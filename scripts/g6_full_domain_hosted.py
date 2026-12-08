#!/usr/bin/env python3
"""Parallel GitHub-hosted shard replay + full kernel/axiom verification for G6 full-domain assemblies.

Aligned 1-to-1 with upstream `scripts/certify_g6_assembly.py` and `.github/workflows/g6-grouped-assembly.yml`:
- Every matrix job uploads a single `shard-oleans.tar.gz` artifact named `shard-{matrix.shard.id}` containing
  disjoint `.lake/build/lib/lean/FivePointEnergy/Tasks/G6/Batches/.../*.olean*` files.
- Batches containing `Dual*.lean` (`DualBatch*` + `DualReplacement`) are NEVER sliced (`shard-*-slice-*`);
  each runs as its own dedicated single-stem `"batches"` shard (`shard-{pot}-batch-NNN`) so upstream
  `certify_g6_assembly.py` restores `DualBatch*`, `DualReplacement`, retained `Replay*`, `Data`, and `{stem}`
  directly without `reassemble`.
- Pure `Replay*.lean` large batches are sliced into `shard-{pot}-slice-{stem}-{start:04d}` and built 1-by-1
  sequentially for `g5Flat`/`g10Sharp` to stay well inside 16 GB runner RAM, while keeping total matrix jobs <= 240.
"""
from __future__ import annotations

from argparse import ArgumentParser
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "scripts"))
sys.path.insert(0, str(REPO / "scripts" / "g6"))

import verify_task as verify
from shard_manifest import numerical_paths, read_manifest
from batch_manifest import parse_batch

BATCHES = Path("FivePointEnergy/Tasks/G6/Batches")
BATCH_PREFIX = "FivePointEnergy.Tasks.G6.Batches."
LIB = Path(".lake/build/lib/lean")
IMPORT_RE = re.compile(r"^(?:(?:public|private|meta) )*import (?:all )?(\w+(?:\.\w+)*)", re.M | re.ASCII)
SLICE_SIZE = 40
BIG_THRESHOLD = 55
BUCKET_LEAVES = 15000
OLEAN_SUFFIXES = (".olean", ".olean.private", ".olean.server")


def mod_name(path: Path) -> str:
    return path.with_suffix("").as_posix().replace("/", ".")


def source_for(module: str) -> Path:
    path = Path(*module.split(".")).with_suffix(".lean")
    if module.startswith("SphericalGeometry."):
        path = Path("Vendor") / path
    return path


def dependencies(module: str) -> list[str]:
    path = REPO / source_for(module)
    return IMPORT_RE.findall(path.read_text(encoding="utf-8-sig")) if path.is_file() else []


def dependency_order(targets: list[str]) -> list[str]:
    seen: set[str] = set()
    order: list[str] = []

    def visit(module: str) -> None:
        if module in seen or not (REPO / source_for(module)).is_file():
            return
        seen.add(module)
        for dep in dependencies(module):
            visit(dep)
        order.append(module)

    for target in targets:
        visit(target)
    return order


def lake(*args: str) -> None:
    print("$ lake", " ".join(args), flush=True)
    subprocess.run(["lake", *args], cwd=REPO, check=True)


POT_TO_TASK = {
    "g4": "G6-6",
    "g5Flat": "G6-7",
    "g6": "G6-8",
    "g10Sharp": "G6-9",
    "g3": "G6-N",
}


def sorted_replays(d: Path) -> list[Path]:
    return sorted(
        (p for p in d.glob("Replay*.lean") if re.fullmatch(r"Replay\d+", p.stem)),
        key=lambda p: int(p.stem.removeprefix("Replay")),
    )


def collect_pot_plan(pot: str, skip_stems: set[str] | None = None) -> tuple[list[dict], list[str]]:
    skip_stems = skip_stems or set()
    if pot == "g10Sharp":
        slice_sz = 25
    elif pot == "g5Flat":
        slice_sz = 20
    else:
        slice_sz = SLICE_SIZE
    bucket_lim = 10000 if pot == "g10Sharp" else BUCKET_LEAVES
    manifest = read_manifest()
    req = set(numerical_paths(manifest, pot, "root0", "A")) | set(numerical_paths(manifest, pot, "root0", "B-"))
    shards: list[dict] = []
    sliced_stems: list[str] = []
    cur_bucket: list[str] = []
    cur_leaves = 0

    def flush_bucket() -> None:
        nonlocal cur_bucket, cur_leaves
        if cur_bucket:
            shards.append({
                "id": f"{pot}-batch-{len(shards):03d}",
                "pot": pot,
                "kind": "batches",
                "stems": cur_bucket,
            })
            cur_bucket, cur_leaves = [], 0

    for jf in sorted((REPO / BATCHES).glob(f"{pot}_root0_*.json")):
        if not jf.with_suffix(".lean").exists():
            continue
        reg = parse_batch(manifest, "batch-" + jf.stem.replace("_", "-"), jf.read_text(encoding="utf-8-sig"))
        if not any(p in req for p in reg.paths):
            continue
        d = REPO / BATCHES / jf.stem
        replays = sorted_replays(d) if d.is_dir() else []
        has_dual = any(d.glob("Dual*.lean")) if d.is_dir() else False
        lc = sum(reg.leaf_counts)

        if has_dual:
            # Sparse-dual + retained-replay batch: build intact on 1 dedicated runner so
            # upstream certify_g6_assembly.py restores DualBatch*, DualReplacement, Replay*, Data, and {stem} directly.
            if jf.stem in skip_stems:
                continue
            flush_bucket()
            shards.append({
                "id": f"{pot}-batch-{len(shards):03d}",
                "pot": pot,
                "kind": "batches",
                "stems": [jf.stem],
            })
        elif len(replays) > BIG_THRESHOLD or (pot == "g10Sharp" and len(replays) > 25):
            sliced_stems.append(jf.stem)
            if jf.stem in skip_stems:
                continue
            for start in range(0, len(replays), slice_sz):
                shards.append({
                    "id": f"{pot}-slice-{jf.stem}-{start:04d}",
                    "pot": pot,
                    "kind": "slice",
                    "stem": jf.stem,
                    "start": start,
                    "count": slice_sz,
                })
        else:
            if jf.stem in skip_stems:
                continue
            if cur_bucket and cur_leaves + lc > bucket_lim:
                flush_bucket()
            cur_bucket.append(jf.stem)
            cur_leaves += lc

    flush_bucket()
    assert len(shards) <= 250, f"Shard count {len(shards)} exceeds GitHub Actions 256-job matrix safety limit!"
    return shards, sliced_stems


def collect_stem_oleans(stems: list[str]) -> list[Path]:
    batches_lib = REPO / LIB / BATCHES
    rels: set[Path] = set()
    for stem in stems:
        for suffix in OLEAN_SUFFIXES:
            top_o = batches_lib / f"{stem}{suffix}"
            if top_o.is_file():
                rels.add(top_o.relative_to(REPO))
        sub_d = batches_lib / stem
        if sub_d.is_dir():
            for p in sub_d.rglob("*"):
                if p.is_file() and p.name.endswith(OLEAN_SUFFIXES):
                    rels.add(p.relative_to(REPO))
    return sorted(rels)


def archive_oleans(rels: list[Path], out_tar: Path) -> None:
    assert rels, "No .olean files produced!"
    with tarfile.open(out_tar, "w:gz") as tf:
        for rel in sorted(rels):
            tf.add(REPO / rel, arcname=rel.as_posix())
    print(f"Archived {len(rels)} files into {out_tar} ({out_tar.stat().st_size} bytes)", flush=True)


def run_shard(shard_json: str) -> None:
    spec = json.loads(shard_json)
    if spec["kind"] == "batches":
        if len(spec["stems"]) == 1 and any((REPO / BATCHES / spec["stems"][0]).glob("Dual*.lean")):
            stem = spec["stems"][0]
            ns = f"FivePointEnergy.Tasks.G6.Batches.{stem}"
            d = REPO / BATCHES / stem
            lake("build", f"+{ns}.Base:olean")
            dual_targets = [f"+{mod_name(p.relative_to(REPO))}:olean" for p in sorted(d.glob("Dual*.lean"))]
            for i in range(0, len(dual_targets), 80):
                lake("build", *dual_targets[i : i + 80])
            # Build reachable Replay modules via Lake (chunked by 4 when >100 small Replay files, else 1-by-1 to avoid 16 GB OOM)
            rep_mods = [f"+{m}:olean" for m in dependency_order([ns]) if m.startswith(ns + ".Replay")]
            step = 4 if len(rep_mods) > 100 else 1
            for i in range(0, len(rep_mods), step):
                lake("build", *rep_mods[i : i + step])
            lake("build", f"+{ns}:olean")
        else:
            targets = [f"+FivePointEnergy.Tasks.G6.Batches.{stem}:olean" for stem in spec["stems"]]
            lake("build", *targets)
        archive_oleans(collect_stem_oleans(spec["stems"]), REPO / "shard-oleans.tar.gz")
    elif spec["kind"] == "slice":
        stem = spec["stem"]
        d = REPO / BATCHES / stem
        replays = sorted_replays(d)
        selected = replays[spec["start"] : spec["start"] + spec["count"]]
        assert selected
        ns = f"FivePointEnergy.Tasks.G6.Batches.{stem}"
        prefix = re.escape(ns)
        for p in selected:
            txt = p.read_text(encoding="utf-8-sig")
            rewritten = re.sub(
                rf"^(?:public |private )?import {prefix}\.Replay[0-9]+[ \t]*\r?\n",
                "",
                txt,
                flags=re.M,
            )
            p.write_text(rewritten, encoding="utf-8")
        lake("build", f"+{ns}.Base:olean")
        if spec.get("pot") in ("g10Sharp", "g5Flat"):
            for p in selected:
                lake("build", f"+{mod_name(p.relative_to(REPO))}:olean")
        else:
            targets = [f"+{mod_name(p.relative_to(REPO))}:olean" for p in selected]
            lake("build", *targets)
        rels: list[Path] = []
        for p in selected:
            compiled = REPO / LIB / p.relative_to(REPO).with_suffix(".olean")
            assert compiled.is_file(), f"Missing compiled {compiled}"
            for suffix in ("", ".private", ".server"):
                blob = compiled.with_name(compiled.name + suffix)
                if blob.is_file():
                    rels.append(blob.relative_to(REPO))
        if spec["start"] == 0:
            sub_d = REPO / LIB / BATCHES / stem
            if sub_d.is_dir():
                for p in sorted(sub_d.rglob("*")):
                    if not (p.is_file() and p.name.endswith(OLEAN_SUFFIXES)):
                        continue
                    base_mod = p.name.split(".", 1)[0]
                    if base_mod == "Data" or re.fullmatch(r"(?:Replay|Leaf)\d+", base_mod):
                        continue
                    rels.append(p.relative_to(REPO))
        archive_oleans(rels, REPO / "shard-oleans.tar.gz")
    else:
        raise ValueError(spec)


def certify_pot(pot: str, task_id: str, artifacts_dir: Path) -> None:
    """Reassemble and verify using the exact same dependency/reassembly semantics as scripts/certify_g6_assembly.py."""
    _, sliced_stems = collect_pot_plan(pot)
    top = f"FivePointEnergy.Tasks.G6.Task_{task_id.replace('-', '_')}"
    modules = dependency_order([top])

    sliced_mods = {BATCH_PREFIX + stem for stem in sliced_stems}
    reassemble = sliced_mods | {m + ".Data" for m in sliced_mods}
    numerical = {m for m in modules if re.search(r"\.(?:Replay|Leaf)\d+$", m)}
    replay_dependent: set[str] = set()
    for module in modules:
        if module in numerical or any(dep in replay_dependent for dep in dependencies(module)):
            replay_dependent.add(module)
    support = [m for m in modules if not m.startswith(BATCH_PREFIX) and m != top and m not in replay_dependent]
    support_dependencies = set(dependency_order(support))

    tarballs = sorted(artifacts_dir.rglob("shard-oleans.tar.gz"))
    assert tarballs, f"No shard-oleans.tar.gz tarballs found in {artifacts_dir} for {pot}!"
    print(f"Extracting {len(tarballs)} disjoint shard-oleans.tar.gz tarballs for {pot}...", flush=True)
    seen_entries: dict[str, bytes] = {}
    restored: set[str] = set()
    for tb in tarballs:
        with tarfile.open(tb) as tf:
            for entry in tf:
                if not entry.isfile():
                    continue
                blob = tf.extractfile(entry).read()
                fp = hashlib.sha256(blob).digest()
                if entry.name in seen_entries and seen_entries[entry.name] != fp:
                    raise ValueError(f"Conflicting versions of {entry.name} across shard tarballs!")
                seen_entries[entry.name] = fp
                dest = REPO / entry.name
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(blob)
                if entry.name.endswith(".olean"):
                    rel_mod = Path(entry.name).relative_to(LIB).with_suffix("").as_posix().replace("/", ".")
                    restored.add(rel_mod)

    absent = sorted(numerical - restored)
    assert not absent, f"Missing {len(absent)} numerical modules from shards, starting with {absent[:5]}"

    lake("build", "+Verification.AxiomAudit", *(f"+{m}:olean" for m in support))
    compiled = support_dependencies | (restored - reassemble - {top})

    for module in modules:
        if module in compiled:
            continue
        if re.search(r"\.(?:Replay|Leaf)\d+$", module):
            raise ValueError(f"Numerical proof missing from restored shards: {module}")
        src = source_for(module)
        if module in reassemble and module.endswith(".Data"):
            stem_mod = module.removesuffix(".Data")
            names = [m for m in modules if m.startswith(stem_mod + ".Replay")]
            body = (REPO / src).read_text(encoding="utf-8-sig").replace("\r\n", "\n")
            body = re.sub(rf"^(?:(?:public|private) )?import {re.escape(stem_mod)}\.Replay\d+[ \t]*\n", "", body, flags=re.M)
            anchor = f"public import {stem_mod}.Base\n"
            assert names and body.count(anchor) == 1, f"No unambiguous Replay assembly point in {src}"
            explicit = "".join(f"import {name}\n" for name in names)
            (REPO / src).write_text(body.replace(anchor, anchor + explicit, 1), encoding="utf-8")
        out_o = REPO / LIB / src.with_suffix(".olean")
        out_o.parent.mkdir(parents=True, exist_ok=True)
        lake("env", "lean", "-o", str(out_o), str(src))

    task_rel = source_for(top)
    checks = verify.read_checks(REPO / "TASKS.md", task_id)
    verify.run_lean(verify.find_lake(), verify.lean_source(checks))
    sha = hashlib.sha256((REPO / task_rel).read_bytes()).hexdigest()
    report = {
        "task_id": task_id,
        "pot": pot,
        "task_file": task_rel.as_posix(),
        "sha256": sha,
        "shard_tarballs": len(tarballs),
        "restored_modules": len(restored),
        "checks": checks,
        "status": "VERIFIED_OK",
    }
    Path(REPO / f"certified-{pot}-report.json").write_text(json.dumps(report, indent=2, default=str), encoding="utf-8")
    print(f"=== SUCCESS: {task_id} ({task_rel.as_posix()}, sha256={sha}) passed full type & transitive axiom audit! ===", flush=True)


def prep_0133131_base() -> None:
    lake(
        "build",
        "+FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_0133131.Base:olean",
        "+FivePointEnergy.Tasks.G6.GeometryDual.Sharp:olean",
        "+FivePointEnergy.Tasks.G6.GeometryDual.Flat:olean",
        "+FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval:olean",
    )
    fpe_lib = REPO / LIB / "FivePointEnergy"
    rels = sorted(p.relative_to(REPO) for p in fpe_lib.rglob("*") if p.is_file())
    archive_oleans(rels, REPO / "prep-base.tar.gz")


def prep_0133131_part(prep_dir: Path, targets: list[str]) -> None:
    for tb in sorted(prep_dir.rglob("*.tar.gz")):
        with tarfile.open(tb) as tf:
            tf.extractall(path=REPO, filter="data")
    ns = "FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_0133131"
    full_targets = [f"+{ns}.{t}:olean" for t in targets]
    lake("build", *full_targets)
    sub_d = REPO / LIB / BATCHES / "g5Flat_root0_0133131"
    rels = sorted(
        p.relative_to(REPO)
        for p in sub_d.rglob("*")
        if p.is_file() and not p.name.startswith("Base.")
    )
    archive_oleans(rels, REPO / "prep-part.tar.gz")


def assemble_0133131(prep_dir: Path) -> None:
    lake(
        "build",
        "+FivePointEnergy.Tasks.G6.Batch:olean",
        "+FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_0133131.Base:olean",
        "+FivePointEnergy.Tasks.G6.GeometryDual.Sharp:olean",
        "+FivePointEnergy.Tasks.G6.GeometryDual.Flat:olean",
        "+FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval:olean",
    )
    for tb in sorted(prep_dir.rglob("*.tar.gz")):
        with tarfile.open(tb) as tf:
            tf.extractall(path=REPO, filter="data")
    d = REPO / BATCHES / "g5Flat_root0_0133131"
    for src in (d / "Data.lean", d.with_suffix(".lean")):
        out_o = REPO / LIB / src.relative_to(REPO).with_suffix(".olean")
        out_o.parent.mkdir(parents=True, exist_ok=True)
        lake("env", "lean", "-o", str(out_o), str(src.relative_to(REPO)))
    archive_oleans(collect_stem_oleans(["g5Flat_root0_0133131"]), REPO / "shard-oleans.tar.gz")


def main() -> None:
    ap = ArgumentParser()
    ap.add_argument("mode", choices=("plan", "shard", "certify", "prep-0133131-base", "prep-0133131-part", "assemble-0133131"))
    ap.add_argument("--pot", choices=tuple(POT_TO_TASK.keys()))
    ap.add_argument("--skip-stem", action="append", default=[])
    ap.add_argument("--shard-json")
    ap.add_argument("--artifacts", type=Path, default=Path("cloud-artifacts"))
    ap.add_argument("--targets", nargs="*", default=[])
    args = ap.parse_args()
    if args.mode == "plan":
        pots = [args.pot] if args.pot else ["g4", "g6"]
        skip_set = set(args.skip_stem)
        for p in pots:
            sp_all, sliced = collect_pot_plan(p)
            sp = [
                s for s in sp_all
                if s.get("stem") not in skip_set
                and not (s.get("kind") == "batches" and set(s.get("stems", ())) <= skip_set)
            ]
            print(f"Planned {len(sp)}/{len(sp_all)} {p} shards ({len(sliced)} sliced pure-Replay stems).")
            if "GITHUB_OUTPUT" in os.environ:
                with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as f:
                    f.write(f"shards_{p}=" + json.dumps([{"id": s["id"], "pot": s["pot"], "spec": json.dumps(s)} for s in sp]) + "\n")
    elif args.mode == "shard":
        run_shard(args.shard_json)
    elif args.mode == "certify":
        assert args.pot in POT_TO_TASK
        certify_pot(args.pot, POT_TO_TASK[args.pot], args.artifacts)
    elif args.mode == "prep-0133131-base":
        prep_0133131_base()
    elif args.mode == "prep-0133131-part":
        prep_0133131_part(args.artifacts, args.targets)
    elif args.mode == "assemble-0133131":
        assemble_0133131(args.artifacts)


if __name__ == "__main__":
    main()
