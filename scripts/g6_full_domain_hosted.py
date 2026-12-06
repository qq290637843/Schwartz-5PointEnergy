#!/usr/bin/env python3
"""Parallel GitHub-hosted shard replay + full kernel/axiom verification for G6-6 (g4) and G6-8 (g6)."""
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
LIB = Path(".lake/build/lib/lean")
SLICE_SIZE = 40
BIG_THRESHOLD = 55
BUCKET_LEAVES = 15000
OLEAN_SUFFIXES = (".olean", ".olean.private", ".olean.server")


def mod_name(path: Path) -> str:
    return path.with_suffix("").as_posix().replace("/", ".")


def lake(*args: str) -> None:
    print("$ lake", " ".join(args), flush=True)
    subprocess.run(["lake", *args], cwd=REPO, check=True)


def collect_pot_plan(pot: str) -> tuple[list[dict], list[str]]:
    manifest = read_manifest()
    req = set(numerical_paths(manifest, pot, "root0", "A")) | set(numerical_paths(manifest, pot, "root0", "B-"))
    shards: list[dict] = []
    big_stems: list[str] = []
    cur_bucket: list[str] = []
    cur_leaves = 0

    for jf in sorted((REPO / BATCHES).glob(f"{pot}_root0_*.json")):
        if not jf.with_suffix(".lean").exists():
            continue
        reg = parse_batch(manifest, "batch-" + jf.stem.replace("_", "-"), jf.read_text(encoding="utf-8-sig"))
        if not any(p in req for p in reg.paths):
            continue
        d = REPO / BATCHES / jf.stem
        replays = sorted(d.glob("Replay*.lean")) if d.is_dir() else []
        lc = sum(reg.leaf_counts)
        if len(replays) > BIG_THRESHOLD:
            big_stems.append(jf.stem)
            for start in range(0, len(replays), SLICE_SIZE):
                shards.append({
                    "id": f"{pot}-slice-{jf.stem}-{start:03d}",
                    "pot": pot,
                    "kind": "slice",
                    "stem": jf.stem,
                    "start": start,
                    "count": SLICE_SIZE,
                })
        else:
            if cur_bucket and cur_leaves + lc > BUCKET_LEAVES:
                shards.append({
                    "id": f"{pot}-batch-{len(shards):03d}",
                    "pot": pot,
                    "kind": "batches",
                    "stems": cur_bucket,
                })
                cur_bucket, cur_leaves = [], 0
            cur_bucket.append(jf.stem)
            cur_leaves += lc

    if cur_bucket:
        shards.append({
            "id": f"{pot}-batch-{len(shards):03d}",
            "pot": pot,
            "kind": "batches",
            "stems": cur_bucket,
        })
    return shards, big_stems


def snapshot_tasks_oleans() -> set[Path]:
    tasks_lib = REPO / LIB / "FivePointEnergy" / "Tasks"
    if not tasks_lib.exists():
        return set()
    return {
        p.relative_to(REPO)
        for p in tasks_lib.rglob("*")
        if p.is_file() and p.name.endswith(OLEAN_SUFFIXES)
    }


def archive_oleans(rels: list[Path], out_tar: Path) -> None:
    assert rels, "No .olean files produced!"
    with tarfile.open(out_tar, "w:gz") as tf:
        for rel in sorted(rels):
            tf.add(REPO / rel, arcname=rel.as_posix())
    print(f"Archived {len(rels)} files into {out_tar} ({out_tar.stat().st_size} bytes)", flush=True)


def run_shard(shard_json: str) -> None:
    spec = json.loads(shard_json)
    if spec["kind"] == "batches":
        targets = [f"+FivePointEnergy.Tasks.G6.Batches.{stem}:olean" for stem in spec["stems"]]
        lake("build", *targets)
        archive_oleans(sorted(snapshot_tasks_oleans()), REPO / "shard-oleans.tar.gz")
    elif spec["kind"] == "slice":
        stem = spec["stem"]
        d = REPO / BATCHES / stem
        replays = sorted(d.glob("Replay*.lean"))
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
        archive_oleans(rels, REPO / "shard-oleans.tar.gz")
    else:
        raise ValueError(spec)


def certify_pot(pot: str, task_id: str, artifacts_dir: Path) -> None:
    _, big_stems = collect_pot_plan(pot)
    extra = {
        "+Verification.AxiomAudit",
        "+FivePointEnergy.TaskStatements.G6",
        "+FivePointEnergy.Tasks.G6.Batch",
        "+FivePointEnergy.Tasks.G6.Regional",
    }
    for stem in big_stems:
        d = REPO / BATCHES / stem
        ns = f"FivePointEnergy.Tasks.G6.Batches.{stem}"
        extra.add(f"+{ns}.Base")
        for rp in sorted(d.glob("Replay*.lean")):
            for m in re.findall(
                r"^(?:(?:public|private) )?import (?:all )?([A-Za-z0-9_.]+)",
                rp.read_text(encoding="utf-8-sig"),
                re.M,
            ):
                if not m.startswith(ns + ".Replay"):
                    extra.add(f"+{m}")
    lake("build", *sorted(extra))

    tarballs = sorted(artifacts_dir.glob(f"shard-{pot}-*/shard-oleans.tar.gz"))
    assert tarballs, f"No shard tarballs found in {artifacts_dir} for {pot}!"
    print(f"Extracting {len(tarballs)} shard tarballs for {pot}...", flush=True)
    for tb in tarballs:
        with tarfile.open(tb) as tf:
            tf.extractall(path=REPO, filter="data")

    for stem in big_stems:
        d = REPO / BATCHES / stem
        ns = f"FivePointEnergy.Tasks.G6.Batches.{stem}"
        replays = sorted(d.glob("Replay*.lean"))
        for rp in replays:
            assert (REPO / LIB / rp.relative_to(REPO).with_suffix(".olean")).is_file(), f"Missing {rp}"
        data_p = d / "Data.lean"
        body = data_p.read_text(encoding="utf-8-sig").replace("\r\n", "\n")
        body = re.sub(rf"^import {re.escape(ns)}\.Replay[0-9]+[ \t]*\n", "", body, flags=re.M)
        anchor = f"public import {ns}.Base\n"
        assert anchor in body, f"Missing anchor in {data_p}"
        imports = "".join(f"import {mod_name(rp.relative_to(REPO))}\n" for rp in replays)
        data_p.write_text(body.replace(anchor, anchor + imports, 1), encoding="utf-8")
        for src in (data_p, d.with_suffix(".lean")):
            out_o = REPO / LIB / src.relative_to(REPO).with_suffix(".olean")
            out_o.parent.mkdir(parents=True, exist_ok=True)
            lake("env", "lean", "-o", str(out_o), str(src.relative_to(REPO)))

    task_rel = Path(f"FivePointEnergy/Tasks/G6/Task_{task_id.replace('-', '_')}.lean")
    task_out = REPO / LIB / task_rel.with_suffix(".olean")
    task_out.parent.mkdir(parents=True, exist_ok=True)
    lake("env", "lean", "-o", str(task_out), str(task_rel))

    checks = verify.read_checks(REPO / "TASKS.md", task_id)
    verify.run_lean(verify.find_lake(), verify.lean_source(checks))
    sha = hashlib.sha256((REPO / task_rel).read_bytes()).hexdigest()
    report = {
        "task_id": task_id,
        "pot": pot,
        "task_file": task_rel.as_posix(),
        "sha256": sha,
        "checks": checks,
        "status": "VERIFIED_OK",
    }
    Path(REPO / f"certified-{pot}-report.json").write_text(json.dumps(report, indent=2, default=str), encoding="utf-8")
    print(f"=== SUCCESS: {task_id} ({task_rel.as_posix()}, sha256={sha}) passed full type & transitive axiom audit! ===", flush=True)


def main() -> None:
    ap = ArgumentParser()
    ap.add_argument("mode", choices=("plan", "shard", "certify"))
    ap.add_argument("--pot", choices=("g4", "g6"))
    ap.add_argument("--shard-json")
    ap.add_argument("--artifacts", type=Path, default=Path("cloud-artifacts"))
    args = ap.parse_args()
    if args.mode == "plan":
        s4, _ = collect_pot_plan("g4")
        s6, _ = collect_pot_plan("g6")
        print(f"Planned {len(s4)} g4 shards + {len(s6)} g6 shards = {len(s4) + len(s6)} total shards.")
        if "GITHUB_OUTPUT" in os.environ:
            with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as f:
                f.write("shards_g4=" + json.dumps([{"id": s["id"], "pot": s["pot"], "spec": json.dumps(s)} for s in s4]) + "\n")
                f.write("shards_g6=" + json.dumps([{"id": s["id"], "pot": s["pot"], "spec": json.dumps(s)} for s in s6]) + "\n")
    elif args.mode == "shard":
        run_shard(args.shard_json)
    elif args.mode == "certify":
        task_id = "G6-6" if args.pot == "g4" else "G6-8"
        certify_pot(args.pot, task_id, args.artifacts)


if __name__ == "__main__":
    main()
