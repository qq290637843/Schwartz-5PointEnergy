#!/usr/bin/env python3
"""1-by-1 mini-slice builder (4 modules/job, <=7.5GB RSS) + multi-run certify for g10Sharp-root0-0133120."""
from argparse import ArgumentParser
from pathlib import Path
import re, subprocess, sys, tarfile

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "scripts"))
import verify_task as verify

BATCH_DIR = Path("FivePointEnergy/Tasks/G6/Batches/g10Sharp_root0_0133120")
LIB = Path(".lake/build/lib/lean")
NS = "FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_0133120"


def ordered_replays() -> list[Path]:
    mods = sorted((REPO / BATCH_DIR).glob("Replay*.lean"), key=lambda p: int(p.stem.removeprefix("Replay")))
    assert len(mods) == 1450, f"Expected 1450 Replay modules, found {len(mods)}"
    return [p.relative_to(REPO) for p in mods]


def lake(*args: str) -> None:
    print("$ lake", " ".join(args), flush=True)
    subprocess.run(["lake", *args], cwd=REPO, check=True)


def replay_mini(start: int, count: int) -> None:
    mods = ordered_replays()
    selected = mods[start : start + count]
    assert selected, f"Empty mini-slice {start}:{start+count}"
    prefix = re.escape(NS)
    for rel in selected:
        p = REPO / rel
        src = p.read_text(encoding="utf-8")
        rewritten = re.sub(rf"^public import {prefix}\.Replay[0-9]+\n", "", src, flags=re.M)
        p.write_text(rewritten, encoding="utf-8")
    lake("build", f"+{NS}.Base:olean")
    for rel in selected:
        if not (REPO / LIB / rel.with_suffix(".olean")).is_file():
            lake("build", f"+{NS}.{rel.stem}:olean")
    with tarfile.open(REPO / "cloud-replay.tar.gz", "w:gz") as archive:
        for rel in selected:
            compiled = REPO / LIB / rel.with_suffix(".olean")
            assert compiled.is_file(), compiled
            for suffix in ("", ".private", ".server"):
                blob = compiled.with_name(compiled.name + suffix)
                if blob.is_file():
                    archive.add(blob, arcname=blob.relative_to(REPO).as_posix())


def certify(artifacts_root: Path) -> None:
    mods = ordered_replays()
    lake("build", "+Verification.AxiomAudit", "+FivePointEnergy.Tasks.G6.Batch", f"+{NS}.Base")
    tarballs = sorted(artifacts_root.rglob("cloud-replay.tar.gz"))
    assert tarballs, f"No cloud-replay.tar.gz artifacts found under {artifacts_root}!"
    print(f"Extracting {len(tarballs)} replay tarballs...", flush=True)
    for tb in tarballs:
        with tarfile.open(tb) as proofs:
            for member in proofs.getmembers():
                path = Path(member.name)
                assert member.isfile() and path.parent == LIB / BATCH_DIR
                assert re.fullmatch(r"Replay[0-9]+\.olean(?:\.(?:private|server))?", path.name), path
            proofs.extractall(path=REPO, filter="data")
    missing = [p.stem for p in mods if not (REPO / LIB / p.with_suffix(".olean")).is_file()]
    assert not missing, f"Missing {len(missing)} Replay .olean files: {missing[:20]}"
    data = REPO / BATCH_DIR / "Data.lean"
    body = data.read_text(encoding="utf-8")
    body = re.sub(rf"^import {re.escape(NS)}\.Replay[0-9]+\n", "", body, flags=re.M)
    anchor = f"public import {NS}.Base\n"
    assert anchor in body
    imports = "".join(f"import {NS}.{p.stem}\n" for p in mods)
    data.write_text(body.replace(anchor, anchor + imports, 1), encoding="utf-8")
    for source in (data, (REPO / BATCH_DIR).with_suffix(".lean")):
        compiled = REPO / LIB / source.relative_to(REPO).with_suffix(".olean")
        compiled.parent.mkdir(parents=True, exist_ok=True)
        lake("env", "lean", "-o", str(compiled), str(source.relative_to(REPO)))
    selection = "batch-g10Sharp-root0-0133120"
    checks = verify.g6_batch_checks("G6-9", selection)
    verify.run_lean(verify.find_lake(), verify.lean_source(checks))
    print(f"G6-9 {selection}: verified full StrictOnBlock, path decode and transitive axioms!", flush=True)


if __name__ == "__main__":
    ap = ArgumentParser()
    ap.add_argument("mode", choices=("mini", "certify"))
    ap.add_argument("--start", type=int)
    ap.add_argument("--count", type=int, default=4)
    ap.add_argument("--artifacts", type=Path, default=Path("cloud-artifacts"))
    args = ap.parse_args()
    if args.mode == "mini":
        replay_mini(args.start, args.count)
    else:
        certify(args.artifacts)
