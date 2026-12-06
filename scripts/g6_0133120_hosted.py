#!/usr/bin/env python3
"""Replay g10Sharp-root0-0133120 certificate slices on GitHub-hosted runners and run full verify_task checks."""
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
import verify_task as verify

BATCH_DIR = Path("FivePointEnergy/Tasks/G6/Batches/g10Sharp_root0_0133120")
LIB = Path(".lake/build/lib/lean")
NS = "FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_0133120"
SLICE_SIZE = 16


def ordered_replays() -> list[Path]:
    mods = sorted((REPO / BATCH_DIR).glob("Replay*.lean"), key=lambda p: int(p.stem.removeprefix("Replay")))
    assert len(mods) == 1450, f"Expected 1450 Replay modules, found {len(mods)}"
    return [p.relative_to(REPO) for p in mods]


def lake(*args: str) -> None:
    print("$ lake", " ".join(args), flush=True)
    subprocess.run(["lake", *args], cwd=REPO, check=True)


def plan() -> None:
    mods = ordered_replays()
    jobs = [{"start": s} for s in range(0, len(mods), SLICE_SIZE)]
    print(f"Planned {len(jobs)} slices of up to {SLICE_SIZE} modules for {len(mods)} Replay modules.")
    if "GITHUB_OUTPUT" in os.environ:
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as out:
            print("shards=" + json.dumps(jobs), file=out)


def replay(start: int) -> None:
    mods = ordered_replays()
    selected = mods[start : start + SLICE_SIZE]
    assert selected and start % SLICE_SIZE == 0
    prefix = re.escape(NS)
    for rel in selected:
        p = REPO / rel
        src = p.read_text(encoding="utf-8")
        rewritten = re.sub(rf"^public import {prefix}\.Replay[0-9]+\n", "", src, flags=re.M)
        p.write_text(rewritten, encoding="utf-8")
    lake("build", f"+{NS}.Base:olean")
    for off in range(0, len(selected), 2):
        sub = [rel for rel in selected[off : off + 2] if not (REPO / LIB / rel.with_suffix(".olean")).is_file()]
        if not sub:
            continue
        try:
            lake("build", *(f"+{NS}.{rel.stem}:olean" for rel in sub))
        except subprocess.CalledProcessError:
            for rel in sub:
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


def certify() -> None:
    mods = ordered_replays()
    lake("build", "+Verification.AxiomAudit", "+FivePointEnergy.Tasks.G6.Batch", f"+{NS}.Base")
    tarballs = sorted((REPO / "cloud-artifacts").glob("*/cloud-replay.tar.gz"))
    assert tarballs, "No cloud-replay.tar.gz artifacts found!"
    for tb in tarballs:
        with tarfile.open(tb) as proofs:
            for member in proofs.getmembers():
                path = Path(member.name)
                assert member.isfile() and path.parent == LIB / BATCH_DIR
                assert re.fullmatch(r"Replay[0-9]+\.olean(?:\.(?:private|server))?", path.name), path
            proofs.extractall(path=REPO, filter="data")
    assert all((REPO / LIB / p.with_suffix(".olean")).is_file() for p in mods)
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
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("mode", choices=("plan", "replay", "certify"))
    ap.add_argument("--start", type=int)
    args = ap.parse_args()
    if args.mode == "plan":
        plan()
    elif args.mode == "replay":
        replay(args.start)
    else:
        certify()
