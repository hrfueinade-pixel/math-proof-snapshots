#!/usr/bin/env python3
"""Reconstruct and replay the exact Lean source dependency closure.

The object archive deduplicates byte-identical modules without merging
different versions of modules that happen to have the same name.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
manifest = json.loads((HERE / "manifest.json").read_text())
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("case", choices=["all", *manifest["cases"]], default="all", nargs="?")
parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
parser.add_argument("--verify-only", action="store_true", help="Check every stored source hash, without compiling.")
parser.add_argument("--extract", type=Path, help="Extract to a new or empty directory for inspection.")
args = parser.parse_args()
objects = {}
with zipfile.ZipFile(HERE / "lean-sources.zip") as archive:
    for name in archive.namelist():
        if not re.fullmatch(r"objects/[0-9a-f]{64}\.lean", name):
            raise ValueError(f"Unexpected archive member: {name}")
        data = archive.read(name)
        digest = Path(name).stem
        if hashlib.sha256(data).hexdigest() != digest or digest in objects:
            raise ValueError(f"Invalid source object: {name}")
        objects[digest] = data

cases = manifest["cases"]
for case, entry in cases.items():
    files = set()
    for filename, digest in entry["modules"]:
        if not re.fullmatch(r"[A-Za-z0-9_]+\.lean", filename) or filename in files or digest not in objects:
            raise ValueError(f"Invalid module in {case}: {filename}")
        files.add(filename)
    if not all(root + ".lean" in files for root in entry["roots"]):
        raise ValueError(f"Missing root in {case}")
print(f"Validated {len(objects)} unique sources, {sum(len(t['exact']) for t in cases.values())} exact theorem endpoints.", flush=True)
if args.verify_only:
    raise SystemExit(0)

selected = cases if args.case == "all" else {args.case: cases[args.case]}
def extract(directory: Path):
    for case, entry in selected.items():
        folder = directory / case
        folder.mkdir(parents=True, exist_ok=False)
        (folder / "lean-toolchain").write_text("leanprover/lean4:v4.19.0\n")
        for filename, digest in entry["modules"]:
            (folder / filename).write_bytes(objects[digest])

if args.extract is not None:
    args.extract.mkdir(parents=True, exist_ok=True)
    extract(args.extract)
    print("Extracted standalone source directories; no compilation performed.")
    raise SystemExit(0)

lean = shutil.which(args.lean)
if lean is None:
    raise SystemExit("Install Lean 4.19.0 or set LEAN to its executable.")
version = subprocess.check_output([lean, "--version"], text=True)
if not version.startswith("Lean (version 4.19.0,"):
    raise SystemExit(f"Expected Lean 4.19.0; got {version.strip()}")
print(version.strip(), flush=True)
allowed = {"propext", "Classical.choice", "Quot.sound"}
with tempfile.TemporaryDirectory(prefix="qgt-replay-") as temporary:
    folder = Path(temporary)
    extract(folder)
    for case, entry in selected.items():
        cwd = folder / case
        env = {**os.environ, "LEAN_PATH": str(cwd)}
        print(f"Replaying {case} ({len(entry['modules'])} modules)", flush=True)
        for filename, _ in entry["modules"]:
            subprocess.run([lean, "-o", filename.removesuffix(".lean") + ".olean", filename],
                           cwd=cwd, env=env, check=True)
        check = cwd / "Audit.lean"
        checks = [f"import {module}" for module in entry["roots"]]
        for t in entry["exact"]:
            checks.extend((f"#check {t['theorem']}", f"#print axioms {t['theorem']}"))
        check.write_text("\n".join(checks) + "\n")
        log = subprocess.check_output([lean, check.name], cwd=cwd, env=env, text=True)
        print(log, end="")
        for t in entry["exact"]:
            name = re.escape(t["theorem"])
            if re.search(rf"'{name}' does not depend on any axioms", log):
                continue
            found = re.search(rf"'{name}' depends on axioms: \[([^]]*)\]", log)
            if not found or not set(found[1].split(", ")) <= allowed:
                raise ValueError(f"Unexpected axiom audit: {t['theorem']}")
print("All requested exact theorem replays passed.", flush=True)
