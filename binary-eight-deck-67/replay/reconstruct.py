"""Reconstruct the three source-only proof archives, checking every digest and CRC.

This is an archive integrity check, not a Lean proof replay.
"""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import tempfile
import zipfile

BASE = Path(__file__).resolve().parent


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def reconstruct(out, extract):
    manifest = json.loads((BASE / "manifest.json").read_text())
    for archive in manifest:
        dest = out / archive["name"]
        with dest.open("wb") as output:
            for info in archive["parts"]:
                part = BASE / info["path"]
                if part.stat().st_size != info["size"] or digest(part) != info["sha256"]:
                    raise ValueError(f"Part failed integrity check: {part.name}")
                with part.open("rb") as inp:
                    shutil.copyfileobj(inp, output)
        if dest.stat().st_size != archive["size"] or digest(dest) != archive["sha256"]:
            raise ValueError(f"Archive failed integrity check: {dest.name}")
        with zipfile.ZipFile(dest) as z:
            if z.testzip() is not None:
                raise ValueError(f"ZIP CRC failed: {dest.name}")
            for n in z.namelist():
                p = Path(n)
                if p.is_absolute() or ".." in p.parts:
                    raise ValueError(f"Unsafe archive path: {n}")
            if extract:
                z.extractall(out)
                for i in z.infolist():
                    if not i.is_dir() and Path(i.filename).suffix == ".sh":
                        (out / i.filename).chmod(0o755)
        print(f"PASS: {dest.name} (SHA-256, size, CRC)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    if args.verify_only:
        with tempfile.TemporaryDirectory() as d:
            reconstruct(Path(d), False)
    else:
        if args.output is None:
            parser.error("--output is required unless --verify-only is used")
        args.output.mkdir(parents=True, exist_ok=False)
        reconstruct(args.output, True)
        print(f"Sources and mathematical data extracted to {args.output}.")
    print("Scope: archive integrity only; see REPLAY.md for Lean source verification.")


if __name__ == "__main__":
    main()
