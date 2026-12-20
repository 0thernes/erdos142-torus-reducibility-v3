# SPDX-License-Identifier: Apache-2.0
"""Verify names and bytes of every tracked file other than the inventory itself."""
from pathlib import Path
import argparse
import hashlib
import re
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "CHECKSUMS.sha256"


def inventory():
    files = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode("utf-8").split("\0")
    if MANIFEST not in files:
        raise ValueError("Digest list must be tracked")
    rows = []
    for name in sorted(set(files) - {"", MANIFEST}):
        path = ROOT / name
        if path.is_symlink() or not path.is_file() or "\n" in name or "\\" in name:
            raise ValueError("Unexpected path " + name)
        rows.append(hashlib.sha256(path.read_bytes()).hexdigest() + "  " + name + "\n")
    return "".join(rows).encode("utf-8")


def versions():
    version = (ROOT / "VERSION").read_text().strip()
    cff = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    citation = re.findall(r'^version:\s*"([^\n"]+)"$', cff, re.M)
    lake = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    if not version or citation != [version] or lake["version"] != version:
        raise ValueError("VERSION, CITATION.cff and Lake disagree")
    for filename in ("README.md", "paper/main.tex", "CHANGELOG.md"):
        if version not in (ROOT / filename).read_text(encoding="utf-8"):
            raise ValueError("Missing working version in " + filename)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate after reviewing tracked changes.")
    args = parser.parse_args()
    versions()
    path = ROOT / MANIFEST
    actual = inventory()
    if args.write:
        path.write_bytes(actual)
    if actual != path.read_bytes():
        expected = set(path.read_bytes().splitlines())
        observed = set(actual.splitlines())
        raise ValueError("Inventory mismatch: " + str(sorted(expected ^ observed)[:10]))
    print("Checked working version and", actual.count(b"\n"), "tracked file digests.")


if __name__ == "__main__":
    main()
