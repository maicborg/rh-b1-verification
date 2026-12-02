#!/usr/bin/env python3
"""Stage the pinned preterminal compact targets in the prepared QRH port."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tomllib

PNT = "127b50e33f6033e2147921167a117af96d9ba4ea"
COMPACT = "72fead102f663d5c7a407964a13dc0cf9d977207"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("port", type=Path)
    parser.add_argument("compact", type=Path)
    args = parser.parse_args()
    port, compact = args.port.resolve(), args.compact.resolve()
    for repo, pin in ((port, PNT), (compact, COMPACT)):
        head = subprocess.check_output(
            ["git", "-C", str(repo), "rev-parse", "HEAD"], text=True
        ).strip()
        if head != pin:
            raise SystemExit(f"{repo}: expected {pin}, got {head}")

    compact = compact / "grh-compact"
    if (port / "lean-toolchain").read_text().strip() != (
        compact / "lean-toolchain"
    ).read_text().strip():
        raise SystemExit("Port and compact Lean toolchains differ")

    pinned = []
    for package in (port, compact):
        manifest = json.loads((package / "lake-manifest.json").read_text())
        pinned.append({p["name"]: p["rev"] for p in manifest["packages"]})
    port_revs, compact_revs = pinned
    if compact_revs.get("mathlib") != MATHLIB or any(
        port_revs.get(name) != rev for name, rev in compact_revs.items()
    ):
        raise SystemExit("Port and compact package revisions differ")

    lakefile = port / "lakefile.toml"
    content = lakefile.read_text()
    libraries = {lib["name"] for lib in tomllib.loads(content).get("lean_lib", [])}
    if not {"OAI", "Lib"} <= libraries:
        raise SystemExit("Run the pinned QRH port preparation first")
    if {"New", "Statements"} & libraries or any(
        (port / target).exists() for target in ("New", "Statements.lean")
    ):
        raise SystemExit("Use a fresh prepared port without compact targets")

    src = compact / "src"
    shutil.copy2(src / "Statements.lean", port / "Statements.lean")
    shutil.copytree(src / "New", port / "New", ignore=shutil.ignore_patterns("Main.lean"))
    content += '\n[[lean_lib]]\nname = "Statements"\n'
    content += '\n[[lean_lib]]\nname = "New"\nglobs = ["New.+"]\n'
    lakefile.write_text(content)
    print(f"FINAL ENV PASS: {len(compact_revs)} common packages and nonterminal compact targets")


if __name__ == "__main__":
    main()
