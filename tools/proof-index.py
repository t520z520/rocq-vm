#!/usr/bin/env python3
"""Check the two project manifests and navigate the local Rocq dependency graph."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

os.chdir(Path(__file__).resolve().parents[1])
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("module", nargs="?", help="e.g. SeqMacro or src/ISA/Hart.v")
parser.add_argument("--pending", action="store_true", help="list proof sources outside the build")
args = parser.parse_args()

manifests = ["_CoqProject", "_CoqProject.proofs"]
files = [Path(s.strip()) for f in manifests for s in Path(f).read_text().splitlines()
         if s.strip().endswith(".v")]
if len(files) != len(set(files)):
    sys.exit("Duplicate source in project manifests")
missing = [str(p) for p in files if not p.is_file()]
if missing:
    sys.exit("Missing sources: " + ", ".join(missing))
listed = set(files)
pending = sorted(set(Path("proofs").rglob("*.v")) - listed)
print(f"{sum(p.parts[0] == 'src' for p in files)} model files, "
      f"{sum(p.parts[0] == 'proofs' for p in files)} listed proofs, {len(pending)} unlisted proofs")
if args.pending:
    print(*(str(p) for p in pending), sep="\n")
    sys.exit()

# rocq dep resolves Require, including multi-line imports and re-exports.
result = subprocess.run(["rocq", "dep", "-f", manifests[0], "-f", manifests[1]],
                        text=True, capture_output=True)
if result.returncode or result.stderr:
    sys.exit(result.stderr or "rocq dep failed")
deps = {}
for line in result.stdout.splitlines():
    targets, _, prereqs = line.partition(":")
    p = Path(targets.split()[0]).with_suffix(".v")
    local = {Path(s).with_suffix(".v") for s in prereqs.split()
             if s.startswith(("src/", "proofs/")) and s.endswith(".vo")}
    if local - listed:
        sys.exit(f"{p} depends on unlisted modules: {local - listed}")
    deps[p] = local
if deps.keys() != listed:
    sys.exit("Dependency graph differs from project manifests")
print("Local imports resolve within the manifests. This does not typecheck proofs.")
if args.module:
    matches = [p for p in files if args.module in (str(p), p.stem, p.name)]
    if len(matches) != 1:
        sys.exit("Specify a unique listed module or a repository-relative .v path")
    p = matches[0]
    for label, group in [("Imports", deps[p]), ("Imported by", {q for q in deps if p in deps[q]})]:
        print(f"{label} ({len(group)})")
        for q in sorted(group):
            print("  ", q)
