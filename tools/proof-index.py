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
parser.add_argument("--path", action="store_true", help="locate a proof by name without running Rocq")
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
proofs = sorted(Path("proofs/SailEquiv").rglob("*.v"))
# All leaves share a logical namespace, including unlisted files that
# Rocq might discover when resolving an import.
by_name = {}
for p in proofs:
    if p.stem in by_name:
        sys.exit(f"Duplicate proof module: {p} and {by_name[p.stem]}")
    by_name[p.stem] = p
if args.path:
    if not args.module:
        parser.error("--path requires a module")
    key = Path(args.module).stem
    if key not in by_name:
        sys.exit(f"No proof named {key}")
    print(by_name[key])
    sys.exit()
roots = {Path(line.split()[1]) for line in Path("_CoqProject.proofs").read_text().splitlines()
         if line.startswith("-Q ") and line.split()[-1] == "RocqVMProofs.SailEquiv"}
leaves = {p.parent for p in proofs}
if any(set(root.parents) & roots for root in roots):
    sys.exit("Overlapping -Q mappings for SailEquiv")
if roots != leaves:
    sys.exit(f"Check -Q mappings for: {sorted(roots ^ leaves)}")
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
seen = set()
for p in files:
    if p.parts[0] == "proofs" and deps[p] - seen:
        sys.exit(f"{p} precedes its dependencies: {sorted(deps[p] - seen)}")
    seen.add(p)
if args.module:
    matches = [p for p in files if args.module in (str(p), p.stem, p.name)]
    if len(matches) != 1:
        sys.exit("Specify a unique listed module or a repository-relative .v path")
    p = matches[0]
    print(p)
    for label, group in [("Imports", deps[p]), ("Imported by", {q for q in deps if p in deps[q]})]:
        print(f"{label} ({len(group)})")
        for q in sorted(group):
            print("  ", q)
