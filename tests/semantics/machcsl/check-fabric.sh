#!/usr/bin/env bash
# Reduced check, not a build of Sail, Iris or the full upstream project.
# Run with Lean 4.34.1 on PATH, or set LEAN to an absolute path.
set -euo pipefail
pin=5cb9df992c45829f6210b3e4176962d7b7a4c408
repo=${1:?pass a local xv6iris checkout containing the pinned Lean commit}
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp "$(dirname "$0")/FabricAudit.lean" "$work/"
mkdir -p "$work/MachCSL/Dev"
git -C "$repo" show "$pin:MachCSL/TsoMem.lean" > "$work/original"
# The device modules need just four declarations from TsoMem.
{
  echo 'namespace MachCSL'
  grep -E '^(abbrev (CPU|PAddr)|def NCPU) ' "$work/original"
  grep -A1 '^def nthByte' "$work/original"
  echo 'end MachCSL'
} > "$work/MachCSL/TsoMem.lean"
for name in DevIds DevLang Uart Plic Virtio Fabric; do
  git -C "$repo" show "$pin:MachCSL/Dev/$name.lean" > "$work/MachCSL/Dev/$name.lean"
done
cd "$work"
export LEAN_PATH="$work"
for file in MachCSL/{TsoMem,Dev/{DevIds,DevLang,Uart,Plic,Virtio,Fabric}} FabricAudit; do
  "${LEAN:-lean}" -o "$file.olean" "$file.lean"
done
