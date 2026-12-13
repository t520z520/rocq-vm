#!/usr/bin/env bash
# Argument: an xv6iris checkout. Compile only the two pinned source files.
set -euo pipefail
pin=e2d23d627ae3e9c9520399121d260f11592df45f
repo=${1:?pass the path to the xv6iris repository}
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp "$(dirname "$0")/LogAudit.v" "$work/"
for unit in TsoMem TsoLitmus; do
  git -C "$repo" show "$pin:iris/$unit.v" > "$work/$unit.v"
done
printf '\nPrint Assumptions mp_allowed.\nPrint Assumptions mp_fence_forbidden.\nPrint Assumptions iriw_allowed.\n' >> "$work/TsoLitmus.v"
for unit in TsoMem TsoLitmus LogAudit; do
  rocq c -q -Q "$work" xv6iris "$work/$unit.v"
done
