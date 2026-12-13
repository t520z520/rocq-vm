#!/usr/bin/env bash
# Run in the project's Rocq environment. Build only the model dependencies.
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work/src"
while read -r file; do
  case "$file" in
    src/Exec/*|src/ISA/FloatFlocq.v) continue ;;
    src/*.v) ;;
    *) continue ;;
  esac
  mkdir -p "$work/$(dirname "$file")"
  cp "$file" "$work/$file"
  rocq c -q -Q "$work/src" RocqVM "$work/$file"
done < _CoqProject
cp tests/semantics/AlignedStoreAudit.v "$work/"
rocq c -q -Q "$work/src" RocqVM "$work/AlignedStoreAudit.v"
