#!/usr/bin/env bash
set -euo pipefail

# One-click build for the OCaml-extracted rocq-vm runner shell
# (backed by native OCaml Bytes.t + Int64.t FastMem).

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

mkdir -p runner/extracted

echo "[build_runner] Compiling Rocq runner & extracting OCaml..."
rocq c -Q src RocqVM src/Exec/FastMem.v
rocq c -Q src RocqVM src/Exec/Runner.v
rocq c -Q src RocqVM src/Exec/Extract.v

echo "[build_runner] Compiling native OCaml runner (runner/rocq-vm-run)..."
ocamlopt -O2 -I runner -I runner/extracted \
  runner/fast_mem.ml \
  runner/extracted/rocq_vm.mli runner/extracted/rocq_vm.ml \
  runner/main.ml -o runner/rocq-vm-run

echo "[build_runner] Done: $ROOT_DIR/runner/rocq-vm-run"
