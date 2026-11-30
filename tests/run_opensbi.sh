#!/usr/bin/env bash
set -euo pipefail

# One-click OpenSBI build & boot on rocq-vm (QEMU virt + DTB + NS16550A UART0).

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
RUNNER="$ROOT_DIR/runner/rocq-vm-run"
WORK_DIR="/tmp/opencode/rocq-vm-opensbi"
SRC_DIR="$WORK_DIR/src"
BUILD_DIR="$WORK_DIR/build"
DTB_PATH="$WORK_DIR/virt.dtb"
MAX_STEPS="${MAX_STEPS:-2000000}"

if [[ -z "${OPENSBI_SRC:-}" ]]; then
  echo "Error: OPENSBI_SRC is not set. Run inside 'nix develop'." >&2
  exit 1
fi

if [[ ! -x "$RUNNER" ]]; then
  "$ROOT_DIR/tests/build_runner.sh"
fi

mkdir -p "$WORK_DIR"

echo "[run_opensbi] Compiling QEMU virt DTB ($DTB_PATH)..."
dtc -I dts -O dtb "$ROOT_DIR/tests/virt.dts" -o "$DTB_PATH"

if [[ ! -f "$BUILD_DIR/platform/generic/firmware/fw_jump.bin" ]]; then
  echo "[run_opensbi] Building OpenSBI generic firmware (fw_jump.bin)..."
  rm -rf "$SRC_DIR"
  cp -r "$OPENSBI_SRC" "$SRC_DIR"
  chmod -R u+w "$SRC_DIR"
  make -C "$SRC_DIR" \
    CROSS_COMPILE=riscv64-none-elf- \
    PLATFORM=generic \
    FW_JUMP_ADDR=0x80200000 \
    O="$BUILD_DIR" \
    -j"$(nproc)"
fi

echo "[run_opensbi] Booting OpenSBI on rocq-vm (max steps: $MAX_STEPS)..."
exec "$RUNNER" \
  "$BUILD_DIR/platform/generic/firmware/fw_jump.bin" \
  --dtb "$DTB_PATH" \
  --max-steps "$MAX_STEPS"
