#!/usr/bin/env bash
set -euo pipefail

# One-click MIT xv6-riscv build & boot on rocq-vm
# (QEMU virt: CLINT, PLIC, NS16550A UART0, virtio-blk DMA + fs.img, Sv39).

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
RUNNER="$ROOT_DIR/runner/rocq-vm-run"
WORK_DIR="/tmp/opencode/rocq-vm-xv6"
MAX_STEPS="${MAX_STEPS:-5000000}"

if [[ -z "${XV6_RISCV_SRC:-}" ]]; then
  echo "Error: XV6_RISCV_SRC is not set. Run inside 'nix develop'." >&2
  exit 1
fi

if [[ ! -x "$RUNNER" ]]; then
  "$ROOT_DIR/tests/build_runner.sh"
fi

if [[ ! -f "$WORK_DIR/kernel.bin" || ! -f "$WORK_DIR/fs.img" ]]; then
  echo "[run_xv6] Building xv6-riscv kernel & fs.img..."
  rm -rf "$WORK_DIR"
  cp -r "$XV6_RISCV_SRC" "$WORK_DIR"
  chmod -R u+w "$WORK_DIR"
  make -C "$WORK_DIR" TOOLPREFIX=riscv64-none-elf- kernel/kernel fs.img -j"$(nproc)"
  riscv64-none-elf-objcopy -O binary "$WORK_DIR/kernel/kernel" "$WORK_DIR/kernel.bin"
fi

echo "[run_xv6] Booting xv6-riscv on rocq-vm (max steps: $MAX_STEPS)..."
exec "$RUNNER" \
  "$WORK_DIR/kernel.bin" \
  --disk "$WORK_DIR/fs.img" \
  --max-steps "$MAX_STEPS"
