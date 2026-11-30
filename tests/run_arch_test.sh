#!/usr/bin/env bash
set -euo pipefail

# One-click UART-based riscv-arch-test runner for rocq-vm (NO HTIF).
# Usage:
#   ./tests/run_arch_test.sh                    # run default representative tests
#   ./tests/run_arch_test.sh I/I-add-00.S ...   # run specific tests under tests/rv64i/

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
RUNNER="$ROOT_DIR/runner/rocq-vm-run"
BUILD_DIR="/tmp/opencode/rocq-vm-arch-test"
mkdir -p "$BUILD_DIR"

if [[ -z "${RISCV_ARCH_TEST_SRC:-}" ]]; then
  echo "Error: RISCV_ARCH_TEST_SRC is not set. Run inside 'nix develop'." >&2
  exit 1
fi

if [[ ! -x "$RUNNER" ]]; then
  "$ROOT_DIR/tests/build_runner.sh"
fi

if [[ "$#" -gt 0 ]]; then
  TESTS=("$@")
else
  TESTS=(
    "I/I-add-00.S"
    "M/M-mul-00.S"
    "Zaamo/Zaamo-amoadd.d-00.S"
    "F/F-fadd.s-00.S"
    "D/D-fadd.d-00.S"
  )
fi

PASS_COUNT=0
FAIL_COUNT=0

for t in "${TESTS[@]}"; do
  name="${t//\//_}"
  name="${name%.S}"
  src="$RISCV_ARCH_TEST_SRC/tests/rv64i/${t}"
  elf="$BUILD_DIR/${name}.elf"
  bin="$BUILD_DIR/${name}.bin"

  if [[ ! -f "$src" ]]; then
    echo "  $t ... SKIP (not found: $src)"
    continue
  fi

  riscv64-none-elf-gcc \
    -march=rv64imafdc_zicsr_zifencei -mabi=lp64d \
    -static -mcmodel=medany -fvisibility=hidden -nostdlib -nostartfiles \
    -DXLEN=64 -DFLEN=64 -DRVTEST_SELFCHECK \
    -I"$ROOT_DIR/tests/arch-env" \
    -I"$RISCV_ARCH_TEST_SRC/tests/env" \
    -T"$RISCV_ARCH_TEST_SRC/config/sail/sail-RVA20S64/link.ld" \
    "$src" -o "$elf" 2>/dev/null

  riscv64-none-elf-objcopy -O binary "$elf" "$bin"

  printf "  %-28s ... " "$t"
  if out="$("$RUNNER" "$bin" --test-mode --max-steps 500000 2>&1)"; then
    printf "PASS (UART: %s)\n" "$(echo "$out" | tr -d '\r\n')"
    PASS_COUNT=$((PASS_COUNT + 1))
  else
    printf "FAIL (output: %s)\n" "$(echo "$out" | tr -d '\r\n')"
    FAIL_COUNT=$((FAIL_COUNT + 1))
  fi
done

echo ""
echo "riscv-arch-test summary: $PASS_COUNT passed, $FAIL_COUNT failed."
[[ "$FAIL_COUNT" -eq 0 ]]
