#!/usr/bin/env bash
set -euo pipefail

# UART-based riscv-tests smoke verification suite for rocq-vm (NO HTIF).
# Compiles official upstream riscv-tests ISA tests against tests/uart-env/
# and executes them on the OCaml-extracted rocq-vm-run shell.

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
RUNNER="$ROOT_DIR/runner/rocq-vm-run"
BUILD_DIR="/tmp/opencode/rocq-vm-smoke"
mkdir -p "$BUILD_DIR"

if [[ -z "${RISCV_TESTS_SRC:-}" ]]; then
  echo "Error: RISCV_TESTS_SRC is not set. Run inside 'nix develop'." >&2
  exit 1
fi

if [[ ! -x "$RUNNER" ]]; then
  echo "Building OCaml runner shell..."
  ocamlopt -O2 -I "$ROOT_DIR/runner/extracted" \
    "$ROOT_DIR/runner/extracted/rocq_vm.mli" \
    "$ROOT_DIR/runner/extracted/rocq_vm.ml" \
    "$ROOT_DIR/runner/main.ml" \
    -o "$RUNNER"
fi

# Representative upstream riscv-tests across all mandatory RVA20S64 extensions:
#   RV64I, M, A (Zaamo + Zalrsc), F, D, C (Zca + Zcd)
TESTS=(
  "rv64ui/add"
  "rv64ui/sub"
  "rv64ui/sra"
  "rv64ui/beq"
  "rv64ui/jalr"
  "rv64ui/ld_st"
  "rv64um/mul"
  "rv64um/mulh"
  "rv64um/div"
  "rv64um/rem"
  "rv64ua/amoadd_d"
  "rv64ua/lrsc"
  "rv64uf/fadd"
  "rv64uf/fdiv"
  "rv64uf/fmadd"
  "rv64uf/fmin"
  "rv64uf/fcmp"
  "rv64uf/fclass"
  "rv64uf/fcvt"
  "rv64ud/fadd"
  "rv64ud/fdiv"
  "rv64ud/fmadd"
  "rv64ud/fmin"
  "rv64ud/fclass"
  "rv64ud/fcvt"
  "rv64ud/recoding"
  "rv64uc/rvc"
)

PASS_COUNT=0
FAIL_COUNT=0

for t in "${TESTS[@]}"; do
  name="${t//\//_}"
  src="$RISCV_TESTS_SRC/isa/${t}.S"
  elf="$BUILD_DIR/${name}.elf"
  bin="$BUILD_DIR/${name}.bin"

  riscv64-none-elf-gcc \
    -march=rv64imafdc_zicsr_zifencei -mabi=lp64d \
    -static -mcmodel=medany -fvisibility=hidden -nostdlib -nostartfiles \
    -I"$ROOT_DIR/tests/uart-env" \
    -I"$RISCV_TESTS_SRC/isa/macros/scalar" \
    -T"$ROOT_DIR/tests/uart-env/link.ld" \
    "$src" -o "$elf" 2>/dev/null

  riscv64-none-elf-objcopy -O binary "$elf" "$bin"

  printf "  %-18s ... " "$t"
  if out="$("$RUNNER" "$bin" --test-mode --max-steps 200000 2>&1)"; then
    printf "PASS (UART: %s)\n" "$(echo "$out" | tr -d '\r\n')"
    PASS_COUNT=$((PASS_COUNT + 1))
  else
    printf "FAIL (output: %s)\n" "$(echo "$out" | tr -d '\r\n')"
    FAIL_COUNT=$((FAIL_COUNT + 1))
  fi
done

echo ""
echo "Smoke summary: $PASS_COUNT passed, $FAIL_COUNT failed (total ${#TESTS[@]})."
[[ "$FAIL_COUNT" -eq 0 ]]
