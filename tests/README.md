# Tests

This directory contains test inputs and focused checks. Nix build and run
definitions live in [`../nix/rocq-vm.nix`](../nix/rocq-vm.nix), with commands
and coverage notes in [`../doc/validation/runner-and-tests.md`](../doc/validation/runner-and-tests.md).

- `virt.dts`: device tree source used for the QEMU `virt` board configuration.
- `uart-env/`: UART pass/fail environment and linker script for the configured
  `riscv-tests` smoke binaries.
- `arch-env/`: UART self-check macros and configuration for architectural
  tests.
- `semantics/`: aligned-store audit input and check script, a focused local
  semantics check.

The upstream suites are fetched as flake inputs and built by Nix; their
generated binaries are not maintained here. Historical execution results and
their limits are documented in [`../doc/validation/verification-results.md`](../doc/validation/verification-results.md).

## Reading a successful check

- [AlignedStoreAudit.v](semantics/AlignedStoreAudit.v) constructs a torn
  read. A passing check reproduces the problem. A model change that excludes
  the trace needs a replacement theorem about allowed outcomes.
- [LogAudit.v](semantics/machcsl/LogAudit.v) checks a separate, pinned
  Rocq memory model. [FabricAudit.lean](semantics/machcsl/FabricAudit.lean)
  checks device dispatch in a reduced Lean build. Neither imports the entire
  upstream machine. See the [audit](../doc/validation/machcsl-comparison.md).
