# rocq-vm

Formal small-step operational semantics of a QEMU `virt`-style multi-hart RISC-V (`RVA20S64 + Priv v1.12 + Ztso + Sstc + B`) machine in Rocq 9.1, **featuring an extensible bus synthesizer and a non-SC memory model**.

**Memory model caveat.** The current byte drains allow a second hart to observe a partially published aligned store. See the [checked counterexample and MachCSL comparison](doc/dev/machcsl-comparison.md).

## Highlights

- **Complete Single-Hart `RVA20S64 + Priv v1.12 + Ztso + Sstc + B` ISA (`src/ISA/`)**:
  - RV64I, M (`Zmmul`), A (`Zaamo`, `Zalrsc`), F & D (complete axiom-free **Flocq** IEEE-754 implementation via parameterized `FloatOps`), C (`Zca`, `Zcd`), **B** (`Zba`, `Zbb`, `Zbs`), `Zicsr`, `Zicntr`, `Zifencei`, `Zicclsm` (misaligned scalar splitting), Privileged ISA 1.12 (`M`/`S`/`U`, `Sstc` `stimecmp` / `menvcfg.STCE`), 16-entry `PMP`, `Sv39` + `Svade`.
  - Explicit micro-architectural relaxations: byte-granular `Ztso` FIFO Store Buffer, non-deterministic abstract TLB (`SFENCE.VMA`), and non-deterministic abstract I-Cache (`FENCE.I`).
  - Zero custom axioms (`hart_step` and `sys_step` are closed under the global context).
- **QEMU `virt` Whole-Machine Bus Synthesizer (`src/Bus/`, `src/Machine/Virt.v`)**:
  - Single-source `VirtBoardConfig` deriving both bus routing and per-hart PMA tables, plus per-instance DTB loaded into Boot ROM (`0x1000`).
  - Strict Cartesian-product `SysState` composing multi-hart arrays, Boot ROM, byte-granular RAM (with proved `ram_load_pure` and `ram_store_frame`), CLINT, PLIC, NS16550A UART0, and VirtIO-MMIO v2 `virtio-blk` (with symmetric DMA bus master).
  - Combinational interrupt wiring (`IrqLines`) and bus write snooping for `LR/SC` reservation invalidation.
- **Native OCaml Runner & UART Test Suites (`src/Exec/`, `runner/`, `tests/`)**:
  - Unlike typical paper-only formal models, `rocq-vm` is **directly executable** via an OCaml-extracted runner shell backed by native `Bytes.t` + `Int64.t` (`FastMem` + `Fast_bv`, strictly isolated in `src/Exec/`).
  - Empirically validated (see [`doc/verification-results.md`](./doc/verification-results.md)): **27/27** `riscv-tests` over UART0 (no HTIF), **362/362** `riscv-arch-test` v4 across all `RVA20S64 + B` extensions (`I`/`M`/`A`/`F`/`D`/`C`/`Zba`/`Zbb`/`Zbs`) against Sail golden signatures, and full **OpenSBI v1.8** boot on `virt.dtb` (auto-detecting Priv v1.12, `rv64imafdc` + `zicntr`, 16 PMPs, CLINT, PLIC, and UART8250).

## Quick Start

```bash
# Typecheck the handwritten Rocq semantics (src/, default package)
nix build
# or explicitly: nix build .#rocq-vm

# Run 27 upstream riscv-tests over NS16550A UART0 (no HTIF)
nix run .#smoke
nix flake check

# Run upstream riscv-arch-test (Sail golden signatures + UART0 self-check)
nix run .#arch-test                       # quick preset (5 tests)
nix run .#arch-test -- --preset extended  # extended preset (38 tests across I/M/A/F/D/C)
nix run .#arch-test -- --ext F            # all tests for a single extension

# Boot official OpenSBI v1.8 with QEMU virt DTB over UART0
nix run .#opensbi                         # default 2,000,000 steps
nix run .#opensbi -- 4000000              # override max-steps

# Boot MIT xv6-riscv with virtio-blk fs.img
nix run .#xv6                             # default 5,000,000 steps

# Run any raw RISC-V binary directly on the extracted runner
nix run .#run -- <binary.bin> --dtb <virt.dtb> --disk <fs.img> --max-steps 500000

# Enter interactive Rocq 9.1 development shell
nix develop
```

## Flake Outputs

- **Packages**:
  - `rocq-vm` *(default)*: Compiled handwritten `RocqVM` semantics (`src/`).
  - `rocq-vm-runner`: Native OCaml-extracted `rocq-vm-run` executable.
  - `virt-dtb`, `opensbi`, `xv6-riscv`, `smoke-bins`: Cached test and firmware artifacts.
  - `rocq-sail-riscv`, `rocq-sail-riscv-src`, `rocq-sail-stdpp`: Golden Sail-RISC-V Rocq reference model generated from `config/rocq-hart.json` (`M`, `Zba`/`Zbb`/`Zbs`, `Zca`, `Zicsr`, `Zicntr`, `Zifencei`, `Sstc`, etc.).
- **Apps**: `smoke`, `arch-test`, `opensbi`, `xv6`, `run`, `gen-rocq`.
- **Checks**: `smoke`.

## Documentation

See [`doc/README.md`](./doc/README.md) for the complete documentation index:

- **Specification**: [`doc/hart-isa.md`](./doc/hart-isa.md), [`doc/machine-bus.md`](./doc/machine-bus.md)
- **Usage & Interfaces**: [`doc/api-reference.md`](./doc/api-reference.md), [`doc/runner-and-tests.md`](./doc/runner-and-tests.md)
- **Verification Results**: [`doc/verification-results.md`](./doc/verification-results.md) *(362/362 `riscv-arch-test`, 27/27 `riscv-tests`, OpenSBI v1.8 boot)*
- **Developer & Proof Plans**: [`doc/dev/sail-equivalence-plan.md`](./doc/dev/sail-equivalence-plan.md)
