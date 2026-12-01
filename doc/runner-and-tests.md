# Executable Runner Shell & Nix Flake Test Suites Guide

This guide explains **how to build and run the OCaml-extracted runner (`rocq-vm-run`)** and **how to run all Nix-packaged test, firmware, and OS targets**.

All build artifacts (`rocq-vm`, `rocq-vm-runner`, `virt-dtb`, `opensbi`, `xv6-riscv`, `smoke-bins`) are declared as reproducible Nix derivations in `nix/rocq-vm.nix` and exposed via `flake.nix` (`packages`, `apps`, and `checks`).

---

## 1. Quick-Start Nix Flake Commands

| Command | Description |
| :--- | :--- |
| **`nix run .#smoke`** | Runs 27 cached upstream `riscv-tests` binaries (RV64I/M/A/F/D/C) over NS16550A UART0 (**no HTIF**); 27/27 PASS |
| **`nix flake check`** | Runs the `smoke` suite as a reproducible Nix check |
| **`nix run .#opensbi`** | Boots official **OpenSBI v1.8** (`fw_jump.bin`) with `virt.dtb` over UART0 (default `2000000` steps; override via `nix run .#opensbi -- 4000000` or `-- --max-steps 4000000`) |
| **`nix run .#xv6`** | Boots MIT **`xv6-riscv`** (`kernel.bin` + `--disk fs.img`) exercising CLINT, PLIC, UART0, `virtio-blk` DMA, and Sv39 (default `5000000` steps; override via `nix run .#xv6 -- 10000000`) |
| **`nix run .#arch-test`** | Compiles & runs upstream `riscv-arch-test` self-check tests with Sail golden signatures over UART0 (presets: `--preset quick` [default, 5], `--preset extended` [44], `--preset all-rva20s64` [**362/362 PASS** across `I/M/Zaamo/Zalrsc/F/D/Zca/Zcd/Zba/Zbb/Zbs`], `--ext <EXT>`, or explicit test paths) |
| **`nix run .#run -- <bin> [opts]`** | Invokes the extracted `rocq-vm-run` binary directly on any raw RISC-V binary |
| **`nix build`** (or `.#rocq-vm`) | Typechecks all handwritten Rocq sources under `src/` (default package) |
| **`nix build .#rocq-vm-runner`** | Builds the standalone OCaml-extracted `bin/rocq-vm-run` executable |

---

## 2. Runner Architecture (Non-Destructive `FastMem` Acceleration)

`rocq-vm-run` executes our **actual handwritten Rocq semantics** end-to-end (including `FlocqFloatOps`, `Decode`, `CSR`, `PMP`, `Sv39`, `Ztso` Store Buffer, `CLINT`, `PLIC`, `UART`, `VirtioBlk` DMA, and `Virt`):

1. `src/Exec/FastMem.v` defines a pure `gmap Z byte` memory abstraction strictly for the executable runner (zero axioms; zero changes to `src/ISA/`, `src/Bus/`, or `src/Machine/`).
2. `src/Exec/Extract.v` maps `fast_mem` to OCaml's native `Bytes.t` + `Int64.t` flat buffer (`runner/fast_mem.ml`), and maps `stdpp.bitvector.bv` (and all `bv_*` / `BitOps` primitives) to native OCaml `Int64.t` (`runner/fast_bv.ml`), while keeping arbitrary-precision `Z` intact for `FlocqFloatOps`.
3. `src/Exec/Runner.v` steps harts, `virtio-blk` DMA (`exec_blk_dma_step`), UART TX streaming, and CLINT ticks.
4. `runner/main.ml` wraps the extracted code in a zero-dependency OCaml CLI.

### Runner CLI Flags

```bash
nix run .#run -- <binary.bin> \
  [--dtb <virt.dtb>]        \ # Optional DTB loaded into Boot ROM at 0x1000
  [--disk <fs.img>]         \ # Optional backing disk image for virtio-blk DMA
  [--harts 1]               \ # Number of harts (default: 1)
  [--ram-mb 128]            \ # RAM size in MiB (default: 128)
  [--entry 0x80000000]      \ # Entry PC & load address (default: 0x80000000)
  [--max-steps 500000]      \ # Step limit (default: 500000)
  [--test-mode]               # Exit 0 on UART "PASS", exit 1 on "FAIL"/timeout/halt
```

---

## 3. Declarative Test Assets (`tests/`)

Imperative shell build scripts have been replaced by Nix derivations in `nix/rocq-vm.nix`. `tests/` contains only pure declarative test assets:

- `tests/virt.dts` — QEMU `virt` Device Tree Source matching `qemu_virt_config 1 (128 * 1048576)` verbatim (compiled by `packages.virt-dtb`).
- `tests/uart-env/` (`riscv_test.h`, `link.ld`) — Drop-in UART0 environment for `riscv-tests` (outputs `"PASS\n"` / `"FAIL:<hex>\n"` to `0x10000000` + `wfi`, **zero HTIF**).
- `tests/arch-env/` (`rvmodel_macros.h`) — Drop-in UART0 environment for `riscv-arch-test` self-check mode (**zero HTIF**).

---

## 4. Interactive Development (`nix develop`)

Inside `nix develop`, `rocq`, `vsrocq-language-server`, `ocamlopt`, `riscv64-none-elf-gcc`, `dtc`, and pinned source trees (`$RISCV_TESTS_SRC`, `$RISCV_ARCH_TEST_SRC`, `$XV6_RISCV_SRC`) are available on `PATH` / environment for interactive Rocq development and ad-hoc experiments.
