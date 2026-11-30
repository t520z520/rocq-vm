# Executable Runner Shell & One-Click Test Suites Guide

This guide explains **how to build and use the OCaml-extracted runner shell (`runner/rocq-vm-run`)** and **how to run each one-click test / firmware / OS script** inside `nix develop`.

---

## 1. Entering the Environment

All tools and upstream test sources are pinned in `flake.nix` / `flake.lock`:

```bash
nix develop
```

Available tools and environment variables inside `nix develop`:

| Tool / Env Var | Purpose |
| :--- | :--- |
| `rocq`, `vsrocq-language-server` | Rocq 9.1.1 + `stdlib` + `stdpp` + `flocq 4.2.2` + `SailStdpp` + `Riscv` |
| `ocamlopt` | Compiles the extracted OCaml runner shell |
| `riscv64-none-elf-gcc` / `objcopy` | Cross-compiles RISC-V tests, firmware, and kernels |
| `dtc` | Compiles Device Tree Source (`.dts`) to binary DTB (`.dtb`) |
| `$RISCV_TESTS_SRC` | Pinned `riscv-software-src/riscv-tests` |
| `$RISCV_ARCH_TEST_SRC` | Pinned `riscv-non-isa/riscv-arch-test` |
| `$OPENSBI_SRC` | Pinned `riscv-software-src/opensbi` |
| `$XV6_RISCV_SRC` | Pinned `mit-pdos/xv6-riscv` |

---

## 2. Fast Native OCaml Runner Shell (`runner/rocq-vm-run`)

### Architecture (Non-Destructive `FastMem` Acceleration)
The runner executes our **actual handwritten Rocq semantics** end-to-end (including `FlocqFloatOps`, `Decode`, `CSR`, `PMP`, `Sv39`, `Ztso` Store Buffer, `CLINT`, `PLIC`, `UART`, `VirtioBlk` DMA, and `Virt`):
1. `src/Exec/FastMem.v` defines a pure `gmap Z byte` memory abstraction strictly for the executable runner (zero axioms, zero changes to `src/ISA/`, `src/Bus/`, or `src/Machine/`).
2. `src/Exec/Extract.v` maps `fast_mem` to OCaml's native `Bytes.t` + `Int64.t` flat buffer (`runner/fast_mem.ml`), giving O(1) RAM/ROM/Disk access and millisecond image loading—while keeping arbitrary-precision `Z` intact so `FlocqFloatOps` never overflows.
3. `src/Exec/Runner.v` steps harts, `virtio-blk` DMA (`exec_blk_dma_step`), UART TX streaming, and CLINT ticks.
4. `runner/main.ml` wraps the extracted code in a zero-dependency OCaml CLI.

### One-Click Build

```bash
./tests/build_runner.sh
```

### CLI Usage

```bash
./runner/rocq-vm-run <binary.bin> \
  [--dtb <virt.dtb>]        \ # Optional DTB loaded into Boot ROM at 0x1000
  [--disk <fs.img>]         \ # Optional backing disk image for virtio-blk DMA
  [--harts 1]               \ # Number of harts (default: 1)
  [--ram-mb 128]            \ # RAM size in MiB (default: 128)
  [--entry 0x80000000]      \ # Entry PC & load address (default: 0x80000000)
  [--max-steps 500000]      \ # Step limit (default: 500000)
  [--test-mode]               # Exit 0 on UART "PASS", exit 1 on "FAIL"/timeout/halt
```

---

## 3. One-Click Test & Boot Scripts (`tests/`)

Every target has its own self-contained one-click script under `tests/` (auto-building `runner/rocq-vm-run` if missing):

| Script | Target | Transport / Notes |
| :--- | :--- | :--- |
| **`./tests/build_runner.sh`** | Rebuild `runner/rocq-vm-run` | Re-extracts `src/Exec/Extract.v` + compiles OCaml `FastMem` runner |
| **`./tests/run_smoke.sh`** | 27 upstream `riscv-tests` (RV64I/M/A/F/D/C) | Pure NS16550A UART0 (`tests/uart-env/`, **no HTIF**); 27/27 PASS |
| **`./tests/run_arch_test.sh`** | Upstream `riscv-arch-test` (self-check mode) | Pure NS16550A UART0 (`tests/arch-env/rvmodel_macros.h`, **no HTIF**); accepts optional test paths |
| **`./tests/run_opensbi.sh`** | Upstream `OpenSBI` (`generic`, `fw_jump.bin`) | Compiles `tests/virt.dts` via `dtc` and boots with `--dtb`; override step cap via `MAX_STEPS=...` |
| **`./tests/run_xv6.sh`** | MIT `xv6-riscv` (`kernel.bin` + `fs.img`) | Builds kernel & disk image and boots with `--disk fs.img` (exercises CLINT, PLIC, UART0, `virtio-blk` DMA, Sv39) |
