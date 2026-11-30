# rocq-vm Documentation

`rocq-vm` is a formal, small-step operational semantics of a **QEMU `virt`-style multi-hart RISC-V machine** written in **Rocq 9.1**, targeting the **RVA20S64 + Ztso** profile (all mandatory RVA20S64 extensions plus the ratified Total Store Ordering extension `Ztso`).

The repository also builds a golden reference model (`Riscv.rva20s64`, 60k+ lines of Rocq) exported from `sail-riscv` via Nix Flakes. Rather than verifying systems software directly against auto-generated monadic code, `rocq-vm` provides a clean, handwritten, inductive specification designed for both **real systems verification** (OS kernels, M-mode firmware such as OpenSBI, and MMIO/DMA drivers) and **formal auditability** against the golden ISA model.

---

## Documentation Structure

The documentation is intentionally split into two categories:

### 1. Descriptive Documentation (Project Overview & Specification)
For external readers, reviewers, and users who want to understand *what* `rocq-vm` models and *why* it is designed this way:

- **[`hart-isa.md`](./hart-isa.md)** — Single-hart **RVA20S64 + Ztso** specification: state space (`HartState`), complete Flocq IEEE-754 F/D floating-point design, 16-entry PMP, Sv39 + abstract TLB, abstract I-Cache, `Ztso` Store Buffer, family-grouped `hart_step`, and explicit modeling boundaries.
- **[`machine-bus.md`](./machine-bus.md)** — Whole-machine `virt` specification: single-source `VirtBoardConfig`, per-instance DTB in Boot ROM, Cartesian-product `SysState`, unified relational Load/Store/AMO bus protocol, symmetric Hart + `virtio-blk` DMA bus masters, combinational interrupt wiring (`IrqLines`), `LR/SC` bus write snooping, and `sys_step`.

### 2. Developer & AI Agent Guides (Implementation Plans & Tooling)
For human contributors and AI agents (including subagents) building, testing, and proving the codebase:

- **[`dev/implementation-guide.md`](./dev/implementation-guide.md)** — Tech stack, Rocq/`stdpp`/`Flocq` conventions, `config/rva20s64.json` alignment checklist, directory layout, OCaml runner & UART `riscv-tests` smoke harness, and milestone status.
- **[`dev/sail-equivalence-plan.md`](./dev/sail-equivalence-plan.md)** — Planned proof architecture (not yet implemented) for formally verifying consistency between the handwritten `hart_step` and the exported `Riscv.rva20s64` golden model.

---

## High-Level Design Philosophy

1. **No Spec Shortcuts**: Mandatory RVA20S64 extensions are implemented in full—including complete IEEE-754 F/D arithmetic via Flocq, M+S+U privilege modes, 16-entry PMP, Sv39 virtual memory, and explicit non-deterministic TLB and I-Cache models so that `SFENCE.VMA` and `FENCE.I` carry real semantic weight.
2. **Standard `Ztso` Concurrency**: By targeting the official RISC-V **`Ztso`** memory model, a per-hart byte-granular FIFO Store Buffer provides the *exact* operational memory semantics (no ad-hoc relaxation compromises) while keeping instruction retirement strictly in-order.
3. **Config-Driven Compositional Machine Model**: Whole-machine state is a pure Cartesian product of harts, Boot ROM (holding each instance's DTB), RAM, interrupt controllers (CLINT/PLIC), and peripherals (NS16550A UART, `virtio-blk`). A single `VirtBoardConfig` derives both the bus router's address map and each hart's PMA table. All bus accesses (Load, Store, AMO) are uniform state-transition relations, and DMA devices act as bus masters symmetric to harts.
4. **Executable Validation Without HTIF**: An OCaml-extracted runner shell (`src/Exec/Runner.v` + `runner/main.ml`) executes compiled upstream `riscv-tests` binaries directly on the handwritten semantics, reporting results over NS16550A UART0 (`0x10000000`) rather than HTIF.
5. **Single Explicit Simplification**: The sole intentional architectural simplification in the ISA model is **instruction-level bus atomicity** for multi-transaction instructions (Sv39 page-table walks and split misaligned scalar accesses), documented explicitly in [`hart-isa.md`](./hart-isa.md).

---

## High-Level Roadmap

1. **Phase 1 — Single-Hart RVA20S64 + Ztso Core** *(Implemented)*: Complete single-hart ISA (`src/ISA/*`, zero custom axioms).
2. **Phase 2 — Whole-Machine `virt` Composition & UART Smoke Suite** *(Implemented)*: Multi-hart bus synthesizer (`src/Bus/*`, `src/Machine/Virt.v`), OCaml runner (`src/Exec/`, `runner/`), and UART-based upstream `riscv-tests` smoke suite (`tests/`).
3. **Phase 3 — Golden-Model Validation** *(Planned)*: Formally prove consistency between the single-hart core (`hart_step`) and the exported `sail-riscv` golden model (`Riscv.rva20s64`) on all architectural behavior outside Sail's axiomatized scalar FP kernels.
