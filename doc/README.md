# rocq-vm Documentation

`rocq-vm` is a formal, small-step operational semantics of a **QEMU `virt`-style multi-hart RISC-V machine** written in **Rocq 9.1**, targeting the **RVA20S64 + Ztso + Sstc + B** profile (all mandatory RVA20S64 extensions plus `Ztso`, `Sstc`, and `B` [`Zba`/`Zbb`/`Zbs`]).

The repository also builds a golden reference model (`Riscv.rva20s64`, 60k+ lines of Rocq) exported from `sail-riscv` via Nix Flakes. Rather than verifying systems software directly against auto-generated monadic code, `rocq-vm` provides a clean, handwritten, inductive specification designed for both **real systems verification** (OS kernels, M-mode firmware such as OpenSBI, and MMIO/DMA drivers) and **formal auditability** against the golden ISA model.

---

## Documentation Structure

### 1. Descriptive Documentation (Specification & Design Rationale)
For external readers, reviewers, and users who want to understand *what* `rocq-vm` models and *why* it is designed this way:

- **[`hart-isa.md`](./hart-isa.md)** — Single-hart **RVA20S64 + Ztso + Sstc + B** specification: state space (`HartState`), complete Flocq IEEE-754 F/D design, `B` (`Zba`/`Zbb`/`Zbs`), `Sstc` (`stimecmp`), 16-entry PMP, Sv39 + abstract TLB, abstract I-Cache, `Ztso` Store Buffer, family-grouped `hart_step`, and the one explicit modeling simplification.
- **[`machine-bus.md`](./machine-bus.md)** — Whole-machine `virt` specification: single-source `VirtBoardConfig`, per-instance DTB in Boot ROM, Cartesian-product `SysState`, unified relational Load/Store/AMO bus protocol, symmetric Hart + `virtio-blk` DMA bus masters, combinational interrupt wiring (`IrqLines`), `LR/SC` bus write snooping, and `sys_step`.

### 2. How-To & Interface Guides (Using the Model, Runner & Test Suites)
For anyone importing `RocqVM` in Rocq proofs or running binaries and test suites on the model:

- **[`api-reference.md`](./api-reference.md)** — Formal Rocq API reference (`HartState`, `hart_step`, `FloatOps`/`FlocqFloatOps`, `VirtBoardConfig`, `init_sys_state`, `sys_step`, `ram_load_pure`, `ram_store_frame`) and key design invariants.
- **[`runner-and-tests.md`](./runner-and-tests.md)** — Building and using the OCaml-extracted runner shell (`runner/rocq-vm-run`), the UART-based `riscv-tests` smoke suite (no HTIF), and the installed larger targets (`riscv-arch-test`, `OpenSBI` + `tests/virt.dts`, `xv6-riscv`).
- **[`verification-results.md`](./verification-results.md)** — Recorded empirical results: **27/27** `riscv-tests`, **362/362** `riscv-arch-test` (all `RVA20S64 + B` extensions against Sail golden signatures), and full **OpenSBI v1.8** boot output.

### 3. Developer & AI Agent Guides (Implementation & Proof Plans)
For human contributors and AI agents (including subagents) extending and proving the codebase:

- **[`dev/implementation-guide.md`](./dev/implementation-guide.md)** — Tech stack, Rocq/`stdpp`/`Flocq` conventions, `config/rva20s64.json` alignment checklist, directory layout, and milestone status.
- **[`dev/sail-equivalence-plan.md`](./dev/sail-equivalence-plan.md)** — Planned proof architecture (not yet implemented) for formally verifying consistency between the handwritten `hart_step` and the exported `Riscv.rva20s64` golden model.

---

## High-Level Roadmap

1. **Phase 1 — Single-Hart RVA20S64 + Ztso + Sstc + B Core** *(Implemented)*: Complete single-hart ISA (`src/ISA/*`, zero custom axioms).
2. **Phase 2 — Whole-Machine `virt` Composition & UART Runner/Tests** *(Implemented)*: Multi-hart bus synthesizer (`src/Bus/*`, `src/Machine/Virt.v`), OCaml runner (`src/Exec/`, `runner/`), UART-based upstream `riscv-tests` smoke suite (27/27 passing), and pinned `riscv-arch-test` / `OpenSBI` / `xv6-riscv` targets.
3. **Phase 3 — Golden-Model Validation** *(Planned)*: Formally prove consistency between the single-hart core (`hart_step`) and the exported `sail-riscv` golden model (`Riscv.rva20s64`) on all architectural behavior outside Sail's axiomatized scalar FP kernels.
