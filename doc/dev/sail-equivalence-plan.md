# Sail-RISC-V Golden-Model Equivalence Proof Plan

> **Status**: Planned proof architecture (not yet implemented). Target directory: `proofs/SailEquiv/`. Intended for human developers and AI agents working on Milestone M4.

---

## 1. Scope & Boundary

The exported golden model `Riscv.rva20s64` (generated from `sail-riscv` using `config/rva20s64.json`) specifies a **single sequential hart** with minimal test platform hooks (CLINT and a `simple_interrupt_generator`). It does **not** include QEMU `virt` peripherals (PLIC, NS16550A UART, `virtio-blk` DMA) or multi-hart concurrency.

Therefore, the Sail equivalence proof targets **only the single-hart ISA core (`hart_step`)**:
- `src/ISA/Hart.v` (`hart_step`) ↔ `Riscv.rva20s64.try_step`.
- Whole-machine peripherals and the bus synthesizer (`src/Bus/`, `src/Machine/Virt.v`) are validated separately via device specifications and frame/isolation invariants in `proofs/Invariants/`.

---

## 2. Bridging Sail's Axiomatized Floating-Point Kernels

In `result/.../Riscv/rva20s64.v` (lines 21201+), Sail's Rocq backend declares raw IEEE-754 scalar operations as **uninterpreted `Axiom`s**:
```coq
Axiom riscv_f32Add : forall (_ : mword 3) (_ : mword 32) (_ : mword 32), (mword 5 * mword 32).
Axiom riscv_f32MulAdd : ...
Axiom riscv_f64Sqrt : ...
```

Because `src/ISA/Hart.v` is parameterized over `Class FloatOps`:
- In `proofs/SailEquiv/`, we define a bridge instance `Instance SailFloatOps : FloatOps` backed directly by `Riscv.riscv_f32*` / `Riscv.riscv_f64*` (modulo `stdpp.bv` ↔ `SailStdpp.mword` conversion).
- This yields a **100% axiom-free equivalence proof** covering everything outside the raw scalar FP kernels: 32-bit/16-bit decoding, RV64I/M/A semantics, NaN-boxing, `frm`/`fflags` management, `Fflags_Dirty_Precise`, `mstatus.FS` trapping, CSR views and masks, 16-entry PMP, Sv39 PTW, `Zicclsm` misaligned splitting, and trap/interrupt arbitration.
- Meanwhile, the production model instantiates `FloatOps` with `src/ISA/FloatFlocq.v` for a complete, axiom-free IEEE-754 semantics.

---

## 3. State Correspondence `R_hart`

`Riscv.rva20s64_types.regstate` buckets architectural registers by Sail type (`Privilege_s`, `bitvector_64_s`, `vector_32_bitvector_64_s`, `vector_64_option_TLB_Entry_s`, etc.). We define:

```coq
Definition R_hart (h : HartState) (s : Riscv.regstate) : Prop := ...
```

requiring:
1. Bit-exact correspondence (via `bv` ↔ `mword` isomorphism) for `priv`, `pc`, `xregs`, `fregs`, `fcsr`, `reservation`, all enabled M/S CSRs, 16 PMP entries, and counters.
2. Masked view agreement for `sstatus`, `sie`, and `sip`.
3. Disabled-extension invariants on unused fields in `s` (`V`, `H`, `Sdtrig`, `Zihpm`, etc.).

---

## 4. Target Theorems

`Riscv.rva20s64.try_step` runs in `SailStdpp`'s free monad `M`, emitting register and memory events (`Read_mem`, `Write_mem`, `Barrier`, etc.). Interpreting `M` over a trace of `(BusReq * BusResp)` pairs defines a relational semantics `sail_step cfg irqs s ev s'`.

### Theorem 1: Sequential Bisimulation (Under Sequential Projection)

Define `SeqProjected h` as:
- `hart_sbuf h = []` (empty `Ztso` Store Buffer),
- `hart_icache h` is empty / coherent with RAM,
- `hart_tlb h` is empty (fresh walk) or matches Sail's 64-entry deterministic TLB state.

Under `PlatformConfig = sail_rva20s64_cfg`, `FloatOps = SailFloatOps`, and `R_hart h s`:
- **Bisimulation**: `hart_step` (restricted to sequential non-evict steps) and `sail_step` produce identical `HartEvent` traces and preserve `R_hart h' s'`.

### Theorem 2: Sound Over-Approximation (With Full `Ztso` / TLB / I-Cache Relaxations)

With `hart_sbuf`, non-deterministic `hart_tlb`, and non-deterministic `hart_icache` enabled:
- **Inclusion (`sail_step ⊆ hart_step`)**: Every valid execution step of `Riscv.rva20s64` is a valid derivation of `hart_step`.
- **Consequence**: Any safety property proved over the relaxed handwritten hart model holds automatically on the golden Sail reference model.

---

## 5. Subagent-Friendly Proof Decomposition

To allow parallel or incremental proof development without monolithic proof scripts:

1. **Bitvector & Register Lens Layer (`SailBridge.v`)**: Lemmas converting between `stdpp.bv` and `SailStdpp.mword`, plus `read_reg`/`write_reg` rewrite lemmas for `Riscv.regstate`.
2. **Decode Equivalence (`DecodeEquiv.v`)**: `decode (w) = sail_dec_bits (w)` for both 32-bit and 16-bit RVC instructions.
3. **Pure Subsystems (`PmpEquiv.v`, `CsrEquiv.v`, `Sv39Equiv.v`)**: Standalone equivalence lemmas for 16-entry PMP matching, CSR masks/views, and Sv39 PTE checks.
4. **Per-Family Instruction Simulation (`ExecEquiv_*.v`)**: One file per instruction family (`IntALU`, `BranchJump`, `MemAtomics`, `Float`, `SystemPriv`), matching each constructor of `hart_step` against the corresponding branch of `Riscv.rva20s64.execute`.
5. **Top-Level Assembly (`StepEquiv.v`)**: Combines fetch, interrupt check, decode, and per-family execution lemmas into Theorems 1 and 2.
