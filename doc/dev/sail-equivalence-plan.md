# Sail-RISC-V Golden-Model Equivalence & Proof Plan

> **Status**: Planned proof architecture (not yet implemented). Target directory: `proofs/`. Intended for human developers and AI agents (including subagents) working on `proofs/SailEquiv/` and `proofs/Invariants/`.

---

## 1. Non-Negotiable Engineering Invariants (For `src/` and `proofs/`)

Before modifying `src/` or writing proofs, all contributors and subagents must preserve these invariants:

1. **Bitvectors**: Use `stdpp.bitvector.bv` uniformly across `src/`. Never introduce `bbv`, `coqutil.Word`, or custom bitvector types—`SailStdpp` is built on `stdpp`, keeping Sail equivalence proofs low-friction.
2. **No Sail dependency in `src/`**: Modules under `src/` must **never** `Require Import Riscv.*`. Only `proofs/SailEquiv/` imports `Riscv.sail_riscv_types` and `Riscv.sail_riscv`.
3. **Keep `FloatOps` parameterized**: Never hardcode `FlocqFloatOps` directly inside `Hart.v`. Route all raw IEEE-754 scalar ops through `Class FloatOps` so `Hart.v` works with both `FlocqFloatOps` (production) and Sail's `Axiom riscv_f32*/f64*` (equivalence proofs).
4. **Pure helpers vs. shallow inductive relations**: Keep decoding, arithmetic, Flocq kernels, 16-entry PMP matching, and CSR masking as pure `Definition`/`Fixpoint` functions; keep `hart_step` (family-grouped) and `sys_step` shallow so `inversion` never explodes.
5. **Single Source of Truth**: Never duplicate derived CSR views (`sstatus`, `sie`, `sip`, `frm`, `fflags`) or external interrupt pins (`MEIP/SEIP/MTIP/MSIP`) as mutable fields in `HartState`.
6. **Runner synchronization**: Any semantic change to `src/ISA/` or `src/Machine/` must be mirrored in `src/Exec/Runner.v` (and ideally backed by a soundness lemma `exec_sys_step_sound : sys_step ...`).

---

## 2. Scope & Boundary

The exported golden model `Riscv.sail_riscv` (generated from `sail-riscv` using `config/rocq-hart.json`, now aligned to **RVA20S64 + Priv v1.12 + Ztso + Sstc + B [`Zba`/`Zbb`/`Zbs`]**, 16 PMPs) specifies a **single sequential hart** with minimal test platform hooks. It does **not** include QEMU `virt` peripherals (PLIC, NS16550A UART, `virtio-blk` DMA) or multi-hart concurrency.

Therefore:
- **Hart ISA Core (`proofs/SailEquiv/`)**: Formally prove `src/ISA/Hart.v` (`hart_step`) ↔ `Riscv.sail_riscv.try_step`.
- **Whole-Machine & Runner (`proofs/Invariants/`)**: Verify RAM/device frame conditions, bus isolation, and `exec_sys_step_sound` independently.

---

## 3. Bridging Sail's Axiomatized Floating-Point Kernels

In `rocq-sail-riscv` (`Riscv/sail_riscv.v`, or exported locally to `vendor/rocq-sail-riscv/` via `nix run .#gen-rocq`), Sail's Rocq backend declares raw IEEE-754 scalar operations as **uninterpreted `Axiom`s** (`riscv_f32Add`, `riscv_f32MulAdd`, `riscv_f64Sqrt`, etc.).

Because `src/ISA/Hart.v` is parameterized over `Class FloatOps`:
- In `proofs/SailEquiv/`, define `Instance SailFloatOps : FloatOps` backed directly by `Riscv.riscv_f32*` / `Riscv.riscv_f64*` (via `stdpp.bv` ↔ `SailStdpp.mword` conversion).
- This yields a **100% axiom-free equivalence proof** covering everything outside the raw scalar FP kernels: 32-bit/16-bit decoding, RV64I/M/A/B (`Zba`/`Zbb`/`Zbs`) semantics, NaN-boxing, `frm`/`fflags` management, `Fflags_Dirty_Precise`, `mstatus.FS` trapping, CSR views and masks (`menvcfg`, `senvcfg`, `stimecmp`, `mhpmevent*` RO-0), 16-entry PMP, Sv39 PTW, `Zicclsm` misaligned splitting, and trap/interrupt arbitration.

---

## 4. State Correspondence `R_hart`

`Riscv.sail_riscv_types.regstate` buckets architectural registers by Sail type (`Privilege_s`, `bitvector_64_s`, `vector_32_bitvector_64_s`, `vector_64_option_TLB_Entry_s`, etc.). Define:

```coq
Definition R_hart (h : HartState) (s : Riscv.regstate) : Prop := ...
```

requiring:
1. Bit-exact correspondence (`bv` ↔ `mword` isomorphism) for `priv`, `pc`, `xregs`, `fregs`, `fcsr`, `reservation`, all enabled M/S CSRs (`stimecmp`, `menvcfg`, `senvcfg`, etc.), 16 PMP entries, and counters.
2. Masked view agreement for `sstatus`, `sie`, and `sip`.
3. Disabled-extension invariants on unused fields in `s` (`V`, `H`, `Sdtrig` with `num_triggers = 0`, `Zihpm`, etc.).

---

## 5. Target Theorems

`Riscv.sail_riscv.try_step` runs in `SailStdpp`'s free monad `M`, emitting register and memory events. Interpreting `M` over a trace of `(BusReq * BusResp)` pairs defines a relational semantics `sail_step cfg irqs s ev s'`.

### Theorem 1: Sequential Bisimulation (Under Sequential Projection)

Define `SeqProjected h` as:
- `hart_sbuf h = []` (empty `Ztso` Store Buffer),
- `hart_icache h` is empty / coherent with RAM,
- `hart_tlb h` is empty (fresh walk) or matches Sail's 64-entry deterministic TLB state.

Under `PlatformConfig = sail_rva20s64_platform`, `FloatOps = SailFloatOps`, and `R_hart h s`:
- **Bisimulation**: `hart_step` (restricted to sequential non-evict steps) and `sail_step` produce identical `HartEvent` traces and preserve `R_hart h' s'`.

### Theorem 2: Sound Over-Approximation (With Full `Ztso` / TLB / I-Cache Relaxations)

With `hart_sbuf`, non-deterministic `hart_tlb`, and non-deterministic `hart_icache` enabled:
- **Inclusion (`sail_step ⊆ hart_step`)**: Every valid execution step of `Riscv.sail_riscv` is a valid derivation of `hart_step`.
- **Consequence**: Any safety property proved over the relaxed handwritten hart model holds automatically on the golden Sail reference implementation.

---

## 6. Subagent-Friendly Proof Decomposition

To allow parallel or incremental proof development without monolithic scripts:

1. **Bitvector & Register Lens Layer (`SailBridge.v`)**: Lemmas converting between `stdpp.bv` and `SailStdpp.mword`, plus `read_reg`/`write_reg` rewrite lemmas for `Riscv.regstate`.
2. **Decode Equivalence (`DecodeEquiv.v`)**: `decode (w) = sail_dec_bits (w)` for all 32-bit (`RV64IMAFDCB` + `Priv`) and 16-bit (`Zca` + `Zcd`) instructions.
3. **Pure Subsystems (`PmpEquiv.v`, `CsrEquiv.v`, `Sv39Equiv.v`)**: Standalone equivalence lemmas for 16-entry PMP matching, CSR masks/views (`Sstc`, `Priv 1.12`), and Sv39 PTE checks.
4. **Per-Family Instruction Simulation (`ExecEquiv_*.v`)**: One file per instruction family (`IntALU` incl. `B`, `BranchJump`, `MemAtomics`, `Float`, `SystemPriv`), matching each constructor of `hart_step` against `Riscv.sail_riscv.execute`.
5. **Top-Level Assembly (`StepEquiv.v`)**: Combines fetch, interrupt check, decode, and per-family execution lemmas into Theorems 1 and 2.
