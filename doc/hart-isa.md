# Single-Hart RVA20S64 + Priv v1.12 + Ztso + Sstc + B Specification

This document describes the single-hart ISA semantics of `rocq-vm`, its state space, its micro-architectural relaxations, and the rationale behind key modeling decisions.

---

## 1. Target ISA Profile: RVA20S64 + Priv v1.12 + Ztso + Sstc + B

`rocq-vm` models a 64-bit RISC-V hart (`XLEN = 64`, 56-bit physical addresses, 16-bit ASID, Privileged ISA 1.12) implementing **all mandatory RVA20S64 extensions** together with **`Ztso`**, **`Sstc`**, and **`B` (`Zba`/`Zbb`/`Zbs`)**:

- **Integer, Multiply/Divide, Atomics, Compressed, Bitmanip**: `RV64I`, `M` (`Zmmul`), `A` (`Zaamo`, `Zalrsc`), `C` (`Zca`, `Zcd`), `B` (`Zba`, `Zbb`, `Zbs`).
- **Floating-Point**: Complete IEEE-754 single- and double-precision `F` and `D` (with 64-bit NaN-boxing, single-rounding FMA, dynamic rounding via `frm`, and `Fflags_Dirty_Precise` dirtying of `mstatus.FS`/`SD`).
- **System, Privilege & Virtual Memory**: `M`, `S`, and `U` privilege modes, `Zicsr`, `Zicntr`, `Zifencei`, `Sstc` (`stimecmp` `0x14D`, `menvcfg.STCE`, direct S-mode timer interrupt `STIP`), 16-entry `PMP` (TOR/NA4/NAPOT, grain 0), `Svbare`, `Sv39`, `Svade` (no hardware A/D updates), `Ssccptr`, `Sstvala`, `Sstvecd`.
- **Memory & Ordering**: `Ztso` (Total Store Ordering), `Zicclsm` (split misaligned scalar loads/stores in increasing address order; misaligned AMO/LR/SC raise `AccessFault`), `Ziccamoa`, `Ziccif`, `Ziccrse`, 8-byte `LR/SC` reservation set.

> **Why 16-entry PMP?**
> Although the RISC-V Privileged Specification permits 0 PMP entries, 16-entry PMP is both enabled in our pinned `rva20s64` configuration and expected by real M-mode firmware such as OpenSBI to isolate firmware memory from S-mode. Modeling PMP as a self-contained pure check keeps it simple while enabling real firmware stacks.

---

## 2. Single-Source-of-Truth `HartState`

**Design principle**: `HartState` stores only physically independent architectural state. Derived CSR views (`sstatus`, `sie`, `sip`, `frm`, `fflags`) are computed by bit-masking rather than duplicated, eliminating redundant state-consistency invariants. External interrupt pins driven by CLINT/PLIC are passed into `hart_step` as read-only inputs (`IrqLines`), never cached as mutable copies inside `HartState`.

```coq
Record HartState := {
  (* Core control *)
  hart_priv          : PrivilegeMode;        (* M | S | U *)
  hart_pc            : bv 64;

  (* Register files *)
  hart_xregs         : reg_id -> bv 64;      (* x0 hardwired to 0 *)
  hart_fregs         : freg_id -> bv 64;     (* 64-bit FPRs; F values are NaN-boxed *)

  (* Floating-point & atomic local state *)
  hart_fcsr          : bv 32;                (* frm[7:5] and fflags[4:0] *)
  hart_reservation   : option paddr;         (* LR/SC local reservation address *)

  (* Physically independent M/S CSRs *)
  hart_misa          : bv 64;
  hart_mstatus       : bv 64;                (* sstatus is a masked view *)
  hart_medeleg       : bv 64;
  hart_mideleg       : bv 64;
  hart_mie           : bv 64;                (* sie is masked by mideleg *)
  hart_mip_sw        : bv 64;                (* Software-writable bits; merged with IrqLines *)
  hart_mtvec         : bv 64;
  hart_mscratch      : bv 64;
  hart_mepc          : bv 64;
  hart_mcause        : bv 64;
  hart_mtval         : bv 64;
  hart_mcounteren    : bv 32;
  hart_mcountinhibit : bv 32;
  hart_menvcfg       : bv 64;                (* STCE (bit 63, Sstc) | FIOM (bit 0) *)
  hart_stvec         : bv 64;
  hart_sscratch      : bv 64;
  hart_sepc          : bv 64;
  hart_scause        : bv 64;
  hart_stval         : bv 64;
  hart_satp          : bv 64;                (* MODE[Bare|Sv39], ASID[16b], PPN[44b] *)
  hart_scounteren    : bv 32;
  hart_senvcfg       : bv 64;
  hart_stimecmp      : bv 64;                (* Sstc: Supervisor timer compare *)

  (* 16-entry PMP *)
  hart_pmpcfg        : Fin.t 16 -> bv 8;
  hart_pmpaddr       : Fin.t 16 -> bv 64;

  (* Counters & wait state *)
  hart_mcycle        : bv 64;
  hart_minstret      : bv 64;
  hart_wait          : bool;                 (* WFI state *)

  (* Architectural memory & cache relaxations *)
  hart_sbuf          : list StoreBufEntry;   (* Ztso byte-granular FIFO Store Buffer *)
  hart_tlb           : gset TlbEntry;        (* Non-deterministic abstract TLB *)
  hart_icache        : gmap paddr (bv 8);    (* Non-deterministic abstract I-Cache *)
}.
```

> **Why `hart_fregs` stores raw `bv 64`**:
> RISC-V `F` values inside 64-bit registers use NaN-boxing (upper 32 bits all `1`s) and support bitwise moves (`fmv.x.w`/`fmv.w.x`) and sign-injection (`fsgnj*`) on arbitrary bit patterns. Storing raw `bv 64` preserves exact bit-level semantics.

---

## 3. Complete IEEE-754 Floating-Point (`FloatOps` + Flocq)

Floating-point execution is cleanly factored into two layers:
1. **ISA-level FP envelope**: Instruction decoding, `mstatus.FS = Off` trapping, dynamic `frm` resolution, NaN-boxing validation and canonical NaN substitution, RISC-V `fmin`/`fmax` tie-breaking, `fclass`, `fsgnj*`, `fmv*`, and `Fflags_Dirty_Precise` updates.
2. **Scalar IEEE-754 arithmetic kernel (`FloatOps`)**: Parameterized over a clean typeclass interface (`f32_add`, `f32_muladd`, `f64_sqrt`, integer/float conversions, etc.) and instantiated with a **complete, axiom-free Flocq implementation** for the production semantics.

This separation ensures the production model has zero floating-point axioms while remaining modular for equivalence proofs against external reference models.

---

## 4. Memory Ordering (`Ztso`) & Architectural Cache Relaxations

### 4.1 `Ztso` Byte-Granular FIFO Store Buffer

Declaring the memory model as **`Ztso`** (RISC-V's ratified Total Store Ordering extension) is both standard-compliant and mathematically clean:
- **Exact operational semantics**: Under `Ztso`, a per-hart FIFO Store Buffer with Store-to-Load forwarding is not an approximation—it *is* the canonical operational model. Instructions retire strictly in-order, avoiding the state-space explosion of out-of-order speculative execution and syntactic dependency tracking required by full operational RVWMO.
- **Byte granularity**: Because `Zicclsm` permits misaligned scalar loads and stores, `hart_sbuf` tracks buffered writes at byte granularity (or aligned sub-writes with byte-level forwarding), ensuring partial overlaps between buffered stores and subsequent loads are handled cleanly.
- **Rules**:
  1. `MainMemory` stores enqueue into `hart_sbuf` without immediately hitting the bus.
  2. `MainMemory` loads forward the newest matching bytes from `hart_sbuf` and read remaining bytes from the bus.
  3. `IOMemory` (MMIO) accesses are never buffered or forwarded; they obey ordering constraints and go directly to the bus.
  4. The bus synthesizer may non-deterministically drain the head of `hart_sbuf` to RAM at any step (triggering global `LR/SC` reservation snooping).
  5. `FENCE` (when `pred` includes `W` and `succ` includes `R`/`W`/`O`), `AMO`/`LR`/`SC`, `FENCE.I`, and `SFENCE.VMA` enforce draining of `hart_sbuf`.

### 4.2 Non-Deterministic Abstract TLB (Sv39 + `SFENCE.VMA`)

Because the RISC-V ISA leaves TLB capacity and replacement policy unspecified, `hart_tlb : gset TlbEntry` is modeled as a **non-deterministic abstract set**:
- Under `Sv39` (effective privilege $\le S$), address translation may either hit any matching entry in `hart_tlb` (even if the in-memory page table was modified without a fence) or perform a 3-level Sv39 bus walk and insert the valid leaf PTE into `hart_tlb`.
- Any subset of `hart_tlb` may be evicted non-deterministically on any step.
- `SFENCE.VMA rs1, rs2` drains `hart_sbuf` and filters `hart_tlb` according to all four `(rs1 = x0 | rs1 ≠ x0) × (rs2 = x0 | rs2 ≠ x0)` invalidation modes.

### 4.3 Non-Deterministic Abstract I-Cache (`FENCE.I`)

`hart_icache : gmap paddr (bv 8)` captures instruction-fetch incoherence:
- After translation and PMP/PMA execute checks, each fetched halfword may be read from `hart_icache` (if present) or fetched via `BusLoad` and inserted into `hart_icache`.
- Any subset of `hart_icache` may be evicted non-deterministically.
- `FENCE.I` drains `hart_sbuf` and clears `hart_icache := ∅`.

---

## 5. Family-Grouped Small-Step Relation `hart_step`

To keep proofs tractable and prevent `inversion` blow-up, pure computations (decoding, RVC decompression, RV64I/M arithmetic, Flocq FP kernels, PMP matching, CSR bit-masking) are written as pure `Definition`/`Fixpoint` functions, while control flow and external interactions live in a concise inductive relation (~25–30 constructors grouped by instruction family):

```coq
Inductive HartEvent :=
| HInternal
| HBus (txns : list (BusReq * BusResp)).

Inductive hart_step (cfg : PlatformConfig) (irqs : IrqLines)
  : HartState -> HartEvent -> HartState -> Prop := ...
```

Constructor families cover: traps/interrupts (`Step_Interrupt`, `Step_FetchFault`, `Step_IllegalInstr`, `Step_MemFault`), integer/control (`Step_IntALU`, `Step_Branch`, `Step_Jump`, `Step_UpperImm`), memory/atomics (`Step_Load`, `Step_Store`, `Step_LR`, `Step_SC`, `Step_AMO`), floating-point (`Step_FP_Load`, `Step_FP_Store`, `Step_FP_Arith`, `Step_FP_Cmp`, `Step_FP_Cvt`, `Step_FP_MoveClass`), system/privilege (`Step_CSR`, `Step_ECall`, `Step_EBreak`, `Step_MRET`, `Step_SRET`, `Step_WFI`), and fences/background relaxations (`Step_Fence`, `Step_FenceI`, `Step_SFenceVMA`, `Step_TlbEvict`, `Step_ICacheEvict`, `Step_SbufDrain`).

---

## 6. Explicit Modeling Simplification

With `Ztso` formally specifying the memory model and Flocq/PMP/Sv39/TLB/I-Cache modeled in full, `rocq-vm` makes **one explicit architectural simplification**:

- **Instruction-Level Bus Atomicity for Multi-Transaction Instructions**: When a single instruction performs multiple bus transactions (e.g., a 3-level Sv39 page-table walk followed by a 2-part split misaligned load/store), those transactions are emitted together in a single `HBus txns` step rather than interleaved mid-instruction with other harts or DMA.
- **Rationale**: Splitting every instruction into micro-operational sub-steps would introduce intermediate pipeline states into `HartState` and multiply proof complexity across the entire ISA. Concurrency still interleaves freely at instruction boundaries, Store Buffer drains, and DMA transactions.
