> **Historical snapshot at 8c32c5a.** For current commands, scope and work items, see the [contributor guide](../../CONTRIBUTING.md) and [proof status](../dev/sail-equivalence-status.md). Old session assignments and paths are inactive.

# Sail-RISC-V Golden-Model Equivalence & Proof Plan

> **Status**: See [`sail-equivalence-handoff.md`](sail-equivalence-handoff.md) for the live multi-agent work queue and current snapshot, and [`sail-equivalence-status.md`](sail-equivalence-status.md) for the historical proof milestones. Full `R_hart` (`HartStateEquiv.v`) and initial Bare `StepEquiv.v` assembly now exist; general `R_hart` preservation and both top-level theorems remain open.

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
- `proofs/SailEquiv/SailBridge.v` defines `SailFloatOps : FloatOps` backed directly by `Riscv.riscv_f32*` / `Riscv.riscv_f64*` (via `stdpp.bv` ↔ `SailStdpp.mword` conversion). Select it explicitly; importing the bridge does not change typeclass search.
- This avoids adding axioms equating different kernels. A theorem specialized to this instance may still depend on Sail's existing FP axioms. The decoder, integer semantics, FP envelope, CSR masks/views, PMP, Sv39, misaligned access and trap/interrupt logic remain separate proof obligations.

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

## 5. Target Theorems (Instruction-Boundary Macro-Step Formulation)

`Riscv.sail_riscv.try_step` runs in `SailStdpp`'s V2 instruction monad `M` (`Interface.iMon`), emitting typed register, memory, and barrier outcomes. Raw `HartEvent` trace equality does **not** hold between `hart_step` and `try_step`. The checked witnesses and the model definitions show three differences:
1. **Fetch width (`Ziccif`)**: `hart_step` always emits `W2` `RFetch` reads (or 0 reads on I-cache hit), whereas Sail's `Ziccif` path issues 4-byte reads at 4-byte-aligned PCs.
2. **`Ztso` Store Buffer vs. SC**: `hart_step` enqueues normal RAM stores into `hart_sbuf` and drains them asynchronously as `W1` `Step_SbufDrain` writes, whereas Sail writes `W4`/`W8` directly.
3. **Counter scheduling**: The handwritten model accounts for `mcycle` in the hart step, whereas Sail advances it via external `tick_clock` (`clint_tick_clock`). CSR retirement now uses pre-write `mcountinhibit.IR` for `minstret` (suppressing the increment on an explicit `minstret` write) and post-write `mcountinhibit.CY` for `mcycle`. `CounterWitness.v` checks agreement for an instruction that sets `IR`; the general clock-scheduling proof is still open.

Therefore, define an **instruction-boundary macro-step** on each side. The macro-step skeletons exist in `SeqMacro.v` and `SailMacro.v`, but the general boundary correspondence and common observation policy below remain proof obligations:
- **`hart_seq_macro_step`**: Starting from a clean instruction boundary (`hart_sbuf h = []`, `hart_icache` coherent with RAM, `hart_tlb` empty or synchronized), execute one `hart_step` followed by zero or more `Step_SbufDrain` steps until `hart_sbuf h' = []`.
- **`sail_macro_step`**: Interpret `Riscv.sail_riscv.try_step` together with the matching `tick_clock` step against an explicit RAM + MMIO bus adapter, observing at the instruction boundary:
  - resulting architectural registers (`R_hart h' s'`, including `mcycle`/`minstret`),
    - final RAM byte state (without equating `W4`/`W8` writes with `W1` drains, or requiring successful executable/data RAM reads to have identical chunk widths),
  - synchronous MMIO interactions (which bypass `hart_sbuf` on both sides), and
  - architectural trap / interrupt / WFI outcomes.

For the common sequential schedule, Sail ticks once after the hart
boundary, including after a trap or an idle WFI round. The hart samples
`mtime` and the platform interrupt lines from the corresponding pre-step
device state. The clock condition is explicit because unrestricted
`sail_macro_step` also permits skipping the tick. The clock step advances
device time between successive hart boundaries.

### Target 1: Sequential Macro-Step Bisimulation

Under `PlatformConfig = sail_rva20s64_platform`, `FloatOps = SailFloatOps`, and `R_hart h s` at a clean instruction boundary with a common clock schedule (`hart_sbuf h = []`, executable RAM domain):
- **Bisimulation**: `hart_seq_macro_step` and `sail_macro_step` agree on all observable boundary outcomes (`R_hart h' s'`, final RAM state, MMIO trace, and trap/retire status).

For translated accesses, the sequential macros need the same selected
S-stage lookup and replacement policy. The collision witness in
`TlbBoundaryPolicy.v` establishes that a union-filled set can still
offer an entry that the Sail slot has evicted. The Sail board runs an
explicit direct-map translation relation and its
Runner counterpart. Successful two-halfword fetches thread the selected
slot table through both translations. A second-half translation fault
keeps the first half's fill. The exact collection of per-instruction
macro agreements and their composition into a whole-machine step remain
open.

The exact SC profile disables spontaneous failure after a reservation
match, as the pinned single-hart Sail runtime does for ordinary RAM.
The general handwritten relation retains spontaneous failure. The
Rocq specialization of Sail's reservation operations uses an explicit
typed register, so the same address can miss before LR and match after
it. This removes the old pure-query obstruction while retaining the
runtime's configured eight-byte granule.

Successful S-stage fills remain visible across a later fetch, load or
store fault. The first-halfword fill in an instruction-fetch boundary
test survives a fault on the second halfword in the repaired model.
The post-fault relation must carry the last selected slots as well as
the trap state.

### Target 2: Sound Over-Approximation (`SC ⊆ TSO`)

With the common clock schedule and full `hart_sbuf`, non-deterministic `hart_tlb`, and non-deterministic `hart_icache` enabled in `hart_step`:
- **Inclusion**: Every valid `sail_macro_step` is realized by a valid multi-step `hart_step*` derivation (`hart_seq_macro_step`) preserving `R_hart` and RAM equivalence at instruction boundaries.
- **Consequence**: Any safety property expressed over boundary architectural states and RAM/MMIO observations proved for the relaxed `Ztso` handwritten hart model holds automatically on the sequential Sail reference implementation (this does not transfer properties of raw bus widths or intermediate drain states).

---

### Checked WFI obstruction and repair

On baseline `698ba9a`, `WfiEquiv_MacroMismatch.v` checked a clean related
machine-mode boot boundary under the target platform and `SailFloatOps`.
The instruction at `0x80000000` was WFI. On the fixed executable-RAM
adapters every RocqVM macro advanced PC to `0x80000004`, while the generated
Sail macro waited at `0x80000000` for either `exit_wait` argument and any
tick policy. This ruled out both target directions using the previous WFI
semantics and the exact boundary-PC relation.

The RocqVM model and Runner now leave PC and `minstret` unchanged while
waiting. An enabled pending interrupt releases the wait and completes the
instruction before active interrupt arbitration. The scheduler may also
force an exit, including the supervisor TW trap when appropriate. For the
selected schedule, waiting rounds account for one clock tick. The full WFI
correspondence remains part of the proof. The finite-schedule safety transfer
has been checked conditionally in `BoundarySafetyTransfer.v`.

### Checked Sv39 global-bit discrepancy and repair

Sail derives the effective global bit from the whole Sv39 walk. RocqVM
previously used the leaf PTE alone, causing a cross-ASID lookup mismatch
and a mismatch under ASID-scoped SFENCE.VMA when an ancestor set G. The
relational walker and Runner now preserve the accumulated G separately
from the leaf PTE. The updated correspondence uses the effective G for
lookup and for all four SFENCE selector combinations within the canonical
S-stage profile.

### Checked cause-CSR write discrepancy

The configured RV64 model now applies cause legalization for `mcause`
and `scause` writes. A representative reserved machine exception code
is ignored by both models; the same code in the supervisor CSR is
accepted by its low-code rule. A general paired CSR macro, including
the derivation that both legalizers always agree, remains open.

### Checked CLINT profile difference

The single-hart reference board uses `sail_rva20s64_board_config`, with
Sail's CLINT register map and signal generator. The CLINT profile
supplies matching access widths and guest faults in its aperture. The
ordinary physical access interpreter handles typed RAM/ROM responses and
bus errors. Sail evaluates device accesses inside the generated model,
so the boundary proof must also recover their MMIO observation.

## 6. Subagent-Friendly Proof Decomposition

To allow parallel or incremental proof development without monolithic scripts:

1. **Bitvector & Register Lens Layer (`SailBridge.v`)**: Lemmas converting between `stdpp.bv` and `SailStdpp.mword`, plus `read_reg`/`write_reg` rewrite lemmas for `Riscv.regstate`.
2. **Decode Equivalence (`DecodeEquiv.v`)**: Relate handwritten `decode32` / `decode16` to Sail's monadic `ext_decode` / `ext_decode_compressed` on related states. The two sides use different ASTs; compressed instructions, hints, illegal encodings, and extension gating need explicit rules.
3. **Pure Subsystems (`PmpEquiv.v`, `CsrEquiv.v`, `Sv39Equiv.v`)**: Standalone equivalence lemmas for 16-entry PMP matching, CSR masks/views (`Sstc`, `Priv 1.12`), and Sv39 PTE checks.
4. **Per-Family Instruction Simulation (`ExecEquiv_*.v`)**: One file per instruction family (`IntALU` incl. `B`, `BranchJump`, `MemAtomics`, `Float`, `SystemPriv`), matching each constructor of `hart_step` against `Riscv.sail_riscv.execute`.
5. **Top-Level Assembly (`StepEquiv.v`)**: Combines fetch, interrupt check, decode, and per-family execution lemmas into Theorems 1 and 2.

The [checked status](sail-equivalence-status.md) tracks which of these
layers have been composed. The quiescent, 4-byte-aligned Bare RAM macros
derive a successful Sail fetch, execute the actual `try_step`, and add one
clock tick. They provide instruction-family results, not full `R_hart`
preservation in general or either top-level theorem. The six base-ALU
corollaries in `StepEquiv_OpImmRHart.v` and `StepEquiv_RegALURHart.v` preserve
the full relation for their quiescent aligned Bare profile. The arithmetic core is instantiated
for ITYPE, RTYPE, RTYPEW, SHIFTIOP, SHIFTIWOP, and ADDIW; the upper-immediate,
branch, and jump families have separate full macros. The register and immediate
CSR forms share a dispatcher composition, but generic Sail CSR decode and
the general `doCSR`/handwritten CSR semantics bridge remain separate
obligations. The write-only machine-mode `mcountinhibit` body is now
proved for `CSRRW` and `CSRRWI` with `rd = x0`. Both forms compose from
fetch through the clock tick in the Bare quiescent profile for all 32
source registers or immediates, including Sail decode and the projected RAM trace.
Aligned integer loads and stores now compose actual fetch, instruction
execution, retirement, and tick under the Bare RAM profile with pointer
masking disabled. They compare final RAM and account for store-buffer
drains; they do not equate Sail wide writes and handwritten byte-drain traces.
For aligned loads and stores the fixed-handler Sail-to-Hart direction also reaches
actual paired steps for every successful Sail outcome in that profile.
`MacroSchedule.v` lifts a relation-preserving one-step match to finite
schedules with varying clock and interrupt inputs. The general
relation-preserving match remains open.
JAL, JALR and taken base branches compose with halfword-aligned targets
when `misa.C` is set, from both classes of halfword-aligned instruction
PCs in the stated Bare profiles. Disabled-C alignment traps remain open.
For the M extension, symbolic multiplication now reaches decoded execution
and PC commit for MUL, MULH, MULHSU, MULHU, and MULW. Both XLEN and word
division/remainder forms also reach decoded execution and PC commit,
including their exceptional arithmetic cases. `div_bare_step` and
`divw_bare_step` compose all eight division/remainder forms from the
quiescent Bare boundary through the actual Sail `try_step` and clock tick.
Canonical compressed `C.NOP` and symbolic `C.ADDI` with nonzero destination
have full Bare quiescent macros, including both instruction fetches and the
actual `F_RVC` active step at both `PC = 0 mod 4` and `PC = 2 mod 4`.
