# Sail equivalence: checked results and next proof obligations

The [proof plan](sail-equivalence-plan.md) compares instruction-boundary
macro-steps. The checked examples now run the real Sail `try_step` and
exercise both macro-step definitions. Both `C.NOP` and
`csrrwi x0, mcountinhibit, 4` agree on PC, `mcycle`, `minstret`, and RAM after
one Sail clock tick. These are concrete witnesses, not the general equivalence
or relaxed inclusion theorem.

For decoded base integer ALU operations there is also a symbolic theorem
linking a Hart macro-step to Sail execution and PC commit. It assumes
matching decoded instructions and a prepared Sail `nextPC`. For the six
`ITYPE` encodings there is a stronger result: `opimm_bare_quiescent_macro`
compares the real Sail `try_step` and one clock tick with the handwritten
Bare RAM macro. It proves the quiescent interrupt update, retirement
sampling, active execution and postlude, and relates PC, GPRs, `mcycle`,
`minstret`, and unchanged RAM. The macro advances Sail `mtime` by exactly
one. The Sail `fetch` run is a premise: it must
return the same 32-bit instruction without changing registers or RAM.
`addi_actual_macro_agrees` discharges that premise on a concrete
`addi x12, x0, -1` image, using the symbolic macro theorem for all the
other effects.

The symbolic full Bare RAM macros also derive the Sail fetch rather
than taking its run as a premise. Under `sail_bare_fetch_profile` and the
stated alignment, permission, and quiescence conditions, they compare actual
`try_step` plus one tick against a Hart macro-step, validate the projected
Sail RAM reads, and relate PC, GPRs, `mcycle`, `minstret`, and unchanged RAM.
They also prove that Sail `mtime` advances by one. This is a successful
instruction-boundary comparison, not a theorem about all possible outcomes.

## Reproduce the checks

From the repository root:

```sh
nix develop --no-write-lock-file --command bash -c '
  rocq makefile -f _CoqProject $(cat _CoqProject.proofs) -o Makefile.proofs &&
  make -f Makefile.proofs -j1'
```

`_CoqProject.proofs` is an argument list added to the main project so the
generated makefile builds `src/` dependencies as well as `RocqVMProofs`.
The development shell supplies the compiled `Riscv.*` libraries from
`vendor/rocq-sail-riscv/`. Use `make -B` if existing `.vo` files were
compiled against a previous Sail export. A cached `direnv` shell can still
point to the previous `Riscv.*`; use a fresh `nix develop` for these checks.
Do not run several full-export `vm_compute` builds in parallel on a
memory-constrained machine. For just the end-to-end ADDI check, use
`make -f Makefile.proofs proofs/SailEquiv/ActiveOpImmWitness.vo` after
generating the makefile.
The default library build still has no Sail dependency. Use this same load
path for `Print Assumptions`:

```sh
rocq repl -Q src RocqVM -Q proofs RocqVMProofs
```

```coq
From RocqVMProofs.SailEquiv Require Import FetchWidth FetchWitness
  StoreBuffer SeqMacro RamDrain SailBridge CounterWitness RamWriteAdapter StoreWitness.
From RocqVMProofs.SailEquiv Require Import DecodedBaseALU BareMemMacro
  BareFetch RamReadAdapter LoadWitness DecodeEquiv_OpImm OpImmComposition
  ClockBridge CounterCsrWrite SailPostlude TryStepSuccess SailIrqUpdate
  SailFetchBridge ActiveOpImm ActiveOpImmWitness.
From RocqVMProofs.SailEquiv Require Import DecodeEquiv_OpW RegALUWComposition
  ShiftImmComposition UpperBranchComposition JumpComposition CsrExecCore
  CsrComposition CsrBodyMcountinhibit CsrDecodeMcountinhibit CsrMacroMcountinhibit
  MemComposition MemFetchComposition.
Print Assumptions hart_step_halfword_fetch.
Print Assumptions hart_seq_macro_step_sound.
Print Assumptions ram_store_and_drains_same_memory.
Print Assumptions c_nop_macro_boundary_agreement.
Print Assumptions inhibit_write_macro_agreement.
Print Assumptions sail_ram_writes_refine_to_byte_drains.
Print Assumptions sw_macro_boundary_agreement.
Print Assumptions decoded_base_alu_hart_and_sail.
Print Assumptions bare_integer_load_macro.
Print Assumptions lw_macro_boundary_agreement.
Print Assumptions vm_decode_opimm.
Print Assumptions sail_decode_opimm.
Print Assumptions sail_csr_counter_suffix_agrees.
Print Assumptions sail_counter_csr_write_and_account_agrees.
Print Assumptions sail_counter_dispatch_suffix_agrees.
Print Assumptions opimm_word_dispatch_suffix_agrees.
Print Assumptions fetch32_wide_same_addressed_bytes.
Print Assumptions opimm_word_counter_suffix.
Print Assumptions opimm_with_framed_fetch_agrees.
Print Assumptions sail_macro_retired_boundary_from_active.
Print Assumptions update_mip_no_irq_frame.
Print Assumptions sail_fetch_bytes_physical.
Print Assumptions base_alu_macro_from_matching_fetch.
Print Assumptions opimm_bare_quiescent_macro.
Print Assumptions addi_actual_macro_agrees.
Print Assumptions sail_decode_opw.
Print Assumptions opw_bare_quiescent_macro_full.
Print Assumptions shiftimm_bare_quiescent_macro_full.
Print Assumptions shiftimm32_bare_quiescent_macro_full.
Print Assumptions addiw_bare_quiescent_macro_full.
Print Assumptions upper_bare_quiescent_macro_full.
Print Assumptions branch_bare_quiescent_macro_full.
Print Assumptions jump_bare_quiescent_macro_full_jal.
Print Assumptions jump_bare_quiescent_macro_full_jalr.
Print Assumptions sail_csr_macro_from_execution.
Print Assumptions sail_decode_csr_inhibit_instr.
Print Assumptions sail_decode_csrwi_mcountinhibit_imm.
Print Assumptions doCSR_csrrw_x0_mcountinhibit_exact.
Print Assumptions csrrwi_x0_mcountinhibit_macro_from_matching_fetch.
Print Assumptions csrrwi_x0_mcountinhibit_bare_quiescent_macro.
Print Assumptions csrrwi_x0_mcountinhibit_bare_quiescent_4.
Print Assumptions load_bare_quiescent_macro.
Print Assumptions store_bare_quiescent_macro.
Print Assumptions load_bare_quiescent_macro_full.
Print Assumptions store_bare_quiescent_macro_full.
Print Assumptions SailFloatOps.
```

The handwritten-side theorems are closed under the global context. The
cross-model theorems mention arbitrary instruction dispatch through
`Sail.try_step`, so `Print Assumptions` reports existing Sail dependencies
(including FP and reservation primitives), even though the concrete witnesses
do not execute those paths. The audited ITYPE and Sail RTYPEW decoders, selected CSR counter
write and dispatch suffix theorems, Bare load macro, and RAM write-to-drain
theorem are closed under the global context. The symbolic ALU and ITYPE suffix compositions
still report existing externs through the generated `Sail.execute`
dispatcher. `SailFloatOps` references 38 existing
binary32/binary64 kernel axioms from the Sail export. These files add no axioms.
Sharing the FP kernels does **not** prove they agree with `FlocqFloatOps`, nor
does it mean a theorem specialized to `SailFloatOps` has no axioms.

## What is proved

| Module under `proofs/SailEquiv/` | Checked result |
|---|---|
| `SailBridge.v` | `mword n` reduces to `bv (Z.to_N n)`; the conversions are definitionally identity. The generated `register_lookup_set` and `irrelevant_register_set` give the read-after-write lemmas for the type-indexed register buckets. `SailFloatOps` is available for explicit selection, not registered globally. |
| `SailRun.v`, `SailMacro.v`, `SailRunDeterminism.v` | The interpreter threads an arbitrary state, including `(regstate, bus state)`. `run_sail_sound` lifts every successful evaluation to `sail_run`, without fuel in the relation. `sail_run_complete` goes back to the evaluator with any fuel greater than the trace length, yielding determinism with a fixed handler. `sail_run_embed` transfers a relational run to a handler on a larger state space when successful effects agree; the larger handler can accept additional effects. `sail_macro_step` runs `try_step` with an explicit post-step clock policy. The returned boolean is not a retirement flag. |
| `SeqMacro.v` | `hart_seq_macro_step` pairs one architectural action and its FIFO drains with accepted bus transitions. `hart_seq_macro_step_sound` embeds it into the paired hart/bus closure and proves that the ending buffer is empty. TLB/cache invariants and instruction-outcome matching are separate obligations. |
| `FetchWidth.v` | On every `hart_step`, including fault and background rules, all `BusLoad` requests of kind `RFetch` have width `W2`. Translation uses its own `RPTW` kind. |
| `FetchWitness.v` | `c_nop_macro_boundary_agreement` uses the same RAM image at `0x80000000`. The handwritten side takes the 2-byte fetch; Sail takes the 4-byte fetch, retires `C.NOP`, then ticks. Both end with `PC = 0x80000002`, `mcycle = minstret = 1`, and unchanged RAM. The standalone width mismatch remains checked. |
| `StoreBuffer.v` | A successful RAM store chunk with a nonempty payload enqueues bytes even when starting with an empty buffer; the chunk's bus trace is only its translation trace. `drain_buffer` constructs a sequence of actual `Step_SbufDrain` transitions that empties the buffer and emits `W1` writes in FIFO order. It does not assert that a bus slave accepts them. |
| `RamDrain.v` | For an in-range, non-wrapping RAM access, writing the original word and draining the associated little-endian bytes give exactly the same RAM byte map. `ram_store_and_drains_same_memory` validates both traces against `ram_bus_step`; it does not assert MMIO, reservation-snooping, or concurrency equivalence. |
| `RamWriteAdapter.v` | The effect handler accepts only in-range, untagged `Write_plain` data stores of 1, 2, 4, or 8 bytes. `sail_run_ram_writes` proves the RAM map changes exactly by folding the projected writes in trace order, assuming the fallback does not modify RAM. `sail_ram_writes_refine_to_byte_drains` realizes the projected wide writes and their byte-drain expansion via `ram_bus_step`, with the same final map for a non-wrapping RAM region. |
| `StoreWitness.v` | `sw_macro_boundary_agreement` runs `sw x10, 0(x11)` with both harts given the same source value `0x12345678` and aligned destination `0x80000010`, on the same initial RAM. Sail emits one width-4 data write. The handwritten instruction emits just the fetch trace and enqueues four bytes; the actual FIFO drain steps then commit those bytes. Both macros reach `PC = 0x80000004`, `mcycle = minstret = 1`, and the same final RAM map. |
| `RamChunks.v`, `BareFetch.v`, `BareMemMacro.v` | `split_access_partitions` shows the handwritten splitter covers the requested bytes in order. `partition_read_bytes_of_kind` makes successful RAM-read bytes independent of the partition, for either fetch or data; `fetch32_wide_same_addressed_bytes` compares one width-4 read with two width-2 reads, and `ram_word32_wide_payload` proves equality of their packed words. Under explicit Bare, PMP/PMA, and RAM range premises, the generic Hart load/store macro lemmas construct the correct load value or final RAM for any scalar width and alignment. `fetch32_bare_ram` constructs a legal two-halfword fresh fetch, not a determinism theorem about the I-cache. |
| `RamReadAdapter.v`, `LoadWitness.v` | The typed adapter validates plain untagged fetch/data reads and proves their projected requests and responses are a valid, RAM-preserving `ram_bus_step` trace. A trace with no register writes frames the whole paired state; a read-only trace also transports across an override of a register it never reads. `lw_macro_boundary_agreement` uses a misaligned signed `lw` at `0x80000011`: Sail reads `1+1+1+1` bytes and Hart reads `1+2+1`. The ordered addressed bytes, register result `0xffffffff89abcdef`, PC, counters, and final RAM all agree. |
| `MemComposition.v` | Symbolic natural-alignment integer load and store macros for all legal 1/2/4/8-byte variants under the quiescent Bare RAM profile with `mseccfg.PMM = 00`. They take a framed Sail base fetch as a premise, compose actual `try_step` plus tick with Hart retirement (and FIFO drains for stores), and relate PC, GPRs, counters, RAM, and Sail `mtime + 1`. Loads validate the projected Sail RAM reads; stores relate the Sail wide write to the handwritten byte drains by final RAM equality, not by trace equality. |
| `MemFetchComposition.v` | `load_bare_quiescent_macro_full` and `store_bare_quiescent_macro_full` derive the Sail fetch from `sail_bare_fetch_profile` and a 4-byte-aligned in-range instruction word, without changing the data-access restrictions or the macro observations. |
| `XRegBridge.v`, `PCBridge.v` | `R_xregs` relates all 32 architecturally visible GPRs. The bridge verifies generated `rX_bits` and `wX_bits`, including discarded writes to x0, and proves `tick_pc` commits `nextPC` without affecting GPRs. `R_pc` is the architectural PC relation; it does not identify `nextPC` with PC in all intermediate states. |
| `ExecEquiv_OpImm.v`, `ExecEquiv_Op.v`, `ExecEquiv_ShiftImm.v`, `DecodedBaseALU.v` | Symbolic base integer ALU proofs for ITYPE, RTYPE, RTYPEW, immediate shifts, and ADDIW, over arbitrary source/destination indices and operands. `decoded_base_alu_hart_and_sail` pairs an actual Hart macro-step with Sail `execute` plus `tick_pc` and preserves `R_pc` and `R_xregs`. The fetched instruction/AST and initial Sail `nextPC` are premises. |
| `ExecEquiv_Upper.v`, `ExecEquiv_Branch.v` | Symbolic LUI/AUIPC bodies and all six base branch predicates. Taken branches are proved through `jump_to` and PC commit for 4-byte-aligned targets; the not-taken path preserves the pre-installed fall-through PC. Two-byte target alignment with the `Ext_Zca` check and trap paths are not covered. |
| `Bitfield.v`, `DecodeEquiv_OpImm.v`, `DecodeEquiv_Op.v` | Reusable concatenation/slice lemmas. Both decoders agree symbolically for the six ITYPE and ten RTYPE operations, and Sail's forward encoder gives the same word. ORI can overlap Zicbop, and ADD can overlap NTL. Matching hint encodings are shown to decode safely and fall through with those extensions disabled. |
| `ClockBridge.v` | Symbolic interpretation of the generated retirement gate, its pre-execution latch write, and complete `tick_clock`, including unconditional `mtime + 1`. The factored active-hart counter epilogue plus clock preserves PC and GPRs. The CSR counter corollary assumes the pre-write IR / explicit-write suppression latch relation and disabled privilege filtering, then proves agreement with `retire_csr_to` on both counters. It does not derive the latch relation from an arbitrary CSR body. |
| `CounterCsrWrite.v` | `sail_counter_csr_write_and_account_agrees` uses actual Sail `write_CSR` dispatch and matching handwritten machine-mode `csr_write` for `0x320` and `0xB02`. It verifies pre-write IR sampling, the configured `mcountinhibit` mask, suppression on a `minstret` write, and cycle accounting from post-write CY, for arbitrary values and initially related counters/inhibit. CSR instruction access checks, destination register, and PC effects are outside this theorem. |
| `SailPostlude.v` | `sail_check_active_retirement_exact` verifies the successful-retirement active-state and instruction-count-trigger check for this Sdtrig-disabled export. `sail_postlude_dispatch_exact` executes event dispatch, event-index clearing, and trigger updates with `written_trigger_index = None`; the only register change is clearing `written_event_index`. `sail_counter_dispatch_suffix_agrees` composes that postlude between retirement accounting and the external clock tick. |
| `TryStepSuccess.v` | `sail_try_step_success_from_active` constructs a run of the actual generated `try_step`, including retirement sampling, active-state assertions, PC commit, and event/trigger housekeeping. It takes actual `update_mip` and successful `run_hart_active` runs as premises and returns `false` (not waiting). `sail_macro_retired_boundary_from_active` adds one external clock tick and relates PC, GPRs, `mcycle`, and `minstret` from related execution-body outputs. The Sail handler threads an arbitrary bus state; the boundary corollary restricts the two assumed runs to leave it unchanged. |
| `SailIrqUpdate.v` | Actual `update_mip` runs with unchanged register lookups when MIP and both software sources are clear, the machine timer has not expired, and STCE is off. Actual `dispatchInterrupt` short-circuits on `mie = 0`. Configured `prevent_reentrance` returns `false` without reading state. This is not a general pending-interrupt or delegation proof. |
| `SailFetchBridge.v` | Actual `fetch_bytes` at the aligned executable RAM fixture address succeeds for arbitrary RAM, returns the Sail-assembled word, emits a single validated width-4 fetch, and leaves state and RAM unchanged. This physical-read theorem alone does not establish the control, translation, or width/classification gates in `Sail.fetch`. |
| `OpImmComposition.v` | `opimm_after_fetch_agrees` proves the fall-through PC and retirement latch from an initial PC/GPR/counter/inhibit relation with both privilege filters clear. `opimm_bare_ram_after_fetch_agrees` constructs the handwritten fetch and bus witnesses from a Bare RAM image. `opimm_with_framed_fetch_agrees` inserts a supplied Sail fetch run with unchanged registers and RAM, and validates the whole projected Sail RAM read trace. Separately, `opimm_word_dispatch_suffix_agrees` composes actual Sail event dispatch and the disabled-trigger update with decoded execution and counter accounting. These factored ITYPE programs are not themselves a proof of `run_hart_active`. |
| `ActiveOpImm.v` | `base_alu_macro_from_matching_fetch` works for the proved decoded base ALU family on the actual active-step and `try_step` dispatcher, given matching fetched/decoded instructions, no-interrupt/reentrance runs, and the explicit state premises. `base_alu_bare_quiescent_macro` discharges the interrupt runs and constructs the Hart fetch from the RAM image. `opimm_bare_quiescent_macro` supplies the two ITYPE decoders. Callers still supply the Sail fetch. `R_opimm_initial` is a partial relation, not the general `R_hart`. |
 | `ActiveOpImmWitness.v` | `addi_actual_macro_agrees` checks the initial architectural relation and quiescent inputs on an explicit fixture. The witness evaluates the actual fetch's word, width, and no-register-write projection rather than the whole macro. The symbolic quiescent macro theorem gives matching `PC = 0x80000004`, `mcycle = minstret = 1`, `x12 = 0xffffffffffffffff`, unchanged RAM, and Sail `mtime = 1`. Both projected RAM traces are legal; their fetch transaction widths are not equated. `addi_actual_sail_observation` makes the result apply to every Sail run with this fixed handler, not just the constructed witness. |
| `ActiveOpImm.v`, `RegALUComposition.v`, `RegALUWComposition.v`, `ShiftImmComposition.v` | The `opimm`, `op`, `opw`, `shiftimm`, `shiftimm32`, and `addiw` full macros discharge the matching decode and fetch premises of `base_alu_bare_quiescent_macro_full` for ITYPE, RTYPE, RTYPEW, SHIFTIOP, SHIFTIWOP, and ADDIW, respectively. |
| `UpperBranchComposition.v`, `JumpComposition.v` | The `upper` and `branch` full macros cover LUI, AUIPC, and the six base branch predicates; `jump_bare_quiescent_macro_full_jal` and `_jalr` cover JAL and JALR. Branches and jumps require the stated target-alignment premise. |
| `CsrComposition.v`, `CsrExecCore.v` | Handwritten CSR register/immediate decode and retirement, plus an axiom-free Sail decode certificate for `csrrwi x0, mcountinhibit, 4` (`0x32025073`). The shared `sail_csr_macro_from_execution` composes real Sail `run_hart_active`, `try_step`, and a clock tick for both forms given the relevant decode/execution and body/boundary premises. General Sail CSR decode and `doCSR` correspondence remain open. |
| `CsrBodyMcountinhibit.v` | For machine-mode CSRRW/CSRRWI with `rd = x0` and CSR `0x320`, proves the actual Sail `doCSR` body and its `execute` wrappers. This covers the access check and write-only path, matches the handwritten `csr_write` on counters and inhibit bits, and preserves GPRs, PC, and the sampled retirement latch. It is an instruction-body result, not a fetch-to-tick theorem; the body proof depends on Sail's existing `get_16_random_bits` axiom. |
| `CsrDecodeMcountinhibit.v`, `CsrMacroMcountinhibit.v` | A certified finite check proves Sail decoding for all 32 immediates of `csrrwi x0, mcountinhibit, imm`, without axioms. The Bare quiescent macro derives both fetches and decodes, interrupt runs, and retirement sampling, then composes RocqVM `Step_CSR` with Sail `try_step` plus tick. It validates the projected Sail RAM reads and relates PC, GPRs, counters, unchanged RAM, and Sail `mtime + 1`. The result applies to all immediates and all initial states satisfying the profile. |
 | `CounterWitness.v` | `inhibit_write_macro_agreement` witnesses both sides executing `csrrwi x0, mcountinhibit, 4` from matching PC and counter values, on the same initial RAM. After updating `Step_CSR` (`retire_csr_to`) in `src/ISA/Hart.v` and `src/Exec/Runner.v` to sample pre-write `mcountinhibit.IR` and suppress `minstret` auto-increment when writing `0xB02`, both sides end with `PC = 0x80000004`, `mcycle = 1`, `minstret = 1`, and unchanged RAM. |

`fetch_state` is an explicit test fixture, **not** the result of Sail
initialization and **not** a proof of the full `R_hart` correspondence. The
fixture handler reads only 2-byte and 4-byte instruction fetches in the RAM
domain and handles register operations and selected metadata. It is not a
general memory, reset, or MMIO interpreter. Sail initialization can request a
typed `Choose` outcome, which this handler does not supply. `OutOfFuel`,
`UnhandledEffect`, and Sail `GenericFail` are distinct.
In proofs over the full export, first use `vm_compute` on a small projection
of the result, then use `observe_run_success` and `run_sail_sound` to recover
the relational witness. Prove RAM preservation once on the read-only handler
and lift it to the whole run, rather than evaluating an equality over raw
memory-map representations. Destructing the concrete run or calling an
untargeted `discriminate` on its equality can trigger huge kernel reductions.
For read-only fetches, evaluate the result bits and a boolean "no register
writes" trace projection, then use `register_ram_read_trace_preserves_state`
to recover equality of both register and RAM state without evaluating it.
For the generated decoder, prove each leading guard separately and use the
return-bind equation to advance only the outer monadic computation. Rewriting
every occurrence in the decoder continuation can leave a huge proof term
even when the final `reflexivity` is quick.

## Why the generator uses `--all-modules`

The vendored export uses `SailStdpp.ConcurrencyInterfaceV2`; its monad is
`Interface.iMon`, with `Next` over a typed outcome. The older `Prompt_monad`
constructors are not the interface to implement.

`try_step` starts with `update_mip`, which calls
`supported_interrupts_mask`. This queries `currentlyEnabled Ext_Sscofpmf`
even though `Sscofpmf` is disabled in `config/rocq-hart.json`.
Both the early short module allow-list and the later `extensions mops
postlude` invocation omitted the `Sscofpmf` clause and produced `GenericFail`.
`sail --list-files extensions mops postlude riscv.sail_project` shows that
selecting a parent module does not select all of its children. The latter
export reported:

```text
Pattern match failure at extensions/Zicboz/zicboz_insts.sail:11.0-11.71
```

The diagnostic points to the fallback clause location, not the guest
instruction or the queried extension. `--all-modules` includes the dispatch
clauses even for disabled extensions; `config/rocq-hart.json` remains
unchanged and controls which extensions are enabled. The positive checks
now show `currentlyEnabled Ext_Sscofpmf = false` and a successful `try_step`.
Do not make these checks pass by interpreting `GenericFail` as success.
The Rocq exporter can warn and still emit valid `.v` files (for example
`merge_kids_atoms` diagnostics on the disabled vector crypto code). Keep the
generated files verbatim; some lines contain whitespace from the exporter.

## Remaining proof obligations

* **Fetch:** Sail's configured `Ziccif` path reads 4 bytes at a 4-byte-aligned
  PC before deciding whether the instruction is compressed. The handwritten
  model fetches one `W2` and conditionally another; an I-cache hit can emit no
  read at all. For a common executable RAM domain, show the reads agree on
  instruction bytes and do not change RAM. Do not equate footprints by
  splitting a read blindly: a different access width can affect PMP/PMA
  checks, faults, or observable device behavior. The full macros already
  derive the matching fetch for the successful, 4-byte-aligned Bare profile;
  broader protection configurations, compressed fetches, and matching fetch
  faults remain open.
* **Stores:** An empty store buffer is an instruction-boundary condition,
  not an invariant of every instruction step. Sail issues a write during
  ordinary store execution. Use a retirement plus zero or more permitted
  drains for a sequential macro-step, and compare the RAM effect rather than
  equating a `W4`/`W8` write with several `W1` bus events. In a relaxed model
  those byte drains may expose intermediate states; do not claim they
  preserve multi-byte atomicity. The plain-write adapter proves address
  range checks, accepted RAM responses, and final byte-map agreement for
  the successful write projection. It does not show that arbitrary store
  instructions agree: translation, protection checks, splitting, faults,
  and reservation snooping must still be related on the two sides.
  `MemComposition.v` proves the successful, naturally aligned case under
  the stated Bare RAM profile, with an explicit `mseccfg.PMM = 00` condition:
  in this Sail export, Bare machine-mode data accesses still consult PMM.
  Symbolic misaligned and fault paths remain open. The announce outcome
  does not itself write RAM; the subsequent `MemWrite`
  does. Rejected effects are not guest memory faults. Do not normalize
  MMIO as RAM.
* **Time and counters:** `retire_to` and `apply_trap` call `bump_counters`;
  Sail advances `mcycle` via `clint_tick_clock` (`tick_clock`), not
  automatically at each `try_step`. Specify the schedule and ordering for
  matching `mcycle`, `minstret`, `mtime`, and their inhibit bits, including
  CSR writes that affect that accounting. (`Step_CSR` now uses `retire_csr_to`
  in `src/ISA/Hart.v` and `src/Exec/Runner.v` so `mcountinhibit.IR` is sampled
  before the CSR write and writes to `minstret` suppress retirement increment,
  matching Sail. The symbolic counter suffix verifies the resulting update
  under explicit latch and gate premises. The premises are derived for the
  two selected CSR write effects. The shared dispatcher composition
  still assumes Sail decode and the semantics of the CSR body; prove symbolic
  Sail CSR decode and relate `doCSR`, including access checks and read/write
  effects, to `csr_read`/`csr_write`. WFI/waiting and the machine-level
  `mtime` scheduling relation still need proofs.)
* **State and outcomes:** Generalize the checked quiescent interrupt
  materialization and selection to matching platform inputs with pending
  or delegated interrupts. The successful Bare full macros discharge
  `Sail.fetch` under a restricted profile; they do not prove the fault or
  interrupt paths.
  Define the boundary correspondence using typed
  register accessors, architectural CSR views, and explicit invariants on
  disabled features. Decide when to materialize interrupts and time on the
  Sail side, and how to relate PC/nextPC and WFI state across the boundary.
  Separate architectural traps, waiting/stuttering, and model failures.
  The bus adapter will also need explicit semantics for Sail's memory
  announcements, AMOs, reservation outcomes, and faults; the fixture does
  not define these. Audit opaque externs such as `load_reservation` and
  `plat_term_write` before treating all platform behavior as typed monad effects.

Next, prove a non-vacuous initial-state correspondence and extend the
concrete comparison to per-family and subsystem proofs. For relaxed
inclusion, state exactly which closure and observations the safety property
uses. No full `R_hart`, general decoder equivalence, sequential bisimulation,
relaxed inclusion, or `exec_sys_step_sound` is established by these files.
The QEMU `virt` peripherals and multi-hart interleavings remain separate
from this Sail comparison.
