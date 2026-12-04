# Sail equivalence: checked results and next proof obligations

> **Multi-agent coordination & live work queue:** See [`sail-equivalence-handoff.md`](sail-equivalence-handoff.md) for file-locking rules, proven tactic patterns, and the `READY`/`CLAIMED` task board.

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

For S-stage Sv39, `sv39_fault_walk_entry_agrees` composes checked PTE
reads through clean, valid nonleaf entries to the covered fault cases.
The Sail return and RocqVM exception correspond for invalid-shape PTEs,
nonleaf reserved bits, nonleaves at level zero, misaligned superpages, and
denied reads. For ordinary fetch/load/store in U/S mode, the success
theorem also composes through preceding nonleaves and compares the
physical address, final PTE and projected read transactions. The
recursive aligned-leaf permission fault preserves the complete trace.
The S-stage wrapper lemmas propagate faults given the corresponding
canonical address check, register runs and TLB lookup miss. In the
current Svade profile, a successful walk with missing A or required D
terminates before a PTE write or TLB fill. The paired A/D walk and the
derivation and assembly of the full translation wrapper remain open.

All 14 additional RVC integer forms have decode-through-tick Bare RAM
macros for PC modulo 4 equal to 0 and 2 under the quiescent machine-mode
profile. The encoding lemmas discharge both decoders and the actual
Sail `ExecuteAs` result, including `UTYPE` for `C.LUI`. The two macro
corollaries compare PC, GPRs, retirement counters, unchanged RAM and the
Sail `mtime` increment. The dispatcher-level statements inherit externs
from the generated Sail model, visible in `Print Assumptions`.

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
  CsrRegMcountinhibit MemComposition MemFetchComposition MemMisaligned BareRamRefinement
  MacroSchedule JumpAlignment HalfwordJumpComposition HalfwordJumpCompositionJalr
  HalfwordBranchComposition IrqEquivSelect IrqEquivTimer IrqEquivTimerDispatch
  IrqEquivTimerProfile IrqEquivActive IrqEquivTryStep IrqEquivTrapBoundary
  IrqEquivMtiComposition
  MulEquiv_Op MulEquiv_Macro
  MulEquiv_Decode MulEquiv_Div MulEquiv_DivW MulEquiv_DivMacro MulEquiv_Active
  Sv39Equiv Sv39EquivValidity Sv39EquivSuperpage PmpEquiv PmpEquivTor
  TrapEquivEntry WfiEquiv WfiEquivWake
  RvcDecode RvcFetch RvcComposition RvcFullComposition RvcAddiComposition RvcAddiFullComposition
  RvcFetchPhysical2 RvcHalfwordComposition RvcFetchBaseHalfwordPC RvcBaseHalfwordComposition
  RvcBaseHalfwordFamilies RvcJumpHalfwordPC RvcMemHalfwordPC
  MachineRegisterEquiv PmpEquivTorDeny PmpEquivTorComplete PmpEquivTorIndexed
  Sv39EquivAddress Sv39EquivPtw Sv39EquivPteRead TrapEquivRegisters TrapEquivProjection TrapEquivMtiRun
  HartStateEquiv CsrEquiv_PlainRw CsrEquiv_SupervisorRw CsrEquiv_StvalWrite
  FloatEquiv_Freg FloatEquiv_Dirty FloatEquiv_Rel FloatEquiv_Op FloatEquiv_Unary FloatEquiv_MinMax
  FloatEquiv_Sgnj FloatEquiv_Fma MulEquiv_DecodeFull MulEquiv_FullComposition MulEquiv_DivComposition
  AmoEquiv_Op AmoEquivRam AmoEquivEffects BExtEquiv_Op BExtEquiv_Zba BExtEquiv_Zbs
  StepEquiv StepEquiv_AluState StepEquiv_RHartPres StepEquiv_OpImmRHart StepEquiv_RegALURHart
  PrivEquiv_MretSret CsrEquiv_Mstatus CsrEquiv_SepcScause MemMisalignedMacro
  Sv39EquivWalkRun FloatEquiv_CmpClass BExtEquiv_Zbb BExtEquiv_ZbbUnary FloatEquiv_Cvt
  PrivEquiv_MretSretMacro FenceEquiv LrScEquiv EcallEbreakEquiv
  CsrEquiv_TrapCsrs CsrEquiv_SupervisorVecSatp
  Sv39EquivWalkBody Sv39TranslateWrapper RvcEquiv_MoreOps RvcEquiv_MoreImm RvcEquiv_MoreReg
  RvcEquiv_AluMacro.
Print Assumptions sv39_invalid_pte_step_agrees.
Print Assumptions sv39_invalid_walk_entry_agrees.
Print Assumptions sv39_fault_walk_entry_agrees.
Print Assumptions sv39_aligned_leaf_permission_fault_agrees.
Print Assumptions sv39_aligned_leaf_success_agrees.
Print Assumptions sv39_success_walk_entry_agrees.
Print Assumptions sail_sv39_fault_exception_context.
Print Assumptions c_li_decode_execute_agrees.
Print Assumptions c_li_bare_quiescent_macro_full.
Print Assumptions c_li_bare_quiescent_macro_full_halfword.
Print Assumptions rvc_c_lui_encoding.
Print Assumptions rvc_encoded_alu_bare_quiescent_macro_full.
Print Assumptions rvc_encoded_alu_bare_quiescent_macro_full_halfword.
Print Assumptions c_addi4spn_decode_execute_agrees.
Print Assumptions c_slli_decode_execute_agrees.
Print Assumptions c_mv_decode_execute_agrees.
Print Assumptions c_add_decode_execute_agrees.
Print Assumptions c_srli_decode_execute_agrees.
Print Assumptions c_srai_decode_execute_agrees.
Print Assumptions c_andi_decode_execute_agrees.
Print Assumptions c_addi16sp_decode_execute_agrees.
Print Assumptions c_lui_decode_execute_agrees.
Print Assumptions c_reg_alu_decode_execute_agrees.
Print Assumptions sail_decode_c_lui_runs.
Print Assumptions sail_decode_c_reg_alu_runs.
Print Assumptions hart_step_halfword_fetch.
Print Assumptions hart_seq_macro_step_sound.
Print Assumptions ram_store_and_drains_same_memory.
Print Assumptions execute_F_BIN_TYPE_F_S_agrees.
Print Assumptions execute_F_BIN_F_TYPE_D_agrees.
Print Assumptions execute_F_MADD_TYPE_S_agrees.
Print Assumptions execute_F_MADD_TYPE_D_agrees.
Print Assumptions div_bare_step.
Print Assumptions divw_bare_step.
Print Assumptions execute_zbb_rtype_agrees.
Print Assumptions execute_clz_agrees.
Print Assumptions execute_ctz_agrees.
Print Assumptions execute_cpop_agrees.
Print Assumptions execute_clzw_agrees.
Print Assumptions execute_ctzw_agrees.
Print Assumptions execute_cpopw_agrees.
Print Assumptions execute_orcb_agrees.
Print Assumptions execute_rev8_agrees.
Print Assumptions execute_zbs_rtype_agrees.
Print Assumptions execute_zba_rtype_agrees.
Print Assumptions execute_zba_rtypeuw_agrees.
Print Assumptions bare_alu_sail_final_runs.
Print Assumptions bare_alu_sail_final_unique.
Print Assumptions base_alu_bare_step_R_hart.
Print Assumptions opimm_bare_step_R_hart.
Print Assumptions op_bare_step_R_hart.
Print Assumptions opw_bare_step_R_hart.
Print Assumptions shiftimm_bare_step_R_hart.
Print Assumptions shiftimm32_bare_step_R_hart.
Print Assumptions addiw_bare_step_R_hart.
Print Assumptions sail_write_sscratch_agrees.
Print Assumptions doCSR_csrrw_stval_machine.
Print Assumptions doCSR_csrrw_stval_agrees.
Print Assumptions mret_equiv_R_hart.
Print Assumptions sret_equiv_R_hart.
Print Assumptions sail_read_pte_ram_exact.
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
Print Assumptions sail_decode_csrrw_mcountinhibit_reg.
Print Assumptions csrrw_x0_mcountinhibit_bare_quiescent_macro.
Print Assumptions load_bare_quiescent_macro.
Print Assumptions store_bare_quiescent_macro.
Print Assumptions load_bare_quiescent_macro_full.
Print Assumptions store_bare_quiescent_macro_full.
Print Assumptions mem_misaligned_w2_odd_reads_match_hart.
Print Assumptions bare_ram_store_realizes_sail.
Print Assumptions bare_ram_load_realizes_sail.
Print Assumptions realize_sail_schedule.
Print Assumptions sail_halfword_jump_runs.
Print Assumptions jump_bare_quiescent_macro_full_jal_halfword.
Print Assumptions jump_bare_quiescent_macro_full_jalr_halfword.
Print Assumptions branch_bare_quiescent_macro_full_halfword.
Print Assumptions select_pending_interrupt_matches_sail_dispatch_mti.
Print Assumptions update_mip_timer_matches_vm_selection.
Print Assumptions update_mip_timer_dispatch_runs.
Print Assumptions update_mip_timer_dispatch_profile.
Print Assumptions update_mip_timer_active_mti_short_circuit.
Print Assumptions hart_seq_macro_step_mti_empty.
Print Assumptions sampled_run_hart_active_mti_short_circuit.
Print Assumptions sail_macro_machine_interrupt_from_inner.
Print Assumptions paired_mti_macro_from_inner.
Print Assumptions sail_fetch_halfword_bare_machine_physical.
Print Assumptions c_addi_bare_quiescent_macro_full_halfword.
Print Assumptions sail_fetch_base_halfword_bare_machine_physical.
Print Assumptions addi_bare_quiescent_macro_halfword.
Print Assumptions base_alu_bare_quiescent_macro_halfword_encoded.
Print Assumptions jump_bare_quiescent_macro_full_jalr_halfword_pc2.
Print Assumptions branch_bare_quiescent_macro_full_halfword_pc2.
Print Assumptions sail_pmpCheck_tor0_partial_high_runs.
Print Assumptions eval_mulop_agreement.
Print Assumptions decoded_mul_hart_and_sail.
Print Assumptions vm_decode_mul.
Print Assumptions eval_sail_div_agreement.
Print Assumptions eval_sail_rem_agreement.
Print Assumptions sail_amo_stored_aw4_low.
Print Assumptions sail_amo_return_agrees.
Print Assumptions decoded_div_hart_and_sail.
Print Assumptions mul_macro_from_matching_fetch.
Print Assumptions Sv39Equiv.pte_leaf_eq.
Print Assumptions Sv39EquivValidity.sail_invalid_profile_core_eq.
Print Assumptions sv39_permission_fault_walk_entry_agrees.
Print Assumptions sail_translateAddr_s_stage_from_vs_stage.
Print Assumptions sail_translate_stage_sv39_fault_from_translate.
Print Assumptions sail_sv39_ad_check.
Print Assumptions sail_translate_tlb_miss_sv39_ad_fault.
Print Assumptions pmp_all_off_agrees.
Print Assumptions pmp_check_tor0_sail_unlocked.
Print Assumptions sail_legalize_xepc_agrees.
Print Assumptions wfi_no_pending_pc_disagrees.
Print Assumptions sail_run_hart_waiting_forced_supervisor_tw.
Print Assumptions sail_decode_c_addi_runs.
Print Assumptions sail_fetch_decode_c_nop_bare_machine.
Print Assumptions c_nop_macro_from_bare_fetch.
Print Assumptions c_nop_bare_quiescent_macro_full.
Print Assumptions sail_run_hart_active_c_addi.
Print Assumptions c_addi_bare_quiescent_macro_full.
Print Assumptions machine_csrs_sail_setup.
Print Assumptions related_misa_c.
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
| `RvcDecode.v`, `RvcFetch.v` | With `misa.C` set, symbolic `C.NOP` and `C.ADDI` proofs execute the actual effectful Sail fetch, compressed decode, and instruction body under the stated Bare aligned profile. Decode results need the stated instruction-field facts. |
| `RvcComposition.v`, `RvcFullComposition.v` | Executes actual `F_RVC` `run_hart_active`, `try_step` and tick for canonical `0x0001` C.NOP over symbolic states. The full macro derives the Sail fetch and the handwritten W2 fetch from RAM, and constructs the quiescent interrupt and setup runs. It checks PC advance by two, GPR/counter/RAM agreement and the projected bus reads. |
| `RvcAddiComposition.v`, `RvcAddiFullComposition.v` | Symbolic C.ADDI (nonzero `rd`) executes the actual Sail active step, including decoding, `ExecuteAs` re-dispatch and the GPR result. The full macro derives both RAM fetches and the quiescent setup, then relates PC, GPRs, counters, unchanged RAM and `mtime + 1`. The supported fetch here still starts from a 4-byte-aligned PC. |
| `RvcFetchHalfwordPC.v`, `RvcFetchPhysical2.v` | The generated non-wide fetch at PC `2 mod 4` returns `F_RVC` via the actual `misa.C` check and 2-byte path. The physical `fetch_bytes` run is derived from the Bare, PMA-executable, PMP-off and range premises; the sequence also composes with canonical C.NOP decoding. |
| `RvcHalfwordComposition.v` | Full canonical C.NOP and symbolic nonzero-`rd` C.ADDI macros at PC `2 mod 4`, deriving both W2 fetches, actual compressed decode, and the quiescent setup. The result relates PC/GPRs/counters/RAM and the Sail clock tick. |
| `RvcFetchBaseHalfwordPC.v`, `RvcBaseHalfwordComposition.v` | A noncompressed 32-bit instruction at PC `2 mod 4` takes two W2 reads in the actual Sail fetch and yields the same packed `ram_word32` as RocqVM. The theorem requires a non-wrapping second address and independent width-2 protection/range premises for both halves. A generic matching-decode base ALU macro and the full ADDI instance use this fetch. |
| `RvcBaseHalfwordFamilies.v` | A single encoding classifier proves both decoders and non-compression for all six `BaseALU` families. The full halfword-PC macro derives these facts from the instruction in RAM, without caller-supplied decoder premises. |
| `RvcJumpHalfwordPC.v` | Full JAL, JALR and base conditional branch macros from PC `2 mod 4` and halfword-aligned targets. The two W2 fetches derive decode inputs; JAL and branch target alignment follows from the encoded displacement, and JALR clears its low bit. `misa.C` is required for the non-wide fetch. |
| `RvcMemHalfwordPC.v` | Full aligned load and store macros from PC `2 mod 4` under `misa.C` using two W2 fetches. |
| `StoreBuffer.v` | A successful RAM store chunk with a nonempty payload enqueues bytes even when starting with an empty buffer; the chunk's bus trace is only its translation trace. `drain_buffer` constructs a sequence of actual `Step_SbufDrain` transitions that empties the buffer and emits `W1` writes in FIFO order. It does not assert that a bus slave accepts them. |
| `RamDrain.v` | For an in-range, non-wrapping RAM access, writing the original word and draining the associated little-endian bytes give exactly the same RAM byte map. `ram_store_and_drains_same_memory` validates both traces against `ram_bus_step`; it does not assert MMIO, reservation-snooping, or concurrency equivalence. |
| `RamWriteAdapter.v` | The effect handler accepts only in-range, untagged `Write_plain` data stores of 1, 2, 4, or 8 bytes. `sail_run_ram_writes` proves the RAM map changes exactly by folding the projected writes in trace order, assuming the fallback does not modify RAM. `sail_ram_writes_refine_to_byte_drains` realizes the projected wide writes and their byte-drain expansion via `ram_bus_step`, with the same final map for a non-wrapping RAM region. |
| `StoreWitness.v` | `sw_macro_boundary_agreement` runs `sw x10, 0(x11)` with both harts given the same source value `0x12345678` and aligned destination `0x80000010`, on the same initial RAM. Sail emits one width-4 data write. The handwritten instruction emits just the fetch trace and enqueues four bytes; the actual FIFO drain steps then commit those bytes. Both macros reach `PC = 0x80000004`, `mcycle = minstret = 1`, and the same final RAM map. |
| `RamChunks.v`, `BareFetch.v`, `BareMemMacro.v` | `split_access_partitions` shows the handwritten splitter covers the requested bytes in order. `partition_read_bytes_of_kind` makes successful RAM-read bytes independent of the partition, for either fetch or data; `fetch32_wide_same_addressed_bytes` compares one width-4 read with two width-2 reads, and `ram_word32_wide_payload` proves equality of their packed words. Under explicit Bare, PMP/PMA, and RAM range premises, the generic Hart load/store macro lemmas construct the correct load value or final RAM for any scalar width and alignment. `fetch32_bare_ram` constructs a legal two-halfword fresh fetch, not a determinism theorem about the I-cache. |
| `RamReadAdapter.v`, `LoadWitness.v` | The typed adapter validates plain untagged fetch/data reads and proves their projected requests and responses are a valid, RAM-preserving `ram_bus_step` trace. A trace with no register writes frames the whole paired state; a read-only trace also transports across an override of a register it never reads. `lw_macro_boundary_agreement` uses a misaligned signed `lw` at `0x80000011`: Sail reads `1+1+1+1` bytes and Hart reads `1+2+1`. The ordered addressed bytes, register result `0xffffffff89abcdef`, PC, counters, and final RAM all agree. |
| `MemComposition.v` | Symbolic natural-alignment integer load and store macros for all legal 1/2/4/8-byte variants under the quiescent Bare RAM profile with `mseccfg.PMM = 00`. They take a framed Sail base fetch as a premise, compose actual `try_step` plus tick with Hart retirement (and FIFO drains for stores), and relate PC, GPRs, counters, RAM, and Sail `mtime + 1`. Loads validate the projected Sail RAM reads; stores relate the Sail wide write to the handwritten byte drains by final RAM equality, not by trace equality. |
| `MemFetchComposition.v` | `load_bare_quiescent_macro_full` and `store_bare_quiescent_macro_full` derive the Sail fetch from `sail_bare_fetch_profile` and a 4-byte-aligned in-range instruction word, without changing the data-access restrictions or the macro observations. |
| `MemMisaligned.v` | Symbolic split agreement for an odd-address halfword under the `CanSplit` profile. A successful two-byte Sail `read_ram` sequence projects the same addressed bytes as the handwritten W1+W1 chunks. The generated checked-read loop and full misaligned macro are not yet composed. |
| `MemMisalignedChecked.v` | Proves the two per-byte check/read/update stages for an odd-address halfword, using actual Sail PMP, MMIO-gate and read subprograms. This does not yet identify their composition with the entire generated `checked_mem_read` loop. |
| `BareRamRefinement.v` | Lifts a matched macro witness to every successful Sail outcome under the same handler and clock policy, via run determinism and the Hart macro soundness theorem. For aligned Bare loads and stores, `bare_ram_load_realizes_sail` and `bare_ram_store_realizes_sail` construct actual paired Hart/bus steps for every such Sail run, with an empty ending buffer and matched observations and final RAM. These are local inclusion results, not a proof over arbitrary instructions or schedules. |
| `MacroSchedule.v` | Given a matching-macro theorem that preserves a chosen relation, `realize_sail_schedule` lifts it to every boundary of a finite Sail schedule, retaining the actual Hart/bus chunks and observation at each boundary. External interrupts, time and the tick policy may vary between scheduled steps. The matching-macro hypothesis is still needed; this is not a full instruction-set inclusion result. |
| `XRegBridge.v`, `PCBridge.v` | `R_xregs` relates all 32 architecturally visible GPRs. The bridge verifies generated `rX_bits` and `wX_bits`, including discarded writes to x0, and proves `tick_pc` commits `nextPC` without affecting GPRs. `R_pc` is the architectural PC relation; it does not identify `nextPC` with PC in all intermediate states. |
| `ExecEquiv_OpImm.v`, `ExecEquiv_Op.v`, `ExecEquiv_ShiftImm.v`, `DecodedBaseALU.v` | Symbolic base integer ALU proofs for ITYPE, RTYPE, RTYPEW, immediate shifts, and ADDIW, over arbitrary source/destination indices and operands. `decoded_base_alu_hart_and_sail` pairs an actual Hart macro-step with Sail `execute` plus `tick_pc` and preserves `R_pc` and `R_xregs`. The fetched instruction/AST and initial Sail `nextPC` are premises. |
| `MulEquiv_Op.v`, `MulEquiv_Macro.v` | Symbolic evaluator and actual instruction-body agreement for MUL, MULH, MULHSU, MULHU, and MULW, over arbitrary operands and register indices. With decoded instructions and a prepared Sail `nextPC`, the Hart macro matches Sail `execute` plus PC commit. Decoder equivalence and the `try_step`/clock macro are separate. |
| `MulEquiv_Decode.v` | Symbolic register fields, RocqVM decode, and the Sail encoder body for the four 64-bit MUL shapes. The full Sail `ext_decode` (including runtime extension gating) is still open. |
| `MulEquiv_Active.v` | Given real matching fetch and effectful Sail decode runs, pairs the MUL/MULW macro with actual Sail `run_hart_active`, `try_step` and tick. One MUL encoding has a checked fuel-bounded Sail decode fixture; a general symbolic decode theorem remains open. |
| `MulEquiv_DecodeRun.v` | An actual state-preserving decode proof for `mul x3, x1, x2` at a fixed `misa` value and arbitrary remaining register state, plus a checked Bare RAM `try_step` macro fixture for that encoding. Symbolic register-index decoding remains open. |
| `AmoEquiv_Op.v` | For the nine shared Zaamo operations, the stored-value expression from Sail `execute_AMO` agrees with `eval_amo` for both 32- and 64-bit widths; the old-value GPR return has the same sign extension. This is value-level agreement, not a run of `execute_AMO`, an atomic-trace result, or a proof for CAS/LR/SC. |
| `AmoEquivRam.v`, `AmoEquivEffects.v` | On sequential RAM, `BusAMO` (W4/W8) agrees with Sail read-modify-write and fault characterization, and `AmoEquivEffects.v` adapts actual `sail_mem_read`/`sail_mem_write` effects under an explicit AMO envelope (without claiming concurrent atomicity or general reservation sets). |
| `BExtEquiv_Op.v` | The generated Sail execution bodies for `ANDN`, `ORN`, `XNOR` and `BSET` register forms agree with the RocqVM evaluator for arbitrary register operands and preserve `R_xregs` after the destination write (including x0). Decode, extension checks, immediate forms and the remaining B operations are separate. |
| `BExtEquiv_Zba.v` | Proves generated execution bodies for `ADDUW`, `SH1ADD`/`SH2ADD`/`SH3ADD` and their `.UW` forms. The Sail shift/add and low-32 zero extension agree with the RocqVM evaluator, and the destination update preserves `R_xregs`. Does not cover `SLLIUW` or decode. |
| `MulEquiv_Div.v`, `MulEquiv_DivW.v`, `MulEquiv_DivMacro.v` | Symbolic arithmetic and actual Sail execution-body agreement for all 64-bit and word division/remainder forms, including zero divisors, signed overflow, and 32-bit result sign extension. With matched decoded instructions and a prepared Sail `nextPC`, the Hart macro matches Sail execute and PC commit. Decode and `try_step`/clock composition are separate. |
| `Sv39Equiv.v` | Relates all eight PTE flags, PPN, all `satp` fields, reserved upper bits and the leaf classification on valid shapes to actual Sail accessors. `pte_is_valid_shape` alone is not Sail's full validity predicate: the handwritten walk rejects non-leaf A/D/U bits separately. This is a field and classification result, not page-walk equivalence. |
| `Sv39EquivValidity.v` | Combines shape and the separate non-leaf A/D/U rejection into a pure validity predicate and proves agreement with the Sail profile's pure check after extension gates. Unsupported upper RSW bits 60:59 are rejected; standard software bits 9:8 remain accepted. The actual generated `pte_is_invalid` run and page walk are separate. |
| `Sv39EquivValidityRun.v` | Checks the extension-word partition and the pure decision tree of the current profile, as well as `menvcfg` gate subprograms. The full generated `pte_is_invalid` run is still a premise, not derived. |
| `Sv39EquivSuperpage.v` | The generated leaf PPN alignment test agrees with `pte_superpage_aligned` for 1 GiB, 2 MiB and 4 KiB pages (18, 9 and zero low PPN bits respectively). This checks alignment, not page-walk execution or final address assembly. |
| `Sv39EquivAddress.v` | For 1 GiB, 2 MiB, and 4 KiB pages, `Sail.tlb_get_ppn` plus offset concatenation equals `pte_compose_paddr`. |
| `Sv39EquivPtw.v` | Proves the full `sail_run` of `Sail.pte_is_invalid` under `with_registers reject_effects` for the Sv39 profile, and classifies PTW step outcomes and next-table PPNs against `Sv39.sv39_ptw`. |
| `Sv39EquivPteRead.v` | Runs the raw Sail `Load PageTableEntry` RAM effect at width 8, returns the same little-endian value as one `BusLoad W8 RPTW`, and leaves RAM unchanged. This does not yet include the PMA/PMP/MMIO checks, address construction, or a page-table walk. |
| `PmpEquiv.v` | Actual generated `pmpCheck` matches the handwritten all-OFF table decision for arbitrary width and ordinary privilege/access kind: M-mode bypasses; S/U deny with the corresponding access fault. The theorem relates separately all-OFF tables, not yet active entries. |
| `PmpEquivTor.v` | Relates a non-empty unlocked TOR entry at index 0 and OFF neighbors to Sail's table state. The handwritten decision agrees with the actual Sail range/overlap and permission functions over arbitrary addresses and widths. The generated full-table Sail run with this active entry is separate. |
| `PmpEquivTorRun.v`, `PmpEquivTorDeny.v` | Runs the actual generated PMP loop for the one-active-entry TOR profile: whole-fit permitted access succeeds, partial overlap faults, and whole-fit S/U access with false permission bits faults. The no-match suffix and M-mode unlocked bypass are separate. |
| `PmpEquivTorComplete.v`, `PmpEquivTorIndexed.v` | Full `pmpCheck` run and iff equivalence with `pmp_check` for entry 0 TOR (including no-match and M unlocked bypass), and for entry 0 OFF (non-zero `pmpaddr0`) + entry 1 TOR. |
| `ExecEquiv_Upper.v`, `ExecEquiv_Branch.v` | Symbolic LUI/AUIPC bodies and all six base branch predicates. Taken branches are proved through `jump_to` and PC commit for 4-byte-aligned targets; the not-taken path preserves the pre-installed fall-through PC. Two-byte target alignment with the `Ext_Zca` check and trap paths are not covered. |
| `JumpAlignment.v`, `HalfwordJumpComposition*.v`, `HalfwordBranchComposition.v` | With `misa.C` set in this Sail export, the actual `currentlyEnabled Ext_Zca` read is state-preserving and `jump_to` succeeds on every halfword-aligned target. The full JAL, JALR, and six conditional branch macros use this path and derive target alignment from the encoded displacement plus aligned PC or from the JALR target mask. A branch that falls through needs no `misa.C` assumption. The instruction fetch still requires a 4-byte-aligned PC; the disabled-C trap path is separate. |
| `Bitfield.v`, `DecodeEquiv_OpImm.v`, `DecodeEquiv_Op.v` | Reusable concatenation/slice lemmas. Both decoders agree symbolically for the six ITYPE and ten RTYPE operations, and Sail's forward encoder gives the same word. ORI can overlap Zicbop, and ADD can overlap NTL. Matching hint encodings are shown to decode safely and fall through with those extensions disabled. |
| `ClockBridge.v` | Symbolic interpretation of the generated retirement gate, its pre-execution latch write, and complete `tick_clock`, including unconditional `mtime + 1`. The factored active-hart counter epilogue plus clock preserves PC and GPRs. The CSR counter corollary assumes the pre-write IR / explicit-write suppression latch relation and disabled privilege filtering, then proves agreement with `retire_csr_to` on both counters. It does not derive the latch relation from an arbitrary CSR body. |
| `CounterCsrWrite.v` | `sail_counter_csr_write_and_account_agrees` uses actual Sail `write_CSR` dispatch and matching handwritten machine-mode `csr_write` for `0x320` and `0xB02`. It verifies pre-write IR sampling, the configured `mcountinhibit` mask, suppression on a `minstret` write, and cycle accounting from post-write CY, for arbitrary values and initially related counters/inhibit. CSR instruction access checks, destination register, and PC effects are outside this theorem. |
| `SailPostlude.v` | `sail_check_active_retirement_exact` verifies the successful-retirement active-state and instruction-count-trigger check for this Sdtrig-disabled export. `sail_postlude_dispatch_exact` executes event dispatch, event-index clearing, and trigger updates with `written_trigger_index = None`; the only register change is clearing `written_event_index`. `sail_counter_dispatch_suffix_agrees` composes that postlude between retirement accounting and the external clock tick. |
| `TryStepSuccess.v` | `sail_try_step_success_from_active` constructs a run of the actual generated `try_step`, including retirement sampling, active-state assertions, PC commit, and event/trigger housekeeping. It takes actual `update_mip` and successful `run_hart_active` runs as premises and returns `false` (not waiting). `sail_macro_retired_boundary_from_active` adds one external clock tick and relates PC, GPRs, `mcycle`, and `minstret` from related execution-body outputs. The Sail handler threads an arbitrary bus state; the boundary corollary restricts the two assumed runs to leave it unchanged. |
| `SailIrqUpdate.v` | Actual `update_mip` runs with unchanged register lookups when MIP and both software sources are clear, the machine timer has not expired, and STCE is off. Actual `dispatchInterrupt` short-circuits on `mie = 0`. Configured `prevent_reentrance` returns `false` without reading state. This is not a general pending-interrupt or delegation proof. |
| `IrqEquivSelect.v` | With M-mode interrupts enabled, a related pending word, and no higher-priority MEI/MSI or delegation in the stated profile, the handwritten selector and actual Sail `dispatchInterrupt` both select the machine timer interrupt. The Sail run preserves state. The proof does not yet derive the pending word from the platform or compare trap entry. |
| `IrqEquivTimer.v`, `IrqEquivTimerDispatch.v`, `IrqEquivTimerProfile.v` | Under the expired CLINT timer profile, the actual Sail timer update and `read_mip` materialize MTI and the actual dispatcher returns a machine timer interrupt. The proof derives the relevant priority bits rather than requiring pending-word equality. The full profile discharges the input read runs, including the actual `misa.S` check, and pairs Sail selection with the related RocqVM timer pin/MTI selection. The full active-step and trap entry remain separate. |
| `IrqEquivActive.v`, `IrqEquivTryStep.v` | A real Sail active step short-circuits to `Step_Pending_Interrupt` before fetching when the timer profile selects MTI, including on the retirement-sampled state used by `try_step`. On the handwritten side a selected MTI at an empty-buffer boundary constructs the macro with no bus transactions. |
| `IrqEquivTrapBoundary.v` | A real run of `trap_handler_inner` now suffices for the machine-interrupt path through `handle_interrupt`, `try_step` and one clock tick with the stated active/trigger premises. The shell commits the handler's destination PC, leaves the handler's `minstret` unchanged, and advances its `mtime` by one. Relating the inner-handler effects to the handwritten trap remains open. |
| `IrqEquivMtiComposition.v` | Combines the related, expired-timer profile with both actual macros and related final PC. `paired_mti_macro_from_inner` takes the inner Sail trap-handler run as a premise; `paired_mti_macro` discharges it via `TrapEquivMtiRun` and proves post-trap `mcause`, `mtval`, `cur_privilege`, `mstatus.MPIE/MIE/MPP`, and `mepc` (when `legalize_epc` is a no-op). |
| `TrapEquivEntry.v` | Agrees on machine trap vector and `mcause` for MTI and illegal instruction, including direct/vectored `mtvec`, actual Sail `mtvec` reading, and symbolic agreement on EPC legalization. The full Sail trap-entry register writes and counter schedule are separate. |
| `TrapEquivRegisters.v` | Checks the extracted machine MTI register-write fragment and the actual generated `track_trap` run. It does not derive a run of the whole trap handler or match the final CSR values. |
| `TrapEquivProjection.v` | Projects `mcause`, `mstatus` (`MPIE`/`MIE`/`MPP`), `mepc`, `mtval`, and `cur_privilege` from the MTI write fragment and relates them to `take_trap` (noting Sail writes `mepc = pc` and `MPV`/`GVA`, while RocqVM writes `legalize_epc pc` and does not write `MPV`/`GVA`). |
| `TrapEquivMtiRun.v` | Proves the full `sail_run` of `Sail.trap_handler_inner ST.Machine (ST.Interrupt ST.I_M_Timer) pc` under `with_registers reject_effects`, equates its post-state to `trap_machine_post_state`, and derives the `TrapEquivProjection` and frame lemmas. |
| `PrivEquiv_MretSret.v` | Matches the successful Sail `MRET`/`SRET` execution bodies with `exec_mret`/`exec_sret` and preserves `R_hart` after installing the Sail `nextPC` as PC. Requires aligned EPC and consistent SD, plus the stated privilege/extension and MPP/MPV or TSR conditions. Separate lemmas verify selected illegal Sail outcomes; fetch-to-tick and paired trap paths are not covered. |
| `WfiEquiv.v`, `WfiEquivWake.v` | Checked WFI entry and wake primitives and wake-gate correspondence given a related pending read. Sail leaves PC on WFI during wait and commits on wake; the handwritten model advances at entry. For S-mode `TW=1`, Sail's forced exit checks TW, while the handwritten model faults immediately. A phase-aware PC bridge reaches agreement at the post-wake commit; a unified counter/trap schedule is still open. |
| `MachineRegisterEquiv.v` | Defines a typed privilege and machine CSR slice for trap/interrupt composition, preserved by quiescent IRQ update, retirement sampling, and installing Sail `nextPC`. It relates runtime `misa.C` and `mstatus.MIE/TW` to RocqVM bits. Synthesized pending values are deliberately not identified with a raw stored CSR; this is not full `R_hart`. |
| `HartStateEquiv.v` | Defines full `R_hart` combining `R_pc`, `R_xregs`, `R_privilege`, `R_machine_csrs`, `R_counters`, `R_counter_inhibit`, supervisor CSRs, remaining machine CSRs, `R_fregs`/`R_fcsr`, all 16 PMP entries, WFI `R_wait`, and clean boundary invariants, with projection lemmas. |
| `FloatEquiv_Freg.v`, `FloatEquiv_Dirty.v`, `FloatEquiv_Rel.v`, `FloatEquiv_Op.v`, `FloatEquiv_Unary.v`, `FloatEquiv_MinMax.v` | Proves instruction-body equivalence for RV64F/D binary arithmetic (`FADD`/`FSUB`/`FMUL`/`FDIV`), square-root (`FSQRT.S`/`FSQRT.D`), and `FMIN`/`FMAX` (`S`/`D`, with explicit `Heval` premise where `Sail.fle_{S,D}` vs `riscv_f{32,64}Lt_quiet` differ) between `Sail.execute` and `Hart.v` with `SailFloatOps`, including `dirty_fd_context`, `accrue_fflags`, and the `fflags` bit-slice equivalence `R_fcsr_accrue_bridge_holds`. |
| `CsrEquiv_PlainRw.v` | Proves `read_CSR`, `write_CSR`, and factored `doCSR` (`CSRRW`/`CSRRS`/`CSRRC`) for `mscratch` (`0x340`) in machine mode under `with_registers reject_effects`, preserving `R_machine_extra_csrs` and `R_xregs`. |
| `CsrEquiv_SupervisorRw.v`, `CsrEquiv_StvalWrite.v` | Proves machine-mode Sail read/write and `doCSR` runs for `sscratch` (`0x140`) and `stval` (`0x143`), including `CSRRW`/`CSRRS`/`CSRRC` and the `Ext_S` access check (derived from `misa.S`). Proves RocqVM read and write agreement for both, and paired `stval` `CSRRW` with related supervisor CSRs and GPRs. The other paired `doCSR` cases, `sepc`, and `scause` remain open. |
| `FloatEquiv_Sgnj.v` | Proves the actual `FSGNJ`/`FSGNJN`/`FSGNJX` Sail bodies for `S` and `D` in non-virtual privilege. The result agrees with `eval_fp_arith_instr`, including single-precision NaN unboxing and result boxing, and relates the resulting FPRs and unchanged `fcsr`. This is not a fetch-to-tick result. |
| `FloatEquiv_Fma.v` | Proves the actual Sail bodies for `FMADD`, `FMSUB`, `FNMSUB` and `FNMADD` (`S`/`D`) in non-virtual privilege, given successful, matching rounding-mode selection. Includes sign negation, `SailFloatOps` evaluator agreement, NaN boxing for `S`, destination FPR, and accrued `fflags`/`fcsr`. Does not discharge rounding-mode selection, decode, or the macro-step. |
| `MulEquiv_DecodeFull.v`, `MulEquiv_FullComposition.v` | Proves symbolic `Sail.ext_decode` and `decode32` for all 13 RV64M instructions (`MUL`/`MULH`/`MULHSU`/`MULHU`/`DIV`/`DIVU`/`REM`/`REMU`/`MULW`/`DIVW`/`DIVUW`/`REMW`/`REMUW`) for arbitrary `rs1`, `rs2`, `rd` and `misa.M = 1`, and composes `mul_bare_quiescent_macro_full`, `mulw_bare_quiescent_macro_full`, `mul_bare_step`, and `mulw_bare_step` from `R_bare_boundary`. |
| `StepEquiv.v` | Defines `R_bare_core`, `R_bare_boundary`, and `R_bare_mti_boundary` on top of `R_hart`, bridging to `opimm`/`op`/`opw`/`shiftimm`/`shiftimm32`/`addiw`/`upper`/`branch`/`jal`/`jalr`/`load`/`store`/`mti` (`*_bare_step`). |
| `StepEquiv_AluState.v` | Exposes a canonical final Sail state for successful aligned Bare base-ALU macros (including ITYPE), under the quiescent fetch/decode profile. The run of actual `try_step` plus tick reaches this state, every successful run with the same handler has the same endpoint, and the endpoint frames all registers outside the listed writes. |
| `StepEquiv_RHartPres.v`, `StepEquiv_OpImmRHart.v` | The reusable base-ALU frame turns PC/GPR/counter agreement at the canonical Sail endpoint into full `R_hart` preservation. `base_alu_bare_step_R_hart` takes matching decoders; `opimm_bare_step_R_hart` discharges both decode premises for all six ITYPE forms. Under the existing quiescent aligned Bare profile they pair the actual macros with valid projected RAM reads, unchanged RAM and Sail `mtime + 1`. The general bisimulation is not covered. |
| `StepEquiv_RegALURHart.v` | Discharges both decoders and proves the same full `R_hart` macro result for RTYPE, RTYPEW, SHIFTIOP, SHIFTIWOP, and ADDIW in the existing quiescent aligned Bare profile. |
| `MulEquiv_DivComposition.v` | `div_bare_step` and `divw_bare_step` pair actual fetch, decode, execution, retirement and clock tick for all eight RV64M division/remainder encodings from `R_bare_boundary` under the stated Bare fetch/IRQ profile and `misa.M = 1`. They validate the projected RAM reads and show agreement on PC, GPRs, counters and unchanged RAM, with Sail `mtime + 1`; full `R_hart` preservation is not claimed. |
| `SailFetchBridge.v` | Actual `fetch_bytes` at the aligned executable RAM fixture address succeeds for arbitrary RAM, returns the Sail-assembled word, emits a single validated width-4 fetch, and leaves state and RAM unchanged. This physical-read theorem alone does not establish the control, translation, or width/classification gates in `Sail.fetch`. |
| `OpImmComposition.v` | `opimm_after_fetch_agrees` proves the fall-through PC and retirement latch from an initial PC/GPR/counter/inhibit relation with both privilege filters clear. `opimm_bare_ram_after_fetch_agrees` constructs the handwritten fetch and bus witnesses from a Bare RAM image. `opimm_with_framed_fetch_agrees` inserts a supplied Sail fetch run with unchanged registers and RAM, and validates the whole projected Sail RAM read trace. Separately, `opimm_word_dispatch_suffix_agrees` composes actual Sail event dispatch and the disabled-trigger update with decoded execution and counter accounting. These factored ITYPE programs are not themselves a proof of `run_hart_active`. |
| `ActiveOpImm.v` | `base_alu_macro_from_matching_fetch` works for the proved decoded base ALU family on the actual active-step and `try_step` dispatcher, given matching fetched/decoded instructions, no-interrupt/reentrance runs, and the explicit state premises. `base_alu_bare_quiescent_macro` discharges the interrupt runs and constructs the Hart fetch from the RAM image. `opimm_bare_quiescent_macro` supplies the two ITYPE decoders. Callers still supply the Sail fetch. `R_opimm_initial` is a partial relation, not the general `R_hart`. |
 | `ActiveOpImmWitness.v` | `addi_actual_macro_agrees` checks the initial architectural relation and quiescent inputs on an explicit fixture. The witness evaluates the actual fetch's word, width, and no-register-write projection rather than the whole macro. The symbolic quiescent macro theorem gives matching `PC = 0x80000004`, `mcycle = minstret = 1`, `x12 = 0xffffffffffffffff`, unchanged RAM, and Sail `mtime = 1`. Both projected RAM traces are legal; their fetch transaction widths are not equated. `addi_actual_sail_observation` makes the result apply to every Sail run with this fixed handler, not just the constructed witness. |
| `ActiveOpImm.v`, `RegALUComposition.v`, `RegALUWComposition.v`, `ShiftImmComposition.v` | The `opimm`, `op`, `opw`, `shiftimm`, `shiftimm32`, and `addiw` full macros discharge the matching decode and fetch premises of `base_alu_bare_quiescent_macro_full` for ITYPE, RTYPE, RTYPEW, SHIFTIOP, SHIFTIWOP, and ADDIW, respectively. |
| `UpperBranchComposition.v`, `JumpComposition.v` | The `upper` and `branch` full macros cover LUI, AUIPC, and the six base branch predicates; `jump_bare_quiescent_macro_full_jal` and `_jalr` cover JAL and JALR. Branches and jumps require the stated target-alignment premise. |
| `CsrComposition.v`, `CsrExecCore.v` | Handwritten CSR register/immediate decode and retirement, plus an axiom-free Sail decode certificate for `csrrwi x0, mcountinhibit, 4` (`0x32025073`). The shared `sail_csr_macro_from_execution` composes real Sail `run_hart_active`, `try_step`, and a clock tick for both forms given the relevant decode/execution and body/boundary premises. General Sail CSR decode and `doCSR` correspondence remain open. |
| `CsrBodyMcountinhibit.v` | For machine-mode CSRRW/CSRRWI with `rd = x0` and CSR `0x320`, proves the actual Sail `doCSR` body and its `execute` wrappers. This covers the access check and write-only path, matches the handwritten `csr_write` on counters and inhibit bits, and preserves GPRs, PC, and the sampled retirement latch. It is an instruction-body result, not a fetch-to-tick theorem; the body proof depends on Sail's existing `get_16_random_bits` axiom. |
| `CsrDecodeMcountinhibit.v`, `CsrMacroMcountinhibit.v` | A certified finite check proves Sail decoding for all 32 immediates of `csrrwi x0, mcountinhibit, imm`, without axioms. The Bare quiescent macro derives both fetches and decodes, interrupt runs, and retirement sampling, then composes RocqVM `Step_CSR` with Sail `try_step` plus tick. It validates the projected Sail RAM reads and relates PC, GPRs, counters, unchanged RAM, and Sail `mtime + 1`. The result applies to all immediates and all initial states satisfying the profile. |
| `CsrRegMcountinhibit.v` | The analogous Bare machine-mode `csrrw x0, mcountinhibit, rs1` macro, with symbolic source register and value. The finite decode check covers all 32 choices of `rs1`; the macro derives both fetches and decodes and proves the architectural observations and legal projected Sail RAM reads. |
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
