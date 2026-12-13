> **Historical snapshot at 8c32c5a.** For current commands, scope and work items, see the [contributor guide](../../CONTRIBUTING.md) and [proof status](../dev/sail-equivalence-status.md). Old session assignments and paths are inactive.

# Sail equivalence: checked results and next proof obligations

> **Multi-agent coordination & live work queue:** See [`sail-equivalence-handoff.md`](sail-equivalence-handoff.md) for file-locking rules, proven tactic patterns, and the `READY`/`CLAIMED` task board.

For current theorem entry points and scope, see the [handoff index](sail-equivalence-handoff.md). Build membership is in [the proof roster](../../_CoqProject.proofs).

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

`InitHartEquiv.v` constructs a configured Sail register state satisfying
full `R_hart` and the quiescent `R_bare_boundary` for `init_hart_state`, with
arbitrary entry PC, DTB address, hart ID, and Sail PMA regions.

`InitBootArgsEquiv.v` proves the generated `Sail.init_boot_requirements`
run writes the hart ID to `a0` and `0x1000` to `a1`, preserving every other
GPR. With a matching `mhartid` and the other GPRs initially zero, the
result satisfies `R_xregs` against `init_hart_state` exactly when its DTB
address equals `0x1000`. Any related result of this Sail run requires that
DTB address.

`CsrEquiv_DecodeMscratch.v` pairs the actual decoders for all 192 checked
`mscratch` (`0x340`) encodings. The certificate covers all six register and
immediate forms, all 32 values of the source field, and destinations `x0`
and `x1`.

`RvcEquiv_WordOps.v` supplies symbolic decoding and Sail execution lowering
for `C.ADDIW`, `C.SUBW`, and `C.ADDW`. The certificates meet the instruction
premise of both existing Bare compressed ALU macros for PC modulo 4 equal
to 0 or 2. `Print Assumptions` reports existing Sail externs through
the generated `Sail.execute` dispatcher in both RVC certificates. The
initialization, boot-argument, and paired CSR decode theorems are closed
under the global context.

`InitHartEquiv_Translation.v` establishes an empty related S-stage TLB
at the same configured boot state as `R_hart`. It also builds the Bare
fetch profile from the boot boundary and explicit PMA and address premises.
`RvcEquiv_WordMacro.v` instantiates both Bare fetch-to-tick macros for
`C.ADDIW`, `C.SUBW`, and `C.ADDW`.

On baseline `698ba9a`, `WfiEquiv_MacroMismatch.v` checked a concrete
executable-RAM counterexample under `sail_rva20s64_platform`,
`SailFloatOps`, and an initially clean related boot boundary. WFI advanced
the RocqVM PC to `0x80000004`, while the Sail macro waited at `0x80000000`
for either `exit_wait` argument and any tick policy. The proof excluded
matching macros in both directions. Its inputs and observations are
recorded in the plan.

The repaired `Hart.v` and `Runner.v` park at WFI without retiring it,
count waiting cycles, and commit PC + 4 and retirement on successful wake.
An enabled interrupt takes priority over forced exit while waiting. The
forced exit checks TW at exit, and ordinary interrupt arbitration runs
once the hart returns to active. Runner reduction checks cover entry with
PC unchanged and `minstret = 0`, idle waiting, and a forced machine-mode
exit to `0x80000004` with `minstret = 1`. Separate Runner checks cover an
enabled timer interrupt retiring WFI before interrupt dispatch, and the
supervisor TW trap on forced exit.

`WfiEquiv_EntryMacro.v` pairs WFI entry and a clock tick with full `R_hart`
preservation given matching actual fetch and Sail active-body runs plus
the stated pre-wait relation and clock filter. `fetch_wfi_length_four`
justifies the four-byte PC advance at wake. The repaired MTI composition
includes the active-hart guard.

`WfiEquiv_MacroAgreement.v` checks actual RocqVM and Sail RAM-backed entry
macros on the same instruction image. Both wait with PC `0x80000000`,
`mcycle = 1`, `minstret = 0`, and the same RAM after the scheduled tick.
The checked Sail entry supports either `exit_wait` argument. The full
213-file serial rebuild passed on 2026-12-05.

`WfiEquiv_IdleSail.v` pairs an idle WFI round with the generated Sail
`run_hart_waiting`, the actual `try_step`, and a clock tick. The proof
assumes the matched IRQ inputs, a false generated wake gate, and the
explicit clock filter. It preserves full `R_hart` and platform state.
The idle module passed its targeted Rocq check after the serial rebuild.

`BoundarySafetyTransfer.v` proves the finite-schedule safety consequence
conditional on a relation-preserving one-step simulation with a preserved
invariant. It returns a matching Hart schedule, safety at every recorded
Sail boundary, and the final state relation.

For S-stage Sv39, the two translation entry points agree on successful
canonical TLB misses, noncanonical addresses, and the covered canonical
TLB-miss faults. The generalized miss theorems use recursive checked-read
evidence for ordinary U/S fetch, load or store. The hashed Sail slot can
be empty or contain an entry that fails the full S-stage match. Successful misses compare the physical address and the complete read
trace, and expose the matching RocqVM insertion and exact Sail TLB slot write.
The fault results compare exception codes, virtual addresses, and the full
read trace for invalid PTEs, nonleaf faults, misaligned superpages, denied PTE
reads, leaf permission faults, and Svade A/D faults. A readable TOR entry 0
and ordinary RAM PMA derive successful PTE read evidence under the stated
RAM and MMIO range conditions. `Print Assumptions` reports the existing
Sail `plat_term_write` extern for the composed translation theorems.

`sv39_translate_cached_success_agrees` pairs a permitted hit for a related
entry at the computed Sail slot. Both sides return the same physical address
and no PTE reads, with no TLB update. The related entries have the same
effective G bit. `R_sv39_tlb_walk_fill` preserves the relation from
occupied S-stage Sail slots to the RocqVM sets for all three page sizes,
allowing the set to retain entries evicted by Sail. Under the same S-stage
profile, `sv39_translate_cached_fault_agrees` pairs denied ordinary permissions
and Svade A/D faults, comparing the exception code and virtual address without
PTE reads. The RocqVM relation can also admit a separate walk derivation. At
canonical addresses with translation active, its page faults with an empty
PTE trace require a matching denied cached entry.

A successful walk sets the cached effective G to the disjunction of the G
bits in the complete PTE read trace. The RocqVM Runner propagates the same
bit while descending and preserves the raw leaf PTE. Reset establishes
`R_sv39_tlb_well_formed`, and successful canonical misses preserve it through
the actual TLB fill. The relation equates effective G, so an inherited G
allows a shared cached hit across ASIDs.

The generated S-stage TLB flush computes each slot without PTE reads.
All-address and canonical address-selective invalidation preserve the
occupied-slot relation for wildcard and specified ASIDs. The address
comparison handles 4 KiB, 2 MiB and 1 GiB pages. The shared-hit wrapper
derives a RocqVM witness from Sail's actual lookup. An allowed miss followed
immediately by the same query returns the same physical address on both
sides, with all PTE reads in the first translation.

For aligned W8 PTE reads, `R_pte_pma_regions` relates ordered, nonwrapping
PMA tables, including overlapping regions, and compares the effective PTE
read permission of the first matching region. The related PMP table profile
covers all 16 entries in any mixture of OFF, TOR, NA4 and NAPOT, including
overlapping entries, with the architectural 54-bit address bound for NAPOT.
It preserves the first-match decision, including denial on a partial match.
The protected RAM read theorem supplies the recursive walk's successful PTE
certificate. `sv39_translate_protection_fault_agrees` pairs PMP or PMA denial
at any visited level on a canonical miss. It preserves prior successful PTE
transactions and emits no PTE transaction for the denied address.

An aborted Sail RAM read takes the generated terminal `exit` branch.
`sv39_ptw_bus_fault_requires_new_observation` proves that RocqVM's authorized
PTE bus-fault transaction has no counterpart in the current Sail PTE
projection. The existing relation retains the attempted transaction as
`BusFault`, while the generated RAM abort yields no guest translation result.
The failure-prefix projection records the attempted W8 transaction in that
terminal case. Sail can propagate a guest error through the MMIO branch after
protection passes. The CLINT hole demonstrates the underlying device error;
its default PMA disallows PTE access. Under the checked protection profile,
an injected RAM abort at any Sv39 walk depth propagates through the real
Sail `read_pte`, `pt_walk`, and `translateAddr`. The two sides agree on
the completed nonleaf PTE reads in order and the final failed W8 attempt.
Earlier reads must pass protection and be outside the injection predicate.
Sail terminates with `exit` while RocqVM returns the guest access fault.
A full comparison of bus failures needs an explicit observation for
terminal outcomes or common guest-fault semantics.

`sv39_clint_hole_translation_disagrees` isolates a device-level
difference all the way through translation. For the CLINT hole at
`0x02000008`, standard QEMU virt PMA denies PTE reads. Under related
protection settings that allow the read, RocqVM routes it to CLINT and
interprets the returned zero as an invalid PTE, producing a page fault.
Sail's CLINT returns an access fault, which Sail reports for the original
virtual address. The concrete RocqVM router cannot return `BusFault` for
this request.

`sv39_sfence_vma_step_agrees` connects the generated Sail instruction
body to the RocqVM SFENCE.VMA step for all four VA and ASID selector
combinations. It preserves the well-formed TLB relation and relates the
hart states at the explicit PC advance. The successful profile uses
canonical specified VAs. The exact effective-G relation covers a
specified ASID. In User mode or Supervisor
mode with TVM set, the Sail body returns illegal instruction with unchanged
registers and RocqVM takes the illegal-instruction trap. This comparison
ends at the Sail instruction-body boundary.
`sv39_sfence_vma_all_then_translate_twice` covers the x0/x0 form followed
by two identical canonical queries. Full invalidation establishes an
empty related S-stage TLB without a pre-flush TLB invariant. The first
query uses the checked successful walk and refills the TLB. The second
returns the same physical address without a PTE read.

All 14 additional RVC integer forms have decode-through-tick Bare RAM
macros for PC modulo 4 equal to 0 and 2 under the quiescent machine-mode
profile. The encoding lemmas discharge both decoders and the actual
Sail `ExecuteAs` result, including `UTYPE` for `C.LUI`. The two macro
corollaries compare PC, GPRs, retirement counters, unchanged RAM and the
Sail `mtime` increment. The dispatcher-level statements inherit externs
from the generated Sail model, visible in `Print Assumptions`.

The concrete WFI fixture also excludes exact `R_hart` when the external
Sail tick is skipped. The schedule proofs carry an admissibility premise
at every boundary. The shared clock condition requests one Sail tick per
macro and relates RocqVM's sampled `mtime` input to the Sail pre-state.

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
  RvcEquiv_AluMacro Sv39EquivCheckedPte Sv39EquivCanonical Sv39EquivAdFault
  Sv39EquivTranslateFault Sv39EquivTlbFill Sv39EquivTranslateReturn Sv39EquivTranslateSuccess
  Sv39EquivTlbHitBody Sv39EquivTlbHit Sv39EquivTranslateHit Sv39EquivTlbMiss
  Sv39EquivVmHitFault Sv39EquivTlbHitFault
  Sv39EquivPmpScan Sv39EquivPtePmp Sv39EquivPtePma Sv39EquivProtectedPte Sv39EquivProtection
  Sv39EquivPteBusFault Sv39EquivClintMismatch Sv39EquivTlbInvariant Sv39EquivTlbFlush
  Sv39EquivTlbFlushTag Sv39EquivTlbFlushVa Sv39EquivTlbQuery
  Sv39EquivCheckedPteAbort Sv39EquivPtwAbort Sv39EquivAbortTrace
  Sv39EquivNonleafAbort Sv39EquivDeepAbort Sv39EquivRootAbort
  Sv39EquivSfenceHandler Sv39EquivSfenceExec Sv39EquivSfence.
Print Assumptions sv39_injected_abort_walk_trace_shape.
Print Assumptions sv39_translate_injected_abort_walk_agrees.
Print Assumptions sail_sv39_flush_sfence_handler_run.
Print Assumptions sv39_sfence_vma_step_agrees.
Print Assumptions sv39_sfence_filter_preserves_tlb.
Print Assumptions sv39_sfence_vma_denied_step_agrees.
Print Assumptions sv39_sfence_vma_all_then_translate_twice.
Print Assumptions qemu_virt_clint_hole_pte_no_busfault.
Print Assumptions sv39_clint_hole_pma_denies.
Print Assumptions sv39_clint_hole_translation_disagrees.
Print Assumptions sail_sv39_flush_va_matches.
Print Assumptions sail_sv39_flush_va_all_asids_agrees.
Print Assumptions sv39_flush_va_preserves_tlb.
Print Assumptions sv39_translate_shared_lookup_hit_agrees.
Print Assumptions sv39_translate_miss_then_repeat_agrees.
Print Assumptions pte_sail_failure_excludes_run.
Print Assumptions sv39_translate_protected_root_abort.
Print Assumptions sv39_success_walk_entry_fields_and_global_agree.
Print Assumptions sv39_translate_canonical_success_preserves_tlb_on_miss.
Print Assumptions sail_sv39_cached_entry_match_agrees.
Print Assumptions sail_sv39_flush_all_establishes.
Print Assumptions sv39_flush_all_va_preserves_tlb.
Print Assumptions sail_pma_check_pte.
Print Assumptions sv39_pmp_matches_from_legal_table.
Print Assumptions sv39_pmp_scan_agrees.
Print Assumptions sv39_pte_pmp_profile_from_csr.
Print Assumptions sv39_pte_pmp_agrees.
Print Assumptions sv39_paired_pte_read_protected.
Print Assumptions sv39_translate_protection_fault_agrees.
Print Assumptions sail_pte_ram_abort_has_no_run.
Print Assumptions sv39_ptw_bus_fault_requires_new_observation.
Print Assumptions sv39_translate_bus_fault_requires_new_observation.
Print Assumptions sail_read_pte_mmio_error.
Print Assumptions sail_sv39_tlb_misses_agrees.
Print Assumptions sail_sv39_related_tlb_misses_from_no_match.
Print Assumptions sv39_translate_canonical_success_agrees_on_miss.
Print Assumptions sv39_translate_canonical_fault_agrees_on_miss.
Print Assumptions sv39_translate_cached_page_fault_iff.
Print Assumptions sv39_translate_cached_fault_agrees.
Print Assumptions sail_sv39_tlb_fill_slots.
Print Assumptions R_sv39_tlb_walk_fill.
Print Assumptions sv39_translate_canonical_success_agrees.
Print Assumptions sv39_translate_cached_success_agrees.
Print Assumptions sail_sv39_validate_address.
Print Assumptions sv39_paired_pte_read_ram_profile.
Print Assumptions sv39_ad_fault_tlb_miss_agrees.
Print Assumptions sv39_translate_noncanonical_from_registers.
Print Assumptions sv39_translate_canonical_fault_agrees.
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
Print Assumptions step_wfi_enters_wait.
Print Assumptions step_waiting_wfi_forced_tw_trap.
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
| `Sv39EquivWalkRun.v`, `Sv39EquivCheckedPte.v` | Derives the actual W8 Sail checked read and a matching RocqVM PTE read at each level under the readable TOR entry 0 and ordinary RAM PMA profile. The exact Sail trace projects to a singleton `BusLoad W8 RPTW`. |
| `Sv39EquivWalkBody.v`, `Sv39EquivAdFault.v` | Relates recursive S-stage walks through clean nonleaves. A leaf missing A or required D can complete Sail `pt_walk` and then return `PTW_PTE_Needs_Update` from Sail's Svade miss path, while RocqVM faults in the walk. The two sides agree on the projected trace. |
| `Sv39EquivCanonical.v`, `Sv39TranslateWrapper.v`, `Sv39EquivTranslateFault.v` | Relates the canonical predicate to Sail's sign-extension check and derives the VPN slice. The fault theorems pair actual Sail `translateAddr` with RocqVM `translate_addr` and compare the fault code, virtual address and PTE reads under the stated S-stage conditions. |
| `Sv39EquivTlbFill.v`, `Sv39EquivTranslateReturn.v`, `Sv39EquivTranslateSuccess.v` | Runs the actual TLB fill and pairs a successful canonical miss from checked walk through `translateAddr`. Compares the physical address and PTE reads, derives the exact Sail slot write and RocqVM set insertion, and frames the other slots and registers. |
| `Sv39EquivTlbHit.v`, `Sv39EquivTlbHitBody.v`, `Sv39EquivTranslateHit.v` | Compares tags and addresses for 4 KiB, 2 MiB and 1 GiB entries. Pairs permitted hits in the selected slot with no PTE reads and proves that a walk fill preserves the correspondence from occupied S-stage Sail slots to entries in RocqVM's abstract TLB. |
| `Sv39EquivTlbMiss.v`, `Sv39EquivTranslateFault.v`, `Sv39EquivTranslateSuccess.v` | Relate a failed selected-slot match to a Sail lookup miss and compose the miss through canonical success and fault translation, including occupied slots. |
| `Sv39EquivVmHitFault.v`, `Sv39EquivTlbHitFault.v` | Factor the RocqVM permission check into access and A/D checks, characterize empty-trace cached page faults, and pair the two denied Sail hit paths with RocqVM through both translation entry points. |
| `Sv39EquivTlbInvariant.v` | Establishes the valid-leaf slot relation at reset, preserves it on successful canonical fills, and proves selected-slot matching using exact effective G. |
| `Sv39EquivTlbFlush.v` | Computes each slot through the actual Sail S-stage flush, relates all-address flushes, and retains a shared witness through ASID-specific invalidation. |
| `Sv39EquivTlbFlushTag.v`, `Sv39EquivTlbFlushVa.v` | Relate address-selective invalidation for canonical VAs, and preserve the occupied-slot relation for wildcard and specified ASIDs. |
| `TlbBoundaryPolicy.v` | Relates exact S-stage occupancy, pairs selected hits and misses, proves fill and SFENCE preservation and relaxed-set realization, and checks the concrete VPN 0/64 collision. |
| `Sv39EquivTlbQuery.v` | Derive the paired cached result from the actual selected Sail slot, and compose a successful fill with an immediate repeated translation. |
| `Sv39EquivCheckedPteAbort.v`, `Sv39EquivPtwAbort.v`, `Sv39EquivRootAbort.v` | Inject a failed PTE RAM response after successful protection checks, preserve the attempted transaction in the failure prefix through translation, and compare it with the RocqVM guest access fault. |
| `Sv39EquivPtePma.v`, `Sv39EquivPtePmp.v`, `Sv39EquivProtectedPte.v`, `Sv39EquivProtection.v` | Compare the installed protection checks at aligned PTE addresses and compose a protection denial through canonical translation, including prior successful PTE reads. |
| `Sv39EquivPmpScan.v` | Relates all sixteen PMP entries and proves the S-mode W8 PTE scan from exact per-entry OFF/TOR/NA4/NAPOT matching. The 54-bit NAPOT bound makes Sail's XOR-with-successor mask agree with RocqVM's trailing-ones length. |
| `Sv39EquivPteBusFault.v` | Relate an accepted PTE RAM abort to the Sail exit and prove that the existing completed-run projection cannot emit a failed PTE transaction. |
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
| `TryStepIllegal.v` | Pairs the generated non-retiring illegal-instruction postlude for either active or waiting dispatch with an explicit run of its guest exception handler. |
| `WfiEquiv_BareMacro.v` | Composes the actual RAM word, both fetch paths, generated WFI entry, and clock accounting for a quiescent aligned Bare Machine boundary. Preserves full `R_hart` and establishes the saved WFI invariant. |
| `WfiBoundary.v`, `WfiEquiv_ActiveBody.v` | Checks the saved WFI word and fallthrough invariant at entry and across wait ticks, and verifies the generated 32-bit active WFI dispatch from a matching fetch. |
| `MisaPreservation.v`, `InitHartEquiv_Translation.v` | Proves handwritten MISA invariance and establishes boot correspondence for empty cache and exact TLB slots, initialized CLINT and active WFI state. |
| `WfiEquiv_WakeMacro.v` | Pairs successful wake and retirement through the actual waiting dispatcher, PC commit and one tick. Preserves full `R_hart` from corresponding IRQ update and pending read, with the fallthrough and retirement latch supplied by the related boundary. |
| `IrqEquivMtiFullState.v` | Preserves full `R_hart` through the actual MTI trap write fragment, PC commit and clock tick under the stated machine-state invariants. |
| `FaultTlbFixture.v` | Runs a cross-page instruction fetch in Runner. The second halfword faults with cause 12 and preserves the successful first translation. |
| `SigEquiv.v`, `SigVersionFixture.v` | Pair the Sail signal-generator version and platform offsets with the selected board. Cover the actual version-load macro, the guest-offset fault, set/clear writes and rejection of reserved bits. The version store preserves state while the MMIO router reads the hart ID. |
| `STCEStickyTransition.v` | Checks the generated timer update, CSR transition and next pending read. Runner executes the matching CSR instruction and retains the sampled STIP after STCE is cleared. |
| `SailScExecution.v`, `SailLrScRoundFixture.v` | Composes the generated SC register result and reservation clear after a successful memory return, and exposes the error return without the clear. Runs LR.W and two SC.W instructions through both interpreters to check loaded data, store success, unreserved failure and final RAM. |
| `IrqEquivUpdateFull.v`, `IrqEquivGetPendingSet.v`, `IrqEquivSourceMipBridge.v` | Checks generated MIP materialization with SIG, the standard M/S pending groups and six source interrupt bits, including the STCE-controlled timer value. |
| `CsrEquiv_MisaConfigured.v` | Checks MISA legalization and the actual generated CSR write for any 64-bit input at the configured MISA value. |
| `IrqEquivSelect.v` | Proves all six supported interrupt priorities and the machine-before-supervisor group choice under a supported pending-bit invariant. The pure selection result is independent of the actual generated monadic reads. |
| `MtvecInvariant.v` | Proves direct/vectored modes remain supported through CSR writes, each handwritten hart step and paired executions. |
| `LrScEquiv.v` | Checks typed Sail reservation writes, queries and cancellation over a shared state and proves the aligned W4/W8 granule condition. The supplied memory-run theorem composes with the generated LR register result. |
| `CauseLegalizationFull.v` | Proves generated and handwritten cause CSR legalizers agree on every 64-bit value in the configured profile. The exact Machine-mode CSR writes then return and store the legalized source value. |
| `ClintEquiv_TimerW8.v` | Pairs symbolic W8 loads and stores of both hart-zero CLINT timer registers. The writes preserve clock, comparator and MSIP correspondence. |
| `CauseLegalizationFixture.v` | Checks representative source and Sail cause legalizations and proves agreement for every low-six-bit cause, both interrupt flags and both CSR destinations. Privileged ISA 1.12 rejects hardware-error cause 19 in `mcause`. |
| `ClintEquiv_Inputs.v` | Derives the common pre-step `mtime`, MSIP and MTIP inputs from related CLINT states for both board semantics. |
| `ICacheBoundary.v` | Relates cache bytes and halfword hits to RAM and proves byte-coherence preservation for every successful compressed or base fetch in the stated Bare RAM profile. |
| `ClintEquiv_Profile.v` | Shows that the relational router and Runner share the Sail CLINT transaction outcome and verifies W8 MSIP and hole behavior separately for the supported one-hart Sail configuration and default QEMU virt. Also checks the actual Sail W8 MSIP read and write and preservation of the related CLINT state through a clock tick. |
| `WfiEquiv.v`, `WfiEquivWake.v` | WFI entry and waiting primitives, a wake-gate correspondence given a related pending read, and generated Sail pending and forced-exit outcomes. The RocqVM lemmas cover timed stay, pending wake, successful forced exit, and the TW trap. |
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

### Total translation on the Sail board

`ScalarAccessBoardTranslationTotal.v` constructs the source and Sail
runs for Bare translation, Sv39 hits and misses, and translation faults.
Its projection gives the exact source PTE read trace. For the full
2 GiB JSON RAM aperture, `scalar_sail_board_translation_reflects` maps
every generated translation run to the corresponding source translation
and RAM execution. Successful runs preserve the direct-cache relation
and the non-TLB register frame. Faults preserve the original state,
exception cause and virtual address. A reduced source RAM aperture
retains a PMA denial reflection premise.

### Initialized Runner and translated compressed retirement

`RunnerSailEmptyICache.v` proves that any finite number of Runner rounds
on the concrete Sail board from a shared DTB and contiguous RAM image
has a matching silent source execution. Its image theorem requires the
images to fit their configured regions and the RAM range to avoid wrap.
The route, cache, store buffer, interrupt, opcode dispatch, and clock
obligations are discharged inside the proof.

`ScalarAccessBoardRvcIntWrite.v` matches compressed integer operations
that lower to checked base operations, including symbolic C.ADDI. The
proof covers both PC alignments and preserves the related architectural,
direct-cache and device state through the board clock.
`ScalarAccessFetchWordProtection.v` shows that PMP selects the same
entry for an aligned word and its two halves. Fetch from a smaller RAM
aperture retains the necessary footprint constraints.

### Ordinary fetch faults and Bare integer retirement

`ScalarAccessBoardFaultBoundary.v` uses the real Sail exception handler
and matches architectural state after delivering the exception to M or
delegated S. If the underlying instruction fetch gives the matching
source/Sail fault, the theorem supplies the actual board steps, exact
outcome and the full related boundary after the clock. The Bare
protection-fault theorem derives the fetch witness for a word-aligned
PMP denial and for the concrete nonexecutable CLINT base.

`ScalarAccessBoardBareIntWrite.v` realizes checked Bare BaseALU
instructions from the actual board fetch through decode, execute and
clock. It uses the common writeback proof also used for paged and
compressed arithmetic.

### Initialized instructions and CLINT timer LOAD

`ScalarAccessBoardInitialBareInt.v` pairs the actual first ADDI x0,x0,0
from symbolic RAM containing its code word. `ScalarAccessBoardFenceI.v`
constructs the generated FENCE.I barrier and board retirement from a
matching base fetch, with concrete Bare and reset instances. The paired
instruction fence clears the source I-cache and retains the direct TLB.
`ScalarAccessBoardBareMtimeMacro.v` pairs the exact W8 CLINT mtime request
and the actual device tick with a generated LOAD under explicit generated
access premises.

### Board macro for a translated fetch trap

`ScalarAccessBoardTranslationFetchTrap.v` builds the actual generated
fetch failure, M/S exception handler and clock from source translation
and RAM transactions. The high-half path keeps the low-half TLB fill
and the exact high virtual address. The low-half path covers both
aligned PC positions. Both preserve the direct-cache and device
relations at the next boundary. A smaller board RAM aperture retains
the PMA reflection premise.

### Read/write fence and checked timer protection

`ScalarAccessBoardFenceRw.v` pairs the canonical FENCE rw,rw, including
the actual generated barrier and the final board relation.
`ScalarAccessBoardBareMtimeReadable.v` derives the generated readable
MMIO check and PMP decision for the W8 CLINT mtime address and obtains
the actual checked read from the related timer state.

### Translated protection faults, branches and composed schedules

`ScalarAccessBoardTranslatedFetchProtection.v` derives the actual
generated protection fault after a successful translation, runs the
M/S handler, and preserves the translation's TLB effect in the board
relation. The source PMP denial can use any compatible RAM size, and
the PMA denial uses the full configured aperture.
`ScalarAccessBoardBranch.v` proves exact targets for all six base
branch conditions from matched fetch, with a Bare wrapper.
`ScalarAccessBoardBoundaryComposition.v` allows a waiting result and
projects the actual clocked Sail schedule for any checked board chain.
`ScalarAccessBoardBareMtimeSetup.v` derives the actual mtime address
setup, disabled paging query, and aligned single-fragment geometry.

### Relaxed Sail board schedules and reachable MISA

`DirectRelaxedBoard.v` lifts direct silent Sail-board execution to
relaxed translation with the same routing and device configuration.
It preserves the exact final board state using silent TLB eviction.
`ScalarAccessBoardRelaxedSchedule.v` combines the lift with the actual
generated Sail schedule and the final board relation.
`BoardMisaPreservation.v` proves that every reachable source hart has
the reset MISA value, and `ScalarAccessReachableJumpAlignment.v` derives
the corresponding enabled Sail C and S flags for related harts.

`ScalarAccessBoardBareMtimeVirtualRead.v` derives the actual generated
virtual read from related board state and source PMP permission.
`ScalarAccessWfiEntryFromRuns.v` gives the labeled source WFI entry,
actual generated waiting macro, and related endpoint from matched
source fetch and generated interrupt update and active-step runs.

`ScalarAccessBoardJal.v` and `ScalarAccessBoardJalr.v` pair the actual
jump-and-link execution and clock, with a matching target PC, exact
link register readback, and the full board relation. Each has a matched
fetch theorem and a Bare instance.

`ScalarAccessBoardMtimeFromFetch.v` pairs the full mtime LOAD from
matched fetch and the stated machine-mode effective access profile.
Its source trace is the RAM fetch prefix followed by the exact CLINT
mtime request. Its output includes the actual Sail retirement, board
clock and full related endpoint. `SailScheduleDeterminism.v` proves
uniqueness of the generated finite schedule for fixed macro inputs.

### Source replay of generated runs, TSO, and CSR writeback

`ScalarAccessBoardReplay.v` replays each boundary of an actual
generated Sail schedule given a matching source macro for each
covered step. The final RAM and device state agrees under direct
or relaxed source translation. `ScalarAccessBoardFenceRw.v`
also covers FENCE.TSO, with the exact generated TSO barrier.
`ScalarAccessMscratchWriteback.v` pairs the generated CSRRW
mscratch body with the full source hart state and preserves its
next-PC latch.

`ScalarAccessBoardBareMtime.v` derives the instruction fetch for the
Bare mtime macro directly from RAM. `ScalarAccessBoardWfiBoundary.v`
packages the full board boundary for the WFI wait-and-clock postlude
from the per-register frames and the related instruction endpoint.

`ScalarAccessBoardICacheEviction.v` adds a silent source I-cache
eviction to a matched macro, preserving the initial board relation
and the exact generated run and clock input.
`ScalarAccessMscratchSourceStep.v` proves the source CSRRW mscratch
step and exact retirement behavior.

### Clocked CSRRW mscratch and reachable return addresses

`ScalarAccessBoardMscratch.v` pairs machine-mode CSRRW mscratch
through generated body, retirement, and board clock. It includes
matched-fetch and Bare variants for the checked rd=x0/x1 decodes.
`BoardEpcAlignment.v` preserves both source exception PC low bits
across system steps. `ScalarAccessReachableEpc.v` combines this
with the reset MISA to derive aligned MRET/SRET targets for reachable
source and related Sail harts.

### Bare WFI entry and Zba register arithmetic

`ScalarAccessBoardWfiEntry.v` derives the actual Bare RAM fetch,
generated entry to waiting, and board tick with the full boundary
relation. `ScalarAccessBoardInitialBareWfi.v` derives the reset
waiting endpoint's counter filter conditions.
`ScalarAccessBoardZba.v` covers the seven register arithmetic
operations from matched fetch and generated decode evidence.
`ScalarAccessZbaDecode.v` proves source decoding for the seven
encodings and actual generated SH1ADD decode for arbitrary registers.
`ScalarAccessCommittedRetirement.v` packages counter accounting for
a nonsequential body whose target PC is already related.
`ScalarAccessReturnBody.v` gives the actual MRET and SRET body runs,
exact target PC, committed hart relation, and register frame.

### Reset and translated WFI, seven Zba decoders

`ScalarAccessBoardResetWfi.v` starts WFI from the real board reset
state given the RAM instruction word. `ScalarAccessBoardWfiFromFetch.v`
handles matched base fetch with its direct-TLB effects.
`ScalarAccessBoardPagedWfi.v` derives the word-aligned translated
fetch and carries the resulting cache relation to the waiting boundary.
The entry proof also relates the saved WFI instruction and fallthrough PC.
`ScalarAccessWfiWakeDecision.v` derives the actual generated wake
query from the source pending mask for both possible outcomes.
`ScalarAccessZbaDecode.v`, `ScalarAccessZbaDecodeAddUw.v`, and
`ScalarAccessZbaDecodeUw.v` prove actual generated decoding for
all seven register operations and arbitrary register operands.

### WFI idle and pending interrupt wake

`ScalarAccessBoardWfiIdle.v` derives the actual no-wake round
from the source pending mask, keeps the saved instruction and
next PC, and advances the board clock. `ScalarAccessBoardWfiWake.v`
pairs the pending interrupt wake and retirement at the saved PC.
Both have the exact labeled source macro with an empty bus trace,
the full final board boundary, and the actual source schedule.

`ScalarAccessBoardZbaEncoded.v` derives the full Bare and Sv39 board
macros for all seven Zba register operations from their encoded RAM
words. The translated version retains its source page-table trace
and the direct TLB effect.

`BoardMstatusSdPreservation.v` proves that reachable source harts
have the correct dirty FS summary in mstatus.SD. It covers both
translation policies and preserves the invariant through device
routing and reservation snooping.

### Reachable xRET CSRs, C.NOP, and floating-point sign injection

`ScalarAccessReachableReturnProfile.v` packages the reachable source
CSR facts used by the MRET and SRET body proofs.
`ScalarAccessBoardCNop.v` builds the actual generated C.NOP body
and clock from matched compressed fetch and source execution.
`ScalarAccessFpSignState.v` verifies actual FSGNJ, FSGNJN and FSGNJX
for both widths, with NaN boxing, FS/SD updates, and exact
source and generated hart retirement.
`ScalarAccessBoardFpSign.v` lifts these six operations to the full
board boundary from matched fetch and an actual generated decode run.
`ScalarAccessBoardReturn.v` pairs actual MRET and SRET through the
return target PC, routed source execution, and complete clocked
board relation.
`ScalarAccessBoardReturnFromSource.v` derives the Bare fetch for both
xRET words from the source RAM. `ScalarAccessBoardPagedSret.v` proves
the corresponding SRET macro from direct Sv39 translation and the
RAM halfwords, with exact source page-table traffic and the updated
TLB.

`ScalarAccessNoIrqDispatch.v` relates the exact generated dispatch
result to the source selector, including the interrupt number and
target privilege in the six-interrupt profile.

### Split returns, cached fetch, and active interrupt rounds

`ScalarAccessBoardSplitSret.v` pairs an SRET word fetched through two
independent physical halfword addresses, including their walk traffic
and final TLB. `ScalarAccessBoardCNopFromEncoded.v` verifies the actual
C.NOP word at both PC positions. `ScalarAccessBoardPagedCNop.v`
specializes the complete round to an aligned Sv39 fetch.
`ScalarAccessBoardCoherentHalfFetch.v`
relates a hit in the coherent source I-cache to the generated RAM read
while retaining the source's translation-only trace.
`ScalarAccessBoardCoherentRvcFetch.v` covers both compressed fetch
alignments. `ScalarAccessBoardCoherentCNop.v` carries the halfword-position
cache hit through the full C.NOP board retirement.
`ScalarAccessBoardInterruptMacro.v` derives the actual sampled dispatch,
short circuit, exact interrupt outcome, and clocked source schedule from
an interrupt-handler and final-boundary certificate.
`ScalarAccessFpSignEncoding.v` verifies the source instruction-word
fields and actual generated F/D/FS checks. Its floating-point opcode
chain still requires a separate generated symbolic decoder proof.
`ScalarAccessBoardSfenceAll.v` gives the actual generated SFENCE.VMA
x0,x0 body and its matched-fetch board retirement. The direct TLB
is empty afterward and the source I-cache is preserved. The board
lemma takes the generated decode run as an input. The decode proof and
Bare/Sv39 RAM wrappers discharge that input for x0,x0, including source
PTE traffic on the translated path. `ScalarAccessBoardSfenceSelected.v`
checks arbitrary address/ASID selectors through the full clocked
boundary given matching generated decode and canonical selected VA.
`ScalarAccessBoardMtimecmpRead.v` checks actual Bare address setup,
translation, PMP/PMA, the generated W8 CLINT compare value, and
exact source route/MMIO projection for mtimecmp[0].
`ScalarAccessMtiHandlerState.v` derives the actual generated machine
interrupt handler, including its next-PC write, and the complete
trap-body hart relation under the machine MTI profile.
`ScalarAccessBoardFullMti.v` composes the actual timer dispatch and
handler, direct or vectored target, exact interrupt outcome with
empty source bus trace, and the complete clocked source/Sail board
boundary. `ScalarAccessBoardLrRead.v` checks the actual generated LR
physical RAM payload and matching routed RData transaction.
`ScalarAccessBoardMachineIrq.v` generalizes the full round to every
supported interrupt selected for machine mode, with an exact
architectural outcome, clock and empty bus trace.
`ScalarAccessBoardSupervisorIrq.v` gives the corresponding actual
delegated round from S or U, with direct or vectored STVEC.
`ScalarAccessBoardPendingInterrupt.v` covers both targets for active
harts and pins down both the labeled direct-source round and the Sail
macro-step under the stated trap and clock profile.
`ScalarAccessFpBinaryState.v` and `ScalarAccessBoardFpBinary.v` check
FADD, FSUB, FMUL and FDIV in single and double precision, including
static and dynamic rounding, accrued flags and the clocked board
boundary given matching fetch and actual generated decode certificates.
`ScalarAccessBoardResetSfenceAll.v` derives the encoded Bare
SFENCE.VMA x0,x0 board round from reset and the stored RAM word.
`ScalarAccessBoardLrPma.v` checks the generated LR protection stage,
and `ScalarAccessBoardLrVirtual.v` checks the aligned one-fragment
virtual read including the reservation action given a translated read.
`ScalarAccessBoardMtimecmpFromFetch.v` checks the source MMIO route
and tick for the single mtimecmp[0] read transaction.
`ScalarAccessBoardWaiting.v` selects the exact idle or wake case for
an already-waiting hart. `ScalarAccessBoardBeforeFetch.v` covers it
alongside the active pending-interrupt case, proves uniqueness on each
side, and preserves the saved WFI state and clocked board relation.
`BoardTrapVectorModes.v` proves that MTVEC and STVEC remain in
supported modes at reachable source board states.
`ScalarAccessBoardLrCheckedRead.v` and
`ScalarAccessBoardLrTranslateRead.v` check the generated aligned
Bare LR.D translated RAM read through the PMA/PMP checks and all
four aq/rl combinations.
`ScalarAccessBoardBeforeFetchRouted.v` transfers the full WFI and
pending-interrupt correspondence to the actual board bus relation.
`ScalarAccessBoardReachableInterrupt.v` derives the MISA.S, MPV,
SD and MTVEC/STVEC premises from source reset reachability.
`ScalarAccessBoardCoherentSplitFetch.v` pairs split base fetches
with independent source hit or RAM-read choices on both halves and
preserves I-cache coherence and the related direct TLB.
`ScalarAccessBoardBitmanip.v` proves clocked board retirement for
Zbb, Zbs and SLLI.UW under matching fetch and generated decoder evidence.
`ScalarAccessBoardMtimecmpLoad.v` checks the complete aligned Bare
mtimecmp[0] LOAD from a matched instruction fetch, including the
exact source MMIO projection and clock.
`ScalarAccessBoardLrReservationState.v` checks the related architectural
and reservation state after installation, and
`ScalarAccessBoardLrVmemRead.v` composes the LR.D execution body from its
generated setup, virtual read and writeback runs.
`ScalarAccessBoardBareLrVmemRead.v` derives the actual reservation
installation within the aligned Bare virtual read and derives the
writeback from the prepared architecture. `ScalarAccessBoardLrMacro.v`
proves full clocked board retirement with related outgoing reservation
given matching fetch, actual decoding and prepared execution.
`ScalarAccessLrEncoding.v` checks symbolic source LR.D decode, the
generated W8 argument and the Zalrsc guard.
`BoardMstatusGvaPreservation.v` derives GVA=0 from source board
reset reachability and supplies that premise to the interrupt wrapper.
`ScalarAccessBoardIrqReservation.v` proves reservation preservation
through the full M- and S-targeted interrupt macros.
`ScalarAccessLrFixedDecode.v` checks both decoders on LR.D x12,(x10).
`ScalarAccessLrSetup.v` derives the generated LR access information,
transformed address and disabled memory triggers from the prepared profile.
`ScalarAccessLrPmlen.v` derives a zero pointer-mask length from the
common disabled-PMM profile. `ScalarAccessFpSignDecode.v` now gives
symbolic generated decoding for all six sign-injection encodings.
`ScalarAccessBoardScVmemWrite.v` checks the aligned one-fragment
generated store-conditional virtual write from the translated write run.
`ScalarAccessBoardFpSignEncoded.v` derives both Bare and Sv39
RAM-to-retirement macros for all six sign-injection encodings.
`ScalarAccessFpBinaryDecode.v` checks symbolic generated decoding for
FADD, FSUB, FMUL and FDIV in both precisions with legal rounding fields.
`ScalarAccessBoardFpBinaryEncoded.v` derives the full clocked
board rounds for these encodings from actual Bare or Sv39 RAM fetch.
`ScalarAccessBoardLrFixedFromRam.v` derives both fetches and the actual
Sail decode for the fixed Bare LR.D word.
`ScalarAccessBoardAtomicGeometry.v` checks one-fragment geometry for
aligned 4- and 8-byte atomic accesses, and
`ScalarAccessBoardAtomicRamPolicy.v` derives the actual checked LR.D RAM
read from the source PMP and board PMA profile.
`ScalarAccessBoardScWrite.v`, `ScalarAccessScPma.v` and
`ScalarAccessBoardScVmemExec.v` check SC reservation hit/miss,
physical permission checking, virtual-write composition and generated
SC.D retirement with destination write and reservation cancellation.

`ScalarAccessBoardBareLrPrepared.v` composes the generated LR.D setup,
read, reservation and destination write. The trigger checks use the
architectural current privilege. `ScalarAccessBoardBareScMiss.v` checks
the Bare SC.D reservation-miss body with permission checks, no RAM
change, a one result, and reservation cancellation.
`ScalarAccessBoardScMissMacro.v` derives the full clocked macro from
matched fetch and generated execution premises, while
`ScalarAccessBoardScFixedFromRam.v` derives the fixed SC.D fetch and
decode from Bare RAM.
`ScalarAccessBoardMscratchModify.v` checks clocked CSRRS and CSRRC
mscratch retirement with arbitrary rs1 and rd given matching fetches,
and encoded Bare RAM execution for rd=x0/x1.

The fixed LR.D and reservation-miss SC.D encodings now have complete
Bare RAM-to-retirement board theorems with both decoder runs, exact source
RAM transactions, generated execution, and a related outgoing reservation.
`ScalarAccessBoardLrFixedMacro.v` and `ScalarAccessBoardScFixedMacro.v`
derive these rounds under the explicit common board profile.

The aligned base-fetch proof now covers every combination of coherent
source halfword hits and RAM reads in Bare and Sv39.
`ScalarAccessLrSailDecode.v` checks the symbolic generated LR.D decoder.
Bare CSR register macros for mscratch now accept all register indices.
The checked MRET and SRET runs also preserve the related reservation.
The SC.D success macro accepts a generated execution premise and
derives the exact source W8 RAM update and both clocked endpoints.

`ScalarAccessBoardLrEncoded.v` completes the encoded Bare LR.D
board round for arbitrary registers and aq/rl flags.
The fixed SC.D board theorem now covers both reservation outcomes.
Its hit branch derives the generated announcement and checked W8 write,
with the exact source RAM update. Its miss branch performs the permission
checks and leaves RAM unchanged. Both clear the related reservation.
`ScalarAccessBoardScAnyFixedMacro.v` exposes the result as one board
macro theorem. `ScalarAccessCauseWrite.v` proves actual machine-mode
CSRRW execution for mcause and scause and arbitrary word inputs.

Both SC.D decoders and the full Bare RAM board theorem now take arbitrary
registers and aq/rl flags. The result directly relates both reservation
outcomes. The clocked mcause and scause CSRRW board theorems use matched
fetches and actual generated decoding and relate the complete boundary.

`ScalarAccessBoardFpSqrtEncoded.v` derives FSQRT.S and FSQRT.D
retirement through actual Bare and Sv39 RAM fetch and the stateful
generated decoder. `ScalarAccessBoardLrWordEncoded.v` checks the
complete Bare LR.W round, including the actual W4 read and signed
writeback. The SC.W decoder and prepared reservation-miss body are
checked independently of their full board composition.

`ScalarAccessBoardScWordEncoded.v` now checks both SC.W
reservation outcomes from actual Bare RAM, with the exact W4 low-byte
write on a match. The six FEQ, FLT and FLE encodings have complete
Bare and Sv39 RAM-to-retirement rounds. The coherent RVC fetch
adapter covers hits and RAM fallback at both halfword positions.

`ScalarAccessBoardFpFmaEncoded.v` checks actual Bare and Sv39
RAM-to-retirement macros for the eight fused multiply-add encodings.
`ScalarAccessBoardCoherentRvcAnyEven.v` dispatches coherent compressed
fetch using the width-appropriate checks from an even PC.
`Sv39EquivAtomicPermission.v` relates S-stage LR and SC PTE
permission checks.

`ScalarAccessBoardFpClassEncoded.v` checks both FCLASS encodings from
actual Bare and Sv39 RAM fetch through retirement. The generated
classification produces the source integer result and leaves floating
flags unchanged. `ScalarAccessBoardPagedLrPrepared.v` relates actual
LR.D virtual-read execution and the physical reservation and integer
writeback with a supplied successful translation and checked RAM read.
`Sv39EquivAtomicTlbHit.v` verifies the generated LR/SC S-stage hit,
including the unchanged register and RAM state and absence of PTE reads.

Full generated LR/SC `translateAddr` runs on a related Sv39 direct
cache preserve it and agree on the source physical address without PTE
transactions. The four FMV forms have actual execution and clocked
retirement from matching fetch/decode, and verified source encodings.
Source F2I decoding covers both FP widths and the four integer formats.

`ScalarAccessBoardPagedLrEncoded.v` checks symbolic LR.D through actual
aligned Sv39 RAM fetch and cached data translation, with exact RAM read,
integer writeback, reservation and clocked retirement.

`ScalarAccessBoardPagedLrFromSource.v` covers the successful
data-walk and TLB-hit cases of clocked encoded LR.D, with exact
PTE-read ordering, TLB fill, RAM read, writeback and reservation.
Direct source translation now supplies actual successful LR and SC
address translation, including the walk case. The AMO.W/D instruction
envelope composes all nine generated operations from successful
translation and memory runs. AMO.D includes actual board RAM
announcement and old-value read given generated protection runs.
All four FMV forms have verified generated symbolic decoding.

AMO.D RAM commit has the exact generated memory effect, and successful
RAM BusAMO events route through the actual one-hart source board.
The symbolic AMO source encoding covers both widths and all nine
operations. Paged SC.D actual fetch and symbolic decode are checked.
The F2I body uses matching generated rounding selection to relate integer
writeback and accrued flags. FMIN/FMAX selection reduces agreement to
the strict comparison kernel for distinct ordered inputs outside the
two-zero case.

All four FMV instructions now have complete Bare and Sv39
RAM-to-retirement proofs. Actual AMO.W/D symbolic decoding covers all
nine operations and all register and ordering fields. The AMO.D
matched-fetch macro relates the complete source BusAMO update and
clocked endpoint given the actual generated execution run. FMIN/FMAX
clocked retirement has explicit kernel and matched fetch/decode
premises.

Encoded FMIN/FMAX now has actual Bare and Sv39 RAM fetch, actual
decode, and clocked retirement under the ordered-input comparison
witness. Cached paged SC.D has clocked miss and match retirement from
matching fetch/decode. The AMO.D Bare execution body derives its
generated setup and physical RAM checks from the shared board profile.
AMO.W has actual checked RAM read and four-byte commit, plus exact
sign-extended integer writeback.

All nine AMO.W/D operations now have actual encoded Bare RAM
rounds, including correct width-specific old-value writeback and
exact RAM update. SC.D prepared virtual-write and register
writeback can carry the actual updated translation state. FCVT.W.S
has a symbolic actual generated decoder with its FPU guard.

Encoded aligned Sv39 AMO.D runs through retirement for all nine
operations with a successful data cache hit or source-witnessed
page walk. The theorem relates the actual translation trace, exact
BusAMO effect, old-value writeback and reservation. Misaligned
AMO.W/D has a checked generated execution fault before translation
and the matching labeled source fault. The F2I execution theorem
now derives actual rounding selection from the source resolution.

The runtime PMA table now participates in the reset and sampled
boundary relation. Split fetch matches high-half PMP and PMA
denials, and a matched fetch fault runs the generated trap and
one clock tick to another exact boundary. Matched integer writeback
and a waiting idle round also preserve that boundary. Generic
schedule replay can be instantiated with this relation and a
one-round matcher.

The actual fetch fault and WFI paths now have finite exact replay
theorems. Fetch fault schedules carry reset reachability and
instruction-cache coherence and lift to relaxed board execution.
WFI schedules can contain idle rounds and wake retirement.
An admitted finite schedule may mix base ALU retirement and fetch
faults from reset and replay into the relaxed board.
Successful aligned RAM loads and stores use the exact PMA table
and preserve the exact boundary. Loads preserve fetch coherence;
stores preserve it when their byte writes avoid cached instructions.

The mixed active schedule has a concrete reset ADDI witness.
An active M/S WFI entry from actual sampled fetch relates the
saved successor PC and full exact endpoint and preserves I-cache
coherence. An aligned RAM load
rejected by PMP after a successful translation produces the
matching clocked access trap and preserves the filled TLB.

Certified compressed ALU encodings now retire to the same exact
boundary from a matched sampled compressed fetch.

## Remaining proof obligations

* **Fetch:** On the fixed 2 GiB board the exact PMA proof covers both
  even PC residues, including cache-backed source observations and
  width-sensitive translation and protection traps. It reflects the
  actual Sail fetch by determinism and preserves source cache coherence
  across successful fetches. Clocked fetch-fault replay uses the
  reset-reachable trap profile. The full success dispatcher still
  needs generated decode and execution beyond the covered macros.
  Its executable-cache coherence premise must be transported through
  the remaining instructions and memory updates.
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
  The scalar range theorems now pair successful misaligned RAM effects,
  including two virtual fragments, and derive the first store PMP-denial
  announcement. Full dispatch, trap handling and preservation of the
  related instruction-body state remain to be composed. The announce outcome
  does not itself write RAM; the subsequent `MemWrite`
  does. Rejected effects are not guest memory faults. Do not normalize
  MMIO as RAM.
* **Time and counters.** The checked macros use one CLINT clock tick
  per source boundary and preserve the sampled retirement-inhibit bit.
  WFI entry, idle and wake are checked, and the Bare mtime LOAD includes
  its exact source MMIO transaction. The general CSR dispatcher still
  needs generated decode, access checks and read/write agreement for the
  full supported CSR operation and register set. Writes to retirement
  counters use the source's pre-write inhibit sampling and suppression
  of retirement increment on a write to `minstret`.
* **Interrupts and other outcomes.** The supported six-interrupt
  dispatcher now agrees on the selected number and target after real
  board input materialization. The active interrupt theorem composes
  the generated handler, exact trap CSR/PC effects and full clocked
  boundary for both target privileges under its trap and clock profile.
  The common outcome
  vocabulary already distinguishes retirement, synchronous faults,
  interrupts, and WFI entry, idle and wake. The remaining platform
  adapters must preserve the observable MMIO transactions, reservations
  and final memory effects of all supported accesses.

`ActualResetRHart.v` relates the generated Sail reset and boot setup from
the configured register seed to `R_hart`. The finite Runner-from-images
theorem covers the concrete Sail single-hart board, and direct source
steps lift to relaxed source steps on that same board. The general
Sail/direct decode and instruction coverage, preservation of the
boundary relation for all shared-profile instruction classes, and the
whole bidirectional macro-step theorem remain open. QEMU `virt`
peripherals and multi-hart interleavings are outside this comparison.

### Direct translation and boundary adapters

* `DirectTlbInvariant.v`, `DirectSlotsCompatibility.v`, and
  `DirectFetchSlots.v` connect Sail's S-stage slots to the direct-map
  RocqVM translation and fetch path. The relation distinguishes an
  empty slot, a hit, and successful replacement after a walk, including
  a first-half fill retained across a second-half fetch fault.
* `DirectTlbRunnerFixture.v` checks executable hit and eviction behavior
  on the Sail board and the ordinary Runner's page-walk behavior.
* `SeqMacroOutcome.v` and `BoundaryOutcomeAgreement.v` give a common
  source/Sail boundary-outcome vocabulary. `SailPhysicalBus.v` supplies
  the typed external RAM and ROM interpreter. `BoardMmioTrace.v` defines
  the source-side CLINT/SIG transaction projection and proves RAM disjointness.
  `SailPhysicalBusEmbed.v` lifts the checked plain RAM macros to the board handler.
* `SailBoardInputs.v`, `IrqEquivPendingMask.v`, `IrqEquivMipWord.v`,
  `IrqEquivPriorityDispatch.v`, and `IrqEquivLatchValues.v` align board
  input/tick sampling, exact pending words, enable latches, and selected
  cause and target privilege under their stated premises.

* `DirectTranslationBisim.v` checks the reverse projection for direct
  translation and exact SFENCE slot/set filtering. `HartTranslationPolicy.v`
  connects complete labelled macros when both policies use Bare addresses.
* `ScalarAccessGeometry.v` and `ScalarAccessSourceGeometry.v` connect the
  actual Sail splitters to the selected source scalar memory policy. The
  range check precedes physical reads and the PMP preflight precedes
  stores. `ScalarAccessPolicy.v` gives the relational fault traces,
  including the writes before a second page translation. The
  `MisalignedPmaBoundaryFixture.v` and `ScalarAccessRunnerFixture.v`
  regressions exercise upper-RAM-boundary denial, successful Bare
  load/store, PMP denial and a Sv39 second-page walk that reads the
  PTE modified by the first fragment.
* `BoardMmioObservation.v` retains the actual generated SIG version
  store's width-canonicalized payload alongside the internal register
  trace. `SailScalarPhysicalBus.v` handles nonstandard scalar byte counts
  in generated RAM and ROM effects. Connecting general scalar execution
  and internal MMIO calls to the complete observed macro remains open.
* `ScalarAccessRamBytes.v` relates the typed Sail reply to a legal source
  bus execution for nonstandard RAM reads. `ScalarAccessRamWriteBytes.v`
  gives the same final RAM map for Sail writes and source byte drains.
  `ScalarAccessSailPma.v` verifies the generated load/store PMA decision
  and zero-granule split for related ordered region tables. The same
  range-containment proof supports the PTE region selection lemmas.
* `ScalarAccessPmpScan.v` relates the full scalar PMP scan for each
  privilege under per-entry configuration and address-match evidence.
  `ScalarAccessSailPmaFault.v` carries a protection denial through the
  generated checked scalar read and store announcement with the checker's
  exact trace and state.
* `ScalarAccessPmpTable.v` discharges scalar PMP per-entry address
  matches from `R_pmp` and bounded PMP addresses.
  `PmpAddressPreservation.v` preserves that bound through reachable
  source board steps. The scan lifts to the scalar physical handler.
* `ScalarAccessTranslatedRamRead.v` pairs one successful translated
  scalar RAM range once the translations agree. Related protection
  tables and the source permission checks supply the generated
  physical check and read loop. The outcome includes the exact RAM
  bytes and a legal source RAM transaction trace.
* `ScalarAccessTranslatedRamWrite.v` pairs one successful translated
  scalar RAM store through Sail's actual translation, whole-range
  announcement and checked write loops. Given matching translations
  and related protection, the source buffer drains reach the exact
  Sail RAM map. The source prepend lemmas support subsequent ranges
  while preserving translation and data transaction order.
* `ScalarAccessVirtualRead.v` follows the actual generated virtual
  read for the one-fragment case, including the paging-test trace.
* The paired virtual RAM theorems retain Sail's actual paging test
  and each source data bus run. The two-fragment load theorem packs both
  successful translated reads in virtual-address order.
* The scalar generated LOAD/STORE shells compose real address checks,
  execution and active retirement with the board handler. The scalar
  macro postlude includes the clock tick and admits RAM changes by the
  successful body.
* `ScalarAccessLoadMacro.v` and `ScalarAccessStoreMacro.v` pair actual
  source and Sail instruction macros with matching fetch, interrupt and
  virtual-access evidence. After source drains, STORE has the same RAM
  as Sail. Both macros preserve PC and integer register agreement and
  derive full `R_hart` from related body outputs and counter gates.
* `ScalarAccessVirtualRamStoreSplit.v` sequences the two store fragments
  through a shared intermediate RAM. `ScalarAccessWritePmpFault.v`
  stops at the first denied address announcement under the corresponding
  generated PMP runs.
* Related source and Sail register values give the effective scalar
  access privilege, generated address calculation with pointer masking
  disabled, and the actual Bare or Sv39 paging query. Reachable source
  SATP modes are 0 and 8, and reachable MSTATUS has legal MPP and
  MPV zero. The integer register write preserves full `R_hart` and
  supplies the load macro with its related body state. The aligned
  source constructors retain the exact singleton RAM transactions.
* The source PMP denied range and actual Sail failed store announcement
  now have a paired theorem derived from the related PMA and PMP tables.
  Sail's paged fault address equals the source range-relative virtual
  address.
* The full source paging profile follows from reset reachability and
  the related hart. A one-fragment paged store PMP fault now executes
  the actual virtual store, preserving RAM and reporting the source
  cause and virtual address. The synchronous trap postlude commits the
  handler's next PC and preserves `minstret` through the clock tick.
* The active Sail run fixes the complete macro's architectural outcome.
  The paired STORE fault macro gives the source fetch, data and drain
  transactions, plus the generated trap observation and clock step.
* Machine delivery of store access and page faults executes the actual
  Sail handler with matching trap CSRs, privilege and target PC under
  the machine-target and CSR premises.
* The generated PMP read loop stops at the first denied chunk. Under
  the source partition and matched translation premises, the paired
  one-fragment Sv39 load preserves RAM and agrees on fault cause and
  virtual address.
* A source LOAD fault macro carries the fetch and data transactions, and
  the generated virtual read fault reaches the actual Sail active step.
  The M and delegated S trap macros retain the fault label through the
  clock, along with target PC, privilege, trap CSRs and unchanged `minstret`.
* Given corresponding translations, a first one-fragment translation fault
  now goes through both scalar source and generated Sail virtual entries.
  Checked PTE reads embed into the scalar physical handler with the same
  trace. The allowed prefix of a PMP-denied load is derived from the
  scalar geometry and RAM bounds.
* Actual CLINT `mtime` MMIO dispatch matches the source board's 64-bit
  timer read and 32-bit reads of both halves on hart zero.
* For checked Sv39 translation, the PTE-read projection is executable on
  source RAM. Canonical walk faults go through both actual scalar virtual
  entry points with matching exception causes, addresses and PTW traces.
  The actual board translation agrees for cache hits and misses, and the
  miss preserves the hart and TLB relations after filling.
* The aligned source adapters derive load and store effects from the
  range checks used by Sail. The paired paged load PMP fault derives its
  source prefix without a supplied chunk run. The pointer-masking lookup
  yields zero from disabled PMM fields.
* The clocked machine-origin M trap preserves full `R_hart` with the
  matching cycle filter. Paged base fetch returns matching 32-bit bytes
  under its translation and physical permission premises.
* CLINT `mtimecmp[0]` W8 dispatch matches source read and write values,
  post-write state, and board MMIO transactions.
* The paired aligned LOAD and STORE macros derive address preparation and
  the data operation under corresponding translation and access checks.
  The STORE drain reaches the same RAM result, and the counter-gated
  macros preserve the complete hart relation.
* The direct low-half translation supplies the selected high-half hit
  and the paired paged base fetch. PTE composition preserves alignment
  for every supported scalar width.
* Architectural walk faults retain the actual generated exception
  context, including the scalar LOAD or STORE instruction-offset update.
  The CLINT MSIP[0] W4 read matches the source bus and board observation.
* For a checked Sv39 walk fault, the paired actual LOAD or STORE
  reaches the correct M or S handler and clock boundary. Under matched
  cycle filtering, it preserves full `R_hart` for delegated S and
  nondelegated M traps. The exact direct TLB hit agrees with the actual
  Sail translation and has no PTW reads.
* The direct paged fetch can derive its executable Sail PMA region from
  the related table and source W4 permission. Successful direct and
  relaxed source translations preserve alignment of scalar accesses.
* The generated CLINT W4 MSIP write matches the source device state and
  the board MMIO transaction.
* A `Print Assumptions` audit closes the PTE bus trace, PMM lookup and
  direct translation alignment proofs under the global context. The
  checked physical and translation wrappers can depend on Sail's existing
  `plat_term_write`. The aligned and walk-fault instruction macros also
  inherit opaque floating-point and platform declarations through the
  generated active dispatcher. The proof files introduce no new axioms.
* A checked Sail Sv39 walk supplies the exact source direct-miss fill
  and the source PTW bus evidence. The generated endpoint is related to
  both the direct and relaxed source TLB updates.
* Paired misaligned RAM effects now use the source scalar entry points.
  The split STORE commits its low fragment before the high-page walk,
  and a split LOAD with a failing high translation retains its low read
  and TLB update. Aligned load and store PMP faults stop at the first
  address and preserve RAM while reporting the source virtual address.
* A high-page STORE translation fault preserves committed low bytes.
  Both high walks read the updated RAM. The generated PMA priority check
  propagates initial-address access faults for each effective privilege.
* Successful Sv39 misses expose the non-TLB register frame. The clock
  gates follow from the matching privilege filters and frame, including
  across the integer destination write.
* The aligned frame macros derive the body-state relation, next PC, and
  both counter gates from the post-IRQ relation, the register frame of
  fetch and data translation, and the configuration filters.
* `ScheduledOutcomeUniqueness.v` propagates uniqueness of observed
  Sail outcomes across fixed finite schedules.

* Exact direct fills preserve the source/Sail slot index correspondence
  in both directions. The configured W4 execute grant yields both source
  halfword grants. The actual board selects RAM PMA for accesses fully
  within its configured RAM, while the matching JSON table also
  covers instruction fetch and PTE selection.
* Actual `update_mip` uses related CLINT and interrupt generator inputs and
  preserves `R_hart` and the board relation under the software IRQ frame.
* Runner outer-round refinement composes a hart schedule, optional DMA
  work and a final CLINT tick. The proof checks fast RAM bus operations
  and the absent, waiting and pending-interrupt hart paths. The
  fetch-to-execute hart simulation and unrestricted runner theorem
  remain open.

* Exact slot lookup follows from the bidirectional direct-cache
  relation, uniqueness and S-stage purity. Reset establishes this
  relation and an actual matched Sv39 fill preserves it. Bare,
  noncanonical and cached-denial translations also have actual scalar
  board witnesses.
* Given the per-read bus route simulation, the runner refines Sv39
  traversal, address translation, and base or compressed instruction
  fetch. The machine takes the matching fetch trap. For the checked
  integer families and illegal decode, the machine executes the same
  bus transactions and can clear its I-cache in a silent step to
  restore full runner state agreement.

* Pointwise generated PMA checks now support aligned data macros on the
  concrete board, whose source region table differs from the JSON table
  outside the selected RAM interval. The actual board device state
  supplies `update_mip`, and the LOAD composition obtains its actual
  fetch from the matched low Sv39 translation and configured RAM.
* The generated reset fixture establishes the empty slot correspondence
  and cleared clock filters. Actual S-stage flush preserves both slot
  directions and uniqueness for all-address or canonical-address
  selections.

* Actual board paged fetch-to-STORE now uses the configured PMP and PMA
  checks and source decode. The paired successful aligned LOAD/STORE
  endpoints include the final CLINT and SIG correspondence after the
  shared clock.
* The concrete runner read router supplies the PTW and data callbacks on
  the Sail board. The legacy load implements forwarded RAM reads and
  empty-buffer IO reads with the source trace and preserves related
  states. The parameterized runner fetch proof uses the same W2 routing
  witness.

* Given a single hart-zero map and the standard clock schedule, the
  checked paged aligned LOAD/STORE observations correspond to actual
  board steps, including source byte drains and the board timer tick.
  The reachable source invariant supplies hart-map support, SATP,
  MSTATUS, paging profile and PMP address legality.
* The concrete Bare LOAD macro constructs both actual translations and
  the instruction fetch. Legacy runner LOAD and RAM STORE compose
  actual fetch/translation witnesses with the source storage effects
  and preserve the exact related state after source cache eviction.

* Direct-cache selection supplies the matched low translation and an
  executable board fetch when the selected translation has the required
  RAM/PMP and base-encoding properties. It uses checked walk evidence
  for misses. Successful scalar LOAD/STORE preserve the direct cache,
  board controls and software-held mip bits at the post-clock boundary.
* The Bare STORE composition constructs its actual fetch and data
  translation. Runner covered-round witnesses match actual system
  rounds for ordinary integer paths, fetch faults, legacy loads and RAM
  stores, and retain every timer tick during repeated buffer drains.

* Source direct translations and concrete RAM transactions now supply
  the generated PTE walk and low fetch and data translations in the
  paged aligned LOAD and STORE proofs. The LOAD conclusion supplies the
  shared board relation for the next instruction.
* Concrete generated PTE permission failures preserve an empty read
  trace. The source walk fault classifier uses paired PTE reads and
  explicit denial and leaf premises. Runner misaligned range LOAD
  preserves the ordered reads, successful prefix and exact fault
  address even when a later range fails.

* Source direct translation faults now give actual generated
  noncanonical, cached-denial and walk-fault executions with the same
  cause, address and PTE-read trace. Single-fragment virtual LOAD and
  STORE use these runs. With a matching source board RAM bus, a
  permitted board PTE read cannot fail on the bus. The fixed JSON and
  source-board PTE denials agree at the full 2 GiB RAM aperture, with
  a checked discrepancy for smaller positive apertures.
* Checked board macro runs and their related boundary states compose
  into finite paired schedules. Executable misaligned STORE commits
  each completed low fragment before translating the next range.
  Both split LOAD and STORE proofs now include actual runner rounds
  with the CLINT tick.
* Every direct hart rule now has a relaxed run with the same outcome
  and bus event. The macro preserves the complete trace and final
  bus state, and an internal TLB eviction reproduces the exact direct
  hart endpoint. Whole-Sail inclusion still requires the general
  generated-to-direct macro correspondence.

* The six base ALU families now retire through the actual generated
  fetch and clock from a source low Sv39 translation on the Sail
  board. The resulting source system schedule preserves the shared
  boundary relation. Low fetch faults at a word-aligned PC now yield
  the actual generated fetch and active-step exception, and a
  supplied generated handler run gives the whole non-retiring macro.
* Actual runner rounds cover FENCE, FENCE.I, WFI, SFENCE.VMA and
  LR/SC/AMO, including privilege and access failures and conditional
  store reservation failure. The runner round ticks CLINT once.
* Generated LOAD retirement now composes with a checked source
  device bus. The actual source mtime W8 route preserves the precise
  MMIO transaction; a whole mtime instruction still needs the
  concrete virtual read run. For each covered Sail/direct macro,
  determinism transfers the matched result to any Sail run and the
  direct-to-relaxed theorem preserves the source trace and endpoint.

* The shared paged integer writeback proof now covers base and RV64M
  multiplication, division and remainder with actual generated decode,
  execution and retirement. Source two-halfword fetches can use
  distinct physical mappings. A high translation fault retains the
  low TLB fill and reports the high virtual address in Sail.
* Runner CSR, synchronous traps and returns, floating compute and
  floating memory complete the current opcode dispatcher. The
  dispatcher proves an actual board round under the stated I-cache and
  transaction-routing conditions.
* The generated reset fixture followed by explicit board register
  initialization matches the one-hart source initial boundary.
  Direct source translation has an executable RAM witness for every
  board address under the stated aperture. The mtime device proof
  includes the checked virtual read, exact source IO load, and the
  two actual source board steps. The remaining end-to-end composition
  must derive the concrete generated access setup and routing
  premises together for the instruction.

The Sv39 AMO retirement theorem now covers AMO.W and AMO.D for all
nine operations with either a successful data TLB hit or an actual
page walk and fill. Source and Sail relate the exact new RAM,
reservation and width-specific integer result, including the
sign-extended old value for AMO.W. At opcode 0x2F a successful source
AMO decode reconstructs the symbolic encoding and determines the
generated Sail decoder result.

Encoded SC.D now pairs actual aligned Sv39 fetch and decode with
cached data translation and retires for both reservation results.
The successful case commits the exact RAM store. Both cases clear
the reservation and write the corresponding status register result.

Integer-to-FP conversion for all four integer source formats in S
and D, and S-to-D and D-to-S conversion, now preserve the full
architectural relation with actual generated rounding selection.
The shared FP destination macro pairs their clocked retirement given
matching actual fetch and decode.

The source decoder agrees with the symbolic words for both conversion
families. Reachability from source reset now determines the related
Sail MISA value and the nine configured extension bits. Its lookup is
preserved by interrupt update and retirement sampling.

The unrestricted board relation admits a concrete Sail state with the
machine cycle filter enabled. A generated tick keeps its counter fixed
while the related source clock increments it. The strengthened
clock profile starts with zero filter CSRs at reset and derives both
matching counter gates at every privilege. The existing control frame
preserves the zero filter registers.

The clock and configured MISA profile now composes from reset across
covered board schedules and actual Sail schedule replay. It derives
the nine configured extension guards at the sampled state, alongside
the two matching counter gates. Non-aligned AMO.W/D has full clocked
machine or supervisor trap handling given paired actual fetch and decode.

The generated FCVT decoder candidate proofs cover the rounding and
register prelude and the succeeding XLEN and valid-double-register
guards. Whole generated decoder coverage for those added candidates
is still open.

FCVT.W.S now has actual aligned Bare and Sv39 RAM fetch, actual
guarded decode, source-resolved rounding, exact integer and flags
writeback, and clocked retirement. Both S/D precision conversion
directions also have actual symbolic generated decoder proofs.
Misaligned AMO.W/D now has actual Sv39 RAM fetch and decode leading
to the clocked access-fault outcome.

Both precision conversions now have actual aligned Bare and Sv39 RAM
fetch, generated double-precision decode guard, floating result and
accrued flag agreement through clocked retirement. Encoded Sv39 LR.W
pairs either a successful matched data TLB hit or an actual page walk
and fill with the four-byte read, sign-extended register result, and
matching reservation through the scheduled clock.

The before-fetch WFI idle/wake and machine/supervisor interrupt round
now derives MISA-S and the clock filters from the reachable profile,
and carries that profile and the saved-state relation to its endpoint.
Source reset reachability supplies the trap CSR requirements given
the stated PC legalization premise.

Generated atomic virtual-access fault lemmas now compose an address
translation error into the matching virtual fault. An aligned LR stops
before any reservation installation or value read. Integer-to-FP
decoder candidate runs have checked register/rounding preludes and
exact guards for both precisions.

The actual source and Sail RAM fetch paths now have a common checked
interface at even PCs and an empty source I-cache. The interface covers
compressed instructions, aligned 32-bit instructions and split 32-bit
instructions with their exact bus and TLB effects. A proved aperture
condition applies to the fixed RVA20 RAM extent. Generated misaligned
LR.W/D and SC.W/D execute to the early address fault; the source step
has a fetch-only bus trace. Board-profile trap composition is pending.

FMIN.S, FMAX.S, FMIN.D and FMAX.D now have actual aligned Bare and Sv39
fetch-to-retirement proofs with the ordered comparison derived from
sign, exponent and significand. The source and Runner share this
FMIN/FMAX evaluator. The existing NaN, signaling-NaN flags and
signed-zero selection remain covered. This batch was checked in a full
serial build of the 788 registered proof sources.

The fixed-board reset and before-fetch IRQ/WFI paths now carry an exact
reservation relation. Matched successful RAM fetch accepts coherent
source caches and chooses its shared observation independently of the
sampled Sail registers. The labeled board macro packages the RAM trace
and Sail outcome. Early atomic execution faults and the Sv39
noncanonical source/direct translation are checked separately.

The source fetch now has a total RAM trace with exact PMA permission,
and reachable source PCs and EPCs stay even from an even reset PC in
both stepping profiles. A matched integer writeback now carries the
reachable clock profile and exact reservation into the next round.

A matched fetch fault now composes with clocked trap entry at a
reachable fixed-board boundary and preserves the exact reservation
relation. Successful base integer-register decodes under OP and OP-32
have raw-word reconstruction proofs.

Base ALU and RV64M retire from the common matched-fetch interface under
the reachable clock and exact reservation profile. RV64M has raw-word
reconstruction for the covered OP and OP-32 selectors. A split fetch
denied at the upper half preserves its successful low read and both
translation effects.

Successful base immediate and register ALU decodes now dispatch from
raw instruction words. A compressed integer writeback dispatcher uses
the generated compressed expansion. Conditional schedule replay now
preserves the waiting state and exact reservation and permits silent
source I-cache eviction before active dispatch.

Low fetch protection faults now agree at both even PC residues, and
direct Sv39 translation is deterministic for traces from the same
RAM. An actual mtimecmp[0] W8 device write matches the source route.
Generated SC.D match and miss bodies are checked after a source
Sv39 walk.

Matched source and Sail fetch is now total for coherent source caches
at even PCs under the fixed-board fetch profile. Raw base conditional
branches retire in the clocked board relation. Misaligned LR.W/D and
SC.W/D take clocked access traps with exact fetch-only traffic.

The fixed-board fetch result now follows from reset reachability.
Covered schedule replay reduces to successful instruction dispatch,
with the base ALU, RV64M and conditional branch classes discharged.

Actual source fetch from a coherent cache now reflects to matching
generated Sail fetch with the same successful bytes or exact fault,
the final related TLB, and unchanged RAM. The decoded illegal
instruction board trap is checked, and SC.D now has paired clocked
Sv39 walk rounds for reservation match and miss.

Compressed ALU field classes dispatch through the clocked RVC
writeback theorem. The source compressed jump and branch fields and
generated control redirects are checked. The SC.W counterexample
exhibits an actual reservation miss on the Sail side of the weaker
architectural relation.

Aligned RAM LOAD now composes matched fetch and source classification
with the actual generated Sail translation, read, writeback and clock.
The compressed coverage reduction discharges canonical C.NOP and the
certified ALU field classes.

Aligned RAM STORE now has a paired clocked replay. It checks the
actual generated write against the byte-level effect of the source
buffer drains and preserves the waiting and reservation relations.

The base dispatch now covers raw aligned RAM LOAD/STORE, FENCE.I,
FENCE RW/RW, FENCE.TSO, and M/S WFI entry. Paging and PMP requirements
for the aligned RAM branch follow from source reachability. S/U
pointer masking is disabled on reachable related harts.

Raw LR/SC decoding covers both atomic widths. The corresponding
misaligned cases have clocked board dispatch with matching source
and Sail access faults.

The aligned LOAD translation-fault branch now checks actual
generated access and trap execution for page and access faults. It
keeps the exact source fetch and walk trace and matches the final
architectural hart state.

Permitted MRET, SRET and SFENCE.VMA x0,x0 have clocked board
dispatch after paired fetch. A common ordinary-trap endpoint theorem
checks the generated M/S handler and preserves the device,
translation-cache, clock, waiting and reservation relations
given the corresponding pre-handler frames.

The base residual dispatch discharges permitted MRET, SRET and
SFENCE.VMA x0,x0 and raw misaligned LR/SC. The SIG W4 focused write
route pairs the generated Sail operation with the corresponding
source device transaction.

The aligned LOAD translation-fault round now preserves the complete
clocked board relation. Reachability removes its remaining trap and
PMM guards. Enabled FMIN/FMAX raw dispatch keeps the final register,
clock, WFI and reservation relations with SailFloatOps.

Enabled FMIN/FMAX and aligned LOAD translation faults are wired into
the base residual theorem. Register CSR operations on mscratch have
checked raw M-mode dispatch.

Covered-program replay now has concrete instruction and access
predicates. The base software breakpoint and the generated aligned
PMP-denied LOAD access body are checked. The broad-MMIO PMA witness
shows a source access fault versus a generated LOAD exit on related
prepared states. An exact runtime PMA table is being checked.

Aligned LOAD PMP denial in the RAM aperture has full raw clocked
dispatch in Bare and Sv39. The checked board round carries the exact
source bus trace and related final TLB.

The exact runtime PMA table now agrees with the source board for
data, fetch and PTE permission lookup. Its installation preserves
R_hart, and the generated PMA check returns the expected access
fault at the unmapped address. Covered-program replay includes the
base software breakpoint and aligned RAM LOAD PMP denial.

The exact runtime table has checked generated physical LOAD and
STORE PMA-denial paths, including PMP priority and unchanged memory.


Covered-program replay now includes aligned STORE translation faults,
aligned RAM STORE PMP denials and ECALL. C.J, C.BEQZ and C.BNEZ now
dispatch from paired raw compressed fetch through the generated
redirect and clocked retirement into covered-program replay.


The aligned LOAD and STORE classifiers derive a covered encoding or
a classified non-RAM route from raw decode, alignment, and the
machine pointer mask guard. The non-RAM case retains the source
translation and accepted walk trace.

On related prepared states, the exact runtime PMA makes generated
LW and SW at 0x10000000 return the corresponding architectural
access faults with no changes to registers or memory.


With the exact table, generated scalar PMA checks and source PMA
checks agree over the full 64-bit address space. The checked LOAD
and STORE physical PMA-denial paths no longer require address
validity or a nonwrapping range.


C.JR and C.JALR now dispatch from paired compressed fetch into
covered replay. The actual generated decoder is certified for
each of the 62 nonzero-source-register encodings, and the full
round uses the masked target and PC + 2 for the C.JALR link.


The raw Zba dispatch covers all seven register forms from source
decode through generated writeback and clocked retirement.


C.EBREAK is also included in the compressed replay predicate. Its
clocked trap round handles M, S and U source privilege with the
exact fetch traffic and reservation relation.

Bare CLINT mtime and mtimecmp[0] W8 loads now dispatch from raw
paired fetch through a clocked covered-program round under the
hart-zero, effective privilege, PMM and PMP guards.


With paired Bare or Sv39 translation, naturally aligned LOAD and
STORE now return matching virtual PMA-denial faults under the exact
table. Both retain the translation state and preserve memory.


The exact PMA reset now also relates both hart-zero states, the
direct TLB, devices, software MIP, WFI, reservation and clock
filters. A checked trace frame preserves the installed PMA table
across a generated macro.


Exact PMA denial for instruction fetch now reflects in both
directions for every address. It composes with the generated PMP
scan and the fetch-byte instruction access fault after successful
translation.


Exact PMA gives both directions of actual Bare/Sv39 direct
translation, including aligned PTE reads, protection denials and
the matching direct TLB or fault. It yields total paired fetch
at word-aligned PCs for base and compressed instructions and
translation or protection faults on the full board.

Raw clocked dispatch now covers the enabled FSGNJ-family and FMV
instructions with waiting and reservation preservation.


Exact PMA now also supports successful compressed fetch and split
base fetch at PC modulo 4 equal to 2 with matched successful
translations. In the split case the two physical halfword
addresses and source cache choices are independent.

Raw misaligned AMO.W/D dispatch has a checked clocked access
fault with the matching fetch traffic, WFI and reservation.


The exact PMA low PMP denial and high-half translation fault now
pair with actual Sail.fetch at PC modulo 4 equal to 2. A high
translation fault preserves the low half's TLB effect and high
walk trace.

An exact reset boundary now supplies the sampled state through the
actual MIP update. Finite schedule replay is parameterized by the
board boundary and the matching one-step proof.


## Exact mixed board replay

`realize_exact_board_mixed_schedule_from_reset` reconstructs a
source schedule for every admitted finite Sail schedule on the
fixed 2 GiB board. It retains each actual Sail round and trace
and proves its source endpoint preserves the exact board relation
and instruction-cache coherence. The source schedule lifts to the
relaxed board. The round guard covers encoded base and certified
compressed ALU, JAL/JALR, all six base conditional branches,
the checked FENCE.I, FENCE rw,rw and FENCE.TSO encodings, fetch
faults, the six selected interrupts, WFI entry and waiting rounds,
covered aligned scalar RAM LOAD and STORE, W8 CLINT timer loads,
and W8 mtimecmp[0] stores. A sparse reset image instantiates the theorem with
actual WFI entry followed by an idle round.

The aligned data dispatcher derives the translation and
protection outcomes from the canonical source fetch and resulting
direct TLB. It handles page/access translation faults, PMP or PMA
denials, and successful RAM reads and writes. Allowed data
accesses in this dispatcher require RAM, and a successful STORE
requires disjoint cached instruction bytes. The guard retains the
alignment and applicable machine pointer-mask requirements.

The clocked mtime and mtimecmp[0] reads and mtimecmp[0] writes
require effective M mode, disabled pointer masking, and PMP
permission. A write from actual sampled fetch updates the compare
value before the tick, reports the matching MMIO transaction, and
preserves the exact boundary and the RAM byte map.


### Additional instruction coverage after Q221

Mixed exact-board replay now covers C.J, C.BEQZ, C.BNEZ, C.JR,
C.JALR, encoded RV64M, raw LUI/AUIPC, and all seven raw Zba
register forms. The certified Zbb/Zbs route replays the generated
decoder using its MISA-only trace. Misaligned AMO and LR/SC
match the actual early generated trap before data translation,
under the alignment and applicable machine pointer-mask guards.

The exact mixed schedule also accepts C.NOP and its immediate
hints, permissible MRET/SRET, and enabled FCLASS.S/D and
FMV.X.W/D. The integer writeback macro supplies the fetched
architectural relation to decoders that consult additional
registers.


The exact software-trap route covers ECALL, EBREAK, C.EBREAK and
the separately certified all-zero compressed illegal halfword.
SFENCE.VMA x0,x0 runs in the mixed schedule directly. A paired
decoder certificate also admits arbitrary register selectors
under the privilege, TVM and selected-VA canonicality guards.
The enabled floating-register route includes FMV.W.X/D.X, the six
FSGNJ forms and FADD/FSUB/FMUL/FDIV/FMIN/FMAX in both precisions.
The arithmetic guards retain the actual FP enable and applicable
rounding checks, plus source/Sail evaluator agreement for the
instruction and operands.

### Additional instruction coverage after Q242

The exact mixed schedule includes aligned LR.W and LR.D from
actual sampled fetch, through Bare or successful Sv39 data
translation, to retirement. It matches the signed LR.W result
and the installed physical reservation. Exact RAM selection also
supplies the generated SC permission, announcement and commit
proofs for both widths.

The floating-point route now includes FSQRT, all four fused
multiply-add forms, precision conversion, and the three comparison
forms. Certified actual decodes admit integer-to-float and
float-to-integer conversions in both precisions and all four RV64
integer formats. The raw FCVT.W.S proof supplies the symbolic
decode route for that conversion. Floating-point rounds retain
their FP enable, applicable rounding and evaluator requirements.

The aligned atomic route also matches AMO.W/D RAM updates and
SC.W/D retirement for both reservation results after successful
translation. The noncanonical Sv39 route matches actual aligned
LR load page faults and AMO and SC store page faults.

M-mode CSRRS reads of mscratch with rs1=x0 now replay from
actual fetch for all integer destinations. The proof matches the
read value, x0 behavior, and clocked retirement.

For FCVT.S.W, the symbolic decoder now discharges the actual
decode certificate for all register fields and supported
rounding encodings.

For canonical aligned atomic virtual addresses, the exact round
also covers cached Sv39 page-permission denials for LR.W/D,
SC.W/D, and AMO.W/D. The decision uses the TLB installed by fetch
and matches the appropriate page-fault cause and fault address.

The same decoder guarantee is now available for FCVT.D.W with
the actual double-FPU guard. A checked structural Sv39 walk
translation bridge and a clocked trap finalizer preserve the
projected atomic data-walk trace.

The single-precision route also derives symbolic decode for
FCVT.S.WU and matches the unsigned 32-bit source conversion.

Both precisions now have symbolic decoding for the signed and
unsigned 32-bit integer source conversions, FCVT.S.W/WU and
FCVT.D.W/WU.

Actual sampled LR.W/D, SC.W/D and AMO.W/D now match source
Sv39 walk faults, including structural, permission and A/D
cases, through trap entry. The round guards require the source
fault and its RAM transaction run on an aligned canonical TLB
miss. The generated PTE-read projection is derived by the proof.
The exact M-mode mscratch read covers CSRRS/CSRRC with rs1=x0
and CSRRSI/CSRRCI with uimm=0 for every destination.

Raw integer-to-FP rounds now derive the generated decoder
for both precisions and all four RV64 integer formats.

Both precisions now have raw FP-to-integer decoding for W
and WU, with actual rounding and accrued-flag writeback.

The L/LU routes now also derive raw FP-to-integer decode
in both precisions. All base F/D conversions between floating
values and W/WU/L/LU derive the actual decoder certificate.

At the LR physical and virtual read layers, aligned exact-RAM
PMP denials now produce a generated load access fault for both
widths. The virtual read keeps the translated TLB and reports
the original virtual address.

The LR.W/D and SC.W/D PMP-denial routes now replay actual
sampled fetch and successful data translation through trap
entry. The resulting exact board boundary retains the post-data
TLB and original fault address with unchanged RAM.

For AMO.W/D, actual sampled fetch and successful translation
now also match a denied RAM PMP check through the clocked
store/AMO access fault. All aligned atomic families have this
exact RAM PMP-denial route.

SC.W/D after successful translation and PMP permission
also replays an exact source PMA denial anywhere on the
physical board. Both reservation outcomes report the original
fault address and preserve RAM.

LR.W/D and AMO.W/D use the corresponding actual sampled
PMA-denial rounds with PMP permission. All three aligned
atomic families now match denied PMA under the exact board
table through trap entry.

The aligned atomic protection guards now accept any source
PMP or PMA rejection after a successful translation, including
simultaneous denial, through actual sampled LR, SC and AMO traps.

The mixed dispatcher now selects the aligned or early
misaligned path from the actual fetched LR, SC or AMO.
The aligned route derives translation and its PTE walk and
classifies the source data outcome internally. Source decode
for LR/SC or encoded AMO, the applicable machine pointer
masking guard and conditional cache disjointness for writes
remain explicit.

Actual C.SD and C.SDSP writes to CLINT mtime and mtimecmp[0] now have
checked clocked rounds and exact labelled Sail-to-source retirement in
machine-mode Bare with PMP permission. The theorem preserves the exact
board relation and projects the timer write before the board tick. The
labelled reset dispatcher still needs the timer outcome adapter.

Machine CSRRW and CSRRWI on mtvec and stvec now have checked
legalization, Sail execution, source retirement and clocked board
rounds. For a reachable old vector mode, a reserved new mode retains
the old low two bits while updating the base. Both unreserved modes
write the complete supplied value, with normal x0 destination handling.
The actual observation matcher also passed. Its admission is wired
into the labelled reset dispatcher, whose rebuild remains pending.

Actual machine-mode mhartid reads by CSRRS/CSRRC with rs1=x0 and
CSRRSI/CSRRCI with uimm=0 now replay for every destination. The source
reads the configured hart ID, and the exact single-hart board relates
it to Sail's mhartid value of zero. The clocked int-write proof now
exposes the fetch register frame to callers that need that relation.
The observed matcher passed and is wired into the labelled reset
dispatcher pending its rebuild.

Actual compressed STORE page faults now select the singleton or
split virtual-range proof from the fetched instruction. Actual
machine mtvec/stvec CSRRS, CSRRC, CSRRSI and CSRRCI also have checked
clocked retirement with an arbitrary destination and source field.
The labelled reset dispatcher includes these matchers. Its rebuild
remains pending.


### Computed Bare STORE faults and compressed CLINT retirement

The actual typed C.SW, C.SD, C.SWSP and C.SDSP fault matcher computes
natural alignment from the fetched instruction. The misaligned proof
recovers the initial virtual address, exact reported fault address and
canonical Sail exception context. It reconstructs the source STORE
fault under the RAM or PMA policy and records the exact fetch label.
The fault preserves RAM and the post-fetch TLB and ICache.

Separate clocked rounds match actual C.SD/C.SDSP writes to mtime,
mtimecmp[0] and MSIP[0]. The word forms C.SW/C.SWSP write either half
of mtime or mtimecmp[0] or write MSIP[0]. Each round records one source
device transaction and advances the board clock at retirement.

The machine marchid matcher checks the generated register against
the source board configuration in its admission. Machine medeleg,
mideleg and mie reads use the existing architectural CSR relation
for that equality. These matchers accept all four zero-source CSR
encodings and all destinations.

The targeted STORE fault, CSR read, compressed CLINT write retirement
and device-outcome adapter proofs passed. The combined labelled reset
dispatcher also passed.


### Paged singleton STORE protection and a delegation write discrepancy

The actual typed compressed STORE protection trap now replays after a
successful paged singleton translation. The guard admits board RAM or
a PMA denial. The proof derives the exact fault address and the fetch
and translation traffic, preserves RAM and the post-fetch ICache, and
keeps the translation's updated TLB.

The machine mideleg write of 0x2000 has different checked results.
With Sscofpmf disabled, generated Sail clears LCOFI while the source
CSR mask keeps bit 13. The checked machine delegation CSR reads
continue to use the related input CSR values.


### Computed compressed STORE faults and compressed W4 CLINT reads

The unified actual compressed STORE matcher computes singleton or split
geometry and reflects both page and access faults under its route
guards. For a high-fragment failure it retains the low RAM fragment's
served byte drains and the TLB at the fault. The outgoing cache
coherence follows from disjointness with the post-fetch ICache.

Actual C.LW and C.LWSP retire through each of the five W4 CLINT read
routes. The exact device transaction records the selected 32-bit
value before the tick. The source and Sail paths agree on signed
writeback and advance the PC by two.

Machine mvendorid, mimpid and mconfigptr now share the actual read
matcher and its clocked retirement proof. Each admission supplies
the generated register value alignment to the source platform.

The 1742-source serial proof roster build passed.


### Successful misaligned compressed STORE and wide MSIP reads

The compressed STORE retirement matcher computes singleton or split
geometry and reconstructs the exact served RAM operations, resulting
RAM, TLB and post-fetch ICache coherence. C.LD and C.LDSP can read
MSIP[0] through checked Bare W8 retirement and the exact device
transaction. The labelled reset dispatcher includes both additions.

The generated mideleg write mask is 0x222 in the active extension
profile. The source mask 0x2222 and the generated mask give equal
results exactly when input bit 13 is clear. All four machine information
guards hold at the exact reset and are preserved by macros whose event
traces frame those registers.

The 1749-source serial incremental build passed.


### Q916-Q921. Delegation CSR writes and typed base RAM retirement

Machine medeleg now has exact clocked retirement and labelled reset
replay for the register and immediate write, set and clear operations.
The masks and old-value writeback agree, including the zero-source
set/clear rule.

Machine mideleg has the same six forms under the exact mask agreement
condition. An effective write requires bit 13 clear. A zero-source
set/clear leaves the CSR unchanged. CSRRWI discharges the condition
from the five-bit immediate width.

The base LOAD/STORE matcher derives the exact fetch from actual typed
retirement. Its admission supplies the successful RAM route and the
STORE ICache compatibility condition. It preserves the exact ordering
of fetch and data transactions and covers all supported base widths.

The four machine-information reset guards now carry through explicit
Sail macro schedules whose traces frame the corresponding registers.

The targeted matchers and labelled memory/CSR dispatcher passed in
/tmp/opencode/codex-q916/dispatcher1.log.

The 1767-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/verified-roster.log`.


### Q922-Q924. Machine interrupt enables and typed base memory faults

The source mie mask is invariant from reset. Direct mie writes mask the
input. SIE writes use a submask and preserve zeros outside the supported
bits. Other source steps frame mie. Under this invariant generated Sail
writes produce the same value as the source for CSRRW, CSRRWI, CSRRS,
CSRRC, CSRRSI and CSRRCI. The actual observation matchers derive the
old-value constraint from board reachability.

Typed base paged LOAD and ordinary STORE traps and Bare LOAD traps now
also replay through the labelled RAM outcome dispatcher. The admitted
Bare misaligned routes retain the PMA or first denied PMP chunk guard.

The 1777-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/full5.log`.


### Q925-Q928. CLINT reads and supervisor interrupt-enable CSRs

Actual base LD supports the exact device reads of MSIP[0], mtime and
mtimecmp[0]. The LW and LWU matcher covers MSIP[0] and both 32-bit
halves of each timer register. It preserves signed or unsigned
writeback, the device transaction before the tick and the exact
labelled reset boundary.

Machine SIE reads now replay for the zero-source register and immediate
forms using the reset-reachable mie mask. Under the same invariant
Sail SIE write legalization matches the source masked update. The
generated write stores the full mie value and returns the projected
SIE value.

The 1789-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/full10.log`.


### Q929-Q931. Exact SIE writes and narrow CLINT device faults

Machine SIE write, set and clear now replay through the labelled reset
schedule for all register and immediate source fields. The clocked
proof distinguishes the old SIE projection written back to rd from
the complete mie value stored by the instruction. A zero source
field for set or clear preserves mie.

The byte and halfword CLINT data-stage bridge pairs generated MMIO
rejection with source ExcLoadAccessFault and the exact served
BusFault transaction. The end-to-end typed trap composition is
a continuation.

The 1797-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/full11.log`.


### Q932-Q935. Configured MISA, MSTATUS reads and CLINT access faults

Machine MISA CSR operations replay with the fixed configured value.
The generated write event is retained. The proof frames register
lookups pointwise through the update and recovers the exact retired
writeback through the ordinary CSR round.

Machine MSTATUS reads replay through the four zero-source encodings.
Source reset reachability derives SDT clear and SD synchronized.

Actual LB, LBU, LH and LHU at the five supported CLINT register
addresses now replay their rejected narrow-width reads. The exact
device outcome contains the served BusFault, the load access fault
at the decoded address, and the clocked trap boundary. Successful
device operations still carry their checked retirement outcomes.

The 1809-source serial proof roster passed. Build logs:
`/tmp/opencode/codex-q916/full12.log` records the main rebuild.
`/tmp/opencode/codex-q916/full13.log` records the corrected compressed
timer store adapter and the verified labelled dispatcher.


### Q936-Q937. Supervisor status and narrow CLINT writes

Machine SSTATUS reads replay through the four zero-source encodings.
Source reset reachability supplies the fixed VS and SPELP fields and
synchronized SD. The reachable read theorem and the actual labelled
matcher both passed.

The SB and SH data-stage and checked-write phases pair Sail MMIO
rejection with source ExcStoreAccessFault and the exact device
BusFault. Full observed trap replay is the remaining write path.

The 1816-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/full16.log`.

### Q938. Counter-enable CSR reads

Machine mcounteren and scounteren reads replay through the four
zero-source encodings. The exact board MISA supplies Ext_U and Ext_S
respectively. Both 32-bit values zero-extend to the architecture width.

The 1818-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/full17.log`.


### Q939-Q940. Narrow CLINT store faults and SATP reads

Actual SB and SH at the five CLINT register addresses now replay the
rejected narrow-width store. The exact source trace keeps the
original BusFault transaction. The device outcome records its
normalized payload, the store access fault and the clocked trap
boundary.

Machine SATP reads now replay for the four zero-source encodings.
The generated read returns the related SATP register value.

The 1823-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/full18.log`.

### Q941. Misaligned CLINT word read

The checked word read at MSIP[0] plus two splits into two halfword
requests. The device rejects the first halfword. The generated run
stops there, and the source serves exactly one BusFault transaction
with no high-fragment permission premise.

The 1824-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/verified-1824.log`.


### Q942-Q943. SATP writes and typed misaligned CLINT observation

Configured SATP legalization preserves the full ASID and PPN for
Bare and Sv39. Every other mode retains the old register value. The
source retirement and generated execution proofs cover the six
machine write, set and clear variants with the RV64-SXL and Ext_S
profile. The clocked actual-observation adapter is a continuation.

A typed misaligned LW or LWU at MSIP[0] plus two recovers the precise
original instruction bits and the LOAD access-fault address. Source
data service produces one failing halfword transaction.

The 1829-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/full26.log`.

### Q944. Actual SATP write replay

The six configured machine SATP CSR operations now replay from actual
typed retirement. Source reset reachability supplies Supervisor RV64
and the S extension guard. The round frames the fetch-updated TLB and
carries the exact reset boundary through accepted Bare and Sv39 writes
and writes whose unsupported mode retains the old value.

The 1833-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/full27.log`.


### Q945-Q946. Senvcfg reads and misaligned CLINT trap replay

Machine senvcfg reads recover the same value from the actual typed
Sail retirement and source execution. The source FIOM-only write
mask ensures SSE stays clear from reset, so the generated read's
SSE update preserves the register.

The concrete LW or LWU at MSIP[0] plus two now has a clocked exact
labelled reset replay. The device label contains one W2 BusFault
for the executed first halfword. No permission condition is imposed
on the unexecuted high halfword.

The 1838-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/full36.log`.


### Q947-Q948. Senvcfg write bodies and the five misaligned CLINT word aliases

A reusable source invariant now carries any mask-closed senvcfg
predicate from reset. Its FIOM-only instance supplies the old-value
guard for configured source and Sail senvcfg legalization. Exact
generated writes and all six machine write, set and clear instructions
preserve the architectural relation at the instruction-body boundary.

The checked FIOM update preserves the Sv39 control projections. We also
proved that the existing full-register control frame requires
unchanged senvcfg, so a FIOM-changing write needs an update-aware
board replay contract.

At each of the five configured CLINT word addresses plus two, the
generated split word read and source checks agree on the first
halfword BusFault. The first request alone requires PMP permission.

The 1844-source serial proof roster passed. Build log:
`/tmp/opencode/codex-q916/full48.log`.


### Q949-Q950 and Q952. Machine stimecmp and misaligned CLINT word reads

Machine stimecmp reads match actual retirement for the four zero-source
set and clear encodings. The six write, set and clear instructions have
checked full-width updates, register writeback and exact clocked
observations under the configured Ext_Sstc and related misa.S profile.

A misaligned LW or LWU at any of the five configured CLINT word aliases
plus two has a clocked outcome with one W2 BusFault, the exact load
access fault and unchanged RAM. Only the executed halfword requires PMP
permission.

The individual modules and CLINT outcome adapter passed. The labelled
reset dispatcher and 1868-source serial roster passed.


### Q951. Clocked machine senvcfg write replay

The six machine write, set and clear instructions now replay from actual
typed retirement. The clocked proof preserves the exact updated FIOM
value, old-value writeback and board boundary. It uses the reset-reachable
FIOM-only invariant, retains the relevant Sv39 control projections, and
re-establishes the outgoing machine pointer-masking condition. The
labelled schedule admits this proof through the outgoing boundary, so
the write can change FIOM.

The shared clocked round, observed round and generalized schedule
induction passed their targeted builds.


### Q954-Q955. Counter-enable writes and supervisor stimecmp reads

For both counter-enable registers, the configured Sail write applies the
same low-three-bit mask as the source, preserving the exact 32-bit
register and zero-extended CSR result. The source and generated bodies
agree for machine CSRRW and CSRRWI with arbitrary operands and destination.

Supervisor stimecmp checks agree with the source on menvcfg.STCE and
mcounteren.TM when the configured extensions are enabled. The successful
CSRRS, CSRRC, CSRRSI and CSRRCI zero-source reads pass through actual
retirement and the exact clocked board boundary. The observed admission
requires both bits set. The guard theorem also identifies the illegal
access outcome when either bit is clear.


### Q956-Q957. Counter-enable set and clear, and denied supervisor stimecmp reads

The paired counteren body now covers the four set and clear variants
for both registers. A zero source field performs a read. Otherwise the
32-bit update applies the common 0x7 mask and writes the old CSR value
to rd with normal x0 semantics.

The observed supervisor stimecmp matcher also handles a clear STCE or TM
bit. The four zero-source encodings produce an illegal-instruction trap
with the zero-extended original instruction as the trap value. The
clocked round keeps the exact fetch transaction list and RAM.


### Q949–Q957. Verified 1868-source serial roster

The labelled reset replay now includes the four zero-source machine
stimecmp reads, the six machine stimecmp and senvcfg write operations,
and both successful and illegal supervisor stimecmp reads. The
supervisor guard proofs cover both STCE and TM and preserve the original
instruction trap value on rejection.

Both LW/LWU and SW now replay misaligned CLINT word faults at all five
word aliases plus two. SW checks both halfword permissions at announce
time before the first halfword is rejected. Its source trace retains
the original served W2 fault and the device outcome retains the
normalized transaction. No second bus transaction is served.

Machine mcounteren and scounteren have paired bodies for all six write,
set and clear instructions. Typed fetch extraction is the next stage
toward retirement and labelled reset replay.

The 1868-source serial build exited successfully. Build log:
`/tmp/opencode/q957-full.log`.


### Q958–Q959. Exact counter-enable retirement and verified 1871-source roster

The 32-bit storage variant of the checked CSR round supports both machine
counter-enable registers. Typed actual retirement recovers the served fetch
and encoded instruction, then derives the exact source retirement and
clocked board boundary. CSRRW, CSRRWI, CSRRS, CSRRC, CSRRSI and CSRRCI
track the stored three-bit value, the old XLEN writeback, and the zero-source
set/clear rule. Both registers are now admitted by labelled reset replay.

The 1871-source serial build exited successfully. Build log:
`/tmp/opencode/q959-full.log`.


### Q960–Q961. Status and menvcfg profiles, verified 1876-source roster

Reset-reachable source mstatus has the configured fixed fields, RV64 XL
values, legal MPP, and synchronized SD. The paired actual status CSR
writes cover zero, all ones and the reserved MPP input from reset.
Arbitrary requested and prior MPP fields have a checked legalization.
A stale XS=Dirty witness outside the reset profile differs because the
source preserves XS while the generated status legalizer clears it.

Machine menvcfg has an arbitrary-value exact CSR write under the
reset-reachable FIOM/STCE-only old profile. The resulting XLEN value
is masked by 0x8000000000000001. Sv39 configuration projections and
clock-filter bits carry through the write. When STCE is disabled,
the source STIP latch agrees with the already sampled generated mip.
Full-register control equality still requires an unchanged menvcfg,
so actual retirement needs the update-aware board path.

The 1876-source serial build exited successfully. Build log:
`/tmp/opencode/q961-full.log`.


### Q962–Q963. Status lift and menvcfg bodies, verified 1878-source roster

Machine menvcfg now has the exact generated read and configured CSR
access checks. CSRRW and CSRRWI preserve the old-value writeback and
execute with the masked value. The source matched-fetch retirement
applies the STIP latch, and the companion generated execute theorem
relates the latched hart and frames nextPC. Clocked actual observation
still needs the update-aware menvcfg round.

For arbitrary old and new words, the Sail sstatus lifting operation
followed by the source mstatus write mask produces the source sstatus
masked update. Under the checked fixed-old-field profile and legal MPP,
source legalization of the lift gives the expected sstatus result. The
generated nonvirtual sstatus program reduces to the generated mstatus
legalizer on that lift. The remaining symbolic execution and result
agreement for the generated mstatus core serves both CSR addresses.

The 1878-source serial build exited successfully. Build log:
`/tmp/opencode/q963-full.log`.


### Q964–Q973. Verified 1906-source serial roster

All six machine menvcfg CSR forms now have exact labelled reset replay,
including effective writes which disable STCE and retain the sampled
STIP in the source software-pending state. The four zero-source read
forms also have a full-control round. Machine mstatus and sstatus each
have actual labelled replay for all six write/set/clear forms. The
configured generated legalization uses the arbitrary-word field equality,
the proven old status profile, and exact SD synchronization.

CLINT word fault replay covers all five word aliases at offsets one, two,
and three for base LW/LWU/SW and compressed C.LW/C.LWSP/C.SW/C.SWSP.
It preserves the real fetch width and records just the first rejected
data transaction. Loads require PMP permission for the executed
fragment, and stores check every fragment at announce time.

The 1906-source serial build exited successfully. Build log:
`/tmp/opencode/q973-full.log`.


### Q974–Q976. Verified 1919-source serial roster

Machine mcountinhibit CSRRW/I from actual retirement uses the old
inhibit register for the IR latch and the written register for CY.
The four zero-source read forms also replay exactly with full control
preservation. The common CSR round uses the appropriate retire snapshot
for this target and retains the earlier trap and status round interfaces.

Base LD at MSIP[0], mtimecmp[0] and mtime plus one, two, three, five,
six, or seven now has exact labelled reset replay of the first rejected
subword, without a permission premise for the later unexecuted chunks.
At offset four the source and generated physical proofs preserve the
distinct W4 routes: MSIP rejects the first fragment; either timer
returns its high half before the next address faults.

The 1919-source serial build exited successfully. Build log:
`/tmp/opencode/q978-full.log`.


### Q977–Q980. Verified 1929-source serial roster

All six machine mcountinhibit CSR forms are in labelled reset replay.
Its writes still use pre-write IR for retirement and post-write CY
for the cycle tick. Machine mcycle and minstret zero-source reads
return the execution-stage counter, before the completing macro's
retirement and cycle updates.

The list-valued MMIO replay embeds earlier labelled rounds and adds
the actual LD plus four routes. MSIP has a singleton W4 fault. Each
timer route records the successful high-half W4 read followed by the
next-address W4 BusFault. The combined reset theorem retains the ordered
MMIO list, exact source observation and architectural outcome, and lifts
the replay into the relaxed board. The prior singleton-compatible replay
remains available.

The 1929-source serial build exited successfully. Build log:
`/tmp/opencode/q980-full.log`.

### Q981–Q998. Verified 1959-source serial roster

Machine mcycle/minstret CSRRW/I is checked through the typed observed
outcome matcher. The shared counter round uses the written value in the
body, retains CY behavior, and suppresses this instruction’s retirement
increment when it writes minstret. The four set/clear forms also passed
through the typed observed matcher in q988. Zero-source set/clear preserves
the sampled IR latch. The combined reset dispatch passed in q995.

Base SD at CLINT offsets one, two, three, five, six and seven is checked
at source and physical stages. The generated address announcements
check all PMP fragments before the first data write. That write rejects
with a single W1 or W2 BusFault carrying the matching low source bits.
Virtual, clocked and typed observation adapters passed in q985. The
single-transaction CLINT outcome dispatch and generic ordered store-fault
evidence passed in q987.

The SD plus four source semantics passed in q986. Both W4 fragments
are permission-checked before data effects. MSIP rejects its first
fragment, while either timer keeps the first high-half device update
through the terminal W4 fault. The typed clocked proof preserves that
updated CLINT state through trap handling and tick. The labelled reset
matcher retains the ordered successful write followed by the fault, with
the terminal address as the exact trap value.

The generated permission checks and instruction bodies for cycle, time
and instret aliases now pass for both allowed and denied zero-source
read forms. The denied S/U observed outcome passes in q991 and preserves
the instruction word as the illegal-instruction trap value. Exact successful
M/S/U reads and attempted writes to the read-only aliases passed through
the complete typed labelled reset dispatch in q995. The legal time alias
returns the pre-tick device value. Rejected alias writes preserve the raw
instruction as the trap value for all six write-capable forms.

The 1959-source serial build exited successfully. Build log:
`/tmp/opencode/q998-full.log`.

### Q999–Q1020. Verified 1999-source serial roster

The C.SD/C.SDSP six-offset and plus-four typed rounds passed in q999
and q1002. The singleton outcome matcher for the six subword offsets
passed in q1000. The ordered plus-four reset dispatch passed in q1002.

The privilege-only denied read matchers for the machine counters and
counter enables, including U-mode access to scounteren, passed in q1002.
The common labelled reset dispatch passed in q1002. The corresponding
C.LD/C.LDSP six-offset and plus-four paths passed typed checking in q1003
and labelled reset checking in q1004. Odd-address LH/LHU and SH source,
actual instruction and typed clocked proofs passed through q1006. Loads
check the first W1 fragment before its BusFault. Stores precheck both W1
fragments before recording the same first-width fault. Their common
device outcome dispatch passed in q1008 and labelled reset dispatch
passed in q1009.

PMP symbolic address writes now match the generated 54-bit mask and
lock handling. The actual pmpaddr0 CSR dispatch and the arbitrary
entry 0 through 14 selected projection passed in q1008. The address
proof for entry 15 requires backing Sail slot 16 to be unlocked or
non-TOR. This invariant is absent from the current boundary relation.
The full R_pmp address-write preservation theorem passed in q1013.
The actual packed configuration CSR matches byte legalization and frames
all 64 backing slots. Its source R_pmp relation passed in q1015. The
local backing-slot guard holds at exact reset and is preserved by the
actual configuration writes checked in q1016. The pmpaddr0 CSRRW/I
typed clocked and observed matchers passed through q1016, with the
labelled reset dispatch checked in q1018.

The full-aperture aligned W1/W2 load/store fault proofs passed through
typed observation in q1018. Their device outcome dispatch passed in q1019.
These rules cover LB/LBU/SB and aligned LH/LHU/SH throughout the CLINT
window. The earlier exact split rules cover odd halfwords at the modeled
slots. The broader odd-halfword source draft is saved at
`/tmp/opencode/ScalarAccessBoardExactPmaClintOddHalfwordWindowSource-draft.v` and is outside the proof roster.
The pmpcfg0 and pmpcfg2 CSRRW/I machine execution, source retirement and
old packed readback passed in q1018. The packed configuration board
adapters were scoped out at this checkpoint.

The bounded pmpaddr CSR theorem covers all sixteen generated addresses.
It checks exact read and writeback and preserves the full source PMP
relation. The last address carries the explicit backing-slot guard.
The complete 1999-source serial build exited successfully in q1020.
Build log: `/tmp/opencode/q1020-full.log`.

### Q1021–Q1024. PMP write replay and CLINT odd halfwords

Exact labelled reset replay accepts machine CSRRW and CSRRWI for
pmpcfg0, pmpcfg2, and all sixteen pmpaddr addresses. The typed retirement
bridges recover the actual fetch and preserve the exact board boundary.
The pmpaddr15 case requires backing slot 16 to be unlocked or non-TOR.
A separate finite-schedule theorem derives this guard from reset whenever
each actual write to the backing configuration register installs a safe
slot 16 byte.

The odd halfword CLINT source and generated physical proofs cover accesses
whose two bytes fit inside the window. A load needs permission for its
first byte, which faults. A store checks both byte permissions before its
first data write faults, and its device observation uses the normalized
low byte.

Targeted serial build logs are in `/tmp/opencode/q1024-serial.log` and
`/tmp/opencode/q1024-serial2.log`.

### Q1023–Q1025. Extended reset dispatch

Odd-address LH, LHU and SH within the CLINT window now replay from typed
Sail observations in both exact reset schedules. The source observation
keeps the first rejected byte, and the device trace carries the normalized
store byte. The ordered MMIO schedule retains the same architectural trap.

Machine CSRRS, CSRRC, CSRRSI and CSRRCI now replay exactly for pmpcfg0 and
pmpcfg2. A zero source reads the old packed value and leaves the packed
configuration unchanged. A nonzero source combines its bits with the old
value before legalization. The trace-aware reset theorem can discharge the
pmpaddr15 guard directly from safe configuration writes in the schedule.

The shared reset and MMIO replay targets passed in
`/tmp/opencode/q1024-serial5.log`.

### Q1026, Q1028–Q1030. Indexed PMP set/clear and rejected accesses

The exact labelled and ordered MMIO reset replays include all sixteen
pmpaddr addresses for CSRRS, CSRRC, CSRRSI and CSRRCI. A zero source reads
back the old value without writing. The slot 16 guard applies to actual
writes to pmpaddr15. The packed configuration and indexed address
rounds now share fetch, execution, retirement and clock composition.

The same replays include S/U attempts to access the implemented PMP CSRs
and M/S/U attempts to access unimplemented pmpcfg and pmpaddr slots.
Typed rejection preserves the encoded instruction as the illegal trap
value for all six CSR instruction forms.

The updated reset and MMIO replay targets passed in
`/tmp/opencode/q1024-serial8.log`.

The full 2026-source serial proof roster passed. Build log:
`/tmp/opencode/q1030-full.log`.

### Q1027. CLINT split faults across the window and ordered PMP guard discharge

Both exact reset replays now cover typed base W4/W8 loads and stores whose
access range fits inside the CLINT window and whose native split width is
W1 or W2. The source and generated Sail fault on the first fragment.
Loads require the first read permission, and stores check every fragment
permission before the first data write. The architectural trace retains
the original fault address and the device trace carries the fragment width
and normalized store payload.

The ordered MMIO reset theorem now derives the pmpaddr15 backing slot
16 guard from reset when the schedule's events satisfy
`scalar_pmp_slot16_event_safe`. The 2033-source serial proof roster
passed in `/tmp/opencode/q1031-full.log`.

### Q1032. Packed PMP CSR write event safety

For actual Sail pmpcfg0 and pmpcfg2 writes starting with a safe backing
slot 16, every event in the packed configuration update and subsequent
readback satisfies `scalar_pmp_slot16_event_safe`. The theorem applies
to a run of `Sail.write_CSR` under the exact scalar-board physical handler.
The targeted serial build passed in `/tmp/opencode/q1032-pmpcfg-trace.log`.

### Q1033. W4 CLINT routing

An in-window W4 fragment is accepted by the Sail CLINT width decoder
at offsets 0, 0x4000, 0x4004, 0xBFF8, and 0xBFFC. At the other
in-window offsets the device returns `BusFault` and keeps its state
for either a read or a write. The width classification and rejection
theorems passed in `/tmp/opencode/q1033-targets.log`.

### Q1031. Compressed CLINT split faults

Both exact reset replays now include the ordinary and SP forms of C.LW,
C.LD, C.SW, and C.SD when the complete access fits in the CLINT window
and the native W1/W2 first fragment faults. The proof uses the actual
compressed fetch and typed Sail execution and reuses the base physical
fragment proofs. The typed observation and outcome targets passed in
`/tmp/opencode/q1033-compressed-observed.log`. Both replay targets
compiled in `/tmp/opencode/q1034-targets.log`.

### Q1034. Typed packed PMP instruction-body event safety

Actual Sail execution of CSRRW, CSRRWI, CSRRS, CSRRSI, CSRRC, and CSRRCI
against pmpcfg0 and pmpcfg2 preserves the slot 16 event condition from
a safe starting state, including the zero-source read-only cases.
The checked statements cover the instruction bodies under the exact
scalar-board physical handler. The targeted checks are in
`/tmp/opencode/q1034-targets.log` and `/tmp/opencode/q1034-modify-target.log`.

### Q1036. Split W8 with a successful first word

For a misaligned in-window W8 with native W4 fragments, an accepted
first fragment starts at the high word of MTIMECMP or MTIME. The second
fragment is rejected. The checked bus traces give a successful W4
operation followed by the fault, and the store trace retains the
completed high-word update.

The full 2042-source serial proof roster passed in
`/tmp/opencode/q1036-full.log`.

### Q1037. Base active-shell event safety

The generated active base-instruction shell produces a slot 16 safe
trace when the supplied dispatch, reentrancy, fetch, decode, and
instruction-body traces are safe. The checked composition includes
the shell's register reads and next-PC write. The full clocked round
still requires the individual certificates for its other phases.
The shell target passed in `/tmp/opencode/q1037-active-target.log`.

The canonical Sail tick has a checked safe event trace under the
scalar-board physical handler. The resulting macro theorem transfers a
safe actual `try_step` trace to the corresponding always-ticking macro
trace. The same target batch checked the base matched-fetch CLINT W8
load/store rounds that derive their accepted first-word timer from the
generic split address. See `/tmp/opencode/q1037-next-targets.log` for
those successful targets.

The compressed C.LD/C.LDSP and C.SD/C.SDSP matched-fetch rounds also
derive their timer target from the generic accepted split address.
Their dedicated target passed in `/tmp/opencode/q1036-compressed-prefix.log`.

### Q1035 and Q1039. Split W8 first-fragment and second-PMP faults

For a split W8 wholly inside the CLINT window whose first W4 is rejected
by the device, the source and generated Sail stop on that fragment.
The Bare virtual access, active execution and matched-fetch rounds
checked with the same fault address. Stores require both fragment
permissions before reaching the first device write.

When the first word is a valid timer high word and the second PMP
check denies access, the source load's trace contains the successful
first read and no second device transaction. The source store faults
before either store goes to the device. Both source results and the
first-fragment rounds passed in `/tmp/opencode/q1039-clint-targets.log`.

### Q1038. Interrupt phase event safety

The breakpoint reentrancy phase produces a safe event trace for every
starting state. Interrupt dispatch has a checked certificate when
`mie = 0`, and the generic dispatch theorem derives safety from a
safe `getPendingSet` trace. The check is in the interrupt target of
`/tmp/opencode/q1040-targets.log`.

The typed base observations for first-W4 device faults and the generated
physical load proof for second-PMP denial passed. The full 2055-source
serial roster passed in `/tmp/opencode/q1040-full.log`.

### Q1041. Successful Sail try_step trace composition

The actual successful `try_step` trace is safe if the interrupt-update
and active execution fragments are safe. The checked composition
covers counter sampling, PC and instret updates, and the retirement
event and trigger bookkeeping. The scalar-handler corollary identifies
the observed trace by determinism. The check is in the TryStep target
of `/tmp/opencode/q1041-targets.log`.

The base first-W4 device fault is included in ordered MMIO reset replay
as a fault transaction with an empty successful prefix. The load
and store retain the original fault address, and the store exposes
the normalized first word. The replay target compiled in
`/tmp/opencode/q1042-targets.log`.

### Q1039. Generated W8 second-PMP fault

The generated Sail physical load stops on the denied second PMP check
after its first timer read. The store's physical announce stops on
the denied check before issuing either store. The Bare virtual lifts
preserve the second fragment address for the architectural trap.
The store and virtual targets compiled in `/tmp/opencode/q1043-targets.log`.

### Q1044–Q1045. Compressed first-W4 replay and checked clock phases

The first rejected W4 device access is now included in ordered reset
replay for C.LD/C.LDSP and C.SD/C.SDSP. The split classification derives
the native W4 residue and identifies either a timer high-word decode or
a first-fragment decoder rejection. These targets compiled in
`/tmp/opencode/q1044-targets.log`.

The base W8 second-PMP-denial load and store matched-fetch rounds passed
with their different MMIO traces and the same second-fragment trap
address. The exact board `read_mip` and `update_mip` event certificates
passed under the board's MISA.S condition. The update certificate
covers STCE and the platform callback and can discharge that phase of
the successful `try_step` proof. These four targets passed in
`/tmp/opencode/q1045-targets.log`.

### Q1046–Q1048. Ordered reset replay for second PMP denial

Base LD/SD and compressed C.LD/C.LDSP/C.SD/C.SDSP with a timer high-word
first fragment now replay from reset when the second W4 PMP check denies.
A load retains its successful first W4 read. A store has an empty MMIO
trace because the announce phase denies before the write. Both report
the second fragment as the architectural trap value. The schedule still
projects the typed outcomes and executes in the relaxed board relation.

Machine interrupt dispatch event safety now covers nonzero as well as
zero `mie` under the exact board's MISA.S condition. The aligned fetch
shell composes certified check and access fragments. The full 2082-source
serial roster passed in `/tmp/opencode/q1048-full.log`.

### Q1049–Q1050. Full-window PMP denial and packed PMP clock traces

For Bare W8 accesses confined to CLINT and split into native W4 fragments,
the source and generated Sail paths now agree when PMP denies the first
fragment anywhere in the aperture. The load and store both retain the
original trap value and have no MMIO transactions. The ordinary and
compressed clocked store proofs also cover second-fragment PMP denial
anywhere in the aperture. The announce phase checks both fragments before
the device write and returns the second address with no MMIO transactions.
Those typed and ordered matcher targets passed in
`/tmp/opencode/q1052-targets.log`.

The packed PMP CSR clock composition covers all six write/set/clear forms.
It derives the slot 16 precondition for execute from the initial state,
the checked interrupt update, and the certified fetch. It compares the
actual retirement and clocked traces. The composition passed in
`/tmp/opencode/q1051-targets.log`. The update/sample register frame, PMP
lookup trace, and split fetch shell also passed their targeted builds.

### Q1051–Q1053. Certified ordered replay and narrow split stores

The certified schedule theorem derives the accepted input, event safety,
and the next slot 16 guard at each boundary. Its reset corollary supplies
the initial guard. The exact ordered MMIO replay checks a schedule whose
round certificates can depend on that guard and returns the projected
outcomes, ordered MMIO traces, final relation, and final slot 16 guard.

The full-aperture second-PMP-denied W8 store matcher is part of the checked
labelled dispatcher for ordinary and compressed stores. Source and
generated physical leaves also check stores split into W1/W2 when PMP
denies any fragment after allowing all preceding fragments. The
announcement stops at that address and produces no device transactions.
These targets passed in `/tmp/opencode/q1053-targets.log`; that targeted
batch also reported a separate board-fetch proof error.

The full 2111-source serial roster passed in `/tmp/opencode/q1054-full.log`.
Ordered reset replay now includes first-PMP-denied W8 loads and stores
for LD/SD and C.LD/C.LDSP/C.SD/C.SDSP across the CLINT window. No MMIO
operation takes place, and the trap value is the original access address.

### Q1054–Q1055. Exact fetch and all indexed PMP CSR event certificates

The exact machine-mode Bare fetch proof now builds its aligned W4 or
two-W2 physical reads from the RAM, PMP, PMA and HTIF premises. It
certifies the actual fetch trace used by the packed PMP CSR clock proof.

All sixteen indexed PMP address CSR instructions now have checked
read/write and successful typed execution event certificates for the six
write/set/clear forms. Their clock composition uses the regular
interrupt, decode, retirement and clock phases with a certified fetch.
The indexed CSR certificate itself needs only the implemented index
bound for PMP slot contents. Source/Sail equality of a pmpaddr15 write
still needs the backing slot 16 guard, which is tracked by schedule
replay. The exact fetch and indexed clock targets passed in
`/tmp/opencode/q1055-targets.log`.

The full 2137-source serial roster passed in `/tmp/opencode/q1056-full.log`.
The roster covers ordinary and compressed ordered MMIO matchers for
in-window narrow splits. Store cases use the earliest denied W1/W2 PMP
fragment and perform no MMIO writes. The load cases use a denial of the
first W1/W2 PMP fragment and perform no MMIO reads. The exact trap value
is the denied fragment's address. The classification and dispatcher
that derive these cases from permissions remain in check.

The strengthened exact-board fetch setup carries the fetch domain,
machine privilege, and ELP from the incoming state through interrupt
update, retirement sampling, and actual fetch. The packed and indexed
PMP clock proofs use this setup. The general exact-board CSR certificate
now constructs a safe scheduled round from the certified execute and
active phases. Its retirement and clock traces come from the checked Sail
programs and the one-tick input condition. The corresponding Q1056
targets passed before the narrow store classification target.

### Q1057. Typed PMP CSR round certificates

The exact-board certificate now handles each typed packed PMP configuration
and indexed PMP address CSR write, set and clear form. It derives the round's
slot 16 event safety from the initial RAM-fetch domain, machine privilege,
ELP and the actual Sail phase runs. The packed configuration certificate
uses the incoming slot 16 guard. The indexed-address certificate uses the
implemented CSR index bound and certifies the trace without that guard.
The source/Sail relation still tracks the backing slot guard for pmpaddr15
writes. The typed certificate compiled in
`/tmp/opencode/q1057-targets.log`.

The full 2146-source serial roster passed in
`/tmp/opencode/q1058-full.log`. It includes the typed PMP CSR round
certificates, classified narrow loads and classified W8 stores. Each
of those CLINT classifiers covers the ordinary and compressed forms.
The classified dispatcher still depends on the complementary store
and load classifiers.

### Q1058. Canonical PMP CSR active phase

The checked canonical constructor assembles the actual Sail active run
from interrupt dispatch, reentrancy, fetch and typed execute results.
The packed and indexed CSR corollaries now derive the one-round
certificate from these phase runs without a supplied active-phase run
or outcome. Both canonical targets passed in
`/tmp/opencode/q1058-targets.log`. The schedule replay corollary
depends on this construction and is being checked separately.

### Q1059. Classified CLINT split branches in ordered replay

The full 2155-source serial roster passed in
`/tmp/opencode/q1059-full.log`. The exact labelled MMIO dispatcher
now accepts the classified narrow and W8 word-split inputs for ordinary
and compressed loads and stores. The classifiers select the branch
from PMP permissions and CLINT register decoding. They preserve any
successful first read or write before a later rejection and distinguish
PMP denials that produce no device request. The compiled geometry
theorem derives the narrow or two-W4 shape from an in-window misaligned
address and width. Its observed round adapters are in check.

### Q1058–Q1059. PMP CSR certificates threaded through reset replay

The checked exact reset replay for a schedule of packed or indexed PMP
CSR instructions now obtains each round's event safety from the actual
Sail phase witnesses and the guard established at the previous
boundary. It returns matching source observations, ordered MMIO,
final memory and the final slot 16 guard. This corollary still takes
the existing labelled replay input for each round. The subsequent
corollary that derives that input from the typed phases is in check.
The certified reset replay compiled in
`/tmp/opencode/q1059-targets.log`.

### Q1060. CLINT geometry and aligned PMP faults in reset replay

The full 2177-source serial roster passed in
`/tmp/opencode/q1060-full-retry.log`. For an in-window misaligned
load or store, the ordinary and compressed matchers now derive the
split shape from the permitted width and the address alignment, then
replay the ordered MMIO trace for the resulting PMP and device path.
Aligned ordinary and compressed operations whose PMP check denies
access also enter the ordered reset replay. Their trap value is the
original address, and the device trace is empty.

### Q1061. PMP CSR reset replay derived from observed phases

The typed PMP CSR reset replay now derives both the observed labelled
input and the guarded event certificate from the actual Sail phase
witnesses. The schedule specifies a fixed tick and disables forced
wait exit; the proof uses the actual fetch, CSR execution and interrupt
phase runs. The result retains exact outcomes, ordered observations,
the source lift and slot 16 safety at every boundary. This corollary
passed in `/tmp/opencode/q1060-targets.log`. Separate checked lemmas
cover the Illegal Instruction execute trace of denied and unimplemented
PMP CSR operations and lift safety through the outer exception control
given a safe handler trace.

The full 2180-source serial roster passed in
`/tmp/opencode/q1061-full.log` with the phase-derived reset replay,
the denied PMP CSR execute safety lemma and the outer exception control
safety lemma.

### Q1062. Native CLINT rejection and nonretiring PMP phases

The full 2190-source serial roster passed in
`/tmp/opencode/q1062-full.log`. The native CLINT decoder classifies
aligned widths and register offsets. Checked source and generated
store paths retain the singleton rejected write through ordinary and
compressed matched-fetch rounds. The native load path has checked
source and generated physical proofs. The PMP certificate also covers
the actual denied active phase and the generic nonretiring
instruction shell given certified trap-handler phases.

### Q1063. Aligned CLINT fault classification in ordered replay

The full 2202-source serial roster passed in
`/tmp/opencode/q1063-full.log`. The aligned ordinary and compressed
load and store classifiers derive the exact fault case from the
native PMP check and CLINT decoder. PMP denial has an empty device
trace. When PMP allows an unsupported width or register offset, the
trace contains the singleton rejected read or write. The Machine
synchronous trap core now has a checked slot 16 certificate. The
delegation and complete Machine PMP trap round remain in check.

### Q1064. Checked CLINT aperture load faults and exception delegation

The full 2208-source serial roster passed in
`/tmp/opencode/q1064-full.log`. The geometry proof covers positive
scalar accesses up to eight bytes at either CLINT aperture edge.
A crossing fails the Sail PMA check before any CLINT transaction.
The Bare load proof and its ordinary and compressed observed-round
matchers preserve the empty ordered device trace. Aligned accepted
load and store addresses also have checked CLINT register classifiers.
The PMP exception delegation trace now preserves slot 16 safety.

### Q1065. Checked Machine exception trace and native CLINT route cases

The full 2211-source serial roster passed in
`/tmp/opencode/q1065-full.log`. The Machine exception wrapper preserves
slot 16 safety through actual delegation, synchronous trap handling
and the generated next-PC write. The observed unimplemented PMP phase
also determines the architectural outcome. The native CLINT route
classifier distinguishes PMP denial, permitted decoder rejection and
permitted access to a supported register.

### Q1066. Unified CLINT aperture routing and successful native loads

The full 2215-source serial roster passed in
`/tmp/opencode/q1066-full.log`. One classifier covers all scalar
load and store ranges that touch the CLINT aperture. It identifies
PMA denial across either edge and splits interior ranges by
alignment, PMP and decoder result for native accesses, and by
fragment width for misaligned accesses. Ordinary and compressed
native load replay now derive the accepted register from the decoder
and record the exact singleton ordered read. The ordinary store
proof also derives its register and exact singleton ordered write.

### Q1067. CLINT aperture edge branches in ordered reset replay

The full 2217-source serial roster passed in
`/tmp/opencode/q1067-full.log`. Ordinary and compressed loads and
stores that cross either CLINT edge now dispatch directly in the
ordered reset replay. The observed rounds retain the architectural
fault address and an empty device trace. A source theorem also
covers every misaligned Bare load intersecting CLINT, using the
crossing PMA denial or the applicable interior split proof.

### Q1068. Native CLINT success in ordered reset replay

The full 2219-source serial roster passed in
`/tmp/opencode/q1068-full.log`. Ordinary and compressed aligned
load and store rounds now use the native decoder to select the
register in the labelled ordered replay. The successful cases retain
their single ordered device transaction and, for stores, the exact
device state update. The unified Bare source store proof covers
misaligned requests intersecting either aperture edge and all
interior split cases, including a committed prefix before faulting.

### Q1069. Whole-aperture Bare source and exact Machine PMP round

The full 2226-source serial roster passed in
`/tmp/opencode/q1069-full.log`. Every scalar Bare load or store
intersecting CLINT now has a source execution and ordered bus
route witness. In the aligned case the PMP and decoder results
compute the access outcome. In the misaligned case the source
execution traps, preserving the ordered effects of any accepted
device prefix. The exact Machine unimplemented PMP CSR certificate
uses the actual interrupt, fetch and execute phases and the
nonretiring handler and tick to prove slot 16 event safety for the
round. The Supervisor synchronous trap core and exception wrapper
also passed their event-safety proofs.

### Q1070. Mixed PMP and certified MMIO replay

The full 2229-source serial roster passed in
`/tmp/opencode/q1070-full.log`. Exact replay from reset now accepts
typed successful PMP CSR phases, Machine unimplemented PMP CSR
phases, and any labelled MMIO round with a slot 16 certificate.
The replay produces ordered source observations and proves final
memory and boundary correspondence and the final slot 16 guard.
The lower-privilege denied PMP active-phase observation and ordinary
pending interrupt dispatch safety also passed. The Bare misaligned
load theorem now exposes the exact ordered device prefix for crossing,
narrow-fragment and two-word cases.

### Q1071. Translated aligned CLINT faults and Bare lower-privilege fetch

The full 2235-source serial roster passed in
`/tmp/opencode/q1071-full.log`. The translated aligned source load
and store proofs preserve the original virtual fault address and the
post-walk TLB. They give the exact ordered translation prefix followed
by either no device transaction on PMP denial or a rejected device
transaction after PMP permission. The aligned generated store rejection
proof applies to the physical continuation without requiring Bare mode.
The Supervisor and User Bare fetch certificates derive exact slot 16
event safety for W4 and split-W2 instruction fetches.

### Q1072. Shared generated CLINT physical access

The full 2237-source serial roster passed in
`/tmp/opencode/q1072-full.log`. The Bare aligned CLINT load and store
faults reuse the physical continuations for their translated
counterparts. The translated store continuation composes the actual
address-translation run, with distinct pre- and post-translation
states, with the physical store fault. Ordinary Machine and Supervisor
illegal-instruction rounds now have a fixed-clock slot 16 certificate
through the actual trap handler.

### Q1073–Q1075. Physical MMIO addresses and virtual trap values

The ordered MMIO load fault rule accepts a physical fault transaction
and an independent architectural trap value. Existing same-address
proofs keep their original lemma interface. The translated CLINT load
checks cover a rejected device read and a successful native W4/W8
read, with an exact source and generated read-only page walk. The
shared projection removes the served RAM walk from MMIO and retains
the ordered device suffix. The generated store success leaves check
the selected native write, post-write device state, and composition
after translation.

The async interrupt shell and actual Machine and Supervisor trap
handlers passed the slot 16 event-safety checks. The PMP CSR round
certificate now also derives the guard for actual denied Bare
Supervisor and User rounds with either a privilege-denied or an
unimplemented PMP CSR. The serial rebuild of the ordered replay
dependents is in progress.

### Q1076. Verified translated CLINT and pending-interrupt checkpoint

The full 2252-source serial roster passed in
`/tmp/opencode/q1076-full.log`. The proof audit checked 263 touched
sources. The roster includes the generated accepted CLINT store for
native W4/W8 after translation, the rejected aligned load after a
read-only walk, and the actual exact pending-interrupt certificate
and its labelled replay phase. The next targeted batch extends the
translated access proofs toward observed replay and checks the WFI
and MRET phase certificates.

### Q1077. Checked WFI replay and translated split-store source

The targeted checks in `/tmp/opencode/q1076-targets.log` and
`/tmp/opencode/q1077-targets.log` establish the actual WFI idle, wake,
entry and clock phases. The mixed replay now matches these rounds
alongside PMP CSR accesses and pending interrupts, and threads the
slot 16 guard across the schedule. The ordered replay accepts a union
of checked matchers and can append schedules at an identical Sail
state and memory boundary. The MRET and SRET round work is tracked
separately from these WFI checks.

The translated ordinary aligned store fault now checks through the
actual fetched macro. The source narrow-split and two-W4 store
proofs keep the served walk and the original virtual fault value.
A first or second PMP denial issues no store to CLINT, a first decode
rejection issues one faulting write, and a second decode rejection
keeps the first accepted write and changed CLINT state. The updated
aligned translated load bridge pairs both PMP denial and CLINT
decoder rejection with an actual read-only walk. The native success
and observed matchers are under targeted verification.

### Q1078. Verified mixed WFI and translated CLINT checkpoint

The full 2277-source serial roster passed in
`/tmp/opencode/q1078-full.log`. The proof audit checked 288 touched
sources. The roster includes the mixed replay of actual WFI entry,
waiting and wake, the ordinary aligned translated CLINT store fault
through a complete fetched macro, and the narrow and W8 translated
split-store source classifications. The actual generated Sv39 walk
bridges for aligned CLINT load and store preserve the source device
result. MRET and SRET instruction bodies now have checked slot 16
trace safety. Their exact round endpoint and mixed replay adapters
are under targeted verification.


### Q1079. Translated CLINT load fault round

The verified 2279-source roster adds the following proof modules.

- `ScalarAccessBoardExactPmaClintTranslatedAlignedLoadFaultRound.v`
  composes aligned translated CLINT reads that fault with the generated
  exact-board source round.
- `ScalarAccessBoardExactPmaClintTranslatedMisalignedLoadFirstSource.v`
  ties a first-fragment failure to the original virtual address while
  retaining the completed translation and its TLB effects.


### Q1080. Typed mixed xRET and concrete aligned witness extensions

The 2294-source checkpoint includes exact clocked MRET and SRET
certificates and their combined reset replay. The MRET certificate
identifies the final privilege from the original MPP field.

- `ScalarAccessExactBoardAlignedPhaseWitnesses.v` constructs exact
  aligned Bare fetch, interrupt sampling, and zero-MIE dispatch.
- The aligned WFI and PMP denial phase witnesses instantiate instruction
  fetch with the encoded WFI or denied CSR operation. The configured
  MRET prefix theorem appends MRET and the actual User denial.
- The translated CLINT fragment-geometry proof bounds a first page
  fragment relative to the CLINT aperture. The narrow split load proof
  reports a first-fragment fault while preserving the original virtual
  trap address. The physical and virtual narrow split store proofs
  construct the generated failed address-check runs.


### Q1081. Translated store success and fault adapters

The verified 2301-source roster contains both ordinary aligned translated
CLINT store adapters. The success adapter matches system tick and timer
effects through the generated Sail program. The fault adapter retains the
virtual trap address and observes the rejected physical request when it
reaches CLINT. The checked load success source round includes the exact
payload and destination update. The load observation adapters and combined
reset matcher are in the next targeted build.

### Q1082. Translated load fault and split store fragments

The 2305-source roster includes the ordinary aligned translated CLINT load
fault observation and labelled matcher. It also checks the narrow split
store PMP denial after an actual Sv39 walk, physical device-address
rejection, and virtual first-range failure with an arbitrary trailing
range list. The touched-source audit covered 316 files.

### Q1083. WFI, MRET endpoint and translated CLINT faults

The verified 2316-source roster includes a slot 16 certificate for the
generated Sail forced Supervisor WFI trap and a register-derived
interrupt sampler and wake decision. It also checks the actual MRET
endpoint frame used for aligned User PMP denial, the compressed aligned
translated store fault matcher, the ordinary W8 split load fault branches,
and the virtual narrow split store device bridge. The audit checked 327
touched proof sources.

### Q1084. User fetch transport and translated first-fragment classification

The verified 2325-source roster derives the aligned User PMP CSR denial
from an actual configured MRET prefix, including the User Bare fetch
domain and preserved SXL. It checks WFI idle/wake classification and
the scheduled Supervisor TW trap label on the handwritten side. It
also includes compressed aligned translated store success at the
source boundary, generated narrow split store device rejection after
the walk, and the first-range translated load classification. The audit
covered 336 touched proof sources.

### Q1085. Compressed translated observations and W8 first-store faults

The serial roster build passed all 2336 proof sources and the audit
covered 347 touched proof sources. The compressed
aligned translated CLINT load fault and successful store now have checked
source observation adapters. The ordinary narrow split store has a
matched-fetch source round through the first failing fragment. The W8
split store proofs cover physical and virtual first-fragment PMP denial
and device rejection. The accepted first timer-word store threads the
updated device state forward. The generated Sail forced Supervisor WFI
step has an illegal-instruction macro observation and a slot 16 certificate.

### Q1086. Ordinary translated replay and the scheduled WFI trap label

The serial roster build passed all 2346 proof sources and the audit
covered 357 touched proof sources. The ordinary aligned translated CLINT
replay composes the checked read and write success and fault matchers.
The generic reset replay composes typed xRET rounds with any labelled
MMIO matcher whose rounds supply slot 16 certificates. The scheduled
Supervisor WFI trap now has the same illegal-instruction label on both
sides with the fixed board input. The verified translated first-fragment
proofs include the accepted timer-word read, the generated accepted
first write, and a native-width physical read fault.

### Q1087. Compressed translated replay and the concrete reset WFI prefix

The serial roster build passed all 2358 proof sources and the audit
covered 369 touched proof sources. The ordinary and compressed aligned translated CLINT load and store success and fault
matchers now compose with typed xRET in the exact reset schedule. The
concrete reset WFI instruction supplies actual entry and idle rounds to
the certified schedule. The ordinary narrow translated split store has a
checked labelled replay matcher. The W8 store case in which the first
timer write succeeds and the later fragment faults carries the generated
walk trace, updated timer, and post-walk register frame. Aligned CSR
phases, EPC observation, and the concrete zero-destination CSR execute
adapters also passed.

### Q1088. Reset TOR configuration and exact WFI schedule labels

The serial roster build passed all 2361 proof sources and the audit
covered 372 touched proof sources. The reset TOR setup computes the
three source CSR updates for `pmpaddr0`, `pmpcfg0`, and `mepc`, and
proves that the resulting execute-only TOR entry admits the selected
User word fetch. The handwritten forced-WFI macro produces the
illegal-instruction trap under the explicit forced-exit input. The
certified reset WFI prefix now fixes its generated schedule labels to
`HWfiEntered` and `HWfiIdle`. The translated CLINT first-store
classifier separates first-fragment failure from the admitted timer
write.

### Q1089. Reset WFI replay and translated split memory observations

The serial roster build passed all 2375 proof sources and the audit
covered 386 touched proof sources. The WFI reset witness now replays
the entry and idle labels against the source system, and establishes the
final boundary, retained memory, and slot 16 trace safety. The generated
scheduled Supervisor WFI trap establishes a related architectural
endpoint under the explicit force-exit input and trap premises. The
combined forced-trap macro is in the next build.

Typed xRET replay now also admits both ordinary and compressed narrow
translated split-store faults. The verified translated first-load
proofs cover the admitted timer read and native-width early fault over
a trailing range list. The accepted first-store physical proof shows
payload identity, the exact source transaction, and the generated timer
update. The W4 high-load fault adapters cover source and Sail rejection
after the first successful fragment. The checked TOR prelude phases
derive actual generated rounds from their configured register state.
The AUIPC and `mepc` body proofs establish slot 16 trace safety.

### Q1090. Scheduled WFI endpoint and generated translated range adapters

The serial roster build passed all 2380 proof sources and the audit
covered 391 touched proof sources. The paired forced Supervisor WFI
macro establishes the source and Sail illegal-instruction label,
architectural endpoint correspondence, and slot 16 certificate under
the scheduled force-exit input. The exact `mepc` CSRRW certificate
combines fetch, CSR body, and postlude.

The generated translated first-load adapters now derive the page-walk
run, native first-range fault, and accepted first CLINT timer read,
with the frame outside the translated cache. The physical low store
chunk adapter expresses the exact accepted or rejected device result
for a native-width request. The accepted first-load source theorem
also exposes its exact CLINT response for the high-fragment
composition.

### Q1091. Closed WFI image and two-range CLINT store rejection

The serial roster build passed all 2386 proof sources and the audit
covered 397 touched proof sources. The concrete WFI reset image replays
the entry and idle rounds with the same labels, related final states
and memory, and safe slot 16 traces. The translated CLINT first-store
device rejection now has physical, virtual, and paired proofs over a
genuine two-range plan. It retains the page-walk prefix, preserves
memory and devices at rejection, and uses the original virtual address
as the trap value. The generic nonstandard first-load physical fault
and the second-load boundary alignment after translation also passed.

### Q1092. Concrete TOR image and generated cross-page frame

The serial roster build passed all 2391 proof sources and the audit
covered 402 touched proof sources. The generalized actual reset AUIPC
round loads x5 with either the RAM base or the next page, preserves the
configuration registers, and carries a slot 16 certificate. The
concrete TOR reset image checks each of its six instruction words at
the intended fetch address, including the User-mode PMP CSR probe.
The actual CSR and xRET rounds are tracked in the following build.

The finite waiting theorem composes any number of actual idle rounds
from an exact waiting boundary with interrupts disabled. The split
load proof pairs an accepted first CLINT read with a fault on the
second translated range. The W8 store classifier now also exports
the register frame after the actual translation and timer write.

### Q1093. Finite reset WFI and TOR setup certificates

The serial roster build passed all 2398 proof sources and the audit
covered 409 touched proof sources. The concrete WFI reset image now
runs through entry and any finite number of disabled-interrupt idle
rounds, with consecutive step indices, the source silent-step
closure and a related final boundary. The three TOR setup CSR
admissions carry slot 16 certificates and frame unmodified registers
at their clocked endpoints. The four Machine instructions in the
image have PMP flash fetch admission, and the source setup preserves
SATP. The ordinary translated CLINT load now matches the first native
range fault at the real instruction boundary. The nonstandard-width
virtual first-fragment path and the accepted first timer write with
a compatible continuation also passed. The full TOR replay and the
two-walk high-fragment fault remain in progress.

### Q1094. Matched translated CLINT instructions and replay certificates

The serial roster build passed all 2403 proof sources and the audit
covered 414 touched proof sources. The ordinary translated CLINT load
first-range fault now supplies a labelled observation. The ordinary
translated W8 split store now matches the real instruction boundary
for a committed timer write followed by a high-fragment fault.
The access-generic second-range geometry connects the source split
address and translated physical word width. The TOR matcher combines
existing PMP and MRET admissions with the pure RAM upper instruction.
The exact waiting boundary gives a slot 16 certificate for one
disabled-interrupt idle step. The concrete six-round TOR composition
and the translated W8 split-store observed adapter remain in progress.

### Q1095. Two real CLINT page walks and finite WFI trace safety

The serial roster build passed all 2411 proof sources and the audit
covered 422 touched proof sources. The compressed translated CLINT
load matches the native first-fragment range fault with a labelled
observation. Its source counterpart classifies native and nonstandard
widths and gives the corresponding device suffix. The successful
first load followed by a high-fragment fault now has two independently
reflected RAM page walks, the post-walk TLB relation and a register
frame. The accepted high-fragment word geometry limits native reads to
MSIP0 or the low word of MTIMECMP0. The first-store source classifier
covers PMP and decoder rejection after a real walk, and the accepted
timer write followed by a high-page translation fault has a checked
Sail composition. Any finite exact WFI idle suffix with zero mie has
slot 16 safe traces and preserves the guard. The reset-entry safety
composition and the concrete TOR schedule remain in progress.

### Q1096. Actual three-round TOR CSR setup

The serial roster build passed all 2414 proof sources and the audit
covered 425 touched proof sources. The TOR machine-ready boundary
gives the exact aligned Bare RAM fetch domain and preserves the
unmodified controls through each CSR round. The three actual PMPADDR0,
PMPCFG0 and MEPC rounds now compose from the post-AUIPC boundary,
including consecutive PCs, the final MEPC target and the pre-MRET
register frame. The concrete reset-to-AUIPC connection and the
MRET/User-denial tail are still under targeted checking.

### Q1097. Actual MRET and User PMP CSR denial tail

The serial roster build passed all 2415 proof sources and the audit
covered 426 touched proof sources. The TOR tail now constructs an
actual MRET into User mode and the actual aligned Bare fetch of the
denied PMP CSR, with both generated macro runs and the typed privilege
trap phases. Connecting this tail and the three certified CSR rounds
to the concrete cold-start AUIPC is still under targeted checking.

### Q1098. Exact WFI wake trace certificate

The serial roster build passed all 2416 proof sources and the audit
covered 427 touched proof sources. A waiting exact board boundary
with pending enabled interrupts now implies slot 16 safety for every
matching unforced macro run. The proof derives the actual sampled wake
decision from the source pending interrupts and uses the existing
generated wake trace certificate. The combined idle/wake classification
and the finite reset-entry trace safety composition remain in progress.

### Q1099. Six cold-reset TOR rounds and translated split access

The serial roster build passed all 2430 proof sources and the audit
covered 441 touched proof sources. The cold-reset TOR image executes
AUIPC, the PMPADDR0, PMPCFG0 and MEPC writes, MRET, and the User PMP CSR
denial in six actual generated physical macro runs. The shared label
list for the source and Sail schedules remains under targeted checking.
The WFI trace certificate now handles both idle and wake at any exact
waiting boundary. From reset, WFI entry followed by any finite number of
idle rounds has safe slot 16 traces and preserves the slot guard.
Ordinary and compressed W8 loads pair the first CLINT read with a
second translated access fault, and the compressed proof also projects
the complete labelled MMIO observation. Both instruction formats have
a matched first-fragment decoder-range case. A separate generated
composition handles an accepted first read followed by a high-page
translation fault. The ordinary W8 store now has the labelled MMIO
observation for a committed first timer write followed by a fault.

### Q1100. Ordinary split-load projection and translated store phases

The serial roster build passed all 2435 proof sources and the audit
covered 446 touched proof sources. The ordinary W8 CLINT load now
matches the labelled MMIO observation for the accepted first read
followed by a translated high access fault. The ordinary and compressed
native first-fragment decoder faults share a certified replay adapter.
A separate round fragment realizes the accepted first read and failed
high-page translation from actual page walks, including the last TLB
state. On the store side, an actual low-page walk and CLINT write now
compose with the post-write device and cache relations. The source
high-word fault lemma distinguishes PMP denial and CLINT decoder
rejection after successful translation. The high-page store
compositions and the complete split-load schedules are still in
targeted checking.

### Q1101. Bidirectional WFI rounds and exact translated fault observations

The serial roster build passed all 2442 proof sources and the audit
covered 453 touched proof sources. The WFI waiting round works in both
directions at an exact boundary, with the outcome determined by the
sampled pending interrupts. Both directions preserve the slot 16 guard
and memory, and match the actual source clock tick and trace. The TOR
round outcomes record five retirements and the exact User illegal
instruction trap. The common reset replay is still under targeted
checking. Ordinary and compressed translated CLINT first-fragment load
faults now have complete labelled MMIO observations. The compressed
W8 store matches the actual split round, including its committed first
write. Separate store proofs classify first-fragment PMP and decoder
rejection and compose the generated word-store fault fragment.

### Q1102. Actual translated split-load walks and WFI schedule replay

The serial roster build passed all 2451 proof sources and the audit
covered 462 touched proof sources. A supplied admissible WFI waiting
schedule now replays through related exact source board states and
preserves the slot 16 guard. A source schedule projection retains the
Hart and MMIO labels of a supplied ordered replay. The ordinary and
compressed translated split-load rounds now handle a successful first
CLINT read followed by a high-page translation fault. A separate
composition pairs two successful CLINT reads through both actual page
walks and preserves both device requests. The first- and second-range
split-load access faults share an ordinary and compressed replay
adapter. The compressed W8 split store now matches the complete
labelled MMIO observation, including the committed first write.

### Q1103. Common cold-reset TOR replay and translated CLINT observations

The serial roster build passed all 2460 proof sources and the audit
covered 471 touched proof sources. The six actual TOR runs from cold
reset now form a certified schedule and a common replay with a shared
label list, a silent relaxed-board schedule and slot 16 safety. The
concrete values of the shared labels are still under targeted checking.
Any supplied labelled exact source WFI waiting step now matches an
actual Sail round, with the same outcome, memory and final wait flag.
Ordinary and compressed split loads have complete labelled observations
for first-word success followed by high-page translation failure. The
compressed split store handles first-fragment PMP or decoder rejection.
The ordinary store composes the committed low CLINT write and the
high-page translation failure through actual walks. The split-load
success setup and the high-side CLINT read composition are also checked.

### Q1104. Typed six-round TOR schedule and bidirectional WFI schedules

The serial roster build passed all 2474 proof sources and the audit
covered 485 touched proof sources. The actual cold-reset TOR schedule
has five retirements and a final User illegal-instruction trap. The
trap value is the zero-extended CSR encoding 0x3a002073. A separate
projection retains the common source Hart and MMIO labels and the
final RAM equality. Any admissible finite Sail WFI waiting schedule
now has a source replay with the same Hart outcomes, step numbers and
sampled times. Conversely, a supplied exact source waiting schedule
has a generated replay with slot 16-safe traces. The fuel-bounded
construction stops on the first wake and preserves the exact board
relation and physical memory. The ordinary and compressed CLINT
split loads now have complete matched success rounds. Both store
formats have first-fragment decoder or PMP fault observations, and
the ordinary store also has a complete observation for a committed
first write followed by a high-page translation fault. A source
lemma composes two successful CLINT writes across virtual pages.

### Q1105. Shared WFI source labels and next-sample timer wake

The serial roster build passed all 2476 proof sources and the audit
covered 487 touched proof sources. The WFI schedule projects to the
shared exact source relation with empty bus and device observations
on every waiting round. At an exact waiting boundary with only the
machine timer interrupt enabled, a CLINT comparison that becomes true
after one tick now gives actual generated idle and wake rounds.
The proof gives consecutive step numbers, both sampled clock values,
the source endpoint after two CLINT ticks, unchanged ROM and RAM,
and slot 16-safe traces with the guard preserved. The closed reset
labelled waiting schedule, compressed high-page store fault, and
two successful translated device writes are in targeted checking.

### Q1106. Exact TOR source labels and successful translated load observations

The serial roster build passed all 2484 proof sources and the audit
covered 495 touched proof sources. The cold-reset TOR source replay
has the five retirement labels and the exact User illegal-instruction
label with trap value 0x3a002073, and preserves the reset RAM image.
Ordinary and compressed translated W8 loads now record both successful
CLINT reads in order. The compressed W8 store has the actual round
and complete observation for a committed low CLINT write followed by
a high-page translation fault. A separate generated composition pairs
the low CLINT read with a successful translated high RAM read. The
second successful CLINT store fragment is checked, with its full
two-walk composition still in targeted checking. For WFI with all
interrupt enables clear, the exact source and Sail waiting schedules
exhaust the supplied budget with precisely that many idle labels,
with consecutive step numbers and all sampled clock values.

### Q1107. Common reset WFI labels and mixed CLINT/RAM split load

The serial roster build passed all 2489 proof sources and the audit
covered 500 touched proof sources. From reset, WFI entry and any finite
idle suffix now share exact source and generated Hart labels and retain
the source device projection. The proof gives the sampled times and
step numbers and preserves slot 16 safety. The source-to-Sail WFI
theorem now constructs a schedule with the proved input clock and
waiting-state conditions. The next-sample timer wake also has a
matching exact source schedule. The generic certified matcher now
projects entire reset schedules to exact source labels. The ordinary
translated W8 load has a complete matched round for a low CLINT read
and a high RAM read. The store composition pairs an actual low CLINT
write with a high word access fault after successful translation.

### Q1108. First timer wake and mixed split-load completion

The serial roster build passed all 2494 proof sources and the audit
covered 505 touched proof sources. When only MTIE is enabled, the
first sampled CLINT comparison that asserts the timer interrupt now
determines the exact finite shared schedule with one idle per earlier
sample and a final wake. The proof gives the step numbers, clock
samples and slot 16 safety. The compressed translated W8 load has the full round
for a low CLINT read followed by a high RAM read, and the ordinary
form records the single device transaction in its complete
observation. Both ordinary and compressed successful two-CLINT loads
and high translation faults now project to the common source-labelled
relation. The generated high RAM store fragment is also checked after
a committed low CLINT write.

### Q1109–Q1110. Safe typed TOR replay and translated store composition

The serial roster build passed all 2503 proof sources and the audit
covered 517 touched proof sources. The cold-reset TOR schedule gives
the six exact typed outcomes, slot 16-safe events on each round and the
final slot 16 guard. Its six observed instruction forms supply fetch-only
source rounds with empty MMIO projections, using the original observed
interfaces as wrappers. The full reset composition with the empty
device projection is in targeted checking.

Ordinary and compressed CLINT-to-RAM split loads now match exact source
observations and compose with reset replay. A shared generated word-pair
load composition admits a RAM first read followed by a device read after
the second translation. Both successful translated CLINT writes now
compose through the two actual walks with their exact ordered device
transactions. The translated mixed store also composes a committed
CLINT write with a later RAM write. The ordinary and compressed
instruction round wrappers for these store results are queued.

### Q1111. General WFI wake and two successful translated device stores

The serial roster build passed all 2517 proof sources and the audit
covered 531 touched proof sources. The first nonzero pending
interrupt sample now determines the exact WFI idle prefix and final wake
for the full enabled interrupt mask. Each round preserves the slot 16
guard, and the proof gives the sampled clocks and step numbers.

Ordinary and compressed W8 stores that complete both CLINT fragments
have exact generated rounds and source observations. The observations
preserve both writes in order through the two page-table walks. The
reverse mixed load establishes the ordered physical effects of a low RAM
read followed by a high CLINT read from two actual page-table walks.
The ordinary and compressed mixed-load rounds are checked, and the
ordinary observation records the high CLINT read. The compressed
observation and joint reset replay are in follow-up checking. When
translation succeeds but the high word access faults after the low
CLINT write, both generated instruction rounds are checked and the
compressed form has a complete source-matched observation.

### Q1112. Cold-reset TOR replay with empty device observations

The serial roster build passed all 2528 proof sources and the audit
covered 542 touched proof sources. The six cold-reset TOR rounds
have five exact retirements and the exact User illegal-instruction trap.
All six rounds have an empty source MMIO projection, and the final RAM
is the original reset image. The generic fetch-only schedule carries
these conclusions from each exact instruction phase. Labelled source and
generated schedules can now be appended at a checked common boundary.

The reverse mixed split load records the single CLINT read after the
low RAM read in both ordinary and compressed instruction rounds. Its
shared matcher supports source-labelled replay from reset.
A shared two-walk load proof preserves the completed low CLINT read
when the high word access faults. The high RAM protection and missing
PMA branches instantiate that proof in the next batch.

A shared two-word store round abstracts the successful ordinary split
store after fetch. A mixed-store drain lemma maps committed device
transactions and the remaining RAM update through the source silent
system steps.
Both ordinary and compressed high word fault observations now preserve
the completed low CLINT write and the exact virtual trap address.

### Q1113. WFI compare deadline, finite execution budget and boot prefix

The serial roster build passed all 2542 proof sources and the audit
covered 556 touched proof sources. The first possible CLINT timer
wake is derived from the unsigned counter and compare registers. An
already-expired comparison wakes on the first sample. A future comparison
wakes after precisely the counter difference, with no overflow before
that sample. The matched schedule accounts for every clock advance and
preserves ROM and RAM.

For any quiet pending-mask interval the exact schedule exhausts its
execution budget with idle labels and the corresponding waiting Hart
state. With a first pending sample, the exact schedule uses the smaller
of the budget and the first wake length. A certified boot prefix can now
be followed by the timer wake while retaining every source and generated
outcome, the sampled clocks and slot 16 safety.

The six checked TOR phases can be combined with any existing exact
board matcher while giving an empty MMIO observation for the added
rounds. For split loads, two actual page-table walks now connect a
completed low CLINT read to a high RAM PMP rejection or to a missing
high PMA mapping. Both branches retain the low device observation and
the high virtual fault address.

The ordinary and compressed split-load and split-store trap rounds now
share checked high-fragment access fault proofs. The reverse RAM-to-CLINT
store has a checked source execution theorem that records both effects in
order.

### Q1114. WFI timer entry and translated split-access replay

The serial roster build passed all 2550 proof sources and the audit
covered 564 touched proof sources. An actual WFI fetch and entry
can now run through to the first machine-timer wake with exact round
labels, clocks, and final memory. With only supervisor timer interrupts
enabled, the wait ends at the first qualifying STIMECMP sample. With
both timers enabled, the first pending sample is the earlier of the
unsigned CLINT and supervisor comparisons.

Ordinary and compressed doubleword loads now have exact observed traps
after a successful low CLINT request and a high page whose physical
access is rejected by PMP or has no PMA mapping. The new reset replay
preserves the successful low device request, the high virtual fault
address, and the slot 16 certificate. A separate reset matcher combines
twelve ordinary and compressed split-store observations with the
existing labelled memory and CSR rounds.

### Q1115. Exact architectural endpoints for WFI

The serial roster build passed all 2561 proof sources and the audit
covered 575 touched proof sources. A waiting schedule that ends
with a wake now determines the complete Hart endpoint. The wake advances
the PC by four bytes, increments minstret once subject to its inhibit
bit, and advances mcycle once per waiting or waking round subject to its
inhibit bit. An idle-only schedule gives the corresponding iterated Hart
state. The machine compare theorem includes these facts and the exact
CLINT, RAM, and ROM endpoints. A certified boot prefix also composes with
a budgeted WFI suffix, retaining the ordered observations and each
sampled clock.

The reverse split load now has actual paired page-table walks, a
checked instruction body, ordinary and compressed trap observations,
and source-labelled replay from reset. It retains the completed low
RAM read when the high CLINT request is rejected by PMP or by the
device. The SIG version register also has a checked source bus read
with exact ordered traffic after translation.

The high store fragment now has a checked PMA classification for its
page-aligned physical address, including the fixed SIG version address
and the permitted CLINT word.

### Q1116. Budgeted WFI endpoints and CLINT rollover

The serial roster build passed all 2573 proof sources and the audit
covered 587 touched proof sources. The finite-budget waiting
schedule determines its complete Hart endpoint in both cases. If the
budget runs out, the endpoint is the Hart after the idle rounds. If the
first pending sample is reached, the endpoint additionally retires WFI.
In both cases the theorem gives the exact final CLINT state and
preserves the original RAM and ROM. With both machine and supervisor
timers enabled, the shorter compare deadline sets the waiting budget
threshold.

The timer sample that wakes a Hart is the unsigned maximum of the
starting counter and the compare register. The next sample increments
that value modulo 2^64. MTIP stays asserted when that increment does
not wrap. At rollover the next sample asserts MTIP exactly when the
compare register is zero.

The supervisor-only budget also has the same exact architectural and
physical endpoints. A certified boot prefix can be followed by the
actual WFI instruction, the finite idle interval and the machine timer
wake in a single labelled execution with a shared set of sampled clock
inputs and slot 16 certificates.

The checked MMIO replay witness also yields a fetch-only prefix with
one empty MMIO observation per prefix round. The same witness gives the
entire suffix observation list. On the translated-load side, a checked
source read at the Boot ROM aperture returns the exact little-endian
word and preserves RAM. The exact high-page geometry classifies the
fixed SIG version address after a second translation.

The reverse translated store follows both actual page-table walks,
commits the first RAM fragment, and preserves the exact traffic and
state of the high CLINT write. A separate source result accounts for
the committed RAM fragment when the high CLINT request is rejected.
The low store fragment also has an exact page-end PMA classification.

### Q1117. Post-wake interrupt selection and TOR schedule composition

The serial roster build passed all 2590 proof sources and the audit
covered 604 touched proof sources. The machine-timer selection
after WFI now follows the exact CLINT reading on the first active
round. With MTIE and global MIE enabled and machine timer delegation
clear, the next round selects MTI precisely when the incremented
counter still meets the compare. The no-wrap and rollover corollaries
give the concrete selection in each case, including a zero compare at
rollover. Appending a round to any exact waiting schedule also yields
its exact sampled time from the initial CLINT state.

The generated TOR MMIO replay now composes from separate certified
prefix and trap witnesses. The abstract composition retains the
retired instruction and fetch-fault outcomes, the ordered source
observations, and the final board boundary. A separate theorem appends
a certified continuation and preserves the empty MMIO prefix.

The translated device checks now relate the fixed SIG version register
and the Boot ROM aperture to their actual generated word reads. A
separate high-page result covers a physically aligned word whose PMA
mapping allows the request and whose PMP check rejects it.

Ordinary and compressed translated CLINT paths share a source-labelled
reset matcher with the legacy memory and CSR rounds, including the
reverse load success and fault paths. A first CLINT store fragment of
3, 5, 6, or 7 bytes now has the exact generated address and protection
checks, including an actual first translation. The high SIG word of a
split store has exact source and generated routes, with a separate
physical PMP rejection result and a checked paired translation for
the successful device route.

### Q1118. Exact WFI wake and subsequent interrupt

The serial roster build passed all 2604 proof sources and the audit
covered 618 touched proof sources. A machine-timer wait and
wake can now be followed by the actual generated interrupt handler.
This proof gives a single Sail schedule with matching source labels,
contiguous step numbers, and the final exact board boundary.
The general source-labelled schedule now projects directly to a silent
schedule in the relaxed board.

In supervisor mode with Sstc enabled, STIE as the only local interrupt
enable, SIE enabled, and STI delegated, the first active round after
WFI selects STI exactly when its next CLINT time still meets STIMECMP.
The comparison accounts for the 64-bit timer wrap.

If the translated high fragment is accepted by the CLINT native
decoder, the original scalar operation has width eight and the page
plan consists of two four-byte fragments. The accepted address is
the machine software-interrupt register or a permitted machine timer
compare register.

Ordinary and compressed translated stores with a first CLINT fragment
of 3, 5, 6, or 7 bytes now have exact observed traps after the first
actual translation. Their observations retain the first-fragment
fault and have an empty device projection. The high store fragment
also has an exact PMA classification for its actual translated
address and arbitrary page-fragment length.

The ordinary and compressed CLINT-to-SIG split store rounds now have
exact observations. They keep the successful low CLINT request, the
high SIG version-register write and its response, and the final board
relation with both translated pieces accounted for.

The generated TOR MMIO prefix now has exact outcomes and source
observations for the retired setup instructions and last-instruction
fetch fault.

### Q1119. Comparator-driven replay and translated device rounds

The serial roster build passed all 2628 proof sources and the audit
covered 642 touched proof sources.

Starting from a waiting Hart at the exact board boundary, a compare
deadline now yields matching Sail and source schedules through the first
wake and the actual machine or delegated supervisor timer trap. The
clock samples include the trap round. In the machine case the schedule
also gives the exact step numbers, and the trap endpoint updates
MEPC, MCAUSE, MTVAL and PC. Finite wait budgets give exact inhibit-aware
counter deltas. The machine trap adds a cycle when CY is clear and
leaves the retired-instruction count at the value established by WFI.

The ordinary and compressed CLINT-to-SIG split load observations now
compose through the actual pair of Sv39 translations, preserving the
ordered low and high device observations. Their typed input replay
can share an exact source-labelled schedule. A PMA-admitted four-byte
high fragment at any supported physical region may fail its actual
PMP check after the successful low CLINT fragment. The checked Boot ROM adapter covers native and
nonstandard fragment reads. A Boot ROM low word followed by a native
CLINT high word now has a composed source and Sail execution through
the two actual translations.

The reverse RAM-to-CLINT split store has ordinary and compressed
whole-round execution proofs, and the ordinary instruction has an
exact observation. The actual paired translation also composes through
the reverse device fault and through a high RAM PMP rejection after a
low CLINT store. Ordinary and compressed nonstandard first-fragment
store faults, and successful CLINT-to-SIG split stores, now have exact
source-labelled replay adapters.

### Q1120. Exact labelled safety and reverse ROM-to-CLINT replay

The serial roster build passed all 2,648 proof sources and the audit
covered 662 touched proof sources.

For any covered exact-board Sail schedule from reset, the matcher
now transfers a relaxed-board safety property that can refer to
the final physical memory and the full source observation sequence.
Each architectural label is the one forced by the supplied Sail
schedule, and the paired device observations remain available to the
property.

The delegated supervisor timer trap after WFI has the exact SEPC,
SCAUSE, STVAL and vector PC. An interrupt trap in either privilege
path preserves the inhibit register and adds an enabled cycle
without incrementing the retired-instruction counter. This gives
the total counter deltas for a checked wait, wake and interrupt.

An outcome certificate for a real mixed suffix can be appended at
the matching Sail prefix endpoint. Outcome uniqueness identifies
the architectural labels of that suffix in the source-labelled
replay.

The ROM-to-CLINT split load now has ordinary and compressed
observed rounds and the typed exact source-labelled replay.
The reverse CLINT-to-ROM case has an exact source and generated
execution through both actual translations. The checked physical
read adapter now composes native and nonstandard ROM chunks, and
its source device projection is empty.

The ordinary and compressed RAM-to-CLINT stores now expose
the paired source outcome and device observation. The successful
RAM-to-SIG split store has both its source execution and its
generated execution through the actual pair of Sv39 translations.
For CLINT-to-SIG, ordinary and compressed stores preserve the
accepted CLINT write when the high SIG fragment is PMP-denied
and report the high virtual fault address. The generated
high-fragment PMA fault also carries the two actual translations.

### Q1121. Concrete TOR suffix certificates and WFI entry-to-trap replay

The serial roster build passed all 2,679 proof sources and the audit
covered 693 touched proof sources.

A checked boot prefix can be followed by actual WFI entry,
the first machine-timer wake, and the actual interrupt handler.
The composed Sail schedule retains all prefix labels and adds
the entry, wait, wake and trap labels. The paired source observations
retain the WFI fetch trace and the endpoint remains in the exact
board relation. The proof records both step numbers and clock
samples across the join and supplies relaxed-board reachability.

The concrete six-round reset TOR prefix has a checked standalone
certificate. It composes with the fetch-only and typed mixed suffix
replays. The resulting proofs carry the exact architectural labels,
the empty prefix MMIO projection, final RAM agreement, a final
slot 16 guard, and slot 16 safety for every event in the same execution.

Ordinary and compressed CLINT-to-ROM split loads have checked
source observations and typed source-labelled replay through
the actual Sv39 walk pair. For arbitrary split lengths, the high
load fragment has a checked PMA classification and an access-fault
composition after a successful low fragment.
For a successful low ROM fragment followed by a rejected high
CLINT fragment, the ordinary and compressed load rounds keep the
low data read, expose the high virtual fault address and record
the rejected device request when one was issued. Their combined
typed replay uses the same source-labelled schedule.

Ordinary and compressed CLINT stores preserve the committed
low write when the high fragment fails its PMA check or its RAM
PMP check. Both branch pairs now have exact round and source
observation proofs. The high SIG store cases classify the
requested width and accepted shape. A generic ordinary split
store round accepts an exact high-device callback after an
already-committed low RAM write.
The reverse RAM-to-SIG high-PMP case now has the checked source
and generated executions through both actual walks. The ordinary
RAM-to-CLINT high device-fault round preserves the low RAM
write, the ordered source trace and the high virtual fault address.

### Q1122. Certified forced WFI exit and checked trap target

The serial roster build passed all 2,698 proof sources and the audit
covered 712 touched proof sources.

A checked unforced waiting prefix can be followed by the explicit
Supervisor WFI exit input. With TW set and no pending enabled interrupt
at that sample, the paired architectural result is the illegal-instruction
trap for the WFI encoding. The schedule carries exact clock samples,
the same labelled architectural result on both sides, the final
register relation, the full safe Sail trace and the final slot 16 guard.

For ordinary Machine and Supervisor illegal-instruction handlers,
the selected trap-vector address is the actual next-PC. A checked
nonretiring macro step commits that PC, retains the handler's
retired-instruction counter, and identifies the physical memory
endpoint.

Ordinary and compressed CLINT-to-RAM split stores keep the accepted
low device write and record the high RAM update in the exact generated
round and source observation. The successful reverse-direction
RAM-to-SIG cases expose both the committed RAM prefix and the exact
accepted device request. A generic ordinary split store proves the
round with a high data fault after a committed low RAM write. The
narrow high SIG device rejection has an exact source proof through the
low PMP-permitted RAM store and the high walk.

Successful read ranges can be composed at an arbitrary split point.
The translated RAM adapter covers native and nonnative read widths
with the same exact source data and transaction trace.

### Q1123. Selected interrupt certificates and exact prefix safety

The serial roster build passed all 2,708 proof sources and the audit
covered 722 touched proof sources.

For a waiting schedule that reaches an active boundary, the actual
selected interrupt can follow the checked wake. The Sail schedule
records the selected trap outcome, all generated events satisfy the
slot 16 predicate, and the final boundary retains the guard.

A single exact source-labelled replay realizes every prefix of the same
Sail schedule. At each prefix it supplies the exact intermediate
registers and physical memory, the corresponding prefix of the source
observations, and reachability in the relaxed board. The certified
form also supplies full-run slot 16 event safety and the final guard.
The invariant transfer applies to schedules covered by the supplied
source-labelled matcher.

Both real Sv39 translations can be composed generically when they
succeed. For a routed boot ROM read, the generated physical guard
checks the permitted access without emitting a device transaction.
The ordinary illegal-instruction handler preserves `minstret` on both
the Machine and Supervisor trap paths.

The checked store cases include the compressed RAM-to-CLINT device
fault and the compressed generic high-fragment fault after a committed
RAM prefix. The ordinary and compressed CLINT-to-RAM success cases
now have a common exact source replay. The narrow high SIG rejection
also has checked generated write-enable, value and active fault proofs.

### Q1124. Clocked timer selection and translated store replay

The serial roster build passed all 2723 proof sources and the audit
covered 737 touched proof sources.

For a waiting Supervisor hart with both timer sources enabled, the
post-wake sample selects an eligible nondelegated machine timer before
the delegated supervisor timer. The active sample has a closed form in
the initial clock and the earlier compare value, with 64-bit wrap. A
selected interrupt can follow the same waiting trace as a checked
Sail trap round and source-labelled execution. The combined run retains
the exact clock samples, final board relation, slot 16 guard and trace
safety for every Sail event.

A generated schedule can be split at any number of rounds, preserving
its labels on both sides at a shared register and memory boundary.
Fixed macro inputs determine the entire generated sequence of
boundaries, physical memory endpoints, event traces and architectural
labels.

The boot ROM PMP fault source reads the real allowed prefix and produces
no device traffic. Ordinary and compressed RAM-to-SIG cases now have
a common exact source replay for both accepted stores and high-fragment
PMP faults. The unified partial store-fault replay covers all six
ordinary and compressed protection branches after a committed low
fragment. The narrow-width SIG rejection is derived directly from the
high-fragment geometry and PMP permissions. The high-fragment
classifier identifies the accepted word shape or the exact rejection
branch.

### Q1125. Exact schedule cuts and the reset TOR trap boundary

The serial roster build passed all 2737 proof sources and the audit
covered 751 touched proof sources.

A cut of an exact generated schedule identifies the same register and
physical memory boundary in both segments. The source-labelled matcher
replays both segments through a shared source boundary and preserves the
labels and relaxed-board reachability. An already matched MMIO schedule
can be cut at any round count with its observations in the original order
on both sides. At a quiet active boundary, the actual Sail MIP update and
interrupt dispatch leave the hart active with its selected translation
cache and Sv39 controls intact. The dual-timer selection theorem chooses
the eligible machine timer or the delegated supervisor timer at the
first active sample when the clock does not wrap.

The concrete six-round TOR reset trace now exposes the final User CSR
denial observations and the generated trap endpoint. The exact fetch-only
replay keeps the final source and Sail boundary relation. The updated TOR
lemmas retain the previous replay entry points.

The real Sv39 ROM load covers arbitrary successful read ranges and PMP
faults after an allowed ROM prefix. Both sides preserve the exact virtual
fault address and exclude device requests along that physical range. ROM
read permissions also establish PMA containment and address legitimacy.
The ordinary and compressed RAM-to-CLINT store faults now share an exact
source replay that preserves the committed low RAM fragment. The unified
translated CLINT replay combines the checked read and write directions and
can start at the exact reset boundary.

### Q1126. Timer rollover and safety at an exact MMIO cut

The serial roster build passed all 2747 proof sources and the audit
covered 761 touched proof sources.

A waiting hart can wake at the final clock tick and reach an active Sail
dispatch with no selected interrupt. This case has positive compare
values, an exact singleton wake schedule, a post-wake clock value of
zero, and the same selected translation cache and Sv39 controls at the
active sample. When the clock does not wrap, the selected timer now
determines a checked generated trap round directly, with matching
source labels, all clock samples, the final board boundary and the PMP
trace certificate.

For an explicitly forced WFI exit after a finite quiet prefix, the
synchronous illegal-instruction trap preserves `minstret`. The count of
`mcycle` increments includes the trap round when its inhibit bit is clear.
The source endpoint records the selected trap vector and the corresponding
Supervisor or Machine EPC, cause and tval. The matching Sail boundary
projects the same PC and counters.

A certified exact MMIO schedule can replay from any related boundary.
Its cut preserves source observations in order, relaxed reachability for
both segments, event safety on both sides and the PMP slot 16 guard at
the shared generated boundary.

The translated RAM PMP fault proof covers an arbitrary supported read
range and matches the allowed prefix before denial. Ordinary and
compressed split stores now preserve an arbitrary supported committed
low RAM fragment when the high fragment traps. The high address reported
by the trap remains explicit.

### Q1127. Matched source segments and generated trap endpoints

The serial roster build passed all 2760 proof sources and the audit
covered 774 touched proof sources.

An exact certified MMIO schedule now yields two source executions at a
chosen generated cut, with the same intermediate related state, ordered
MMIO projections and exact physical memory. Each segment carries the
slot 16 event certificate. A single indexed matcher admits traces
combining ordinary memory, CSR and MMIO, the TOR boot phases, translated
CLINT, ROM-to-CLINT load faults, nonstandard CLINT stores and stores
from CLINT to SIG.

The forced WFI replay exposes the generated PC, `minstret` and
`mcycle` at the final trap alongside the per-round source inputs and
trace certificate. After a rollover wake followed by a quiet active
sample, a supplied fetch-failure callback propagates its typed context
through the generated active macro.

The TOR cold-boot endpoint now exposes the final source state and the
fetch-only cut preserves its exact relation. The Machine illegal trap
proof projects EPC, cause and tval. The translated SIG load fault has
checked MMIO and physical components for short high fragments, and the
RAM/ROM selector classifies arbitrary supported physical read ranges.
The native high SIG PMP denial passes through the actual virtual store
path.

### Q1128. Sampled dispatch, TOR trap counts and split RAM/ROM reads

The serial roster build passed all 2770 proof sources and the audit
covered 784 touched proof sources.

For every selectable source interrupt, actual Sail `update_mip` and
dispatch agree on the interrupt and target privilege at the sampled
boundary. The same boundary retains the related hart, the selected
translation cache and the Sv39 controls. At clock rollover, a zero
Machine compare selects the Machine timer. When only the Supervisor
compare is zero, the Supervisor timer is selected. Both selected cases
have a checked wake and generated trap with the exact source schedule.

The concrete TOR reset certificate now compares the source retirement
counter immediately before and after the sixth round. The final trap
preserves the count and agrees with the Sail counter. The same source
partition has an empty MMIO projection.

Two actual Sv39 walks support a split doubleword read whose physical
fragments may independently lie in RAM or boot ROM. The generated body,
base and compressed observed rounds, and their shared reset replay
are checked. For high SIG stores, the actual split PMP plan identifies
the permitted prefix and first denied check. The nonstandard physical
write also identifies the first rejected byte request.

### Q1129. Fixed-run replay and translated read faults

The serial roster build passed all 2784 proof sources. The audit covered
798 touched proof sources.

Generic local forward and backward simulation rules lift to ordered
replay over a fixed list of round inputs. Exact clocked source schedules
carry the board inputs and architectural labels for each round. Given an
actual Sail execution on those inputs, replay relates its actual
endpoint to the source endpoint. A fixed WFI schedule carries the PMP
trace and memory equality. Safety predicates on the relaxed machine
transfer at any related boundary along a matching schedule.

For split reads, three fault cases now derive from the actual two-walk
path. The high fragment can fail physical memory attributes, the second
translation can fault, or the high RAM/ROM fragment can fail PMP.
Generated read bodies are checked for the high physical attribute and
PMP faults. The short high SIG read is checked at the source and virtual
access boundaries. High SIG stores have checked dispatch geometry and
the typed payload of a rejected native write.

### Q1130. Reachable timer traps and the combined split-read replay

The 22 targeted successes extend the roster to 2806 proof sources.
The Q1131 serial build checked the combined roster.

Sampled Sail time and the corresponding board IRQ lines determine the
canonical per-round input. The actual generated active round either
takes the selected interrupt or reports a typed fetch failure or
execution. Exact clocked replay covers the modular source cases and the
mixed RAM/ROM split reads. A reset-reachable dual-timer WFI path now
derives the trap-vector, EPC and status premises for the first selected
timer from reachability. Full-mask ordinary FENCE decodes on both sides
and its generated execute path emits the read/write barrier.

The concrete six-round TOR reset execution now exposes the Machine
trap CSRs in Sail. The generic Machine PMP denial and delegated
Supervisor illegal-instruction cases project EPC, cause and tval.
Ordinary and compressed split reads have typed observers and reset
replay for high protection and second-translation faults. One replay
domain combines these with successful RAM/ROM fragments. For high SIG
stores, the nonstandard virtual path and the exact virtual fault
address of the first denied byte are checked.

### Q1131. Fixed-run outcomes, relaxed transactions, and the TOR cut

Fifteen further targeted successes were integrated. The serial full
roster and source audit passed with 2821 proof sources and 835 touched
sources. The build reused 287 timestamp-stale objects after checking the
Rocq library digests, local dependency graph, and source freshness.

Two matched source schedules with the same boundary and inputs agree
on the labels and share an exact Sail endpoint. A generic forward rule
uses backward matching, source determinacy, and existence of a typed
Sail run on admissible inputs. The fixed generated active interrupt
round now identifies its interrupt and target privilege directly.
Supervisor and User Bare fetch of a four-byte word covers both an
aligned read and a split halfword pair.

Clocked replay from an actual covered Sail schedule derives architectural
labels and source observations. The relaxed replay preserves the
structured source macro, its ordered bus transactions, and the
post-eviction hart and bus states. A cut at a concrete Sail boundary
relates the source prefix and suffix with the same clock inputs.
From a reachable WFI boundary, consecutive samples at maximum time
and zero now produce a checked wake and selected timer trap.

The concrete six-round TOR reset run ends at the same labelled Machine
illegal-instruction boundary, with cause 2, EPC 0x80001000, tval
0x3a002073, unchanged retirement count and RAM, and empty projected
MMIO. The translated SIG proofs check a word-load PMP denial, a
rejected split store, a physical split-store PMP denial, and the
actual two-walk native-high store PMP-denial body.

### Q1132. Exact full-mask FENCE and fixed-run cuts

The serial Q1132 build checked 2,840 proof files after integrating 19 targeted
modules. The source audit covered 854 touched proof files.

- A fetched ordinary `fence iorw, iorw` retires through both exact board models.
  The proof includes cache effects, the board clock, and the next related boundary.
- The clocked covered domain includes this fence and the covered split RAM, ROM,
  protection, and second-translation cases. A fixed Sail run can be cut at an
  arbitrary round boundary and replayed as two relaxed traces with a shared
  related boundary and the original typed outcome sequence.
- Reachable active dispatch has typed outcomes. Covered normal and split
  PMP-denied Sail fetches give the final machine or supervisor trap CSRs.
- Translated low-RAM/high-SIG stores with split virtual PMP denial,
  nonstandard PMA rejection, and native PMP denial have checked walk and
  normal/compressed source-labelled replay results.

### Q1133. Ordinary FENCE masks, observation safety, and translated SIG loads

The serial Q1133 build checked 2,853 proof files after integrating 13 targeted
modules. The source audit covered 867 touched proof files.

- Both decoders agree on all 256 pairs of predecessor and successor masks
  for ordinary FENCE with zero register fields.
- A per-round relaxed trace invariant lifts to every source observation and
  the corresponding typed outcomes of the actual Sail run.
- Source-side PMP-denied normal and split fetches give the trap PC, machine
  or supervisor CSRs, counter update, and original RAM.
- The translated RAM/ROM-low and SIG-high load fault proof starts from
  actual page-table walks and reaches ordinary and compressed observers and
  a source-labelled reset replay.
- The range protection classifier and the SIG native store decode lemmas
  were checked. The unfinished register-sampled, generic FENCE retirement,
  and additional translated access targets were queued for Q1134.

### Q1134. Actual ordinary FENCE rounds and paired PMP-denial trap state

The serial Q1134 checkpoint checked 2,867 proof files after integrating 14
targeted modules. The source audit covered 881 touched proof files.

- The exact FENCE retirement proof accepts a shared fetch and generated
  execution certificate. All 256 pairs of ordinary masks now have a matched
  actual Sail macro and source-labelled round.
- A fixed PMP-denied normal or split fetch constructs the matching source
  round and relates both models' machine or supervisor trap CSRs, final PC,
  RAM, and counters. The round has no MMIO and preserves slot 16 safety.
- Both translated RAM/ROM-low and SIG-high version reads reach the successful
  device effect through actual walks. The separate translated RAM/ROM-low
  and CLINT-high load fault walks and their classifier are checked.
- The generic two-range memory-load bodies and ordinary/compressed rounds
  are checked. The translated RAM-low and SIG-high device-rejected stores
  reach their actual Sail and source faults for native and split high widths.

### Q1135. Register sampling, exact FENCE modes, and extended actual runs

The serial Q1135 checkpoint checked 2,887 proof files after integrating 20
targeted modules. The source audit covered 901 touched proof files.

- The canonical macro input is read from the Sail registers at every actual
  boundary. Machine software pending combines CLINT and SIG, machine timer
  pending uses the sampled `mtimecmp` and `mtime`, and the other interrupt
  lines come from SIG. The input agrees with the related source board.
  Register sampling preserves the generated run and its typed outcomes.
- The register-sampled schedule returns the clocked source schedule, the
  transaction-preserving relaxed schedule, and the related final state.
  The extended board matcher includes selected IRQ, wait and fetch-fault
  cases, the existing labelled instruction and memory/CSR matrix, and the
  checked translated MMIO faults.
- Actual FENCE decoding and retirement agree for all 4,096 combinations of
  mode, predecessor and successor with both register fields zero. The
  `0x8330000f` encoding uses the separately proved FENCE.TSO body.
- The actual ordinary and compressed RAM/ROM-low to SIG-high load successes
  and their reset replay are checked. The width-generic ordinary and
  compressed RAM/ROM split-load successes reach the common reset replay.
  The high CLINT fault body, generic checked MMIO store at a translated
  physical address, and SIG aligned walk/store leaves also passed.
- The exact TOR label, first-range PMA/PMP source wrappers, high CLINT
  cache-frame adaptation, and remaining aligned SIG store integrations
  continue in Q1136.

### Q1136. Cuts, safety, and exact TOR and translated-fault round witnesses

The serial Q1136 checkpoint checked 2,906 proof files after integrating 19
targeted modules. The source audit covered 920 touched proof files.

- Register-sampled exact and relaxed replay reaches the same Sail boundary
  at an arbitrary schedule cut and reproduces both segments. The sampler
  commutes with the prefix and suffix. The relaxed invariant transfers to
  the observed architectural labels.
- The extended board replay starts from the exact cold reset. It accepts a
  supplied list of actual Sail observations, with the source labels proved
  equal to that list. Original inputs with the same Sail run controls give
  identical generated rounds and endpoints. Pointwise always-ticking
  policies also preserve the actual runs and labels.
- Normal and split privilege-denied PMP fetches now have a single theorem
  relating the actual Sail label to the source trap CSR values and the
  instruction word at the original RAM PC. The before-instruction register
  matcher accepts the checked TOR fetch classes.
- The first-range PMA and PMP fault paths construct their source transition
  and pair it with the actual translation and physical effects. The
  width-generic translated range access-fault bodies and ordinary and
  compressed rounds passed. The checked split geometry excludes native
  device requests for the specified subword cuts.
- The SIG platform write's actual generated effect and translated virtual
  step passed, as did the separate version-register fault source and walk.
  The SIG store board round and the high CLINT fault observations continue
  in Q1137.

### Q1137. Register replay data, reset TOR and translated device rounds

The serial Q1137 checkpoint checked 2,916 proof files after integrating 10
targets. The audit covered 930 touched sources across that roster.

- `ScalarAccessExactBoardRegisterReplayData` ties the read-back schedule to the
  actual Sail rounds and their typed source observations, including the timer
  transactions and the relaxed board endpoint.
- `ScalarAccessExactBoardRegisterReplayTor` proves that a six-round cold-reset
  TOR program samples the register inputs and reaches the related endpoint.
  Five rounds retire and the last reports the original illegal instruction.
- The ordinary and compressed high-CLINT translated load-fault observations
  now feed source schedule replay. The accepted first-CLINT range theorem also
  exposes the supported request geometry from the translated walk.
- The translated SIG platform-store walk and source step, the hart frame and
  the generated execution across all 32 masks passed. Further SIG round and
  device-fault adapters continue in Q1138. The synchronized source schedule
  and FENCE.I decoder fields also continue in Q1138.

### Q1138. Synchronized witnesses and generated instruction observations

The serial Q1138 checkpoint checked 2,931 proof files after integrating 15
targets. The audit covered 945 touched sources across that roster.

- The synchronized register schedule records each original Sail macro, the
  corresponding sampled source macro, the typed and MMIO observations, and
  the related successor boundary. It projects to source and Sail outcome
  schedules and relaxed source execution. Its cut preserves the same
  source witnesses, and its safety theorem transfers round observations
  and boundary invariants.
- The register-sampled translated-load replay admits the existing board
  cases, TOR, arbitrary-width covered two-range RAM/ROM loads, and checked
  high-fragment SIG success and CLINT fault observations.
- A sampled prefix can end in an actual forced Supervisor WFI illegal
  instruction trap under the stated readiness premises. The final Sail
  label and hart agree with a source trap reproduced by paired relaxed
  steps under the same explicit WFI exit input.
- The FENCE.I decoder checks all 1,024 rs1/rd pairs with immediate zero,
  plus 64 immediate values with both register fields zero. The execution
  adapter remains in Q1139. Observed 32-bit illegal instructions have a
  typed matcher with the original word, and the fixed reserved word
  0x6b has checked source and Sail decoder results.
- The ordinary and compressed SIG version stores now have actual typed
  observations and a source matcher. The SIG platform store ordinary and
  compressed rounds and actual translated post-state passed. The platform
  observation adapters and additional translated faults continue in Q1139.

### Q1139. Observed cold-reset replay, split-load protection and SIG stores

The serial Q1139 checkpoint checked 2,956 proof files after integrating 25
targeted proofs. The audit covered 970 touched proof sources.

- Cold-reset synchronized register replay covers the TOR path, the covered
  translated split loads, and the checked FENCE.I field families. The FENCE.I
  observation proves the generated execution round and instruction-cache clear
  for 1,024 register-field pairs with immediate zero and the 64 immediate values
  from 0 to 63 with both register fields zero.
- The concrete reset image containing the reserved base instruction `0x6b`
  reaches an actual Sail illegal-instruction round. The observed unknown custom CSR
  read at `0x7ff` yields illegal instruction. Reset endpoint and synchronized
  replay proofs for the reserved instruction continue in Q1140.
- Width-parametric source matchers cover first-fragment PMA and PMP protection
  faults and high-fragment RAM/ROM protection faults for ordinary and compressed
  translated loads. The first-CLINT range classification also checked. Its
  observed execution and the combined split-load matcher continue in Q1140.
- Ordinary and compressed aligned SIG version store faults have an observed
  round and a common source replay matcher. The ordinary and compressed SIG+4
  platform store success observations feed the synchronized board overlay.
  Subsequent MIP and MSIP reads were checked. Arbitrary platform masks and active
  exit-wait control continue in Q1140.

### Q1140. Illegal-instruction replay and width-parametric split faults

The serial Q1140 checkpoint checked 2,978 proof files after integrating 22
targeted proofs. The audit covered 992 touched proof sources.

- The reserved base instruction `0x6b` has a source replay matcher, a
  slot 16 certificate, and a cold-reset trap endpoint that agrees on PC,
  `mepc`, `mcause`, `mtval`, and privilege. A register-sampled matcher
  unifies the admitted before-instruction illegal cases. The concrete
  reset schedule certificate continues in Q1141.
- The ordinary and compressed split-load proofs cover second-fragment
  translation faults at arbitrary widths and high-fragment CLINT and SIG
  faults at arbitrary widths. All three groups have observed execution
  proofs and source replay. The first- and second-fragment case
  classifications and the total, deterministic real-bus page-walk
  routing also checked.
- The real walk yields the high-SIG split-store device fault. Its
  observed execution adapters continue in Q1141. The aligned SIG replay
  matcher combines the checked version-store success, version-store
  fault, and platform-store success.
- First-fragment CLINT observation, arbitrary SIG+4 masks, active
  exit-wait replay, and the forced WFI device frame continue in Q1141.

### Q1141. Active exit-wait and translated trap replay

The serial Q1141 checkpoint checked 2,993 proof files after integrating 15
targeted proofs. The audit covered 1,007 touched proof sources.

- On the Sail side, active dispatch preserves the macro result, event trace
  and typed observation when the exit-wait flag changes. The handwritten
  source active labeled macro also admits either value of this flag.
- The handwritten decoder accepts the symbolic FENCE.I fields. Ordinary
  illegal traps have a generic actual-round replay and a singleton schedule
  adapter. The undefined custom CSR at `0x7ff` has an observed illegal trap
  with slot 16 and board memory preserved.
- Translated RAM outcomes and page-walk traps have source replay matchers.
  The aligned translated store PMP denial agrees in the source and Sail
  virtual access. The high-SIG fault of a RAM-to-SIG split store has ordinary
  and compressed observations, source replay and a marked MMIO adapter.

### Q1142. Active-exit schedules and split-read coverage

The serial Q1142 checkpoint checked 3,015 proof files after integrating 22
targeted proofs. The audit covered 1,029 touched proof sources.

- The synchronized register schedule accepts either exit-wait flag at an
  active boundary using the actual Sail interrupt update and status
  prefix. Its cold-reset theorem combines checked translated setup,
  illegal instructions, FENCE.I fields and translated SIG store cases.
  The source board also has a labeled active-exit equivalence. A separate
  Sail lemma preserves a macro execution when two clock policies agree at
  the actual waiting result.
- Handwritten FENCE.I decoding is characterized for all 32-bit words. Its
  generated-decoder correspondence uses the checked field families.
  The quiescent canonical reset fetch and sample construction also checked.
- The translated first-fragment CLINT fault now has an actual walk,
  ordinary and compressed trap observations and source replay. The
  split-read matcher combines the checked first- and second-fragment
  cases at all supported widths. The aligned SIG version load has
  successful and PMP-denied actual translation paths.
- The aligned store PMP denial has an actual translation proof. The
  translated SIG/CLINT matcher combines the checked aligned SIG cases
  and classified split stores with the translated CLINT replay.

### Q1143. Result-dependent clocking and actual reset traps

The serial Q1143 checkpoint checked 3,033 proof files after integrating 18
targeted proofs. The audit covered 1,047 touched proof sources.

- Synchronized register replay accepts varying clock policies with one
  tick at each actual waiting result. The combined cold-reset theorem
  includes the checked all-width split-read and translated CLINT/SIG
  matchers. A separate theorem transfers relaxed invariants to the
  architectural labels and corresponding source MMIO projections.
- Actual aligned cold-reset fetch and dispatch are certified. The
  concrete instruction `CSRRS x0, 0x7ff, x0` reaches the same trap
  boundary on both sides. Its trap value is `0x7ff02073`, and all Sail
  events preserve backing slot 16.
- Translated SIG version reads have complete ordinary and compressed
  success and PMP-denial observations and reset replay. A generic
  MMIO store fault at a translated address also checked.

### Q1144. Actual tick checks and forced WFI device state

The serial Q1144 checkpoint checked 3,052 proof files after integrating 19
targeted proofs. The audit covered 1,066 touched proof sources.

- The cold-reset replay uses a tick check for each actual Sail waiting result
  and allows either exit flag at active boundaries. A forced Supervisor TW WFI
  suffix has a paired source step, a Sail illegal-instruction label, related
  hart state and devices after the tick, preserved board controls and TLB,
  and slot-16 safety.
- The concrete reset word `0x0000006b` has an actual macro execution and
  register replay. The generic cold-reset illegal-instruction endpoint gives
  the resulting trap CSRs, Machine privilege and counter values.
- The generated SIG platform store accepts arbitrary payloads satisfying its
  checked masks. Virtual and actual page-walk theorems retain the internal
  SIG update. The aligned store PMP denial has both ordinary and compressed
  trap observations and source replay at arbitrary checked physical addresses.

### Q1145. Certified cold-reset replay and translated SIG platform access

The serial Q1145 checkpoint checked 3,066 proof files after integrating 14
targeted proofs. The audit covered 1,080 touched proof sources.

- A common cold-reset adapter replays a certified before-instruction phase
  and an actual labeled Sail round. Its checked two-encoding theorem takes
  arbitrary RAM whose reset fetch returns `0x0000006b` or `0x7ff02073`.
  It retains the original trap value, related source and Sail endpoints,
  and backing slot-16 safety.
- A translated SIG platform read goes from the actual page-table walk to
  ordinary and compressed observations and source replay. A SIG platform
  write with accepted masks has the same two observation forms and source
  replay, with its generated device update in the macro.
- The aligned store PMA denial source theorem preserves the walk prefix
  and can express denial at an arbitrary physical address.

### Q1146. Cold-reset safety and SIG split-load geometry

The serial Q1146 checkpoint checked 3,074 proof files after integrating eight
targeted proofs. The audit covered 1,088 touched proof sources.

- Cold-reset safety transfers a relaxed invariant to the actual Sail
  architectural labels and paired source MMIO projections with a clock
  check at each actual waiting result. A per-round slot-16 certificate
  gives event safety and preserves the guard at the actual endpoint.
- The concrete reset CSR trap has Machine privilege, PC zero,
  `mepc = 0x80000000`, `mcause = 2` and `mtval = 0x7ff02073`.
  Source and Sail preserve RAM and the retirement count.
- An aligned SIG device-denied load has a source replay. The checked
  split-load source and physical geometry preserve the successful word
  at SIG platform offset 4 and its following fault. The accepted SIG
  platform-write update has a generated MIP characterization and joins
  the certified translated device-store replay.


### Q1147. Symbolic decoding, WFI trap boundary and reset traces

The serial Q1147 checkpoint checked 3,088 proof files after integrating 14
new modules. The touched-source audit covered 1,102 files.

- `ScalarAccessBoardFenceIGeneratedPrefix` through
  `ScalarAccessBoardFenceIGeneratedPrefix352` skip the preceding generated
  candidates for every raw word with FENCE.I opcode and function bits.
- `ScalarAccessExactBoardWfiForcedTrapBoundary` reconstructs the full exact-board
  endpoint relation from the trap frames and sampled device state.
- `ScalarAccessExactBoardResetCertifiedActualTickSafety` derives actual-round
  trace safety, per-round slot 16 certificates and the endpoint guard for a
  certified reset schedule. `ScalarAccessExactBoardResetKnownIllegalTrace`
  instantiates the result for known illegal reset words.
- The translated SIG additions cover aligned aperture-load source cases, split
  first-register geometry and the aligned store device-denial source step.

### Resumed slot 16 and translated SIG edge checks

Ten proof modules passed individual Rocq checks. The new slot 16 proofs
cover aligned Bare compressed fetch, active illegal compressed execution,
and the compressed-zero round assembled from phase witnesses. The SIG
proofs cover both aperture edges, preserve alignment across direct
translation, and pair the lower-edge first-translation PMA denial with the
source access fault. The upper-edge fault body also checks. The cold-reset
compressed-zero paired trap label now has a focused proof. The serial
build reached the raw FENCE.I replay wrapper and ran out of memory there. See the
[handoff](sail-equivalence-handoff.md#q1148-resumed-checks-for-slot-16-and-translated-sig-edges).

### Raw FENCE.I macro and cold-reset slot-16 safety

- Every source word decoding to `I_FenceI` executes on the physical Sail
  board with exactly one instruction barrier. Checked active and macro
  compositions use explicit fetch and scheduling phase witnesses. The
  source and Sail macros observe `HRetired` and preserve memory when
  both fetch the given raw word under those premises. The aligned Bare
  RAM theorem constructs both fetches from the same word, derives the
  instruction-length bits from source decoding, and proves agreement of
  the final PCs. The slot-16 certificates cover the actual active run
  and the full retired macro from safe dispatch and fetch phase witnesses.
- A zero halfword at the reset PC certifies slot-16 safety for every
  actual Sail macro from the exact board reset state and preserves the
  final slot-16 guard. A paired theorem constructs the source and Sail
  rounds from the same reset RAM with the same illegal-instruction
  label, zero trap value, unchanged memory, and final PC zero. The
  endpoint `mepc`, `mcause`, and `mtval` also agree. Every actual Sail
  macro from those reset inputs reaches the same endpoint with the same trace.
- For a successful direct scalar translation, the physical byte interval
  fits in one page exactly when the source virtual plan is a singleton.
- A one-byte source load whose successful translation lands at
  `0x0C000020` faults on PMA and commits the translation cache update.
  Given a matching actual instruction fetch, the checked paired round
  proves trap agreement, an empty MMIO projection for instruction fetch
  and data translation together, and restoration of the exact board
  boundary for the deterministic Sail endpoint.
- A raw word decoded as `FENCE.I` has low bits `11` and is
  non-compressed in Sail. The exact PMA retirement proof uses the concrete
  source fetch, RAM transactions, actual Sail fetch, and fetched register
  frame to establish matching retired macros and the final hart relation.
- The exact PMA fence endpoint proof restores the clocked board
  execution and invariant after the matching retirement, including the
  direct translation cache, reservation, interrupt state, and
  board control registers.
- `ScalarAccessExactBoardResetFenceIRawSource` checks the source round directly
  from cold reset and the first RAM word. It constructs both halfword reads
  and their RAM bus transactions, then proves a labeled retirement with
  unchanged RAM, an empty instruction cache, and the PC advanced by four.
- `ScalarAccessExactBoardResetAlignedFetch` constructs matching source and
  Sail fetches at the exact cold reset from the first aligned 32-bit RAM
  word. Both fetches use the reset address and leave RAM unchanged.
- `ScalarAccessBoardExactPmaFenceIRawRound` takes matching actual fetches
  and generated Sail decode and execute witnesses. It checks matching
  labeled retirement, a flushed source instruction cache, empty MMIO,
  and the clocked exact-board boundary. Every actual Sail macro from
  these inputs has the same wait flag, endpoint, memory, and trace.
- `ScalarAccessExactBoardResetFenceIPaired` constructs the cold-reset source
  and Sail retirement macros given the generated Sail decoder and executor
  witnesses and the aligned instruction word. It proves that both endpoints
  advance PC by four, flushes the source instruction cache, preserves RAM
  and the exact board boundary, and yields an empty MMIO projection. It also
  relates every actual Sail macro from those inputs to the same endpoint,
  wait flag, memory, trace and retirement label.
- `ScalarAccessObservedDispatchPrefix` derives the actual active-run step
  selected by a typed macro observation. This proof uses neither source
  fetch replay nor total fetch.
- A typed noncompressed retirement now determines its canonical Sail
  fetch result. The proof splits into the observed active dispatch,
  the active fetch form, and the recovered base instruction. The
  reachable board data profile can be loaded independently of the
  store-protection replay.
- The translated SIG upper-edge source proof now covers aligned byte,
  halfword, word, and doubleword loads. Its fault retains the original
  virtual address and the TLB produced by translation.
- The aligned SIG upper-edge walk theorem pairs all four widths with
  the generated Sail virtual load. The walk trace has an empty MMIO
  projection and the translation-cache relation holds after the fault.
- The exact-board aligned SIG upper-edge round now covers W1, W2, W4 and W8
  using a matching actual fetch and an actual successful translated walk.
  Both models trap at the source virtual address, with empty MMIO and the
  clocked board invariant restored. W8 uses the signed load encoding.
- The cold-reset FENCE.I slot 16 certificate applies to every actual Sail
  macro when the initial RAM word decodes as FENCE.I. It establishes
  event safety throughout the trace and the slot 16 guard at the endpoint.
- The cold-reset Sail FENCE.I macro is constructed from the source decode
  alone. It retires, advances PC by four and preserves physical memory.
- `ScalarAccessExactBoardResetFenceIRawLeanPair` derives actual source and
  Sail FENCE.I retirement from the first RAM word's source decode. Both
  PCs advance by four, memory is unchanged and the source cache is flushed.
  The actual Sail trace is slot-16-safe, the final slot-16 guard holds, and
  every actual Sail macro from the same reset state shares the endpoint and trace.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeAlignedStoreSource`
  proves PMA denial for W1, W2, W4 and W8 after a successful translation to
  the first physical byte past SIG. The fault retains the source virtual
  address and post-walk TLB. The walk preserves memory and projects no MMIO.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeAlignedStoreFromWalk`
  pairs the source denial with the actual Sail Sv39 walk and virtual store
  for all four aligned widths. Both sides preserve memory, the walk projects
  no MMIO, and the final Sail registers match the source's updated TLB.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeAlignedStoreMatched`
  constructs both actual trap macros after a matched fetch. They report the
  same store-access fault at the original virtual address. Fetch and walk
  together project no MMIO, and the final clocked board relation and controls
  hold. Every actual Sail macro shares the constructed endpoint and trace.
- `ScalarAccessBoardExactPmaObservedFenceIRawFromDecode` recovers the
  actual reachable FENCE.I fetch from a typed retirement observation.
  Given generated Sail decode and execute witnesses, it restores the
  clocked PMM-disabled exact-board boundary, flushes the source instruction
  cache and relates the observed Sail endpoint to the constructed source step.
- `ScalarAccessBoardExactPmaFenceIRawRoundSlot16` lifts an actual FENCE.I
  trace safety certificate and the entry slot-16 guard to the final clocked
  boundary. It retains the source/Sail retirement agreement, unchanged
  memory, empty MMIO projection, and determinism of every actual Sail macro.
- `ScalarAccessExactBoardResetFenceIRawExactPair` proves the complete cold-reset
  exact-board FENCE.I round from the first source instruction's decoding.
  The source cache is flushed, both PCs advance by four, memory is unchanged,
  and the source bus trace projects no MMIO. The final clocked board relation
  and controls hold, and every actual Sail macro shares the retirement result,
  endpoint, and trace. The focused FENCE.I field decoder is checked separately.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeCompressedAlignedStoreMatched`
  connects an actual compressed fetch and explicit source/Sail decode and
  redirect witnesses to the exact store-access trap beyond the SIG aperture.
  The rounds preserve memory and controls, report the original virtual address,
  project no MMIO from fetch or walk, and fix every actual Sail macro endpoint.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeLoadBody` adapts a successful
  Sv39 walk crossing the lower SIG boundary to a first-fragment PMA fault.
  The fault retains the original load address and the post-walk TLB, and the
  walk preserves memory with no MMIO projection.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeLoadMatched` composes that
  first-fragment fault with a matched base fetch and clocked trap entry. The
  actual source and Sail runs agree on the original virtual address and fault
  cause. Memory is unchanged, fetch and walk project no MMIO, and all actual
  Sail runs share the same wait flag, endpoint and trace.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeCompressedAlignedLoadMatched`
  connects an actual compressed fetch and explicit source/Sail decode and
  redirect witnesses to the exact load-access trap beyond the SIG aperture.
  The rounds preserve memory and controls, report the original virtual address,
  project no MMIO from fetch or walk, and fix every actual Sail macro endpoint.
- `ScalarAccessBoardExactPmaCompressedTranslatedLoadAccessFaultReplay` shares
  compressed fetch, explicit decode and redirect, and clocked load-trap
  replay across both SIG edges. `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeCompressedLoadMatched`
  applies it to the first-fragment PMA fault across the lower edge. Both
  actual macros report the original virtual address, preserve memory and
  controls, and project no MMIO from the fetch or walk. Every actual Sail
  macro shares the constructed wait flag, endpoint and trace.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeStoreGeometry` derives the
  split plan and first-fragment PMA denial from the successful store address
  translation. `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeStoreSource`
  uses that denial to construct the source store fault at the original virtual
  address with only the page walk's transactions and the updated TLB.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeStorePmaFaultFromWalk`
  realizes the same first-fragment denial in Sail. The actual Sv39
  translation and virtual store preserve memory, and the fault retains the
  original virtual address. The proof relates the post-walk TLB and fault
  state and shows that the routed walk projects no MMIO.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeStoreMatched` composes
  that fault with a matched base fetch and clocked trap entry. Both actual
  rounds report the same store access fault at the original virtual address.
  Memory and board controls are preserved, fetch and walk together project
  no MMIO, and all actual Sail runs share the wait flag, endpoint and trace.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeCompressedStoreMatched`
  pairs the lower-edge first-fragment store denial with an actual compressed
  fetch and explicit source and Sail decode and execute-redirect witnesses.
  Both rounds fault at the original virtual address, preserve memory and
  board controls, and project no MMIO from the combined fetch and walk.
  Every actual Sail macro shares the constructed wait flag, endpoint and trace.
- `ScalarAccessExactBoardResetFenceISlot16Focused` checks the reset
  slot 16 round through the focused symbolic decoder and the active
  instruction trace certificate. The resulting corollary certifies every
  actual Sail run from the reset word and preserves the final slot 16 guard.
- `ScalarAccessExactBoardResetFenceIRawExactPairSlot16` combines the exact
  cold-reset FENCE.I round with slot 16 safety. The initial RAM word's source
  decode supplies both actual retirements, the clocked board boundary, and
  an empty MMIO projection. Every actual Sail round reaches the same
  endpoint with a safe trace and a final slot 16 guard.
- `ScalarAccessBoardExactPmaObservedCompressedTrapFetchFocused` and
  `ScalarAccessBoardExactPmaObservedNoncompressedTrapFetchFocused` recover
  matching source and Sail fetches from actual synchronous trap observations.
  The typed observation selects the instruction form and bits, and the
  canonical sampled fetch supplies the source cache and TLB witnesses.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeCompressedLoadObservedCore`
  recovers the fetch from an actual compressed load trap and replays the
  lower SIG boundary crossing on both machines. It gives the trap at the
  original virtual address, empty MMIO, and a reachable exact final boundary
  with a coherent instruction cache and preserved PMM mode.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeCompressedLoadObservedCore`
  recovers the fetch from an actual compressed load trap and replays the
  aligned denial for a translation to `0x0C000020`. Both sides trap at the
  original virtual address. The replay has empty MMIO and preserves reachability,
  cache coherence and machine PMM at the exact final boundary.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeAlignedStoreObservedCoreFocused`
  recovers an ordinary store's matched fetch from the actual Sail observation.
  The source store decode determines the raw encoding and 12-bit immediate.
  With the aligned SIG-edge walk and trap-frame premises it gives the same
  source trap, unchanged memory, empty MMIO, and an exact clocked endpoint
  preserving reachability, instruction-cache coherence, and machine PMM.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeCompressedStoreObservedCore`
  reconstructs the matched compressed fetch from the actual Sail observation.
  For an aligned translated store at physical address `0x0C000020`, it pairs
  the two access-fault rounds at the original virtual address, with unchanged
  memory, empty MMIO, and an exact clocked endpoint preserving reachability,
  cache coherence, and the machine PMM controls.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeCompressedStoreObservedCore`
  recovers the compressed store fetch from the actual Sail observation and
  replays the lower SIG boundary crossing on both machines. It gives the
  store access fault at the original virtual address, unchanged memory,
  empty MMIO and an exact clocked endpoint preserving reachability, cache
  coherence and machine PMM.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeLoadObservedCoreFocused`
  recovers an ordinary load's matched fetch from the actual Sail observation.
  With a successful source decode and a walk crossing the lower SIG boundary,
  both machines trap at the original virtual address. The replay has empty
  MMIO, unchanged memory and an exact clocked endpoint preserving
  reachability, cache coherence and machine PMM.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeAlignedLoadObservedCoreFocused`
  recovers an ordinary load's matched fetch from the actual Sail observation.
  With a successful source decode and an aligned translation to `0x0C000020`,
  it gives the access fault on both
  machines at the original virtual address, with unchanged memory, empty
  MMIO, and an exact clocked endpoint preserving reachability, cache
  coherence and machine PMM.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeStoreObservedCoreFocused`
  recovers an ordinary store's matched fetch from the actual Sail observation.
  The source store decode determines the raw encoding and 12-bit immediate.
  For a walk crossing the lower SIG boundary it pairs the store access fault
  at the original virtual address. The replay has unchanged RAM, empty MMIO,
  and a clocked exact endpoint preserving reachability, cache coherence and
  machine PMM.
- `ScalarAccessExactBoardResetIllegalSourceFetch` starts with a noncompressed
  first RAM word that fails source decode. It builds the source illegal step
  and the actual sampled Sail fetch from the reset state. The concrete
  `0x6b` corollary discharges both encoding checks by computation.
- `ScalarAccessExactBoardResetReservedBasePairedFocused` pairs the actual
  cold-reset Sail trap for RAM word `0x6b` with the RocqVM illegal-instruction
  step. Both report the instruction word as the trap value. The Sail round
  preserves memory, has a slot 16 safe trace and retains the final slot 16
  guard. Any other observed Sail round has the same outcome.
- `ScalarAccessExactBoardResetCustomCsrSourceFetch` uses the reset RAM
  word `0x7ff02073` to obtain the source fetch, the actual sampled Sail
  fetch and the source illegal-instruction step. It derives the quiet
  interrupt sample directly from the exact board reset.
- `ScalarAccessExactBoardResetIllegalPairedFocused` pairs reset illegal
  instruction traps for any first RAM word with low bits `11`, failed
  source decode and Sail decode to `ILLEGAL`. The two sides report the same
  word as the trap value. The actual Sail macro preserves memory, has a
  slot 16 safe trace and retains the slot 16 guard. Its observed outcome
  is unique across Sail macro runs.
- `ScalarAccessExactBoardResetCustomCsrPairedFocused` pairs the actual
  cold-reset traps for CSRRS x0,x0 at address `0x7ff` from the first RAM word
  alone. The result gives the common trap value `0x7ff02073`, unchanged Sail
  memory, safe Sail events and the final slot 16 guard. Determinism fixes
  the observed outcome on other Sail runs. The active phase and full round
  are checked in `ScalarAccessExactBoardResetCustomCsrActiveSlot16` and
  `ScalarAccessBoardExactPmaResetUndefinedCustomCsrFocused`.
- `ScalarAccessExactBoardResetIllegalEndpointFocused` derives the actual
  Sail trap PC and machine CSRs for a first aligned word decoded as ILLEGAL.
  `ScalarAccessExactBoardResetIllegalPairedEndpointFocused` proves those
  fields agree with the source trap when source decode fails, while carrying
  the unchanged Sail memory, slot 16-safe trace and final guard.
- `ScalarAccessBoardExactPmaResetUndefinedCustomCsrEndpointFocused` gives
  the actual cold-reset custom CSR macro with unchanged memory, slot 16
  safety, and the Sail trap PC, mepc, mcause and mtval. The handler
  projection uses the same run as the observable trap.
- `ScalarAccessExactBoardResetCustomCsrPairedEndpointFocused` pairs the actual source and Sail trap endpoints for
  the reset custom CSR word. Both sides have PC zero, the reset PC in
  mepc, illegal-instruction cause 2 and the raw word in mtval.
- `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeCompressedLoadObservedCoreDecodeFocused`
  recovers the generated compressed decoder run from the source decode
  and the fetched misa.C bit. The replay uses the TLB from the observed
  fetch and proves the common access fault, empty MMIO projection,
  clocked endpoint and next exact board boundary.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeCompressedLoadObservedCoreDecodeFocused` covers crossing loads at the lower SIG boundary.
  `ScalarAccessBoardExactPmaTranslatedSigUpperEdgeCompressedStoreObservedCoreDecodeFocused` covers aligned stores at the upper boundary. Both derive
  the Sail decoder and redirect from source decode and preserve the TLB
  selected by fetch before replaying the data walk.
- `ScalarAccessBoardExactPmaTranslatedSigLowerEdgeCompressedStoreObservedCoreDecodeFocused`
  covers stores crossing the lower SIG boundary. It derives Sail decode
  and execute from the source compressed decode, then replays the fault
  with the post-fetch TLB and proves the next exact board boundary.
- `ScalarAccessExactBoardResetSyncSourceFetch` proves the source
  `hart_step_using` trap and the aligned Sail fetch for the cold-reset
  ECALL and EBREAK words.
- `ScalarAccessExactBoardResetSyncMatchedFetch` derives matched source and
  Sail base fetches for both reset words, carrying the filled source
  instruction cache, the RAM fetch transactions, and the Sail register frame.
- `ScalarAccessSyncInstructionSlot16Trace` certifies the generated
  decode and execute phases for both instructions. Decode emits no events,
  and execute produces the Machine trap with a slot 16-safe trace.
- `ScalarAccessResetSyncHandlerSlot16` proves the actual Machine exception
  delegation and selected handler runs for both synchronous instructions.
  Both runs have slot 16-safe traces.
- `ScalarAccessResetSyncEndpointFields` identifies PC, mepc, mcause and mtval
  on the source trap and the clocked Sail handler endpoint for both reset
  instructions.
- `ScalarAccessBoardExactPmaObservedFenceIRawMatchedSourceDecode` combines
  a successful source decode with matched fetch runs to derive an actual
  retiring macro, the clocked exact board boundary, and slot 16 safety.
- `ScalarAccessBoardFenceISourceDecodedReplay` starts with
  `decode32 raw = Some I_FenceI` and constructs the generated Sail
  decoder result and retiring barrier run on the same word.
- `ScalarAccessRvcOrdinaryLoadDecodedReplay` starts with a successful
  source compressed-load decode and enabled misa.C. It produces the
  generated decoder run and its execution redirect with the same width,
  registers and effective-address immediate.
- `ScalarAccessRvcOrdinaryStoreDecodedReplay` starts with a successful
  source compressed-store decode and enabled misa.C. It produces the
  generated decoder run and its execution redirect with the same width,
  base register, data register and effective-address immediate.
- `ScalarAccessRawLoadStoreDecodeInversion` recovers the canonical encoding
  and sign-extended immediate from a successful ordinary load or store
  decode. For a supplied sign-extended 12-bit immediate it identifies the
  same immediate in the canonical word. A decoded LD forces the signed flag.

`ScalarAccessResetSyncBoardFrame.v` checks the cold-reset synchronous trap
postlude's one-tick device relation and its board controls, TLB, reservation
address, hart ID, and updated MIP frame.

`ScalarAccessResetSyncExactRHart.v` checks the concrete post-trap
`R_hart` relation for both cold-reset synchronous instructions from
the matched pre-execution hart and the enabled clock increment.

`ScalarAccessExactBoardResetSyncCacheBoundary.v` checks the exact
board boundary after installing the cold-reset source fetch's
instruction cache fill. The source hart's TLB and CSR state and the
paired Sail register state still satisfy the boundary relation.

`ScalarAccessExactBoardResetSyncRound.v` checks the actual cold-reset
Machine ECALL and EBREAK rounds. The proof pairs the source trap with
the typed Sail outcome, unchanged Sail physical memory, the shared
sampled PC, and preservation of the PMP slot 16 guard by the safe trace.

`ScalarAccessExactBoardResetSyncBoundaryAfterCache.v` rebuilds the exact
board boundary after either trap and one clock tick, for any source
instruction-cache fill. It composes the device and register frames with
the concrete post-trap hart relation.

`ScalarAccessExactBoardResetSyncPairedEndpointFocused.v` combines the
actual source and Sail reset rounds with the shared sampled PC and
the architectural endpoint fields. For both ECALL and EBREAK, both
models reach PC zero and agree on mepc, mcause and mtval.

`ScalarAccessExactBoardResetSyncBoundary.v` links the source hart step
and actual typed Sail macro to the exact next board boundary for
Machine ECALL and EBREAK at cold reset. The Sail macro preserves
physical memory and the PMP slot 16 guard.

`ScalarAccessLuiGeneratedSlot16Run.v` runs the generated LUI decoder
and execution for any 20-bit immediate and register index. Its actual
register-write trace is safe for PMP slot 16, including writes to x0.

`ScalarAccessExactBoardResetLuiSourceStep.v` proves the source fetch and
retiring hart step for an encoded cold-reset LUI with arbitrary immediate and
destination register. It also supplies the matching generated Sail base fetch.

`ScalarAccessExactBoardResetLuiRetireRHart.v` relates the source integer
write and retirement to the clocked Sail success endpoint. Its premises
capture the entry-state hart relation, the sampled register frame and
the two counter gates, and it covers every destination register.

`ScalarAccessExactBoardResetLuiMacroFocused.v` executes the generated
Sail cold-reset LUI macro with one tick and unchanged physical memory.
It proves the typed retirement observation and identifies the endpoint
as the postlude of the exact destination-register write.

`ScalarAccessExactBoardResetLuiBoundaryFocused.v` combines the observed
Sail LUI retirement with the exact source endpoint. A reflected silent
source schedule suffices to obtain the exact next board boundary.

`ScalarAccessExactBoardResetAuipcSourceStep.v` proves the source fetch and
retiring step for a cold-reset AUIPC with arbitrary immediate and destination.
The destination write adds the sign-extended upper immediate to the sampled
source PC. The theorem supplies the matching generated Sail base fetch.

`ScalarAccessExactBoardResetLuiSourceLabelledRelaxed.v` proves the labelled
source LUI round with one CLINT tick, silent and relaxed reachability, empty
MMIO and byte coherence between the updated instruction cache and RAM.

`ScalarAccessExactBoardResetAuipcMacroFocused.v` proves the actual generated
Sail AUIPC macro for arbitrary immediate and destination, including typed
retirement, exactly one clock tick and unchanged physical memory.

`ScalarAccessExactBoardResetUpperImmSourceLabelled.v` factors the source
schedule for upper-immediate retirement. Given a successful source fetch
and retiring step, it supplies the labelled schedule and coherent cache.

`ScalarAccessExactBoardResetUpperImmBoundary.v` reconstructs the exact
board boundary from the clocked generated retirement, the silent source
step, and the shared destination value. It preserves the board controls.

`ScalarAccessExactBoardResetLuiSynchronized.v` pairs those LUI executions
from cold reset. The labelled source macro and generated Sail macro both
retire, leave the MMIO projection empty and reach a clocked exact-board
boundary with a coherent instruction cache. The theorem supplies both
silent and relaxed source reachability.

`ScalarAccessExactBoardResetAuipcSynchronized.v` pairs cold-reset AUIPC
for every immediate and destination. The source and Sail use the same
sampled PC for the destination write, retire with empty MMIO and reach
a clocked exact-board boundary with a coherent instruction cache.

### Exact reset instruction schedules

- `ScalarAccessExactBoardResetSyncCanonicalInvariant` establishes the canonical cache invariant at the computed Machine ECALL and EBREAK endpoints.
- `ScalarAccessExactBoardResetLuiSchedulePrefix` prepends the exact reset LUI round to any suffix admitted by the RAM outcome schedule matcher, preserving typed observations and the final exact invariant.
- `ScalarAccessExactBoardResetCompressedFetch` matches the source and Sail fetch paths for an arbitrary compressed reset halfword and proves Sail fetch slot-16 safety.
- `ScalarAccessExactBoardResetCAddiSourceStep` derives a two-byte source fetch and integer ALU step from the reset halfword and its C.ADDI fields.
- `ScalarAccessExactBoardResetCAddiPhysicalBody` checks Sail’s generated C.ADDI decoder and execution of its lowered ADDI body under the physical handler.
- `ScalarAccessExactBoardResetRegisterSourceLabelled` constructs the source labelled and silent round for a register write given its fetch and RAM bus witnesses, including the relaxed trace and empty MMIO projection.
- `ScalarAccessExactBoardResetRegisterRetireRHart` relates the source and Sail register-write retirement states with the supplied instruction length and matching writeback value.
- `ScalarAccessExactBoardResetCAddiMacro` constructs the actual generated Sail macro from the reset compressed fetch, interrupt and trigger phases, and redirected ADDI body. It proves retirement after one clock tick with unchanged physical memory.
- `ScalarAccessExactBoardResetRegisterBoundary` uses the reflected source schedule to derive the exact clocked board endpoint and preserved controls for register retirement at the supplied instruction length.
- `ScalarAccessBoardExactPmaRamOutcomeRelaxedTrace` replays each exact RAM schedule round with its typed outcome and bus trace in the relaxed model, including its MMIO projection and relaxed board reachability.
- `ScalarAccessExactBoardResetRegisterSynchronized` pairs the labelled reset register-write step with observed Sail retirement and derives the next exact invariant, including source cache coherence and relaxed replay.
- `ScalarAccessExactBoardResetCAddiPaired` pairs reset C.ADDI for all certified fields with nonzero destination, including typed Sail retirement, the clocked boundary, and empty MMIO.
- `ScalarAccessExactBoardResetSyncStrengthened` pairs Machine ECALL and EBREAK with the exact cache-filled source endpoint, typed Sail trap, one clock tick, empty MMIO, and slot-16 safety.
- `ScalarAccessBoardExactPmaRamOutcomePrefix` composes a typed reset round with unchanged RAM and an admitted Sail suffix. Determinism identifies the prefix memory with the clocked source endpoint.
- `ScalarAccessExactBoardResetAuipcSchedulePrefix` instantiates that composition with the generated cold-reset AUIPC and its matching source round.
- `ScalarAccessExactBoardResetRegisterSuccessorFetch` establishes the source fetch conditions after a four-byte reset register write, including the exact successor PC, PMP and RAM range, and absence of a pending interrupt for arbitrary interrupt inputs.
- `ScalarAccessExactBoardResetCAddiSchedulePrefix` and `ScalarAccessExactBoardResetSyncSchedulePrefix` extend the typed RAM schedule by a paired reset C.ADDI or Machine ECALL/EBREAK round before an admitted suffix.
- `ScalarAccessBoardExactPmaRamRelaxedReplay` starts with an admitted generated Sail schedule from exact reset and derives its typed relaxed source trace, MMIO projections, and final exact invariant.
- `ScalarAccessExactBoardBareColdRvcResidueTwo` constructs the paired halfword fetch and coherent source cache fill when the Bare PC is two modulo four. Its Sail result frames registers and physical memory.
- `ScalarAccessExactBoardBareColdAlignedRvcMatchedRound` uses either halfword fetch position to construct a retiring compressed ALU round that preserves RAM, the exact boundary, and the board controls.
- `ScalarAccessExactBoardResetLuiCAddiSchedule` constructs consecutive LUI and C.ADDI retirements from the words at reset PC and reset PC plus four. The second round starts from the actual LUI endpoint. Both rounds preserve physical memory and the final board boundary satisfies the exact invariant.
- `ScalarAccessBoardExactPmaRamOutcomeScheduleAppend` appends any two typed RAM outcome schedules at their shared source boundary and final Sail register state, preserving the input, boundary, and observation lists.
- `ScalarAccessExactBoardResetLuiCAddiSourceFacts` establishes the next source PC at `0x80000006`, with Bare Machine translation, W2 RAM and PMP permissions, and no pending interrupt.
- `ScalarAccessExactBoardResetLuiTwoCAddiSchedule` constructs three consecutive retirements from the reset LUI and the C.ADDI halfwords at `0x80000004` and `0x80000006`. Each round starts from the actual source and Sail endpoints of the preceding round, and the final exact invariant and physical memory are preserved.
- `ScalarAccessExactBoardBareRvcRamSchedule` turns any finite source path with certified compressed ALU fetches into a typed RAM schedule, with consecutive step numbers, an exact final boundary, and unchanged physical memory.
- `ScalarAccessExactBoardBareRvcRamProgram` constructs the source path from a RAM encoding certificate for a list of compressed ALU instructions. The proof carries the actual writeback and cache fill to each successor and preserves the fetch guards through the PC, privilege, PMP and interrupt state.
- `ScalarAccessExactBoardResetLuiRvcProgram` constructs the reset LUI round and a certified compressed ALU program of arbitrary length as one typed schedule. The compressed suffix starts with the actual updated hart and Sail state after LUI. The number of suffix observations equals the program length, and the final board invariant and physical memory are preserved.
- `ScalarAccessExactBoardResetRvcFetchDomain` derives the width-specific fetch range from the reset RAM window and PC residue, including a halfword at the end of RAM. Reset Machine PMP permits either fetch width.
- `ScalarAccessBoardExactPmaRamOutcomeSailSchedule` extracts the generated Sail schedule from a typed RAM schedule. Sail determinism identifies the boundaries, final state and physical memory of every generated run with the same inputs.
- `ScalarAccessExactBoardResetRvcProgram` executes a certified compressed ALU program directly from cold reset and preserves the exact boundary and physical memory.
- `ScalarAccessBoardExactPmaRamOutcomeSailRelaxed` derives a typed relaxed source trace with the same observations and per-round MMIO projections for any generated Sail schedule whose inputs have a typed RAM certificate.
- `ScalarAccessExactBoardResetRvcProgramFromLength` derives all per-instruction fetch premises from the RAM encodings, the starting PC residue and one global byte bound. `ScalarAccessExactBoardResetRvcProgramFromLengthConvenience` uses that certificate to construct the schedule directly from cold reset.
- `ScalarAccessExactBoardResetAuipcEndpointFocused` exposes the exact cache-filled source hart and clocked board state after the paired reset AUIPC, including the addition to the pre-retirement PC.

### Mutable RAM and cache repair

- `ScalarAccessBoardExactPmaReachableStoreBeforeCacheRepair` proves exact architectural and committed-RAM agreement for an observed generated STORE before restoring instruction-cache coherence.
- `ScalarAccessBoardExactPmaCacheRepairableSchedule` and `ScalarAccessBoardExactPmaCacheRepairableRelaxedTrace` compose real silent cache repairs between matched macros. They retain the actual Sail memory, boundary observations and per-round MMIO projections, and transfer safety from the reachable relaxed execution to those Sail boundaries.
- `ScalarAccessExactBoardTaggedCacheRepairReplay` composes distinct repairable round matchers selected by each input's tag.
- `ScalarAccessBoardExactPmaGeneratedStoreCacheRepairable` reflects an independently supplied generated STORE, preserves its complete Sail result and yields a repairable boundary with matching committed RAM.
- `ScalarAccessExactBoardResetTaggedCacheRepairSafeTrace` transfers safety from relaxed source executions along a tagged schedule from cold reset. `ScalarAccessExactBoardMixedGeneratedObservedSafeTrace` combines generated, observed and cache-repairable rounds and keeps each actual Sail boundary and typed source observation.
- `ScalarAccessSourceRoutedStoreSourceRelabel` identifies the complete committed endpoint of an independently classified routed STORE and labels it with the original transactions followed by its drain.

### Generated software traps and source routing

- `ScalarAccessExactBoardEcallPostlude` and `ScalarAccessExactBoardEcallMatchedCore` prove agreement for the generated ECALL handler and its clock update with an exact source fetch. They cover both Machine and Supervisor trap targets, with cause determined by the incoming privilege.
- `ScalarAccessExactBoardEcallTypedRoutedConnector` and `ScalarAccessExactBoardEbreakTypedRoutedConnector` keep the complete endpoint and transactions of an independently served source bus step in a clocked typed round.
- `ScalarAccessExactBoardEcallActualRoutedRound` and `ScalarAccessExactBoardEbreakActualRoutedRound` derive the Machine-mode guard conditions from reachability and match independently supplied generated and source executions.
- `ScalarAccessExactBoardSoftwareTrapApertureClassify` recovers the direct RAM fetch and complete ECALL or EBREAK trap endpoint from the actual routed transactions and their RAM aperture evidence. The classification is independent of privilege and translation mode.

### Exact routed LOAD and mixed schedules

- `ScalarAccessBoardExactPmaAlignedLoadReplayWithControls` retains the source load's cache and clock endpoints and proves preservation of the Sail board control registers.
- `ScalarAccessExactBoardMixedGeneratedObservedStoreSafeTrace` composes generated rounds, observed rounds and generated STORE rounds that require a silent I-cache repair. The trace retains the actual Sail memory and per-round outcomes and satisfies the relaxed source safety transfer.

- `ScalarAccessExactBoardResetIntegerFenceAluResidueClosed` constructs the generated cold-reset schedule and relaxed replay for certified mixed compressed ALU, upper-immediate, base ALU and FENCE.I programs. The concrete FENCE.I adapter covers both halfword-aligned PC residues modulo 4.
- `ScalarAccessExactBoardGeneratedStoreApertureReplaceSource` derives the canonical source fetch from the generated STORE's actual fetch and preserves the actual handwritten transactions and the complete committed hart, including with translated fetch.
- `ScalarAccessExactBoardGeneratedStoreServedRound` derives the concrete STORE route witness from the actual source transactions. Its generated and routed round preserves the complete committed handwritten hart and the exact event-plus-drain trace, and establishes the cache-repairable boundary.
- `ScalarAccessExactBoardSoftwareTrapGeneratedApertureRaw` matches independently generated and routed ECALL and EBREAK executions from their actual fetched words at both supported trap targets.
- `ScalarAccessExactBoardGeneratedAlignedLoadServedRound` and `ScalarAccessExactBoardGeneratedSplitLoadServedRound` match actual generated and routed successful RAM LOADs in the aligned and translated cross-page cases. They recover the loaded bytes from the served source transactions and preserve the complete retired source hart, exact event trace and unchanged RAM.
- `ScalarAccessSourceRetirementBusResponses` proves that every transaction of a successfully retired handwritten instruction received `BusOk`, including instruction fetches, page-table walks, and successful atomic memory operations. `ScalarAccessExactBoardRetiredBusLowBound` combines this fact with the actual board route to derive RAM aperture membership from the RAM base lower bound on each request address.
- `ScalarAccessExactBoardGeneratedStoreServedRoundLowBound` applies the retirement result to the generated and routed STORE round. The caller supplies the lower bounds for the actual transactions and the existing Machine PMM admission condition.
- `ScalarAccessExactBoardBaseAluRoutedApertureClassify` recovers the actual source fetch, its RAM trace, and the complete retired BaseALU hart using coherent fetch observations.
- `ScalarAccessExactBoardGeneratedMisalignedSingleLoadServedRound` covers the remaining successful base LOAD case with one served fragment. It derives the exact source-loaded bytes from the actual routed event and preserves the complete retired hart, transaction list and RAM.
- `ScalarAccessExactBoardGeneratedLoadServedRound` dispatches a decoded base LOAD to the aligned, single-fragment or cross-page proof. `ScalarAccessExactBoardGeneratedLoadServedRoundLowBound` obtains the RAM aperture from the actual successful retirement and lower bounds on its request addresses.
- `ScalarAccessExactBoardGeneratedBaseAluServedRound` matches the independently supplied generated BaseALU retirement and routed source retirement at their complete endpoints. It supports canonical encodings and raw words accepted by the BaseALU classifier.
- `ScalarAccessBoardExactPmaActualCompressedFetchMatch` recovers the coherent handwritten fetch from an actual generated compressed fetch. `ScalarAccessExactBoardGeneratedCompressedEbreakServedRound` uses that fetch to pair the complete generated and routed source breakpoint endpoints, retaining the actual source transaction trace.
- `ScalarAccessExactBoardObservedLoadServedRoundLowBound` recovers the actual Sail fetch and active hart from the typed retirement, then pairs every decoded and RAM-served successful base LOAD shape with the actual labeled source step using only the request-address lower bound. `ScalarAccessExactBoardGeneratedBaseAluServedRoundLowBound` derives BaseALU RAM aperture from the routed retirement and the same lower bound.
- `ScalarAccessExactBoardObservedBaseAluServedRoundLowBound` and `ScalarAccessExactBoardObservedStoreServedRoundLowBound` recover the actual fetch from the typed Sail retirement and derive the RAM aperture from request lower bounds. The STORE endpoint includes the buffer commit and retains the Machine PMM premise.
- `ScalarAccessExactBoardObservedCompressedEbreakServedRound` and `ScalarAccessExactBoardSoftwareTrapObservedApertureRaw` pair compressed EBREAK, base EBREAK and ECALL from typed Sail trap observations and independently routed source events on the RAM aperture.
- `ScalarAccessExactBoardBranchUpperRoutedApertureClassify` recovers the full source retired hart and original source fetch trace for RAM-served branch and upper-immediate instructions.
- `ScalarAccessExactBoardObservedBranchServedRoundLowBound` pairs the actual typed Sail branch retirement and independently routed source retirement at their complete endpoints. It retains the original event transactions for taken and fall-through branches and derives the RAM aperture from request lower bounds.
- `ScalarAccessSourceSoftwareTrapBusResponses` proves that synchronous source traps with causes 3, 8, 9 and 11 emit no fault response. `ScalarAccessExactBoardSoftwareTrapBusLowBound` derives RAM aperture for these actual routed events from per-request address lower bounds.
- `ScalarAccessSourceRoutedJumpClassifier`, `ScalarAccessExactBoardGeneratedJumpServedRound` and `ScalarAccessExactBoardObservedJumpServedRoundLowBound` pair actual JAL and JALR retirements with the exact source event transactions and full retired hart. The typed-observation adapter derives the Sail fetch and uses the actual request lower bounds for the source RAM aperture.
- `ScalarAccessExactBoardResetConcreteComputeEbreak` derives the final EBREAK fetch certificate after the cold-reset compute fold from the word in RAM, the halfword-aligned PC and its four-byte RAM window.
- `ScalarAccessExactBoardObservedSoftwareTrapLowBound` pairs typed ECALL, EBREAK and C.EBREAK traps with independent routed source events using request-address lower bounds.
- `ScalarAccessSourceRoutedFenceClassifier` recovers the original routed fetch and exact source FENCE or FENCE.I retirement, including the instruction-cache effect.
- `ScalarAccessExactBoardGeneratedCJumpServedRound` and `ScalarAccessExactBoardObservedCJumpServedRoundLowBound` pair an actual C.J retirement with the independently routed source fetch and complete hart endpoint. The observation wrapper derives the RAM aperture from request address lower bounds.
- `ScalarAccessExactBoardGeneratedFenceServedRound` and `ScalarAccessExactBoardObservedFenceServedRoundLowBound` check actual retirements for canonical FENCE.I, FENCE RW and FENCE.TSO encodings. They pair the independently routed source event and the full clocked retirement state, including the instruction-cache effect.
- `ScalarAccessSourceRoutedMulDivClassifier` checks the actual routed fetch and exact source RV64M and word-width multiply/divide retirement, including the register write.
- `ScalarAccessExactBoardGeneratedMulDivServedRound` and `ScalarAccessExactBoardObservedMulDivServedRoundLowBound` pair actual RV64M retirements with the original routed source event and the complete clocked retirement state.
- `ScalarAccessExactBoardGeneratedCIndirectJumpServedRound` and `ScalarAccessExactBoardObservedCIndirectJumpServedRoundLowBound` pair C.JR and C.JALR with their original routed bus transactions, masked target address, and complete retired hart. The observed theorem derives the RAM aperture from request lower bounds.
- `ScalarAccessBoardExactPmaMmioRelaxedTrace` replays each original bus transaction list in a mixed RAM/MMIO schedule with relaxed hart steps and reaches the matching clocked board boundary. `ScalarAccessExactBoardIntegerSpecialMmioReplay` supplies that ordered trace for mixed admitted schedules starting at cold reset, with final memory equality and Machine PMM disabled.

The checked generated software-trap adapters admit ECALL, EBREAK and
C.EBREAK from their actual dispatch prefixes. They derive the trap cause and
value through the observed matcher and replay the corresponding source
round at the exact clock boundary.

The checked mixed RAM/MMIO schedule identification theorem aligns a typed
source replay with an independently supplied Sail execution for the same
inputs. It equates the full boundary list, final registers and final memory,
identifies the outcome labels with the source projections, and returns the
relaxed certificate carrying the original per-round bus transactions.

The cold-reset branch/compute/EBREAK endpoint theorem checks the corresponding
mepc, mcause and mtval values on both sides. The source trap targets PC zero
because the preceding schedule preserves the reset mtvec.

- `ScalarAccessExactBoardSoftwareTrapMmioReplay` composes generated software
  traps, integer and control rounds, and labelled MMIO from cold reset.
- `ScalarAccessBoardExactPmaMmioRelaxedCut` gives typed Sail and relaxed
  source schedules on both sides of any round cut, with the same boundary
  and memory at the cut.
- `ScalarAccessBoardExactPmaRelaxedPrefixSafety` derives relaxed trace
  safety for every prefix of an admitted mixed Sail schedule and retains
  one common observation sequence throughout.
- `ScalarAccessExactBoardWfiWakeGeneratedMatcher` matches a generated
  pending-interrupt wake on a waiting hart to the exact clocked source
  round, with label `HWfiWake` and an empty transaction list.
- `ScalarAccessExactBoardResetEcallMatchedFetchProvider` derives the exact
  callback-matched ECALL fetch from the reset RAM image at either
  halfword-aligned PC residue.
- `ScalarAccessExactBoardMemoryAtomicTrapMmioReplay` extends the cold-reset
  mixed replay with RAM and data-trap rounds, LR/SC/AMO, fetch faults,
  MRET/SRET and WFI wake. It retains the Sail labels, original source
  transactions, and exact final boundary and memory.
- `ScalarAccessSourceRoutedCAddiClassifier` recovers the actual source
  C.ADDI fetch and retired register state from an independently routed
  retirement with RAM fetch evidence.
- `ScalarAccessBoardExactPmaFpMmioReplay` adds observed FCLASS, FEQ, FLT,
  FLE, moves to integer registers and supported floating-point register
  operations to the mixed matcher for `SailFloatOps`.
- `ScalarAccessBoardExactPmaIllegalBaseFromFetch` matches observed base
  fetches whose word is illegal in both decoders and retains the actual
  fetch transactions. It includes a computed instance for `0x6b`.
- `ScalarAccessExactBoardResetComputeEcallSuffix` appends an exact ECALL
  to a cold-reset compute prefix using the original RAM image at the
  folded hart.
- `ScalarAccessExactBoardMixedObservedReplay` checks a single cold-reset
  schedule that can also interleave floating-point register instructions,
  base and compressed illegal traps, and covered compressed memory rounds.
  The replay keeps ordered source transactions and Sail outcome labels.
- `ScalarAccessExactBoardGeneratedCAddiServedRound` matches actual routed
  C.ADDI retirement and fetch transactions to the exact clocked boundary.
- `ScalarAccessExactBoardResetBranchComputeFoldEcall` proves terminal PC,
  MEPC, MCAUSE and MTVAL projections for the machine ECALL trap following
  the reset compute fold.
- `ScalarAccessBoardExactPmaObservedFpBinary` matches observed single-
  and double-precision FADD, FSUB, FMUL and FDIV, using typed retirement
  to obtain fetch evidence and the no-interrupt decision.
- `ScalarAccessBoardExactPmaObservedFpMinMax` matches observed single-
  and double-precision FMIN and FMAX retirements with exact source
  transactions and board controls.
- `ScalarAccessBoardExactPmaObservedFpSqrt` and
  `ScalarAccessBoardExactPmaObservedFpFma` match observed FSQRT and fused
  multiply-add retirements in both precisions, including flags and
  the original fetch trace.
- The mixed observed profile includes arithmetic, square root and fused
  FP rounds and transfers relaxed transaction-trace safety to every
  prefix of an admitted Sail run.
- `ScalarAccessBoardExactPmaObservedFpPrecision` matches observed FCVT.S.D
  and FCVT.D.S. The mixed cold-reset profile includes both and obtains
  the prefix-safety labels from the same admitted schedule.
- `ScalarAccessBoardExactPmaObservedFpToInt` matches all eight observed
  FP-to-integer conversions, including x0, with accrued flags and the
  original fetch trace.

`ScalarAccessBoardExactPmaObservedFpFromInt` proves FCVT from each signed
or unsigned 32-bit or 64-bit integer format to either FP precision. It
derives the generated decoder run at the actual fetch state and preserves
the accrued flags and exact board controls.

The unified observed cold-reset replay includes both FP/integer conversion
directions, the all-address, selected and denied SFENCE.VMA paths, and
the labelled memory, CSR and MMIO profile. This permits CSR writes that
enable FP within the same schedule that executes the conversions. The
replay and all-prefix safety corollaries use the same Sail observations.

`ScalarAccessRawFpMemoryEncoding` checks source decoding of FLW, FLD, FSW
and FSD directly from the raw opcode and width fields.

`ScalarAccessBoardExactPmaObservedAsynchronousOutcome` derives the selected
source interrupt from the observed Sail trap label and proves exact
one-tick replay with an empty transaction list and equal memory. The
mixed cold-reset replay includes this observed interrupt path.

`ScalarAccessBoardExactPmaObservedBitmanip` uses the real fetch and
dispatch selected by the Sail retirement. Each case in `R_scalar_bitmanip`
replays with an equal retirement label, unchanged RAM and preserved
board controls. Admission still requires a generated decoder run for the
observed encoding.
