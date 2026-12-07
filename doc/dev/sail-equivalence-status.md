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
