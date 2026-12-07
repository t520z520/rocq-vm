(** * Typed Sail observation of a misaligned LW or LWU at MSIP[0]+2 *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart FloatOps PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome SailStepObservation BoundaryOutcomeAgreement SailPhysicalBus SailScalarPhysicalBus
  HartStateEquiv ClockBridge PCBridge PmpEquiv IrqEquivUpdateFull IrqEquivTimerProfile
  SailBoardInputs ScalarAccessUpdateMip ScalarAccessSampledNoIrq
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardTranslationProfile ScalarAccessBoardExactPmaLoadBoardFinishLength
  ScalarAccessBoardExactPmaObservedTrapFetchMatch ScalarAccessBoardExactPmaBareLoadDenial
  ScalarAccessBoardExactPmaClintMisalignedWordLoadFault
  ScalarAccessPointerMask ScalarAccessPaging ScalarPagingProfilePreservation
  ScalarAccessFetchDataFrame ScalarAccessSetupPmm ScalarAccessActiveLoad
  ScalarAccessOrdinaryTrapHandler MemComposition.
From RocqVMProofs.SailEquiv Require SailIrqUpdate SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_observed_clint_misaligned_word_load_fault `{FloatOps}
    initial_ram disk sectors sys h s step_no (signed : bool) (imm : bv 12) (rs rd : reg_id)
    tlb ic fetch_bus fetched t_fetch waiting final final_mem trace :
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let h_read := set_icache (set_tlb h tlb) ic in
  let raw := encode_load W4 signed imm rs rd in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let addr := scalar_clint_misaligned_word_load_addr in
  let outcome := HTrap false (exception_code ExcLoadAccessFault) addr in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h sampled rom ram fetch_bus
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  bv_add (read_xreg h rs) (sext64 imm) = addr ->
  eff = PrivM ->
  pmp_check (csr_pmp cs) eff addr W2 AccLoad = true ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  exists reported,
    let info := active_load_instruction_info sampled W4 signed imm rs rd false in
    let step := ST.Step_Execute (ST.Trap
      (ST.register_lookup sail_priv_reg entry, reported, sail_pc entry), info) in
    sail_macro_observation handle step_no false initial s mem waiting trace
      (observe_sail_macro_outcome initial false waiting step) /\
    ST.instr_info_compressed info = false /\
    ST.instr_info_instbits info = raw /\
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace outcome /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb addr W4
      [scalar_clint_misaligned_word_load_fault_txn] (LoadFault ExcLoadAccessFault addr tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      [scalar_clint_misaligned_word_load_fault_txn] sys sys.
Proof.
  intros rom ram mem irqs mtime s_irq sampled entry h_read raw cs priv eff addr outcome initial
    ((Hreach & _ & Hboundary) & Hpmm_machine) Hwait Hnone Hmatch Haddr Hmachine Hallow Hactual.
  assert (Hpmm : scalar_pmm_disabled s eff) by now rewrite Hmachine.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hrel.
  pose proof (scalar_exact_boundary_devices _ _ _ _ Hboundary) as Hdev.
  pose proof (scalar_exact_boundary_software_mip _ _ _ _ Hboundary) as Hsoftware.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa; reflexivity).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (t_irq & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime Hirq_rel HS_irq Hmip Hmask Hnone)
    as (t_dispatch & Hdispatch).
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct Hmatch as (_ & _ & _ & Hfetch & _ & _ & Hfetch_frame).
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched entry tlb ic
    Hirq_rel Hfetch_frame ltac:(intros; reflexivity)) as (_ & Hlanding & Hentry & _ & Hentry_frame).
  pose proof (scalar_board_sampled_data_register_frame s entry Hentry_frame) as Hframe.
  pose proof (scalar_board_controls_from_sampled_data_frame s entry Hentry_frame) as Hentry_controls.
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_controls Hpmm) as Hentry_pmm.
  assert (Hhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0).
  { rewrite (Hframe _) by (reflexivity || discriminate).
    exact (scalar_exact_boundary_mhartid _ _ _ _ Hboundary). }
  assert (Htable : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) entry =
      scalar_exact_board_pma_regions 0x80000000).
  { rewrite (Hframe _) by (reflexivity || discriminate).
    exact (scalar_exact_board_sv39_pma _ _ (scalar_exact_boundary_controls _ _ _ _ Hboundary)). }
  assert (HS_entry : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa entry))
    (MachineWord.N_to_word 1 1) = true).
  { unfold sail_r_misa in *. rewrite Hframe by (reflexivity || discriminate). exact HS. }
  pose proof (scalar_paging_registers_from_hart h_read entry eff Hentry Hpaging Hsatp) as Hregs.
  assert (Hbare : translation_active cs eff = false) by (rewrite Hmachine; reflexivity).
  destruct (scalar_exact_board_clint_misaligned_word_load_first_fault cs priv tlb sys entry
    Hhartid Hbare Htable (R_hart_pmp _ _ Hentry) Hlegal Hallow) as (tread & Hread & Hdata & Hbus).
  assert (Hranges : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(addr, 4%nat)]
    [scalar_clint_misaligned_word_load_fault_txn] (LoadFault ExcLoadAccessFault addr tlb)).
  { change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges false addr W4) [scalar_clint_misaligned_word_load_fault_txn]
      (LoadFault ExcLoadAccessFault addr tlb)).
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) addr W4) [scalar_clint_misaligned_word_load_fault_txn]
      (LoadFault ExcLoadAccessFault addr tlb)) in Hdata.
    now rewrite Hbare in Hdata. }
  destruct (scalar_exact_board_bare_single_fragment_load_physical_fault 0x80000000
    cs priv tlb entry rom ram addr addr W4 [scalar_clint_misaligned_word_load_fault_txn] tread
    eq_refl Hregs Hbare Hranges Hread) as (tvirtual & _ & Hvirtual).
  destruct (sail_scalar_access_setup_from_pmm_profile board h_read entry mem false W4 rs imm
    Hentry Hstatus Hregs HS_entry Hentry_pmm) as (tinfo & taddr & _ & Hinfo & Haddress & _).
  assert (Haddr_read : bv_add (read_xreg h_read rs) (sext64 imm) = addr) by exact Haddr.
  change (sail_run handle
    (Sail.get_transformed_data_addr (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (ST.Load ST.Data)
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} 4)
    (entry, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr (bv_add (read_xreg h_read rs) (sext64 imm))))
    (entry, mem) taddr) in Haddress.
  rewrite Haddr_read in Haddress.
  set (ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) addr).
  destruct (sail_run_hart_active_scalar_load_trap_from_virtual board sampled mem fetched mem
    entry entry mem step_no W4 signed imm rs rd false t_dispatch [] t_fetch _ (ST.Virtaddr addr)
    (ST.register_lookup sail_priv_reg entry) ctx (sail_pc entry) tinfo taddr tvirtual
    ltac:(discriminate) Hdispatch Hreenter Hfetch Hlanding Hinfo Haddress Hvirtual)
    as (reported & tbody & Hbody & Hcause & _).
  set (info := active_load_instruction_info sampled W4 signed imm rs rd false).
  set (step := ST.Step_Execute (ST.Trap (ST.register_lookup sail_priv_reg entry, reported, sail_pc entry), info)).
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hirq_active.
  destruct (ScalarAccessBoardExactPmaObservedTrapFetchMatch.scalar_active_dispatch_prefix_from_observed_body
    board step_no false s mem s_irq mem entry mem step t_irq tbody Hirq Hirq_active Hbody)
    as (prefix & Hprefix).
  destruct (sail_macro_step_dispatch_from_run handle step_no false (fun _ => true)
    s mem waiting final final_mem trace Hactual) as (actual_step & middle & before & after & Hactual_prefix & Hevents).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hprefix Hactual_prefix) as (Hstep & _).
  subst actual_step.
  assert (Htyped : sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting step)).
  { split; [reflexivity|]. exists step, middle, before, after.
    exact (conj Hactual_prefix (conj Hevents eq_refl)). }
  assert (Hobserved : sail_macro_observes_hart_outcome handle step_no false s mem waiting trace outcome).
  { exists (observe_sail_macro_outcome initial false waiting step). split; [exact Htyped|].
    change (Some (sail_exception_outcome reported) = Some outcome).
    rewrite Hcause. unfold ctx, outcome. now rewrite (scalar_address_exception_outcome
      ExcLoadAccessFault (ST.E_Load_Access_Fault tt) addr ltac:(constructor)). }
  assert (Hbits : ST.instr_info_instbits info = raw).
  { change (@Sail.zero_extend' 32 32 raw = raw).
    apply bv_eq. unfold Sail.zero_extend', Operators_mwords.zero_extend.
    cbn. apply bv_wrap_small, bv_unsigned_in_range. }
  exists reported. exact (conj Htyped (conj eq_refl (conj Hbits (conj Hobserved (conj Hdata Hbus))))).
Qed.
