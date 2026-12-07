(** * Select the scalar RAM LOAD proof from its source access plan *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PCBridge ClockBridge
  SeqMacroOutcome IrqEquivUpdateFull MemComposition BoundaryOutcomeAgreement
  ScalarAccessPointerMask ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation Sv39EquivPmpScan ScalarAccessDirectTranslationCache
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaObservedAlignedLoadReflect ScalarAccessBoardExactPmaObservedLoadReflect
  ScalarAccessBoardExactPmaSplitLoadExecutionReflect ScalarAccessBoardExactPmaSplitLoadBoardFinish.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_observed_ram_load_reflects_with_controls `{FloatOps}
    sys h s step_no w (signed : bool) (imm : bv 12) rs rd
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let raw := encode_load w signed imm rs rd in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let room := 4096 - bv_unsigned va mod 4096 in
  let single_route := forall walk pa tlb2,
    translate_addr_direct cfg cs tlb1 priv AccLoad va walk (TransOk pa tlb2) ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa in
  (w = W8 -> signed = true) ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 4 raw (decode32 raw) tlb1 ic1) (ST.F_Base raw) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  (if is_aligned va w then single_route
   else if translation_active cs eff && (room <? width_bytes_Z w) then
     scalar_exact_board_split_load_ram_permissions (set_tlb h tlb1) entry rom ram va w room
   else single_route) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  exists data_txns retired,
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired ram /\
    R_hart retired final /\
    R_scalar_direct_translation_cache (hart_tlb retired) final /\
    hart_icache retired = ic1 /\
    waiting = false /\ final_mem = mem /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final retired final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw entry room single_route
    Hwidth Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hroute Hrun Hretired.
  assert (Hretire_tlb : forall tlb bytes,
    hart_tlb (retire_to (write_xreg (set_icache (set_tlb h tlb) ic1) rd
      (if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes))
      (bv_add_Z (hart_pc h) 4)) = tlb).
  { intros tlb bytes. unfold retire_to, write_xreg.
    destruct (decidable.bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hretire_icache : forall tlb bytes,
    hart_icache (retire_to (write_xreg (set_icache (set_tlb h tlb) ic1) rd
      (if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes))
      (bv_add_Z (hart_pc h) 4)) = ic1).
  { intros tlb bytes. unfold retire_to, write_xreg.
    destruct (decidable.bool_decide (bv_unsigned rd = 0)); reflexivity. }
  destruct (is_aligned va w) eqn:Haligned.
  - destruct (scalar_exact_board_observed_aligned_load_reflects
      sys h s step_no w signed imm rs rd tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace
      Hwidth Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Haligned Hroute Hrun Hretired)
      as (pa & tlb2 & walk & Hstep & Hhart & Hcache & Hwaiting & Hmem & Hboard & Hrelated & Hcontrols_final).
    eexists _, _. split; [exact Hstep|]. split; [exact Hhart|].
    rewrite Hretire_tlb, Hretire_icache.
    exact (conj Hcache (conj eq_refl (conj Hwaiting (conj Hmem (conj Hboard (conj Hrelated Hcontrols_final)))))).
  - destruct (translation_active cs eff && (room <? width_bytes_Z w))%bool eqn:Hsplit.
    + apply Bool.andb_true_iff in Hsplit as [Hactive Hcross]. apply Z.ltb_lt in Hcross.
      destruct (scalar_exact_board_split_load_board_finish_reflects
        sys h s step_no w signed imm rs rd tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace
        Hwidth Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hactive Hcross Hroute Hrun)
        as [(pa_low & pa_high & mid_tlb & tlb2 & walk_low & reads_low & walk_high & reads_high
          & _ & _ & _ & Hstep & Hhart & Hcache & Hwaiting & Hmem & _ & Hboard & Hrelated & Hcontrols_final)
          | (fault_priv & context & fault_pc & executed & t_exec & _ & Hfault)].
      * eexists _, _. split; [exact Hstep|]. split; [exact Hhart|].
        rewrite Hretire_tlb, Hretire_icache.
        exact (conj Hcache (conj eq_refl (conj Hwaiting (conj Hmem (conj Hboard (conj Hrelated Hcontrols_final)))))).
      * pose proof (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hretired Hfault)
          as Himpossible.
        discriminate Himpossible.
    + assert (Hplan : scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)]).
      { change ((if translation_active cs eff && (room <? width_bytes_Z w) then
          [(va, Z.to_nat room); (bv_add_Z va room, width_bytes w - Z.to_nat room)%nat]
        else [(va, width_bytes w)]) = [(va, width_bytes w)]).
        now rewrite Hsplit. }
      destruct (scalar_exact_board_observed_single_fragment_load_reflects
        sys h s step_no w signed imm rs rd tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace
        Hwidth Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Haligned Hplan Hroute Hrun Hretired)
        as (pa & tlb2 & walk & reads & Hstep & Hhart & Hcache & Hwaiting & Hmem & Hboard & Hrelated & Hcontrols_final).
      eexists _, _. split; [exact Hstep|]. split; [exact Hhart|].
      rewrite Hretire_tlb, Hretire_icache.
      exact (conj Hcache (conj eq_refl (conj Hwaiting (conj Hmem (conj Hboard (conj Hrelated Hcontrols_final)))))).
Qed.

Theorem scalar_exact_board_observed_ram_load_reflects `{FloatOps}
    sys h s step_no w (signed : bool) (imm : bv 12) rs rd
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let raw := encode_load w signed imm rs rd in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let room := 4096 - bv_unsigned va mod 4096 in
  let single_route := forall walk pa tlb2,
    translate_addr_direct cfg cs tlb1 priv AccLoad va walk (TransOk pa tlb2) ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa in
  (w = W8 -> signed = true) ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 4 raw (decode32 raw) tlb1 ic1) (ST.F_Base raw) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  (if is_aligned va w then single_route
   else if translation_active cs eff && (room <? width_bytes_Z w) then
     scalar_exact_board_split_load_ram_permissions (set_tlb h tlb1) entry rom ram va w room
   else single_route) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  exists data_txns retired,
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired ram /\
    R_hart retired final /\
    R_scalar_direct_translation_cache (hart_tlb retired) final /\
    hart_icache retired = ic1 /\
    waiting = false /\ final_mem = mem /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final retired final.

Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw entry room single_route
    Hwidth Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hroute Hrun Hretired.
  destruct (scalar_exact_board_observed_ram_load_reflects_with_controls
    sys h s step_no w signed imm rs rd tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace
    Hwidth Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hroute Hrun Hretired)
    as (data_txns & retired & Hstep & Hhart & Hcache & Hic & Hwaiting & Hmem & Hboard & Hrelated & _).
  exists data_txns, retired.
  split; [exact Hstep|]. split; [exact Hhart|]. split; [exact Hcache|].
  split; [exact Hic|]. split; [exact Hwaiting|]. exact (conj Hmem (conj Hboard Hrelated)).
Qed.
