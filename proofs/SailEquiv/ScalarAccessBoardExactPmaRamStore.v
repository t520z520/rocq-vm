(** * Select the scalar RAM STORE proof from its source access plan *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PCBridge ClockBridge
  SeqMacroOutcome IrqEquivUpdateFull MemComposition BoundaryOutcomeAgreement
  ScalarAccessPointerMask ScalarAccessBoardControls ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation Sv39EquivPmpScan ScalarAccessDirectTranslationCache
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaAlignedStoreBoundaryReflect ScalarAccessBoardExactPmaStoreBoundaryReflect
  ScalarAccessBoardExactPmaSplitStoreExecuteReflect ScalarAccessBoardExactPmaSplitStoreBoundaryReflect.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_ram_store_reflects `{FloatOps}
    sys h s step_no w (imm : bv 12) rs1 rs2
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
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let raw := encode_store w imm rs1 rs2 in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let room := 4096 - bv_unsigned va mod 4096 in
  let single_route := forall pa walk tlb2,
    translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransOk pa tlb2) ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa in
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
     scalar_exact_board_split_store_ram_base (set_tlb h tlb1) ram va room bytes
   else single_route) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  let successful := exists data_txns retired final_ram,
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys final_ram) in
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired final_ram /\
    R_hart retired final /\
    R_scalar_direct_translation_cache (hart_tlb retired) final /\
    hart_icache retired = ic1 /\
    waiting = false /\ final_mem = mkSailPhysicalMemory rom final_ram /\
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final retired final /\
    scalar_board_controls_preserved s final in
  let faulted := exists fault_priv context fault_pc executed t_virtual,
    sail_run handle
      (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
        (scalar_store_payload w (read_xreg h rs2)) (ST.Store ST.Data) false false false)
      (entry, mem) (Values.Err (ST.Trap (fault_priv, context, fault_pc))) executed t_virtual /\
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
      (sail_exception_outcome context) in
  (successful \/ faulted) /\
  (sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired -> successful).
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va bytes raw entry room single_route
    Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hroute Hrun successful faulted.
  assert (Hcases : successful \/ faulted).
  { unfold successful, faulted.
  assert (Hretire_tlb : forall tlb buffer,
    hart_tlb (set_sbuf (retire_to (set_sbuf (set_icache (set_tlb h tlb) ic1) buffer)
      (bv_add_Z (hart_pc h) 4)) []) = tlb) by reflexivity.
  assert (Hretire_icache : forall tlb buffer,
    hart_icache (set_sbuf (retire_to (set_sbuf (set_icache (set_tlb h tlb) ic1) buffer)
      (bv_add_Z (hart_pc h) 4)) []) = ic1) by reflexivity.
  destruct (is_aligned va w) eqn:Haligned.
  - destruct (scalar_exact_board_aligned_store_boundary_reflects
      sys h s step_no w imm rs1 rs2 tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace
      Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Haligned Hroute Hrun)
      as [(pa & tlb2 & walk & Hstep & Hhart & Hcache & Hwaiting & Hmem & Hobserve & Hboard & Hrelated & Hcontrol)
        | Herror].
    + left. rewrite <- app_assoc in Hstep.
      eexists _, _, _. split; [exact Hstep|]. split; [exact Hhart|].
      rewrite Hretire_tlb, Hretire_icache.
      exact (conj Hcache (conj eq_refl (conj Hwaiting (conj Hmem (conj Hobserve (conj Hboard (conj Hrelated Hcontrol))))))).
    + now right.
  - destruct (translation_active cs eff && (room <? width_bytes_Z w))%bool eqn:Hsplit.
    + apply Bool.andb_true_iff in Hsplit as [Hactive Hcross]. apply Z.ltb_lt in Hcross.
      destruct (scalar_exact_board_split_store_boundary_reflects
        sys h s step_no w imm rs1 rs2 tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace
        Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hactive Hcross Hroute Hrun)
        as [(pa_low & pa_high & mid_tlb & tlb2 & walk_low & walk_high
          & _ & _ & Hstep & Hhart & Hcache & Hwaiting & Hmem & Hobserve & _ & Hboard & Hrelated & Hcontrol)
          | Herror].
      * left. rewrite <- app_assoc in Hstep.
        eexists _, _, _. split; [exact Hstep|]. split; [exact Hhart|].
        rewrite Hretire_tlb, Hretire_icache.
        exact (conj Hcache (conj eq_refl (conj Hwaiting (conj Hmem (conj Hobserve (conj Hboard (conj Hrelated Hcontrol))))))).
      * now right.
    + assert (Hplan : scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)]).
      { change ((if translation_active cs eff && (room <? width_bytes_Z w) then
          [(va, Z.to_nat room); (bv_add_Z va room, width_bytes w - Z.to_nat room)%nat]
        else [(va, width_bytes w)]) = [(va, width_bytes w)]).
        now rewrite Hsplit. }
      destruct (scalar_exact_board_single_fragment_store_boundary_reflects
        sys h s step_no w imm rs1 rs2 tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace
        Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Haligned Hplan Hroute Hrun)
        as [(pa & tlb2 & walk & Hstep & Hhart & Hcache & Hwaiting & Hmem & Hobserve & Hboard & Hrelated & Hcontrol)
          | Herror].
      * left. rewrite <- app_assoc in Hstep.
        eexists _, _, _. split; [exact Hstep|]. split; [exact Hhart|].
        rewrite Hretire_tlb, Hretire_icache.
        exact (conj Hcache (conj eq_refl (conj Hwaiting (conj Hmem (conj Hobserve (conj Hboard (conj Hrelated Hcontrol))))))).
      * now right.
  }
  split; [exact Hcases|].
  intro Hretired.
  destruct Hcases as [Hsuccessful|Hfaulted]; [exact Hsuccessful|].
  destruct Hfaulted as (fault_priv & context & fault_pc & executed & t_virtual & _ & Hfault).
  pose proof (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hretired Hfault)
    as Himpossible.
  discriminate Himpossible.
Qed.
