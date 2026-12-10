(** * Actual compressed zero instruction trap at exact board reset *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Decode Sv39 PMP Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv PCBridge WfiEquiv_ActiveBody
  IrqEquivTimerProfile IrqEquivSelect IrqEquivUpdateFull ScalarAccessUpdateMip MacroSchedule SailBoardInputs
  BareFetch ICacheBoundary BoardMmioTrace
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaAlignedFetch
  ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro ScalarAccessBoardControls
  IrqEquivSourceMipBridge SailIrqUpdate BoundaryOutcomeAgreement
  ScalarAccessBareTranslation ScalarAccessPaging ScalarAccessSampledNoIrq
  ScalarPagingProfilePreservation SatpModePreservation PmpAddressPreservation Sv39EquivPmpScan.

From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaMixedReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaIllegal
  ScalarAccessBoardCoherentAlignedFetch ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardFetchReplay JumpAlignment.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_compressed_zero_trap `{FloatOps} ram disk sectors :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let handle := sail_scalar_physical_effects board in
  ram_half ram (hart_pc h) = scalar_exact_illegal_zero_half ->
  exists sys' h' final trace fetch_txns,
    sail_macro_step handle 0 false (fun _ => true) s mem false final
      (mkSailPhysicalMemory (sys_rom sys') (sys_ram sys')) trace /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      h ram (mkHartMacroObservation (HTrap false (exception_code ExcIllegalInstr)
        (Z_to_bv 64 0)) fetch_txns) h' (sys_ram sys') /\
    sail_macro_observes_hart_outcome handle 0 false s mem false trace
      (HTrap false (exception_code ExcIllegalInstr) (Z_to_bv 64 0)) /\
    scalar_board_clocked_macro_execution board 0 sys h s sys' h' final /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sys' h' final /\
    board_mmio_trace board fetch_txns = nil /\
    mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') = mem /\
    sys_ram sys' = sys_ram sys /\
    exists tlb ic, h' = apply_trap (set_icache (set_tlb h tlb) ic) false
      (exception_code ExcIllegalInstr) (Z_to_bv 64 0).
Proof.
  intros board cfg sys h s mem handle Hraw.
  set (sampled := sample_retirement_state (sail_mip_before_callback s)).
  assert (Hsize : 4 <= 0x80000000 <= 0x80000000) by lia.
  assert (Hsize' : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors Hsize) as Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hboundary.
  assert (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None).
  { exact (scalar_board_reset_pending_interrupt_none 0x80000000 ram disk sectors). }
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s 0 false Hboundary)
    as (_ & _ & _ & Hsample & Hcache & Hcontrols & _ & Hsample_misa).
  assert (Hpaging : hart_scalar_paging_profile h) by apply reset_hart_scalar_paging_profile.
  assert (Hsatp : hart_satp_mode_legal h) by apply reset_hart_satp_mode_legal.
  assert (Hpmp : sv39_pmp_addresses_legal (csr_pmp (hart_csr h))) by apply reset_hart_pmp_addresses_legal.
  pose proof (scalar_paging_registers_from_hart h sampled (hart_priv h)
    Hsample Hpaging Hsatp) as Htranslation_profile.
  assert (Hbare : translation_active (hart_csr h) (hart_priv h) = false) by reflexivity.
  destruct (sail_scalar_translate_bare board (hart_csr h) (hart_priv h) (hart_pc h)
      (ST.InstructionFetch tt) sampled mem Htranslation_profile Hbare eq_refl)
    as (t_translate & Htranslate).
  assert (Hsource_translation : translate_addr_direct (board_to_platform_cfg board 0)
    (hart_csr h) (hart_tlb h) (hart_priv h) AccFetch (hart_pc h) [] (TransOk (hart_pc h) (hart_tlb h))).
  { apply TransDirect_Bare. exact Hbare. }
  assert (Hcoherent : icache_byte_matches_ram ram (hart_icache h)) by apply icache_byte_matches_ram_empty.
  assert (HC : sail_misa_c_enabled sampled).
  { unfold sail_misa_c_enabled.
    change (Sail._get_Misa_C (ST.register_lookup sail_r_misa sampled) = Z_to_bv 1 1).
    change (ST.register_lookup sail_r_misa sampled = rva20s64_misa) in Hsample_misa.
    rewrite Hsample_misa. apply bv_eq. reflexivity. }
  assert (Hcompressed : is_compressed (ram_half ram (hart_pc h)) = true).
  { rewrite Hraw. reflexivity. }
  destruct (scalar_exact_board_coherent_aligned_rvc_fetch 0x80000000 h sampled sampled
    (sys_rom sys) ram (hart_pc h) (hart_tlb h) [] false t_translate
    Hsize' Hsample Hsample Hcache (fun _ _ => eq_refl)
    (scalar_exact_board_sv39_pma _ _ Hcontrols) (scalar_exact_board_sv39_htif _ _ Hcontrols)
    Hpmp scalar_board_reset_pc_aligned HC Hcompressed Hsource_translation ltac:(constructor)
    Htranslate (scalar_board_reset_pc_in_ram 0x80000000 Hsize) eq_refl Hcoherent ltac:(discriminate))
    as (Hsource & Hbus & Hic & tf & Hfetch & _).
  set (txns := scalar_coherent_half_trace ram (hart_pc h) [] false) in *.
  set (ic := scalar_coherent_half_cache ram (hart_icache h) (hart_pc h) false) in *.
  rewrite Hraw in Hsource, Hfetch.
  assert (Hmatch : scalar_exact_board_fetch_match h sampled (sys_rom sys) ram txns
    (FetchOk 2 (BitOps.zext32 scalar_exact_illegal_zero_half) (decode16 scalar_exact_illegal_zero_half) (hart_tlb h) ic)
    (ST.F_RVC scalar_exact_illegal_zero_half) (hart_tlb h) sampled tf).
  { exact (conj Hsource (conj Hbus (conj (ScalarBoardFetchCompressed scalar_exact_illegal_zero_half _ _)
      (conj Hfetch (conj Hsample (conj Hcache (fun _ _ => eq_refl))))))). }
  rewrite scalar_exact_illegal_zero_source_decode in Hmatch, Hsource.
  pose proof (scalar_exact_board_fetch_trace_success h ram txns _ Hsource Hbus) as Hsuccess.
  destruct (scalar_exact_board_reachable_data_profile ram disk sectors sys h s
    ltac:(apply rt_refl) Hboundary) as (_ & _ & _ & _ & _ & Hepc & Hsd & Hmachine & Hvec & _).
  destruct (scalar_exact_board_illegal_zero_from_matched_fetch sys h s 0 txns (hart_tlb h) ic sampled tf
    Hboundary eq_refl Hnone Hmatch Hsuccess Hepc Hsd (fun _ => Hmachine)
    (Hvec (exception_code ExcIllegalInstr)))
    as (final & trace & Hsource_macro & Hrun & Hlabel & Hclock & Hfinal).
  set (trapped := apply_trap (set_icache (set_tlb h (hart_tlb h)) ic) false
    (exception_code ExcIllegalInstr) (zext64 (BitOps.zext32 scalar_exact_illegal_zero_half))).
  set (sys' := scalar_source_board_tick (scalar_source_board trapped sys ram)).
  change (R_scalar_exact_board_boundary 0x80000000 sys' trapped final) in Hfinal.
  change (sail_macro_observes_hart_outcome handle 0 false s mem false trace
    (HTrap false (exception_code ExcIllegalInstr)
      (zext64 (BitOps.zext32 scalar_exact_illegal_zero_half)))) in Hlabel.
  change (hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    h ram (mkHartMacroObservation (HTrap false (exception_code ExcIllegalInstr)
      (zext64 (BitOps.zext32 scalar_exact_illegal_zero_half))) txns) trapped ram) in Hsource_macro.
  rewrite scalar_exact_illegal_zero_tval in Hsource_macro, Hlabel.
  exists sys', trapped, final, trace, txns.
  split; [exact Hrun|]. split; [exact Hsource_macro|]. split; [exact Hlabel|].
  split; [exact Hclock|].
  split.
  { split.
    - pose proof Hclock as [[Hsteps _ _] _].
      eapply rt_trans; [apply rt_refl|].
      now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
    - split; [|exact Hfinal].
      change (icache_byte_matches_ram ram (hart_icache trapped)).
      unfold trapped, apply_trap, take_trap. cbn beta zeta. destruct (_ && _); exact Hic. }
  split.
  { exact (scalar_exact_board_source_fetch_projects_empty h ram txns _ Hsource Hbus). }
  split; [reflexivity|]. split; [reflexivity|]. exists (hart_tlb h), ic.
  unfold trapped. now rewrite scalar_exact_illegal_zero_tval.
Qed.

Corollary scalar_exact_board_empty_ram_compressed_zero_trap `{FloatOps} disk sectors :
  let sys := scalar_board_reset_sys 0x80000000 empty_ram disk sectors in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let handle := sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000) in
  exists final trace,
    sail_macro_step handle 0 false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle 0 false s mem false trace
      (HTrap false (exception_code ExcIllegalInstr) (Z_to_bv 64 0)).
Proof.
  intros sys s mem handle.
  assert (Hzero : ram_half empty_ram (hart_pc scalar_board_reset_hart) = scalar_exact_illegal_zero_half).
  { apply bv_eq. vm_compute. reflexivity. }
  destruct (scalar_exact_board_reset_compressed_zero_trap empty_ram disk sectors Hzero)
    as (sys' & h' & final & trace & txns & Hrun & _ & Hlabel & _ & _ & _ & Hmemory & _).
  exists final, trace. split; [|exact Hlabel].
  rewrite Hmemory in Hrun. exact Hrun.
Qed.
