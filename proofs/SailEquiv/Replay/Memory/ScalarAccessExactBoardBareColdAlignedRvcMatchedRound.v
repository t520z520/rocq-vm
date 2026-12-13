(** Generic exact-boundary Machine/Bare RVC retirement through the focused
    cold aligned RVC fetch certificate. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions decidable.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro ClockBridge HartStateEquiv SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRvcWrite
  ScalarAccessBoardClockSchedule ScalarAccessBoardControls
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessSourceBoardMacro
  ScalarAccessSourceRamTrace ScalarAccessPaging ScalarAccessDirectTranslationCache RvcEquiv_AluMacro RvcAddiComposition
  ScalarAccessExactBoardBareColdAlignedRvc ScalarAccessExactBoardBareColdRvcResidueTwo ICacheBoundary BareFetch RamChunks IrqEquivUpdateFull PCBridge
  FenceEquiv JumpAlignment Sv39EquivPmpScan IrqEquivTimerProfile BoundaryOutcomeAgreement.

Import ListNotations.
Open Scope Z_scope.

Local Definition rvc_board := sail_rva20s64_board_config 0x80000000.
Local Definition rvc_handle := sail_scalar_physical_effects rvc_board.
Local Definition rvc_mem sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_rvc_matched_round_from_either_bare_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no
    (insn : sail_riscv_types.instruction) (body : RvcIntegerBody) (rd : reg_id)
    (Hinv : scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s)
    (Hwait : hart_wait h = false)
    (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs rvc_board sys 0) (clint_mtime (sys_clint sys)) = None)
    (Hpriv : hart_priv h = PrivM)
    (Hencoding : rvc_alu_encoding (ram_half (sys_ram sys) (hart_pc h)) insn body rd)
    (Hbare : translation_active (hart_csr h) (hart_priv h) = false)
    (Hlegal : sv39_pmp_addresses_legal (csr_pmp (hart_csr h)))
    (Hchecks :
      (Z.rem (bv_unsigned (hart_pc h)) 4 = 0 /\
        range_contains (vb_ram_base rvc_board) (vb_ram_size rvc_board) (hart_pc h) W4 = true /\
        pmp_check (csr_pmp (hart_csr h)) (hart_priv h) (hart_pc h) W4 AccFetch = true) \/
      (Z.rem (bv_unsigned (hart_pc h)) 4 = 2 /\
        range_contains (vb_ram_base rvc_board) (vb_ram_size rvc_board) (hart_pc h) W2 = true /\
        pmp_check (csr_pmp (hart_csr h)) (hart_priv h) (hart_pc h) W2 AccFetch = true)) :
  let half := ram_half (sys_ram sys) (hart_pc h) in
  let txns := [ram_read_txn (sys_ram sys) RFetch (hart_pc h, W2)] in
  let tlb := hart_tlb h in
  let ic := icache_insert_half (hart_icache h) (hart_pc h) half in
  let h' := set_sbuf (retire_rvc_body h body rd tlb ic) [] in
  let sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) in
  exists final trace,
    hart_labeled_macro_step translate_addr_direct
      (board_to_platform_cfg rvc_board 0) (derive_irqs rvc_board sys 0)
      (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base rvc_board) (vb_ram_size rvc_board))
      h (sys_ram sys) (mkHartMacroObservation HRetired txns) h' (sys_ram sys) /\
    sail_macro_step rvc_handle step_no false (fun _ => true) s (rvc_mem sys)
      false final (rvc_mem sys) trace /\
    sail_macro_observes_hart_outcome rvc_handle step_no false s (rvc_mem sys)
      false trace HRetired /\
    scalar_board_clocked_macro_execution rvc_board step_no sys h s sys' h' final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final /\
    sys_ram sys' = sys_ram sys /\
    scalar_board_controls_preserved s final /\
    hart_priv h' = PrivM.
Proof.
  cbv zeta.
  destruct Hinv as (Hreach & Hcoherent & Hboundary).
  set (sampled := sample_retirement_state (sail_mip_before_callback s)).
  set (half := ram_half (sys_ram sys) (hart_pc h)).
  set (txns := [ram_read_txn (sys_ram sys) RFetch (hart_pc h, W2)]).
  set (tlb := hart_tlb h).
  set (ic := icache_insert_half (hart_icache h) (hart_pc h) half).
  set (h' := set_sbuf (retire_rvc_body h body rd tlb ic) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (Hfetch_callback :
      R_hart h sampled ->
      R_scalar_direct_translation_cache (hart_tlb h) sampled ->
      scalar_exact_board_sv39_controls 0x80000000 sampled ->
      sail_riscv_types.register_lookup sail_r_misa sampled =
        sail_riscv_types.register_lookup sail_r_misa s ->
      fetch_instr_direct (board_to_platform_cfg rvc_board 0) h txns
        (FetchOk 2 (BitOps.zext32 half) (decode16 half) tlb ic) /\
      bus_txns_step (ram_bus_step (vb_ram_base rvc_board) (vb_ram_size rvc_board))
        txns (sys_ram sys) (sys_ram sys) /\
      exists fetched tf,
        sail_run rvc_handle (Sail.fetch tt) (sampled, rvc_mem sys)
          (sail_riscv_types.F_RVC half) (fetched, rvc_mem sys) tf /\
        R_scalar_direct_translation_cache tlb fetched /\
        (forall r, r <> sail_tlb_reg ->
          sail_riscv_types.register_lookup r fetched =
            sail_riscv_types.register_lookup r sampled)).
  { intros Hrel Hcache Hcontrols Hmisa_sampled.
    assert (Hprofile : scalar_paging_registers (hart_csr h) (hart_priv h) sampled).
    { unfold scalar_paging_registers. rewrite Hpriv. intros Hneq. contradiction. }
    assert (HCsampled : sail_misa_c_enabled sampled).
    { unfold sail_misa_c_enabled.
      change (Sail._get_Misa_C (sail_riscv_types.register_lookup sail_r_misa sampled) = Z_to_bv 1 1).
      rewrite Hmisa_sampled, Hmisa. apply bv_eq. vm_compute. reflexivity. }
    assert (Hcold :
      fetch_instr_direct (board_to_platform_cfg rvc_board 0) h txns
        (FetchOk 2 (BitOps.zext32 half) (decode16 half) tlb ic) /\
      bus_txns_step (ram_bus_step (vb_ram_base rvc_board) (vb_ram_size rvc_board))
        txns (sys_ram sys) (sys_ram sys) /\
      exists tf, sail_run rvc_handle (Sail.fetch tt) (sampled, rvc_mem sys)
        (sail_riscv_types.F_RVC half) (sampled, rvc_mem sys) tf).
    { destruct Hchecks as [(Halign4 & Hram4 & Hpmp4) | (Halign2 & Hram2 & Hpmp2)].
    - destruct (scalar_exact_board_bare_cold_aligned_rvc_fetch_safe
        0x80000000 h sampled (sys_rom sys) (sys_ram sys) ltac:(lia)
        Hrel Hcache Hprofile Hbare Hlegal
        (scalar_exact_board_sv39_pma _ _ Hcontrols)
        (scalar_exact_board_sv39_htif _ _ Hcontrols)
        Halign4 HCsampled (rvc_alu_is_compressed _ _ _ _ Hencoding)
        Hcoherent Hram4 Hpmp4)
        as (Hsource & Hbus & Hicache & tf & Hactual & Hsafe).
      exact (conj Hsource (conj Hbus (ex_intro _ tf Hactual))).
    - destruct (scalar_exact_board_bare_cold_rvc_fetch_at_residue_two
        0x80000000 h sampled (sys_rom sys) (sys_ram sys) ltac:(lia)
        Hrel Hcache Hprofile Hbare Hlegal
        (scalar_exact_board_sv39_pma _ _ Hcontrols)
        (scalar_exact_board_sv39_htif _ _ Hcontrols)
        Halign2 HCsampled (rvc_alu_is_compressed _ _ _ _ Hencoding)
        Hcoherent Hram2 Hpmp2)
        as (Hsource & Hbus & Hicache & tf & Hactual).
      exact (conj Hsource (conj Hbus (ex_intro _ tf Hactual))). }
    destruct Hcold as (Hsource & Hbus & tf & Hactual).
    split; [exact Hsource|]. split; [exact Hbus|].
    exists sampled, tf. split; [exact Hactual|]. split; [exact Hcache|].
    intros r _. reflexivity.
  }
  assert (Htxns : Forall scalar_ram_load_store_success txns).
  { unfold txns. constructor; [apply scalar_ram_read_txn_success|constructor]. }
  destruct (scalar_exact_board_rvc_write_from_matched_fetch_with_controls
    sys h s step_no txns half tlb ic insn body rd Hboundary Hwait Hnone
    Hencoding Hfetch_callback Htxns)
    as (final & trace & Hsource_round & Hmacro & Hobserved & Hclocked & Hexact & Hcontrols).
  assert (Hclocked_copy : scalar_board_clocked_macro_execution
      rvc_board step_no sys h s sys' h' final) by exact Hclocked.
  destruct Hclocked as [[Hsource_steps _ _] _].
  exists final, trace.
  split; [exact Hsource_round|]. split; [exact Hmacro|].
  split; [exact Hobserved|]. split; [exact Hclocked_copy|].
  split.
  - unfold scalar_exact_board_fetch_fault_invariant. split.
    + eapply rt_trans; [exact Hreach|].
      now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
    + split.
      * change (icache_byte_matches_ram (sys_ram sys') (hart_icache h')).
        unfold sys', h', retire_rvc_body, retire_to, write_xreg.
        destruct (bool_decide (bv_unsigned rd = 0));
          apply icache_insert_ram_half_preserves_bytes; exact Hcoherent.
      * exact Hexact.
  - split; [reflexivity|]. split; [exact Hcontrols|].
    unfold h', retire_rvc_body, retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hpriv.
Qed.

Theorem scalar_exact_board_rvc_matched_round_from_bare_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no
    (insn : sail_riscv_types.instruction) (body : RvcIntegerBody) (rd : reg_id)
    (Hinv : scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s)
    (Hwait : hart_wait h = false)
    (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs rvc_board sys 0) (clint_mtime (sys_clint sys)) = None)
    (Hpriv : hart_priv h = PrivM)
    (Hencoding : rvc_alu_encoding (ram_half (sys_ram sys) (hart_pc h)) insn body rd)
    (Hbare : translation_active (hart_csr h) (hart_priv h) = false)
    (Hlegal : sv39_pmp_addresses_legal (csr_pmp (hart_csr h)))
    (Halign4 : Z.rem (bv_unsigned (hart_pc h)) 4 = 0)
    (Hram4 : range_contains (vb_ram_base rvc_board) (vb_ram_size rvc_board)
      (hart_pc h) W4 = true)
    (Hpmp4 : pmp_check (csr_pmp (hart_csr h)) (hart_priv h)
      (hart_pc h) W4 AccFetch = true) :
  let half := ram_half (sys_ram sys) (hart_pc h) in
  let txns := [ram_read_txn (sys_ram sys) RFetch (hart_pc h, W2)] in
  let tlb := hart_tlb h in
  let ic := icache_insert_half (hart_icache h) (hart_pc h) half in
  let h' := set_sbuf (retire_rvc_body h body rd tlb ic) [] in
  let sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) in
  exists final trace,
    hart_labeled_macro_step translate_addr_direct
      (board_to_platform_cfg rvc_board 0) (derive_irqs rvc_board sys 0)
      (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base rvc_board) (vb_ram_size rvc_board))
      h (sys_ram sys) (mkHartMacroObservation HRetired txns) h' (sys_ram sys) /\
    sail_macro_step rvc_handle step_no false (fun _ => true) s (rvc_mem sys)
      false final (rvc_mem sys) trace /\
    sail_macro_observes_hart_outcome rvc_handle step_no false s (rvc_mem sys)
      false trace HRetired /\
    scalar_board_clocked_macro_execution rvc_board step_no sys h s sys' h' final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final /\
    sys_ram sys' = sys_ram sys /\
    scalar_board_controls_preserved s final /\
    hart_priv h' = PrivM.
Proof.
  exact (scalar_exact_board_rvc_matched_round_from_either_bare_fetch initial_ram disk sectors
    sys h s step_no insn body rd Hinv Hwait Hnone Hpriv Hencoding Hbare Hlegal
    (or_introl (conj Halign4 (conj Hram4 Hpmp4)))).
Qed.
