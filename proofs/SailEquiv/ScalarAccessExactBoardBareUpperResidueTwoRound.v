(** Focused residue-two Bare fetch provider for a generated noncompressed U-type
    instruction on the exact board. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions decidable.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import JumpAlignment.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import IrqEquivTimerProfile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaIntWrite.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardIntWrite.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslationReflect.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule.
From RocqVMProofs.SailEquiv Require Import DecodeEquiv_Upper.
From RocqVMProofs.SailEquiv Require Import ExecEquiv_Upper.
From RocqVMProofs.SailEquiv Require Import UpperBranchComposition.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBareTranslation.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardCoherentAlignedFetch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaAlignedFetch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessDirectTranslationCache.
From RocqVMProofs.SailEquiv Require Import FenceEquiv.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary.
From RocqVMProofs.SailEquiv Require Import RamChunks.
From RocqVMProofs.SailEquiv Require Import BareFetch.
From RocqVMProofs.SailEquiv Require Import Sv39EquivPmpScan.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPaging.
From RocqVMProofs.SailEquiv Require Import XRegBridge.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareResidueTwoFetchCallback.

Import ListNotations.
Open Scope Z_scope.

Local Definition upper_board := sail_rva20s64_board_config 0x80000000.
Local Definition upper_cfg := board_to_platform_cfg upper_board 0.
Local Definition upper_handle := sail_scalar_physical_effects upper_board.
Local Definition upper_bus := ram_bus_step (vb_ram_base upper_board) (vb_ram_size upper_board).

Theorem scalar_exact_board_bare_residue_two_upper_round `{FloatOps}
    initial_ram disk sectors sys h s step_no (op : ST.uop) (imm : bv 20) (rd : reg_id)
    (Hinv : scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s)
    (Hwait : hart_wait h = false)
    (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs upper_board sys 0) (clint_mtime (sys_clint sys)) = None)
    (Hpriv : hart_priv h = PrivM)
    (Hbare : translation_active (hart_csr h) (hart_priv h) = false)
    (Hlegal : sv39_pmp_addresses_legal (csr_pmp (hart_csr h)))
    (Hrem : Z.rem (bv_unsigned (hart_pc h)) 4 = 2)
    (Hbase : is_compressed (ram_half (sys_ram sys) (hart_pc h)) = false)
    (Hrange_lo : range_contains (vb_ram_base upper_board) (vb_ram_size upper_board)
      (hart_pc h) W2 = true)
    (Hrange_hi : range_contains (vb_ram_base upper_board) (vb_ram_size upper_board)
      (bv_add_Z (hart_pc h) 2) W2 = true)
    (Hpmp_lo : pmp_check (csr_pmp (hart_csr h)) PrivM
      (hart_pc h) W2 AccFetch = true)
    (Hpmp_hi : pmp_check (csr_pmp (hart_csr h)) PrivM
      (bv_add_Z (hart_pc h) 2) W2 AccFetch = true)
    (HC : sail_misa_c_enabled s)
    (Hraw : ram_word32 (sys_ram sys) (hart_pc h) = encode_upper op imm rd)
    (Hdecode : decode32 (ram_word32 (sys_ram sys) (hart_pc h)) =
      Some (vm_upper op rd (upper_imm imm))) :
  let ram := sys_ram sys in
  let txns := [ram_read_txn ram RFetch (hart_pc h, W2);
               ram_read_txn ram RFetch (bv_add_Z (hart_pc h) 2, W2)] in
  let ic1 := icache_insert_half (hart_icache h) (hart_pc h) (ram_half ram (hart_pc h)) in
  let ic := icache_insert_half ic1 (bv_add_Z (hart_pc h) 2)
      (ram_half ram (bv_add_Z (hart_pc h) 2)) in
  let hread := set_icache (set_tlb h (hart_tlb h)) ic in
  let hwrite := write_xreg hread rd (upper_result h imm op) in
  let hretired := set_sbuf (retire_to hwrite (bv_add_Z (hart_pc h) 4)) [] in
  let sys' := scalar_source_board_tick (scalar_source_board hretired sys ram) in
  exists final trace,
    hart_labeled_macro_step translate_addr_direct upper_cfg
      (derive_irqs upper_board sys 0) (clint_mtime (sys_clint sys)) upper_bus h ram
      (mkHartMacroObservation HRetired txns) hretired ram /\
    sail_macro_step upper_handle step_no false (fun _ => true) s
      (mkSailPhysicalMemory (sys_rom sys) ram) false final
      (mkSailPhysicalMemory (sys_rom sys) ram) trace /\
    sail_macro_observes_hart_outcome upper_handle step_no false s
      (mkSailPhysicalMemory (sys_rom sys) ram) false trace HRetired /\
    scalar_board_clocked_macro_execution upper_board step_no sys h s sys' hretired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' hretired final /\
    R_scalar_exact_board_boundary 0x80000000 sys' hretired final /\
    sys_ram sys' = ram /\ scalar_board_controls_preserved s final.
Proof.
  intros ram txns ic1 ic hread hwrite hretired sys'.
  destruct Hinv as (Hreach & Hcoherent & Hboundary).
  set (sampled := sample_retirement_state (sail_mip_before_callback s)).
  set (raw := ram_word32 ram (hart_pc h)).
  set (sail_insn := ST.UTYPE (imm, ST.Regidx rd, op)).
  set (fetch_result := ST.F_Base raw).
  set (mem := mkSailPhysicalMemory (sys_rom sys) ram).
  assert (Hfetch_callback :
      R_hart h sampled ->
      R_scalar_direct_translation_cache (hart_tlb h) sampled ->
      scalar_exact_board_sv39_controls 0x80000000 sampled ->
      ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
      fetch_instr_direct upper_cfg h txns
        (FetchOk 4 raw (Some (vm_upper op rd (upper_imm imm))) (hart_tlb h) ic) /\
      bus_txns_step upper_bus txns ram ram /\
      exists fetched tf,
        sail_run upper_handle (Sail.fetch tt) (sampled, mem) fetch_result
          (fetched, mem) tf /\
        R_scalar_direct_translation_cache (hart_tlb h) fetched /\
        (forall r, r <> sail_tlb_reg ->
          ST.register_lookup r fetched = ST.register_lookup r sampled)).
  { intros Hrel Hcache Hcontrols Hsample_misa.
    assert (HC_sampled : sail_misa_c_enabled sampled).
    { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa sampled) = Z_to_bv 1 1).
      rewrite Hsample_misa. exact HC. }
    pose proof (scalar_exact_board_bare_residue_two_fetch_callback sys h
      Hcoherent Hlegal Hpriv Hbare Hrem Hbase Hrange_lo Hrange_hi Hpmp_lo Hpmp_hi)
      as Hcallback.
    destruct (Hcallback sampled Hrel Hcache Hcontrols HC_sampled)
      as (Hsource & Hbus & Hicache & fetched & t_fetch & Hactual
        & Hfetched_hart & Hfetched_cache & Hframe).
    change (decode32 raw = Some (vm_upper op rd (upper_imm imm))) in Hdecode.
    change (fetch_instr_direct upper_cfg h txns
      (FetchOk 4 raw (decode32 raw) (hart_tlb h) ic)) in Hsource.
    rewrite Hdecode in Hsource.
    change (bus_txns_step upper_bus txns ram ram) in Hbus.
    split; [exact Hsource|]. split; [exact Hbus|].
    exists fetched, t_fetch. split; [exact Hactual|]. split; [exact Hfetched_cache|].
    exact Hframe.
  }
  assert (Htxns_success : Forall scalar_ram_load_store_success txns).
  { unfold txns. constructor; [apply scalar_ram_read_txn_success|].
    constructor; [apply scalar_ram_read_txn_success|constructor]. }
  assert (Hraw_encoding : encode_upper op imm rd = raw) by (unfold raw; symmetry; exact Hraw).
  assert (Hsail_decode : forall ps,
      ST.register_lookup sail_r_misa ps = ST.register_lookup sail_r_misa s ->
      exists t, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        ps sail_insn ps t).
  { intros ps _. rewrite <- Hraw_encoding, sail_decode_upper.
    exists []. constructor. }
  destruct (scalar_exact_board_int_write_from_fetch_with_controls
    0x80000000 sys h s step_no 4 raw (vm_upper op rd (upper_imm imm)) sail_insn
    fetch_result rd (upper_result h imm op) (hart_tlb h) ic txns Hboundary Hwait Hnone
    Hfetch_callback
    (fun sampled fetched result td tf te _ Hmisa Hlanding Hdispatch Hgenerated Hexec =>
      scalar_sail_base_write_active upper_board mem s sampled fetched result step_no
        raw sail_insn td tf te Hsail_decode Hmisa Hlanding Hdispatch Hgenerated Hexec)
    (fun body Hr => execute_upper_exact reject_effects hread body imm rd op
      (R_hart_pc _ _ Hr) (R_hart_xregs _ _ Hr)))
    as (final & trace & Hsource_round & Hmacro & Hobserved & Hclocked & Hexact & Hcontrols).
  1: { intro Hf. destruct op.
    - exact (@StepUsing_UpperImm _ translate_addr_direct (HartOutcome * HartEvent)%type
        (fun outcome event => (outcome, event)) upper_cfg (derive_irqs upper_board sys 0)
        (clint_mtime (sys_clint sys)) h txns 4 raw (hart_tlb h) ic rd
        (upper_imm imm) false Hwait Hnone Hf).
    - exact (@StepUsing_UpperImm _ translate_addr_direct (HartOutcome * HartEvent)%type
        (fun outcome event => (outcome, event)) upper_cfg (derive_irqs upper_board sys 0)
        (clint_mtime (sys_clint sys)) h txns 4 raw (hart_tlb h) ic rd
        (upper_imm imm) true Hwait Hnone Hf). }
  1: exact Htxns_success.
  exists final, trace.
  refine (conj Hsource_round (conj Hmacro (conj Hobserved (conj Hclocked _)))).
  refine (conj _ (conj Hexact (conj _ Hcontrols))).
  - unfold scalar_exact_board_fetch_fault_invariant.
    assert (Hread_coherent : icache_byte_matches_ram ram ic).
    { unfold ic, ic1. now apply icache_insert_ram_half_preserves_bytes,
        icache_insert_ram_half_preserves_bytes. }
    split.
    + destruct Hclocked as [[Hschedule _ _] _].
      eapply rt_trans; [exact Hreach|].
      exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
    + split.
      * change (icache_byte_matches_ram ram
          (hart_icache (write_xreg (set_icache (set_tlb h (hart_tlb h)) ic)
            rd (upper_result h imm op)))).
        unfold write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); exact Hread_coherent.
      * exact Hexact.
  - unfold sys', scalar_source_board_tick, scalar_source_board. reflexivity.
Qed.
