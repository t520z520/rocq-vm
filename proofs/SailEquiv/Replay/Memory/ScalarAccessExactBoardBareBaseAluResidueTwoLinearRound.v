(** Residue-two sibling of the checked aligned BaseALU linear provider.
    The transaction list is the same [fetch32_txns] pair; only the split
    source-fetch callback and the two W2 range/PMP facts differ. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro SailPhysicalBus SailScalarPhysicalBus MacroSchedule HartStateEquiv FenceEquiv IrqEquivTimerProfile SeqMacroOutcome BoundaryOutcomeAgreement SailIrqUpdate Sv39EquivPmpScan ICacheBoundary DecodedBaseALU RvcBaseHalfwordFamilies BareFetch RamChunks JumpAlignment.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetRegisterSuccessorFetch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessDirectTranslationCache.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslationReflect.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeScheduleAppend.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareBaseAluLinearRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareResidueTwoFetchCallback.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareBaseAluForwardRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardLinearRamSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.

Import ListNotations.
Open Scope Z_scope.

Local Definition residue_base_linear_board := sail_rva20s64_board_config 0x80000000.
Local Definition residue_base_linear_memory (sys : SysState) :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition residue_base_linear_input (sys : SysState) (n : Z) : macro_input :=
  {| input_irqs := derive_irqs residue_base_linear_board sys 0;
     input_mtime := clint_mtime (sys_clint sys); input_step_no := n;
     input_exit_wait := false; input_tick := fun _ => true |}.

Definition residue_base_alu_head (ram : RamState) (pmp : PmpState)
    (pc : paddr) (x : exact_base_alu_step) : Prop :=
  Z.rem (bv_unsigned pc) 4 = 2 /\
  ram_word32 ram pc = encode_base_alu (exact_base_alu_op x) (exact_base_alu_rd x) /\
  range_contains (vb_ram_base residue_base_linear_board)
    (vb_ram_size residue_base_linear_board) pc W2 = true /\
  range_contains (vb_ram_base residue_base_linear_board)
    (vb_ram_size residue_base_linear_board) (bv_add_Z pc 2) W2 = true /\
  pmp_check pmp PrivM pc W2 AccFetch = true /\
  pmp_check pmp PrivM (bv_add_Z pc 2) W2 AccFetch = true.

Section ResidueTwoBaseAluProvider.
Context `{FO : FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_bare_residue_two_base_alu_linear_provider :
  @linear_round_provider FO initial_ram disk sectors
    exact_base_alu_step exact_base_alu_advance exact_base_alu_ready
    residue_base_alu_head residue_base_linear_input.
Proof.
  unfold linear_round_provider.
  intros sys h s n x Hinv Hready Hhead.
  destruct x as [c rd].
  destruct Hhead as (Hrem & Hword & Hrange_low & Hrange_high & Hpmp_low & Hpmp_high).
  destruct Hready as (Hwait & Hpriv & Hmie & Hlegal).
  set (raw := ram_word32 (sys_ram sys) (hart_pc h)).
  assert (Hraw : raw = encode_base_alu c rd) by (unfold raw; exact Hword).
  assert (Hdecode : decode32 raw = Some (vm_base_alu c rd)).
  { rewrite Hraw. apply (proj1 (encode_base_alu_decode c rd)). }
  assert (Hbase : is_compressed (ram_half (sys_ram sys) (hart_pc h)) = false).
  { exact (ram_base_alu_not_compressed _ _ c rd Hword). }
  assert (Hbare : translation_active (hart_csr h) (hart_priv h) = false).
  { rewrite Hpriv. reflexivity. }
  assert (Hcoherent : icache_byte_matches_ram (sys_ram sys) (hart_icache h)).
  { exact (proj1 (proj2 Hinv)). }
  set (ic1 := icache_insert_half (hart_icache h) (hart_pc h)
      (ram_half (sys_ram sys) (hart_pc h))).
  set (ic := icache_insert_half ic1 (bv_add_Z (hart_pc h) 2)
      (ram_half (sys_ram sys) (bv_add_Z (hart_pc h) 2))).
  assert (Hfetch_callback : forall sampled,
      R_hart h sampled ->
      R_scalar_direct_translation_cache (hart_tlb h) sampled ->
      scalar_exact_board_sv39_controls 0x80000000 sampled ->
      ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
      fetch_instr_direct (board_to_platform_cfg residue_base_linear_board 0)
        h (fetch32_txns (sys_ram sys) (hart_pc h))
        (FetchOk 4 raw (Some (vm_base_alu c rd)) (hart_tlb h) ic) /\
      bus_txns_step (ram_bus_step (vb_ram_base residue_base_linear_board)
        (vb_ram_size residue_base_linear_board))
        (fetch32_txns (sys_ram sys) (hart_pc h)) (sys_ram sys) (sys_ram sys) /\
      exists fetched ftrace,
        sail_run (sail_scalar_physical_effects residue_base_linear_board) (Sail.fetch tt)
          (sampled, residue_base_linear_memory sys) (ST.F_Base raw)
          (fetched, residue_base_linear_memory sys) ftrace /\
        R_scalar_direct_translation_cache (hart_tlb h) fetched /\
        (forall r, r <> sail_tlb_reg ->
          ST.register_lookup r fetched = ST.register_lookup r sampled)).
  { intros sampled Hrel Hcache Hcontrols Hmisa.
    assert (HC : sail_misa_c_enabled sampled).
    { assert (Hboundary : R_scalar_exact_board_boundary 0x80000000 sys h s)
        by exact (proj2 (proj2 Hinv)).
      unfold sail_misa_c_enabled.
      change (Sail._get_Misa_C
        (ST.register_lookup sail_r_misa sampled) = Z_to_bv 1 1).
      rewrite Hmisa.
      rewrite (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary).
      apply bv_eq. vm_compute. reflexivity. }
    destruct (scalar_exact_board_bare_residue_two_fetch_callback sys h
        Hcoherent Hlegal Hpriv Hbare Hrem Hbase Hrange_low Hrange_high
        Hpmp_low Hpmp_high sampled Hrel Hcache Hcontrols HC)
      as (Hsource_fetch & Hbus & _ & fetched & ftrace & Hfetch_run & _ & Hfetch_cache & Hframe).
    change (fetch_instr_direct (board_to_platform_cfg residue_base_linear_board 0)
      h (fetch32_txns (sys_ram sys) (hart_pc h))
      (FetchOk 4 raw (decode32 raw) (hart_tlb h) ic)) in Hsource_fetch.
    rewrite Hdecode in Hsource_fetch.
    split; [exact Hsource_fetch|]. split; [exact Hbus|].
    exists fetched, ftrace. exact (conj Hfetch_run (conj Hfetch_cache Hframe)). }
  assert (Hsafe : Forall scalar_ram_load_store_success
      (fetch32_txns (sys_ram sys) (hart_pc h))).
  { unfold fetch32_txns. constructor; [apply scalar_ram_read_txn_success|].
    constructor; [apply scalar_ram_read_txn_success|constructor]. }
  destruct (scalar_exact_board_bare_base_alu_forward_round
      initial_ram disk sectors sys h s n c rd raw (hart_tlb h) ic
      Hinv (conj Hwait (conj Hpriv (conj Hmie Hlegal))) Hraw Hfetch_callback Hsafe)
    as (final & trace & Hsource & Hrun & Hobserved & Hclock & Hinv'
      & Hpc & Hpmp' & Hready' & Hcontrols).
  set (retired := set_sbuf (retire_base_alu h c rd (hart_tlb h) ic 4) []).
  set (sys' := scalar_source_board_tick
      (scalar_source_board retired sys (sys_ram sys))).
  exists retired, sys', final, trace,
    (mkHartMacroObservation HRetired (fetch32_txns (sys_ram sys) (hart_pc h))).
  split; [exact Hpc|]. split; [exact Hpmp'|]. split; [exact Hready'|].
  assert (Hram' : sys_ram sys' = sys_ram sys) by reflexivity.
  assert (Hmemory' : residue_base_linear_memory sys' = residue_base_linear_memory sys)
    by reflexivity.
  split; [exact Hram'|]. split; [exact Hmemory'|]. split.
  - constructor; [exact Hsource|exact Hobserved|exact Hclock|exact Hinv'|exact Hcontrols].
  - change (sail_macro_step (sail_scalar_physical_effects residue_base_linear_board)
      n false (fun _ => true) s (residue_base_linear_memory sys)
      false final (residue_base_linear_memory sys') trace).
    rewrite Hmemory'. exact Hrun.
Qed.
End ResidueTwoBaseAluProvider.
