(** Actual EBREAK matched-fetch provider for aligned and residue-two PCs.
    The input head certifies the exact instruction word and the correct RAM
    range/PMP fetch guards for each geometry. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import EcallEbreakEquiv_ActiveMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchTotal.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslationReflect.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareAlignedFetchCallback.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareResidueTwoFetchCallback.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardMixedIntegerRamSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessDirectTranslationCache.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetRegisterSuccessorFetch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace.
From RocqVMProofs.SailEquiv Require Import JumpAlignment.
From RocqVMProofs.SailEquiv Require Import BareFetch.
From RocqVMProofs.SailEquiv Require Import RamChunks.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import IrqEquivTimerProfile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardFetchReplay.
From RocqVMProofs.SailEquiv Require Import FenceEquiv.
From RocqVMProofs.SailEquiv Require Import LrScEquiv.
Import ListNotations.
Open Scope Z_scope.

Local Definition reset_ebreak_fetch_board := sail_rva20s64_board_config 0x80000000.
Local Definition reset_ebreak_fetch_cfg := board_to_platform_cfg reset_ebreak_fetch_board 0.
Local Definition reset_ebreak_fetch_bus :=
  ram_bus_step (vb_ram_base reset_ebreak_fetch_board)
    (vb_ram_size reset_ebreak_fetch_board).
Local Definition reset_ebreak_fetch_handle :=
  sail_scalar_physical_effects reset_ebreak_fetch_board.
Local Definition reset_ebreak_fetch_memory (sys : SysState) :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_reset_ebreak_fetch_head
    (ram : RamState) (pmp : PmpState) (pc : paddr) : Prop :=
  ram_word32 ram pc = sync_instruction_word MachineEbreak /\
  ((Z.rem (bv_unsigned pc) 4 = 0 /\
      range_contains (vb_ram_base reset_ebreak_fetch_board)
        (vb_ram_size reset_ebreak_fetch_board) pc W4 = true /\
      pmp_check pmp PrivM pc W4 AccFetch = true) \/
   (Z.rem (bv_unsigned pc) 4 = 2 /\
      range_contains (vb_ram_base reset_ebreak_fetch_board)
        (vb_ram_size reset_ebreak_fetch_board) pc W2 = true /\
      range_contains (vb_ram_base reset_ebreak_fetch_board)
        (vb_ram_size reset_ebreak_fetch_board) (bv_add_Z pc 2) W2 = true /\
      pmp_check pmp PrivM pc W2 AccFetch = true /\
      pmp_check pmp PrivM (bv_add_Z pc 2) W2 AccFetch = true)).

Theorem scalar_exact_board_reset_ebreak_matched_fetch_provider `{FloatOps}
    (ram : RamState) (disk : gmap Z byte) (sectors : Z)
    (sys : SysState) (h : HartState) (s : ST.regstate) (step_no : Z) :
  scalar_exact_board_fetch_fault_invariant ram disk sectors sys h s ->
  mixed_integer_source_ready h ->
  scalar_exact_board_reset_ebreak_fetch_head
    (sys_ram sys) (csr_pmp (hart_csr h)) (hart_pc h) ->
  exists txns tlb ic fetched tf,
    scalar_exact_board_fetch_match h
      (sample_retirement_state (sail_mip_before_callback s))
      (sys_rom sys) (sys_ram sys) txns
      (FetchOk 4 (sync_instruction_word MachineEbreak) (Some I_EBreak) tlb ic)
      (ST.F_Base (sync_instruction_word MachineEbreak)) tlb fetched tf /\
    Forall scalar_ram_load_store_success txns /\
    select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs reset_ebreak_fetch_board sys 0)
      (clint_mtime (sys_clint sys)) = None.
Proof.
  intros Hinv Hready Hhead.
  destruct Hhead as (Hword & Hgeometry).
  destruct Hready as (Hwait & Hpriv & Hmie & Hlegal).
  destruct Hinv as (_ & Hcoherent & Hboundary).
  assert (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs reset_ebreak_fetch_board sys 0)
      (clint_mtime (sys_clint sys)) = None).
  { rewrite Hpriv. apply scalar_source_select_pending_none_mie_zero. exact Hmie. }
  assert (Hbare : translation_active (hart_csr h) (hart_priv h) = false).
  { rewrite Hpriv. reflexivity. }
  assert (Hdecode : decode32 (ram_word32 (sys_ram sys) (hart_pc h)) = Some I_EBreak).
  { rewrite Hword. reflexivity. }
  assert (Hlow : bv_extract 0 2 (ram_word32 (sys_ram sys) (hart_pc h)) = Z_to_bv 2 3).
  { rewrite Hword. apply bv_eq. vm_compute. reflexivity. }
  set (sampled := sample_retirement_state (sail_mip_before_callback s)).
  set (raw := ram_word32 (sys_ram sys) (hart_pc h)).
  set (tlb := hart_tlb h).
  set (txns := fetch32_txns (sys_ram sys) (hart_pc h)).
  set (ic := icache_insert_half
      (icache_insert_half (hart_icache h) (hart_pc h)
        (ram_half (sys_ram sys) (hart_pc h)))
      (bv_add_Z (hart_pc h) 2)
      (ram_half (sys_ram sys) (bv_add_Z (hart_pc h) 2))).
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s step_no false
      Hboundary)
    as (_ & _ & _ & Hrel & Hcache & Hcontrols & _ & Hmisa).
  assert (Hsource_bus_cache_run :
    fetch_instr_direct reset_ebreak_fetch_cfg h txns
      (FetchOk 4 (sync_instruction_word MachineEbreak) (Some I_EBreak) tlb ic) /\
    bus_txns_step reset_ebreak_fetch_bus txns (sys_ram sys) (sys_ram sys) /\
    icache_byte_matches_ram (sys_ram sys) ic /\
    exists fetched tf,
      sail_run reset_ebreak_fetch_handle (Sail.fetch tt)
        (sampled, reset_ebreak_fetch_memory sys)
        (ST.F_Base (sync_instruction_word MachineEbreak))
        (fetched, reset_ebreak_fetch_memory sys) tf /\
      R_hart (set_tlb h tlb) fetched /\
      R_scalar_direct_translation_cache tlb fetched /\
      (forall r, r <> sail_tlb_reg ->
        ST.register_lookup r fetched = ST.register_lookup r sampled)).
  { destruct Hgeometry as [Haligned | Hsplit].
    - destruct Haligned as (Hrem & Hrange & Hpmp).
      destruct (scalar_exact_board_bare_aligned_fetch_callback sys h
        Hcoherent Hpriv Hbare Hlegal Hrem Hrange Hpmp Hlow
        sampled Hrel Hcache Hcontrols)
        as (Hsource & Hbus & Hic & fetched & tf & Hrun & Hhart & Hdirect & Hframe).
      change (fetch_instr_direct reset_ebreak_fetch_cfg h txns
        (FetchOk 4 raw (decode32 raw) tlb ic)) in Hsource.
      change (bus_txns_step reset_ebreak_fetch_bus txns
        (sys_ram sys) (sys_ram sys)) in Hbus.
      change (decode32 raw = Some I_EBreak) in Hdecode.
      change (raw = sync_instruction_word MachineEbreak) in Hword.
      rewrite Hdecode, Hword in Hsource.
      change (sail_run reset_ebreak_fetch_handle (Sail.fetch tt)
        (sampled, reset_ebreak_fetch_memory sys) (ST.F_Base raw)
        (fetched, reset_ebreak_fetch_memory sys) tf) in Hrun.
      rewrite Hword in Hrun.
      split; [exact Hsource|]. split; [exact Hbus|]. split; [exact Hic|].
      exists fetched, tf. exact (conj Hrun (conj Hhart (conj Hdirect Hframe))).
    - destruct Hsplit as (Hrem & Hlo_range & Hhi_range & Hlo_pmp & Hhi_pmp).
      assert (Hbase : is_compressed (ram_half (sys_ram sys) (hart_pc h)) = false).
      { apply ram_word32_not_compressed. exact Hlow. }
      assert (HC : sail_misa_c_enabled sampled).
      { unfold sail_misa_c_enabled.
        change (Sail._get_Misa_C (ST.register_lookup sail_r_misa sampled) = Z_to_bv 1 1).
        change (ST.register_lookup sail_r_misa sampled = rva20s64_misa) in Hmisa.
        rewrite Hmisa. apply bv_eq. vm_compute. reflexivity. }
      destruct (scalar_exact_board_bare_residue_two_fetch_callback sys h
        Hcoherent Hlegal Hpriv Hbare Hrem Hbase Hlo_range Hhi_range Hlo_pmp Hhi_pmp
        sampled Hrel Hcache Hcontrols HC)
        as (Hsource & Hbus & Hic & fetched & tf & Hrun & Hhart & Hdirect & Hframe).
      change (fetch_instr_direct reset_ebreak_fetch_cfg h txns
        (FetchOk 4 raw (decode32 raw) tlb ic)) in Hsource.
      change (bus_txns_step reset_ebreak_fetch_bus txns
        (sys_ram sys) (sys_ram sys)) in Hbus.
      change (decode32 raw = Some I_EBreak) in Hdecode.
      change (raw = sync_instruction_word MachineEbreak) in Hword.
      rewrite Hdecode, Hword in Hsource.
      change (sail_run reset_ebreak_fetch_handle (Sail.fetch tt)
        (sampled, reset_ebreak_fetch_memory sys) (ST.F_Base raw)
        (fetched, reset_ebreak_fetch_memory sys) tf) in Hrun.
      rewrite Hword in Hrun.
      split; [exact Hsource|]. split; [exact Hbus|]. split; [exact Hic|].
      exists fetched, tf. exact (conj Hrun (conj Hhart (conj Hdirect Hframe))). }
  destruct Hsource_bus_cache_run as (Hsource & Hbus & Hic & fetched & tf
    & Hrun & Hhart & Hdirect & Hframe).
  assert (Hagree : scalar_board_fetch_agrees tlb
      (FetchOk 4 (sync_instruction_word MachineEbreak) (Some I_EBreak) tlb ic)
      (ST.F_Base (sync_instruction_word MachineEbreak))).
  { constructor. }
  assert (Hmatch : scalar_exact_board_fetch_match h sampled
      (sys_rom sys) (sys_ram sys) txns
      (FetchOk 4 (sync_instruction_word MachineEbreak) (Some I_EBreak) tlb ic)
      (ST.F_Base (sync_instruction_word MachineEbreak)) tlb fetched tf).
  { unfold scalar_exact_board_fetch_match. cbn beta zeta.
    exact (conj Hsource (conj Hbus (conj Hagree
      (conj Hrun (conj Hhart (conj Hdirect Hframe)))))). }
  assert (Hsafe : Forall scalar_ram_load_store_success txns).
  { unfold txns, fetch32_txns. constructor; [apply scalar_ram_read_txn_success|].
    constructor; [apply scalar_ram_read_txn_success|constructor]. }
  exists txns, tlb, ic, fetched, tf. exact (conj Hmatch (conj Hsafe Hnone)).
Qed.
