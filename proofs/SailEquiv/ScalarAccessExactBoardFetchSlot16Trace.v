(** * Slot 16 event safety for a word-aligned machine fetch on the exact board *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailBareTranslate SailCheckedRamRead SailPhysicalBus SailScalarPhysicalBus
  SailScalarPhysicalBusEmbed SailRunDeterminism RamReadAdapter RamChunks
  HartStateEquiv PmpEquiv BareFetch PCBridge ClockBridge
  ScalarAccessBoardExactPma ScalarAccessBoardSourceFetchTotal
  ScalarAccessPmaRangeComposition ScalarFetchPma
  ScalarAccessFetchSlot16Trace ScalarAccessPmpSlot16Trace ScalarAccessPmpCheckSlot16Trace
  ScalarAccessPmpScan Sv39EquivPmpScan.

Local Existing Instance ST.Decidable_eq_Privilege.
Local Existing Instance ST.Decidable_eq_SATPMode.

From RocqVMProofs.SailEquiv Require Import ScalarAccessPmpcfgFetchRegisterFrame ScalarAccessExactBoardRamReadSlot16.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_exact_board_ram_read4_slot16_safe ram_size cs s rom ram pa priv :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pa) 4 = 0 ->
  range_contains base size pa W4 = true ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists trace,
    sail_run (sail_scalar_physical_effects board)
      (Sail.mem_read (ST.InstructionFetch tt) ST.PBMT_PMA (pmp_sail_priv priv)
        (ST.Physaddr pa) 4 false false false)
      (s, mem) (Values.Ok (ram_word32 ram pa)) (s, mem) trace /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros board cfg base size mem Hsize Hrel Hlegal Halign Hrange Hpmp Htable Hhtif.
  pose proof (proj2 (scalar_sail_board_fetch_pma_allows_iff_range
    ram_size 0 pa W4 Hsize) Hrange) as Hsource.
  exact (scalar_exact_board_ram_read4_slot16_safe_with_pma ram_size cs s rom ram pa priv
    Hsize Hrel Hlegal Halign Hrange Hsource Hpmp Htable Hhtif).
Qed.

Local Lemma scalar_bare_senvcfg_slot16_safe s :
  exists v tr, sail_run (with_registers reject_effects) (Sail.read_senvcfg tt) s v s tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  unfold Sail.read_senvcfg, Sail.inVirtualPrivilege.
  destruct (Sail.privLevel_is_virtual (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s))
    eqn:Hvirtual.
  all: eexists; eexists; split; [|shelve].
  all: do 4 (eapply SailRunNext; [reflexivity|]);
    rewrite Hvirtual; cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
  - econstructor; [reflexivity|constructor].
  - constructor.
  Unshelve. all: repeat constructor.
Qed.

Local Lemma sail_scalar_translate_machine_fetch_slot16_safe board s mem va :
  exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.translateAddr (ST.Virtaddr va) (ST.InstructionFetch tt) ST.Machine)
    (s, mem) (Values.Ok (ST.Physaddr va, ST.PBMT_PMA, tt)) (s, mem) tr /\
    Forall scalar_pmp_slot16_event_safe tr.
Proof.
  pose (access := ST.InstructionFetch tt : ST.MemoryAccessType ST.mem_payload).
  assert (Hshadow : Sail.is_shadow_stack_access access = ST.returnM false) by reflexivity.
  change (exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.translateAddr (ST.Virtaddr va) access ST.Machine)
    (s, mem) (Values.Ok (ST.Physaddr va, ST.PBMT_PMA, tt)) (s, mem) tr /\
    Forall scalar_pmp_slot16_event_safe tr).
  assert (Hmode : sail_run (with_registers reject_effects) (Sail.satp_mode ST.Machine)
    s ST.Bare s []) by (rewrite satp_mode_machine; constructor).
  pose (priv := ST.Machine).
  assert (Hvuser : Instances.generic_eq priv ST.VirtualUser = false)
    by reflexivity.
  assert (Hvsup : Instances.generic_eq priv ST.VirtualSupervisor = false)
    by reflexivity.
  assert (Hukte : exists tr, sail_run (with_registers reject_effects)
      (Sail.is_svukte_qualified access priv ST.Bare) s false s tr /\ Forall scalar_pmp_slot16_event_safe tr).
  { unfold Sail.is_svukte_qualified. rewrite Hvuser.
    change (ST.Defs.and_boolM (ST.returnM false) _) with (ST.returnM false).
    rewrite SailBareTranslate.bind_return. cbn beta iota.
    destruct (scalar_bare_senvcfg_slot16_safe s) as (v & t_read & Hread & Hsafe_read).
    eexists. split.
    - eapply sail_run_bind; [eapply sail_run_bind; [exact Hread|constructor]|].
      change (Instances.generic_neq ST.Bare ST.Bare) with false. constructor.
    - rewrite !app_nil_r. exact Hsafe_read. }
  destruct Hukte as (t_ukte & Hukte & Hsafe_ukte).
  assert (Hstage : sail_run (with_registers reject_effects)
      (Sail.translate_vs_stage (ST.Virtaddr va) access priv) s
      (Values.Ok (va, ST.PBMT_PMA, tt)) s []).
  { unfold Sail.translate_vs_stage. rewrite Hvsup, Hvuser. cbn [orb].
    eapply sail_run_bind with (tr1 := []) (tr2 := []);
      [eapply sail_run_bind with (tr1 := []) (tr2 := []); [exact Hmode|constructor]|].
    change (Instances.generic_eq ST.Bare ST.Bare) with true.
    cbn beta iota. cbn [Sail.bits_of_virtaddr]. rewrite zero_extend_64_id. constructor. }
  assert (Hrun : exists tr, sail_run (with_registers reject_effects)
      (Sail.translateAddr (ST.Virtaddr va) access priv) s
      (Values.Ok (ST.Physaddr va, ST.PBMT_PMA, tt)) s tr /\ Forall scalar_pmp_slot16_event_safe tr).
  { unfold Sail.translateAddr. cbn beta zeta. rewrite Hvsup, Hvuser. cbn [orb].
    eexists. split; [|shelve]. eapply run_lift_then_catch; [intros; reflexivity | exact Hmode |].
    cbn beta. rewrite Hshadow, mr_lift_return, mr_bind_return.
    cbn beta iota zeta. rewrite mr_seq_return.
    unfold ST.Defs.and_boolM at 1.
    eapply run_lift_then_catch2; [intros; reflexivity | exact Hukte |].
    cbn beta iota zeta. rewrite mr_bind_returnm. cbn beta iota zeta.
    eapply run_lift_then_catch; [intros; reflexivity | exact Hstage |].
    constructor.
    Unshelve. change (Forall scalar_pmp_slot16_event_safe (t_ukte ++ [])).
    now rewrite app_nil_r. }
  destruct Hrun as (tr & Hrun & Hsafe). exists tr. split.
  - exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hrun).
  - exact Hsafe.
Qed.


Theorem sail_scalar_exact_board_aligned_machine_fetch_slot16_safe_trace_and_frame
    ram_size cs s rom ram result final trace :
  let board := sail_rva20s64_board_config ram_size in
  let pc := sail_pc s in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  Sail.isRVC (@subrange_vec_dec 32 (ram_word32 ram pc) 15 0) = ST.returnM false ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp cs) PrivM pc W4 AccFetch = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  sail_run (sail_scalar_physical_effects board) (Sail.fetch tt) (s, mem) result final trace ->
  final = (s, mem) /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros board pc mem Hsize Hrel Hlegal Hpriv Halign Hbase Hrange Hpmp Htable Hhtif Hrun.
  destruct (sail_scalar_translate_machine_fetch_slot16_safe board s mem pc)
    as (tx & Htx & Hsafe_tx).
  destruct (scalar_exact_board_ram_read4_slot16_safe ram_size cs s rom ram pc PrivM
    Hsize Hrel Hlegal Halign Hrange Hpmp Htable Hhtif) as (tm & Htm & Hsafe_tm).
  destruct (sail_scalar_fetch_bytes4_from_safe_read board mem pc pc s s s
    (ST.Physaddr pc) ST.PBMT_PMA (ram_word32 ram pc) tx tm
    ltac:(rewrite Hpriv; exact Htx) ltac:(rewrite Hpriv; exact Htm) Hsafe_tx Hsafe_tm)
    as (tb & Htb & Hsafe_tb).
  exact (sail_scalar_aligned_base_fetch_frame board mem s (ram_word32 ram pc) tb
    result final trace Halign Hbase Htb Hsafe_tb Hrun).
Qed.

Corollary sail_scalar_exact_board_aligned_machine_fetch_slot16_safe_trace
    ram_size cs s rom ram result final trace :
  let board := sail_rva20s64_board_config ram_size in
  let pc := sail_pc s in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  Sail.isRVC (@subrange_vec_dec 32 (ram_word32 ram pc) 15 0) = ST.returnM false ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp cs) PrivM pc W4 AccFetch = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  sail_run (sail_scalar_physical_effects board) (Sail.fetch tt) (s, mem) result final trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros board pc mem Hsize Hrel Hlegal Hpriv Halign Hbase Hrange Hpmp Htable Hhtif Hrun.
  exact (proj2 (sail_scalar_exact_board_aligned_machine_fetch_slot16_safe_trace_and_frame
    ram_size cs s rom ram result final trace Hsize Hrel Hlegal Hpriv Halign Hbase Hrange
    Hpmp Htable Hhtif Hrun)).
Qed.
