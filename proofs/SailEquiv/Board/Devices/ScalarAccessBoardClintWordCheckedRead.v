(** * One generated aligned W4 read through the CLINT MMIO branch *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT Interface RAM.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  Sv39EquivWalkRun SailByteAssembly SailScalarPhysicalBus
  SailPhysicalBus ClintEquiv_Profile ScalarAccessTranslatedRamRead
  ScalarAccessBoardClintWordLoadRoute SailCheckedRamRead.
From RocqVMProofs.SailEquiv Require ScalarAccessBoardClintCheckedRead.

Open Scope Z_scope.

(** In the aligned W4 case, checked_mem_read performs its global PMA/PMP
    check, then its generated chunk PMP check, confirms the address is MMIO,
    and returns the value produced by the actual generated mmio_read. *)
Theorem sail_checked_mem_read_clint_w4_success {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (pa : paddr) (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (state : S) (info : ST.Phys_Mem_Access_Info) (value : mword 32)
    tpma tpmp tmmio tread :
  Sail.is_aligned_paddr (ST.Physaddr pa) 4 = true ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) pbmt priv (ST.Physaddr pa) 4 false)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 4
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 4) ->
  sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 4 (ST.Load ST.Data) priv)
    state None state tpmp ->
  sail_run handle (Sail.within_mmio_readable (ST.Physaddr pa) 4)
    state true state tmmio ->
  sail_run handle (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr pa) 4)
    state (Values.Ok value) state tread ->
  exists trace, sail_run handle
    (Sail.checked_mem_read (ST.Load ST.Data) pbmt priv (ST.Physaddr pa) 4
      false false false false)
    state (Values.Ok (value, tt)) state trace.
Proof.
  intros Haligned Hpma Hsplit Hpmp Hmmio Hread.
  eexists. unfold Sail.checked_mem_read.
  eapply run_lift_then_catch; [exact no_extra | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.read_kind_of_flags].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_assert_true, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr]. change (0 * 4) with 0.
  rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
  eapply run_lift_then_catch3; [exact no_extra | exact Hpmp |].
  cbn beta iota zeta. rewrite mr_seq_return.
  eapply run_lift_then_catch3; [exact no_extra | exact Hmmio |].
  cbn beta iota zeta.
  (* The true MMIO arm lifts the generated device read.  Its successful value
     is written into the low and high slices of the one-chunk accumulator. *)
  eapply ScalarAccessBoardClintCheckedRead.scalar_clint_run_lift_then_catch4; [exact no_extra | exact Hread |].
  cbn beta iota zeta. rewrite mr_bind_return.
  cbn [ST.Defs.bind ST.Defs.returnR ST.Defs.returnm ST.Interface.iMon_bind].
  rewrite sail_update_full32. constructor.
Qed.


Theorem sail_board_clint_word_translate_and_read_value ram_size sys s target priv
    ttranslate info tpma tpmp :
  let board := sail_rva20s64_board_config ram_size in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let pa := scalar_clint_word_address target in
  let data := scalar_clint_word_value target (sys_clint sys) in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys) s ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr pa) (ST.Load ST.Data) priv)
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s, mem) ttranslate ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA priv (ST.Physaddr pa) 4 false)
    (s, mem) (Values.Ok info) (s, mem) tpma ->
  sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 4 (ST.Load ST.Data) priv)
    (s, mem) None (s, mem) tpmp ->
  exists trace, sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr pa) 4 (ST.Load ST.Data)
      {| ST.AccessInfo_eff_privilege := priv;
         ST.AccessInfo_pmlen := 0;
         ST.AccessInfo_as_guest := false |} false false false)
    (s, mem) (Values.Ok (ST.Physaddr pa, data)) (s, mem) (ttranslate ++ trace)%list.
Proof.
  intros board handle mem pa data Hhart Hclint Htranslate Hpma Hpmp.
  destruct (scalar_sail_board_clint_word_within_mmio_readable board s mem target Hhart)
    as (tmmio & Hmmio).
  destruct (scalar_sail_board_clint_word_read ram_size sys s target Hhart Hclint)
    as (tread & Hread & _ & _).
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) 4 = true).
  { unfold pa. destruct target as [|compare high]; [|destruct compare, high]; reflexivity. }
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) 4
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 4)).
  { apply sail_split_misaligned_aligned4. unfold pa.
    destruct target as [|compare high]; [|destruct compare, high]; reflexivity. }
  destruct (sail_checked_mem_read_clint_w4_success handle ltac:(intros T e [regs physical]; reflexivity)
    pa priv ST.PBMT_PMA (s, mem) info data tpma tpmp tmmio tread
    Halign Hpma Hsplit Hpmp Hmmio Hread) as (tchecked & Hchecked).
  pose proof (sail_mem_read_from_checked_scalar handle pa 4 priv ST.PBMT_PMA
    (s, mem) data tchecked Hchecked) as Hread'.
  exists (tchecked ++ [])%list. unfold Sail.translate_and_read_value.
  eapply sail_run_bind with (tr1 := ttranslate) (tr2 := (tchecked ++ [])%list);
    [exact Htranslate|].
  cbn beta iota zeta. cbn [ST.AccessInfo_eff_privilege].
  eapply sail_run_bind with (tr1 := tchecked) (tr2 := []); [exact Hread'|constructor].
Qed.
