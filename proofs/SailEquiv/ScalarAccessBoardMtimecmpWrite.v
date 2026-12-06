(** * Board/source to generated Sail round for CLINT mtimecmp[0] W8 stores *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition ScalarAccessClintCompareWrite
  BoardMmioTrace ClintEquiv_Profile ClintEquiv_TimerW8 SailIrqUpdate SailEarlyReturn
  ScalarAccessWriteLoop MemMisalignedMacro MemComposition ScalarAccessBoardClintCheckedRead
  ScalarAccessBoardMtimecmpRoute.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_mtimecmp0_within_clint_write s :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.within_clint (ST.Physaddr scalar_board_mtimecmp0_write_pa) 8)
    s true s tr.
Proof.
  intro Hhart. eexists. unfold Sail.within_clint, scalar_board_mtimecmp0_write_pa.
  eapply SailRunNext; [reflexivity |].
  cbn beta zeta. rewrite Hhart. vm_compute. constructor.
Qed.

(** CLINT is checked before the HTIF writable-width condition, so the
    concrete mtimecmp register is writable for an ordinary aligned W8 store. *)
Theorem scalar_sail_board_mtimecmp0_within_mmio_writable `{FloatOps}
    bcfg s mem :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tr, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.within_mmio_writable (ST.Physaddr scalar_board_mtimecmp0_write_pa) 8)
    (s, mem) true (s, mem) tr.
Proof.
  intro Hhart.
  destruct (scalar_mtimecmp0_within_clint_write s Hhart) as [tc Hclint].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    bcfg mem _ _ _ _ _ _ Hclint) as Hclint'.
  exists (tc ++ []). unfold Sail.within_mmio_writable. cbn [Sail.get_config_rvfi].
  unfold ST.Defs.or_boolM at 1. eapply sail_run_bind; [exact Hclint' |].
  cbn beta iota zeta. constructor.
Qed.

Local Lemma scalar_mtimecmp_run_lift_then_catch4 {S A B C D R}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (m : ST.M A) (f : A -> ST.MR R B) (g : B -> ST.MR R C)
    (h : C -> ST.MR R D) (k : D -> ST.MR R R) s a sm tm r s' tk :
  sail_run handle m s a sm tm ->
  sail_run handle (ST.Defs.catch_early_return
    (ST.Defs.bind (ST.Defs.bind (ST.Defs.bind (f a) g) h) k)) sm r s' tk ->
  sail_run handle (ST.Defs.catch_early_return
    (ST.Defs.bind (ST.Defs.bind (ST.Defs.bind (ST.Defs.bind (ST.Defs.liftR m) f) g) h) k))
    s r s' (tm ++ tk)%list.
Proof.
  induction 1 as [|T oc fx st v sf result sr trace Hhandle Hrun IH]; intro Hk.
  - exact Hk.
  - destruct oc; try solve [rewrite no_extra in Hhandle; discriminate].
    all: cbn [ST.Defs.catch_early_return ST.Defs.liftR ST.Defs.try_catch
      ST.Defs.bind ST.Interface.iMon_bind].
    all: econstructor; [exact Hhandle | now apply IH].
Qed.

(** The one-chunk generated checked-write loop takes its MMIO arm when the
    writable aperture test succeeds. This adapter keeps the checks before the
    CLINT write and preserves that write's state transition. *)
Theorem sail_checked_mem_write_mmio_w8 {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (pa : paddr) (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (state state' : S) (info : ST.Phys_Mem_Access_Info) (data : word64)
    tpma tpmp tmmio twrite :
  Sail.is_aligned_paddr (ST.Physaddr pa) 8 = true ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) pbmt priv
      (ST.Physaddr pa) 8 false) state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 8
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 8) ->
  sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 8 (ST.Store ST.Data) priv)
    state None state tpmp ->
  sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 8)
    state true state tmmio ->
  sail_run handle (Sail.mmio_write (ST.Physaddr pa) 8 data)
    state (Values.Ok true) state' twrite ->
  exists trace, sail_run handle
    (Sail.checked_mem_write (ST.Physaddr pa) 8 data (ST.Store ST.Data)
      pbmt priv tt false false false)
    state (Values.Ok true) state' trace.
Proof.
  intros Haligned Hpma Hsplit Hpmp Hmmio Hwrite.
  assert (Hslice : @ScalarAccessWriteLoop.scalar_write_chunk 8 8 data 0 = data).
  { unfold ScalarAccessWriteLoop.scalar_write_chunk.
    exact (MemComposition.sail_subrange_full_width W8 data). }
  unfold ScalarAccessWriteLoop.scalar_write_chunk in Hslice.
  exists (tpma ++ tpmp ++ tmmio ++ twrite).
  unfold Sail.checked_mem_write.
  eapply run_lift_then_catch; [exact no_extra | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing].
  cbn [Sail.write_kind_of_flags].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  unfold ST.Defs.untilMT.
  cbn [ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr]. change (0 * 8) with 0.
  rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
  eapply run_lift_then_catch3; [exact no_extra | exact Hpmp |].
  cbn beta iota zeta. rewrite mr_seq_return.
  eapply run_lift_then_catch3; [exact no_extra | exact Hmmio |].
  cbn beta iota zeta. rewrite Hslice.
  rewrite <- (app_nil_r twrite).
  eapply scalar_mtimecmp_run_lift_then_catch4; [exact no_extra | exact Hwrite |].
  cbn beta iota zeta. repeat rewrite mr_bind_return.
  cbn [ST.Defs.bind ST.Defs.returnR ST.Defs.returnm ST.Interface.iMon_bind].
  constructor.
Qed.

(** The ordinary generated W8 store value wrapper delegates to the checked
    loop and then its pure callback. *)
Theorem sail_mem_write_value_after_checked_mmio_w8 {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (pa : paddr) (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (state state' : S) (info : ST.Phys_Mem_Access_Info) (data : word64)
    tpma tpmp tmmio twrite :
  Sail.is_aligned_paddr (ST.Physaddr pa) 8 = true ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) pbmt priv
      (ST.Physaddr pa) 8 false) state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 8
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 8) ->
  sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 8 (ST.Store ST.Data) priv)
    state None state tpmp ->
  sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 8)
    state true state tmmio ->
  sail_run handle (Sail.mmio_write (ST.Physaddr pa) 8 data)
    state (Values.Ok true) state' twrite ->
  exists trace, sail_run handle
    (Sail.mem_write_value (ST.Physaddr pa) 8 data priv (ST.Store ST.Data)
      pbmt false false false)
    state (Values.Ok true) state' trace.
Proof.
  intros Haligned Hpma Hsplit Hpmp Hmmio Hwrite.
  destruct (sail_checked_mem_write_mmio_w8 handle no_extra pa priv pbmt state state'
    info data tpma tpmp tmmio twrite Haligned Hpma Hsplit Hpmp Hmmio Hwrite)
    as [tchecked Hchecked].
  exists (tchecked ++ []). unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
  eapply sail_run_bind; [exact Hchecked |]. cbn beta iota zeta. constructor.
Qed.

(** The generated ordinary-store address phase does not announce a RAM write
    for a writable MMIO address; the subsequent value phase performs the CLINT
    update. *)
Theorem sail_mem_write_ea_mmio_w8 {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (pa : paddr) (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (state : S) (info : ST.Phys_Mem_Access_Info) tpma tpmp tmmio :
  Sail.is_aligned_paddr (ST.Physaddr pa) 8 = true ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) pbmt priv
      (ST.Physaddr pa) 8 false) state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 8
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) =
      ST.returnM (1, 8) ->
  sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 8 (ST.Store ST.Data) priv)
    state None state tpmp ->
  sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 8)
    state true state tmmio ->
  exists trace, sail_run handle
    (Sail.mem_write_ea (ST.Physaddr pa) 8 priv (ST.Store ST.Data)
      pbmt false false false)
    state (Values.Ok tt) state trace.
Proof.
  intros Haligned Hpma Hsplit Hpmp Hmmio.
  exists (tpma ++ tpmp ++ tmmio).
  unfold Sail.mem_write_ea.
  eapply run_lift_then_catch; [exact no_extra | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.write_kind_of_flags].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  unfold ST.Defs.untilMT. cbn [ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr]. change (0 * 8) with 0.
  rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
  eapply run_lift_then_catch3; [exact no_extra | exact Hpmp |].
  cbn beta iota zeta. unfold ST.Defs.bind0.
  rewrite <- (app_nil_r tmmio).
  eapply scalar_mtimecmp_run_lift_then_catch4; [exact no_extra | exact Hmmio |].
  cbn beta iota zeta. repeat rewrite mr_bind_return.
  cbn [ST.Defs.bind ST.Defs.returnR ST.Defs.returnm ST.Interface.iMon_bind].
  constructor.
Qed.

(** The real ordinary-store address and value phases can be paired at the
    concrete CLINT mtimecmp[0] address. PMA/PMP and aperture checks are exposed
    as premises, while the actual Sail MMIO write and source board route are
    derived from the CLINT profile. *)
Theorem scalar_sail_board_mtimecmp0_generated_store_round ram_size sys s
    (data : word64) info tpma tpmp tmmio :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let st := sys_clint sys in
  let st' := mkClintState (clint_msip_map st)
    (<[0%nat := data]> (clint_mtimecmp_map st)) (clint_mtime st) in
  let s' := ST.register_set r_mtimecmp data s in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA ST.Machine
      (ST.Physaddr scalar_board_mtimecmp0_write_pa) 8 false)
    (s, mem) (Values.Ok info) (s, mem) tpma ->
  Sail.split_misaligned (ST.Physaddr scalar_board_mtimecmp0_write_pa) 8
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 8) ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.pmpCheck (ST.Physaddr scalar_board_mtimecmp0_write_pa) 8
      (ST.Store ST.Data) ST.Machine)
    (s, mem) None (s, mem) tpmp ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.within_mmio_writable (ST.Physaddr scalar_board_mtimecmp0_write_pa) 8)
    (s, mem) true (s, mem) tmmio ->
  exists tea tw,
    sail_run (sail_scalar_physical_effects board)
      (Sail.mem_write_ea (ST.Physaddr scalar_board_mtimecmp0_write_pa) 8 ST.Machine
        (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok tt) (s, mem) tea /\
    sail_run (sail_scalar_physical_effects board)
      (Sail.mem_write_value (ST.Physaddr scalar_board_mtimecmp0_write_pa) 8 data ST.Machine
        (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok true) (s', mem) tw /\
    bus_route_step board (MasterHart 0)
      (BusStore scalar_board_mtimecmp0_write_pa W8 data) sys
      (BusOk (Z_to_bv 64 0))
      (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) st'
        (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)) /\
    R_clint_hart_zero st' s' /\
    board_mmio_trace board
      [(BusStore scalar_board_mtimecmp0_write_pa W8 data, BusOk (Z_to_bv 64 0))] =
      [(BusStore scalar_board_mtimecmp0_write_pa W8 data, BusOk (Z_to_bv 64 0))].
Proof.
  intros board mem st st' s' Hhart Hclint Hpma Hsplit Hpmp Hmmio.
  assert (Hnoextra : forall T (e : ST.exception) st0,
      sail_scalar_physical_effects board T (SI.ExtraOutcome e) st0 = None).
  { intros T e [regs memory]. reflexivity. }
  destruct (scalar_sail_board_mtimecmp0_w8_write_round ram_size sys s data Hhart Hclint)
    as (twrite & Hwrite & Hroute & Hrelated & Htrace).
  destruct (sail_mem_write_ea_mmio_w8 (sail_scalar_physical_effects board) Hnoextra
    scalar_board_mtimecmp0_write_pa ST.Machine ST.PBMT_PMA (s, mem) info tpma tpmp tmmio
    eq_refl Hpma Hsplit Hpmp Hmmio) as (tea & Hea).
  destruct (sail_mem_write_value_after_checked_mmio_w8
    (sail_scalar_physical_effects board) Hnoextra scalar_board_mtimecmp0_write_pa
    ST.Machine ST.PBMT_PMA (s, mem) (s', mem) info data tpma tpmp tmmio twrite
    eq_refl Hpma Hsplit Hpmp Hmmio Hwrite) as (tw & Hwrite_value).
  exists tea, tw. split; [exact Hea|]. split; [exact Hwrite_value|].
  split; [exact Hroute|]. split; [exact Hrelated|exact Htrace].
Qed.
