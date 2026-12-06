(** * Actual aligned AMO.W memory phases on the scalar board *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord
  ConcurrencyInterfaceTypesV2.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus RamWriteAdapter SailByteAssembly SailCheckedRamRead
  ScalarAccessBoardClintCheckedRead MemMisalignedMacro MemComposition ScalarAccessVirtualRead
  ScalarAccessWriteLoop ScalarAccessWritePacking AmoEquivRam
  ScalarAccessBoardAmoRamRead ScalarAccessBoardAmoRamCommit.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_amo_read_ram_w4 bcfg s mem sop aq rl pa :
  range_contains (vb_ram_base bcfg) (vb_ram_size bcfg) pa W4 = true ->
  exists tr, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.read_ram (sail_amo_read_kind_value aq rl)
      (sail_amo_access sop aq rl) (ST.Physaddr pa) 4 false)
    (s, mem)
    (bv_extract 0 32 (sail_amo_old_word (sail_main_ram mem) pa W4), Sail.default_meta)
    (s, mem) tr.
Proof.
  intro Hrange.
  destruct (scalar_sail_board_amo_mem_read_ram bcfg s mem sop aq rl pa W4 Hrange) as [tread Hread].
  destruct aq, rl; cbn [sail_amo_read_kind_value sail_amo_access
    ScalarAccessBoardAmoRamRead.amo_ram_read_request width_bytes_Z width_bytes].
  all: unfold ScalarAccessBoardAmoRamRead.amo_ram_read_request in Hread; cbn beta iota zeta in Hread;
    try rewrite autocast_refl in Hread.
  all: exists (tread ++ []); unfold Sail.read_ram;
    cbn beta iota zeta delta [ST.Defs.bind ST.Interface.iMon_bind ST.returnM
      ST.Defs.returnm];
    eapply sail_run_bind with (tr1 := tread) (tr2 := []);
    [exact Hread |];
    cbn beta iota zeta; rewrite sail_from_bytes_le4_roundtrip, sail_amo_old_word_low32;
    exact (@SailRunRet _ _ _ _ _).
Qed.

Theorem sail_checked_mem_read_amo_w4_from_runs {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    (pa : paddr) (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (state : S) (info : ST.Phys_Mem_Access_Info) (sop : ST.amoop) (aq rl : bool)
    (value : word32) tpma tpmp tmmio tread :
  Sail.is_aligned_paddr (ST.Physaddr pa) 4 = true ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (sail_amo_access sop aq rl)
      pbmt priv (ST.Physaddr pa) 4 true)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 4
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 4) ->
  sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) 4
      (sail_amo_access sop aq rl) priv)
    state None state tpmp ->
  sail_run handle (Sail.within_mmio_readable (ST.Physaddr pa) 4)
    state false state tmmio ->
  sail_run handle
    (Sail.read_ram (sail_amo_read_kind_value aq rl)
      (sail_amo_access sop aq rl) (ST.Physaddr pa) 4 false)
    state (value, Sail.default_meta) state tread ->
  exists trace, sail_run handle
    (Sail.checked_mem_read (sail_amo_access sop aq rl) pbmt priv
      (ST.Physaddr pa) 4 aq (aq && rl) true false)
    state (Values.Ok (value, tt)) state trace.
Proof.
  intros Haligned Hpma Hsplit Hpmp Hmmio Hread.
  eexists. unfold Sail.checked_mem_read.
  eapply run_lift_then_catch; [exact no_extra | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  rewrite sail_amo_read_kind_exact.
  try rewrite mr_lift_return; try rewrite mr_bind_return; try rewrite mr_bind_returnm.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing].
  try rewrite mr_lift_return; try rewrite mr_bind_return; try rewrite mr_bind_returnm.
  cbn beta iota zeta.
  cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_assert_true,
    mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr]. change (0 * 4) with 0.
  rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
  eapply run_lift_then_catch3;
    [exact no_extra | exact Hpmp |].
  cbn beta iota zeta. rewrite mr_seq_return.
  eapply run_lift_then_catch3;
    [exact no_extra | exact Hmmio |].
  cbn beta iota zeta.
  eapply ScalarAccessBoardClintCheckedRead.scalar_clint_run_lift_then_catch4;
    [exact no_extra | exact Hread |].
  cbn beta iota zeta. rewrite mr_bind_return.
  cbn [ST.Defs.bind ST.Defs.returnR ST.Defs.returnm ST.Interface.iMon_bind].
  rewrite sail_update_full32.
  constructor.
Qed.

Lemma sail_mem_read_from_checked_amo_w4 {S} (handle : effect_handler_on S)
    sop aq rl pa priv pbmt state value trace :
  sail_run handle
    (Sail.checked_mem_read (sail_amo_access sop aq rl) pbmt priv
      (ST.Physaddr pa) 4 aq (aq && rl) true false)
    state (Values.Ok (value, tt)) state trace ->
  sail_run handle
    (Sail.mem_read (sail_amo_access sop aq rl) pbmt priv
      (ST.Physaddr pa) 4 aq (aq && rl) true)
    state (Values.Ok value) state trace.
Proof.
  intro Hread.
  destruct aq, rl; cbn [andb] in *.
  all: replace trace with ((trace ++ []) ++ []) by now rewrite !app_nil_r.
  all: unfold Sail.mem_read, Sail.mem_read_priv_meta.
  all: cbn beta iota zeta.
  all: (eapply sail_run_bind with (tr1 := trace ++ []) (tr2 := []);
    [eapply sail_run_bind with (tr1 := trace) (tr2 := []);
      [exact Hread | constructor] | constructor]).
Qed.

Lemma sail_board_amo_announce_w4 cfg s mem sop aq rl pa :
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.write_ram_ea (sail_amo_write_kind_value aq rl)
      (sail_amo_access sop aq rl) (ST.Physaddr pa) 4)
    (s, mem) tt (s, mem)
    [SI.IEvent (SI.MemAddressAnnounce (sail_amo_write_request sop aq rl pa W4)) tt].
Proof.
  pose proof (sail_board_amo_ram_announce_effect cfg s mem sop aq rl pa W4) as Hannounce.
  destruct aq, rl.
  all: unfold Sail.write_ram_ea.
  all: cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
  all: eapply SailRunNext with (v := tt) (s1 := (s, mem)).
  all: try (rewrite ?autocast_refl, ?cast_N_refl; exact Hannounce).
  all: try apply SailRunRet.
Qed.

Theorem sail_amo_mem_write_ea_w4 {S} (handle : effect_handler_on S)
    (Hnoextra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    sop aq rl (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (pa : paddr) (state : S) (info : ST.Phys_Mem_Access_Info)
    tpma tpmp tmmio tannounce :
  sail_run handle
    (Sail.check_pma_with_pmp_priority
      (sail_amo_access sop aq rl) pbmt priv
      (ST.Physaddr pa) 4 true)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 4
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 4) ->
  sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) 4
      (sail_amo_access sop aq rl) priv)
    state None state tpmp ->
  sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 4)
    state false state tmmio ->
  sail_run handle
    (Sail.write_ram_ea (sail_amo_write_kind_value aq rl)
      (sail_amo_access sop aq rl) (ST.Physaddr pa) 4)
    state tt state tannounce ->
  exists trace, sail_run handle
    (Sail.mem_write_ea (ST.Physaddr pa) 4 priv
      (sail_amo_access sop aq rl) pbmt
      (andb aq rl) rl true)
    state (Values.Ok tt) state trace.
Proof.
  intros Hpma Hsplit Hpmp Hmmio Hannounce.
  eexists. unfold Sail.mem_write_ea.
  eapply run_lift_then_catch; [exact Hnoextra | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing].
  rewrite sail_amo_write_kind_exact.
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr]. rewrite Z.mul_0_l, ScalarAccessVirtualRead.add_addr_zero.
  eapply run_lift_then_catch3; [exact Hnoextra | exact Hpmp |].
  cbn beta iota zeta. unfold ST.Defs.bind0.
  eapply MemMisalignedMacro.run_lift_then_catch4;
    [exact Hnoextra | exact Hmmio |].
  cbn beta iota zeta.
  eapply run_lift_then_catch3; [exact Hnoextra | exact Hannounce |].
  cbn beta iota zeta. repeat rewrite mr_bind_return.
  cbn beta iota zeta. constructor.
Qed.

Theorem sail_board_amo_announce_then_read_w4 bcfg s mem sop aq rl pa priv pbmt
    info tpma tpmp twritable treadable :
  (forall T (e : ST.exception) st,
    sail_scalar_physical_effects bcfg T (SI.ExtraOutcome e) st = None) ->
  Sail.is_aligned_paddr (ST.Physaddr pa) 4 = true ->
  range_contains (vb_ram_base bcfg) (vb_ram_size bcfg) pa W4 = true ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.check_pma_with_pmp_priority (sail_amo_access sop aq rl) pbmt priv
      (ST.Physaddr pa) 4 true)
    (s, mem) (Values.Ok info) (s, mem) tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 4
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 4) ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.pmpCheck (ST.Physaddr pa) 4 (sail_amo_access sop aq rl) priv)
    (s, mem) None (s, mem) tpmp ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.within_mmio_writable (ST.Physaddr pa) 4)
    (s, mem) false (s, mem) twritable ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.within_mmio_readable (ST.Physaddr pa) 4)
    (s, mem) false (s, mem) treadable ->
  exists tea tread,
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.mem_write_ea (ST.Physaddr pa) 4 priv (sail_amo_access sop aq rl)
        pbmt (aq && rl) rl true)
      (s, mem) (Values.Ok tt) (s, mem) tea /\
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.mem_read (sail_amo_access sop aq rl) pbmt priv (ST.Physaddr pa)
        4 aq (aq && rl) true)
      (s, mem) (Values.Ok (bv_extract 0 32 (sail_amo_old_word (sail_main_ram mem) pa W4)))
      (s, mem) tread.
Proof.
  intros Hnoextra Haligned Hrange Hpma Hsplit Hpmp Hwrite Hread.
  pose proof (sail_board_amo_announce_w4 bcfg s mem sop aq rl pa) as Hea.
  destruct (scalar_sail_board_amo_read_ram_w4 bcfg s mem sop aq rl pa Hrange)
    as [tdata Hdata].
  destruct (sail_amo_mem_write_ea_w4 _ Hnoextra sop aq rl priv pbmt pa
    (s, mem) info _ _ _ _ Hpma Hsplit Hpmp Hwrite Hea) as [tea Hannounce].
  destruct (sail_checked_mem_read_amo_w4_from_runs _ Hnoextra pa priv pbmt
    (s, mem) info sop aq rl _ _ _ _ _ Haligned Hpma Hsplit Hpmp Hread Hdata)
    as [tread Hchecked].
  exists tea, tread. split; [exact Hannounce |].
  now apply sail_mem_read_from_checked_amo_w4.
Qed.

Lemma sail_board_amo_write_ram_w4 cfg s mem sop aq rl pa (data : word32) :
  range_contains (vb_ram_base cfg) (vb_ram_size cfg) pa W4 = true ->
  exists trace, sail_run (sail_scalar_physical_effects cfg)
    (Sail.write_ram (sail_amo_write_kind_value aq rl)
      (sail_amo_access sop aq rl) (ST.Physaddr pa) 4 data tt)
    (s, mem) true
    (s, mkSailPhysicalMemory (sail_boot_rom mem)
      (apply_ram_write (sail_main_ram mem)
        (pa, W4,
          Z_to_bv 64
            (bv_unsigned
              (ST.Defs.bv_of_bytes (Sail.to_bytes_le 4 data)))))) trace.
Proof.
  intro Hrange.
  pose proof (sail_board_amo_ram_write_effect cfg s mem sop aq rl pa W4
    (ST.Defs.bv_of_bytes (Sail.to_bytes_le 4 data)) (Z_to_bv 0 0) Hrange) as Hwrite_event.
  destruct aq, rl.
  all: eexists.
  all: unfold Sail.write_ram, Sail.__id.
  all: cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
  all: eapply SailRunNext with
    (v := inl (Some true))
    (s1 := (s, mkSailPhysicalMemory (sail_boot_rom mem)
      (apply_ram_write (sail_main_ram mem)
        (pa, W4,
          Z_to_bv 64
            (bv_unsigned
              (ST.Defs.bv_of_bytes (Sail.to_bytes_le 4 data))))))).
  all: try (rewrite ?autocast_refl, ?cast_N_refl; exact Hwrite_event).
  all: cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM
    Sail.__WriteRAM_Meta].
  all: constructor.
Qed.

Theorem sail_checked_amo_ram_write_w4 {S} (handle : effect_handler_on S)
    (Hnoextra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    sop aq rl (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (pa : paddr) (state : S) (info : ST.Phys_Mem_Access_Info) tpma
    (data : word32) (state1 : S) tpmp tmmio twrite :
  sail_run handle
    (Sail.check_pma_with_pmp_priority
      (sail_amo_access sop aq rl) pbmt priv
      (ST.Physaddr pa) 4 true)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 4
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 4) ->
  sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) 4
      (sail_amo_access sop aq rl) priv)
    state None state tpmp ->
  sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 4)
    state false state tmmio ->
  sail_run handle
    (Sail.write_ram (sail_amo_write_kind_value aq rl)
      (sail_amo_access sop aq rl) (ST.Physaddr pa) 4 data tt)
    state true state1 twrite ->
  exists trace, sail_run handle
    (Sail.checked_mem_write (ST.Physaddr pa) 4 data
      (sail_amo_access sop aq rl) pbmt priv tt
      (andb aq rl) rl true)
    state (Values.Ok true) state1 trace.
Proof.
  intros Hpma Hsplit Hpmp Hmmio Hwrite.
  assert (Hslice : @ScalarAccessWriteLoop.scalar_write_chunk 4 4 data 0 = data).
  { unfold ScalarAccessWriteLoop.scalar_write_chunk.
    exact (MemComposition.sail_subrange_full_width W4 data). }
  pose (state_at := fun i => if Z.eqb i 0 then state else state1).
  assert (Hinitial : state_at 0 = state) by (unfold state_at; reflexivity).
  assert (Hchunks : forall i, 0 <= i <= 0 ->
    let addr := ST.Physaddr (@add_vec_int 64 pa (i * 4)) in
    exists tp tm td,
      sail_run handle (Sail.pmpCheck addr 4
        (sail_amo_access sop aq rl) priv)
        (state_at i) None (state_at i) tp /\
      sail_run handle (Sail.within_mmio_writable addr 4)
        (state_at i) false (state_at i) tm /\
      sail_run handle
        (Sail.write_ram (sail_amo_write_kind_value aq rl)
          (sail_amo_access sop aq rl) addr 4
          (@ScalarAccessWriteLoop.scalar_write_chunk 4 4 data i) tt)
        (state_at i) true (state_at (i + 1)) td).
  { intros i Hi. assert (i = 0) by lia. subst i.
    cbn [Z.mul]. rewrite ScalarAccessVirtualRead.add_addr_zero.
    unfold state_at. cbn [Z.eqb].
    exists tpmp, tmmio, twrite. split; [exact Hpmp |]. split; [exact Hmmio |].
    rewrite Hslice. exact Hwrite. }
  destruct (@ScalarAccessWriteLoop.scalar_write_loop_success S handle Hnoextra 4 0 4
      (sail_amo_write_kind_value aq rl)
      (sail_amo_access sop aq rl) priv pa state state_at data tt
      0 0 1 (ST.Defs.Zwf_guarded 1) Hinitial Hchunks
      ltac:(lia) ltac:(lia) ltac:(lia)) as [tloop Hloop].
  unfold state_at in Hloop. cbn [Z.eqb] in Hloop.
  exists (tpma ++ tloop). unfold Sail.checked_mem_write.
  eapply run_lift_then_catch; [exact Hnoextra | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing].
  rewrite sail_amo_write_kind_exact.
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta. unfold ST.Defs.untilMT.
  exact Hloop.
Qed.

Theorem sail_board_amo_ram_commit_w4 cfg s mem sop aq rl
    (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (pa : paddr) (info : ST.Phys_Mem_Access_Info) tpma tpmp tmmio
    (data : word32) :
  range_contains (vb_ram_base cfg) (vb_ram_size cfg) pa W4 = true ->
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.check_pma_with_pmp_priority
      (sail_amo_access sop aq rl) pbmt priv
      (ST.Physaddr pa) 4 true)
    (s, mem)
    (Values.Ok info)
    (s, mem) tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 4
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 4) ->
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.pmpCheck (ST.Physaddr pa) 4
      (sail_amo_access sop aq rl) priv)
    (s, mem) None
    (s, mem) tpmp ->
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.within_mmio_writable (ST.Physaddr pa) 4)
    (s, mem) false
    (s, mem) tmmio ->
  exists trace, sail_run (sail_scalar_physical_effects cfg)
    (Sail.mem_write_value (ST.Physaddr pa) 4 data priv
      (sail_amo_access sop aq rl) pbmt (aq && rl) rl true)
    (s, mem)
    (Values.Ok true)
    (s, mkSailPhysicalMemory (sail_boot_rom mem)
      (mem_write_bytes (sail_main_ram mem) pa (word_to_le_bytes W4 (Z_to_bv 64 (bv_unsigned data))))) trace.
Proof.
  intro Hrange. intros Hpma Hsplit Hpmp Hmmio.
  destruct (sail_board_amo_write_ram_w4 cfg s mem sop aq rl pa data Hrange) as [twrite Hwrite].
  pose proof (ScalarAccessWritePacking.sail_to_bytes_le_scalar_count
    4 data ltac:(lia)) as Hbytes.
  change (bv_unsigned (ST.Defs.bv_of_bytes (Sail.to_bytes_le 4 data)) =
    bv_unsigned data) in Hbytes.
  rewrite Hbytes in Hwrite.
  assert (Hnoextra : forall T (e : ST.exception) st,
      sail_scalar_physical_effects cfg T (SI.ExtraOutcome e) st = None).
  { intros T e [regs memory]. reflexivity. }
  destruct (@sail_checked_amo_ram_write_w4 _
    (sail_scalar_physical_effects cfg) Hnoextra sop aq rl priv pbmt pa
    (s, mem) info tpma
    data
    (s, mkSailPhysicalMemory (sail_boot_rom mem)
      (apply_ram_write (sail_main_ram mem) (pa, W4, Z_to_bv 64 (bv_unsigned data))))
    tpmp tmmio twrite Hpma Hsplit Hpmp Hmmio Hwrite) as [trace Hrun].
  exists (trace ++ []).
  unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
  eapply sail_run_bind; [exact Hrun | constructor].
Qed.
