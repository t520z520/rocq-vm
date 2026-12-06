(** * Generated AMO.D RAM read and address announcement on the scalar board *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord
  ConcurrencyInterfaceTypesV2.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus RamWriteAdapter SailByteAssembly
  ScalarAccessBoardClintCheckedRead MemMisalignedMacro ScalarAccessVirtualRead
  AmoEquivRam.

Import ListNotations.
Open Scope Z_scope.

Local Definition amo_ram_read_request sop aq rl pa w :
  Mem_request (width_bytes_Z w) 0 (Z.of_N ST.Arch.addr_size)
    ST.Arch.addr_space ST.Arch.mem_acc :=
  {| Mem_request_access_kind :=
       ST.AK_Read (sail_amo_read_kind_value aq rl, sail_amo_access sop aq rl);
     Mem_request_address := @to_sail_word 64 pa;
     Mem_request_address_space := tt;
     Mem_request_size := width_bytes_Z w;
     Mem_request_num_tag := 0 |}.

Local Lemma scalar_board_amo_width sop aq rl pa w :
  sail_physical_width (sail_amo_read_request sop aq rl pa w) = Some w.
Proof.
  destruct w; cbn [sail_physical_width sail_amo_read_request
    width_bytes_Z width_bytes bus_width]; reflexivity.
Qed.

Local Lemma scalar_board_amo_kind sop aq rl pa w :
  sail_physical_read_kind (sail_amo_read_request sop aq rl pa w) = Some (RData, true).
Proof.
  unfold sail_physical_read_kind, sail_amo_read_request, sail_amo_read_kind_value,
    sail_amo_access.
  destruct aq, rl; reflexivity.
Qed.

Theorem scalar_sail_board_amo_mem_read_ram bcfg s mem sop aq rl pa w :
  range_contains (vb_ram_base bcfg) (vb_ram_size bcfg) pa w = true ->
  exists tr, sail_run (sail_scalar_physical_effects bcfg)
    (ST.Defs.sail_mem_read (amo_ram_read_request sop aq rl pa w))
    (s, mem)
    (Values.Ok
      (ST.Defs.bytes_of_bv
        (Z_to_bv _ (little_endian_to_bv 8 (mem_read_bytes (sail_main_ram mem) pa
          (width_bytes w)))),
       ST.Defs.bools_of_bv (Z_to_bv _ 0)))
    (s, mem) tr.
Proof.
  intro Hrange.
  pose proof (scalar_board_amo_width sop aq rl pa w) as Hwidth.
  pose proof (scalar_board_amo_kind sop aq rl pa w) as Hkind.
  assert (Hnonstandard : sail_nonstandard_scalar_read_bytes
      (sail_amo_read_request sop aq rl pa w) = None).
  { unfold sail_nonstandard_scalar_read_bytes, sail_amo_read_request,
      sail_amo_access, sail_amo_read_kind_value.
    destruct aq, rl; reflexivity. }
  assert (Haddress : ram_address (sail_amo_read_request sop aq rl pa w) = pa).
  { unfold ram_address, sail_amo_read_request, sail_amo_access,
      sail_amo_read_kind_value.
    destruct aq, rl; apply Z_to_bv_bv_unsigned. }
  assert (Hhandler : sail_scalar_physical_effects bcfg _
      (SI.MemRead (sail_amo_read_request sop aq rl pa w)) (s, mem) =
      Some (inl (Z_to_bv _ (little_endian_to_bv 8
        (mem_read_bytes (sail_main_ram mem) pa (width_bytes w))), Z_to_bv _ 0), (s, mem))).
  { cbn [sail_scalar_physical_effects].
    rewrite Hnonstandard.
    rewrite (sail_physical_load_ram bcfg s mem (sail_amo_read_request sop aq rl pa w) w
      RData true Hwidth Hkind).
    - now rewrite Haddress.
    - now rewrite Haddress. }
  exists [SI.IEvent (SI.MemRead (sail_amo_read_request sop aq rl pa w))
    (inl (Z_to_bv _ (little_endian_to_bv 8
      (mem_read_bytes (sail_main_ram mem) pa (width_bytes w))), Z_to_bv _ 0))].
  unfold ST.Defs.sail_mem_read. cbn beta iota zeta.
  econstructor; [exact Hhandler |]. cbn beta iota zeta. constructor.
Qed.

Theorem scalar_sail_board_amo_read_ram_w8 bcfg s mem sop aq rl pa :
  range_contains (vb_ram_base bcfg) (vb_ram_size bcfg) pa W8 = true ->
  exists tr, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.read_ram (sail_amo_read_kind_value aq rl)
      (sail_amo_access sop aq rl) (ST.Physaddr pa) 8 false)
    (s, mem)
    (sail_amo_old_word (sail_main_ram mem) pa W8, Sail.default_meta)
    (s, mem) tr.
Proof.
  intro Hrange.
  destruct (scalar_sail_board_amo_mem_read_ram bcfg s mem sop aq rl pa W8 Hrange) as [tread Hread].
  destruct aq, rl; cbn [sail_amo_read_kind_value sail_amo_access
    amo_ram_read_request width_bytes_Z width_bytes].
  all: unfold amo_ram_read_request in Hread; cbn beta iota zeta in Hread;
    try rewrite autocast_refl in Hread.
  all: exists (tread ++ []); unfold Sail.read_ram;
    cbn beta iota zeta delta [ST.Defs.bind ST.Interface.iMon_bind ST.returnM
      ST.Defs.returnm];
    eapply sail_run_bind with (tr1 := tread) (tr2 := []);
    [exact Hread |];
    cbn beta iota zeta; rewrite sail_from_bytes_le8_roundtrip;
    exact (@SailRunRet _ _ _ _ _).
Qed.

Theorem sail_checked_mem_read_amo_w8_from_runs {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    (pa : paddr) (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (state : S) (info : ST.Phys_Mem_Access_Info) (sop : ST.amoop) (aq rl : bool)
    (value : word64) tpma tpmp tmmio tread :
  Sail.is_aligned_paddr (ST.Physaddr pa) 8 = true ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (sail_amo_access sop aq rl)
      pbmt priv (ST.Physaddr pa) 8 true)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 8
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 8) ->
  sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) 8
      (sail_amo_access sop aq rl) priv)
    state None state tpmp ->
  sail_run handle (Sail.within_mmio_readable (ST.Physaddr pa) 8)
    state false state tmmio ->
  sail_run handle
    (Sail.read_ram (sail_amo_read_kind_value aq rl)
      (sail_amo_access sop aq rl) (ST.Physaddr pa) 8 false)
    state (value, Sail.default_meta) state tread ->
  exists trace, sail_run handle
    (Sail.checked_mem_read (sail_amo_access sop aq rl) pbmt priv
      (ST.Physaddr pa) 8 aq (aq && rl) true false)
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
  cbn [Sail.bits_of_physaddr]. change (0 * 8) with 0.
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
  rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_update_full.
  constructor.
Qed.

Lemma sail_mem_read_from_checked_amo_w8 {S} (handle : effect_handler_on S)
    sop aq rl pa priv pbmt state value trace :
  sail_run handle
    (Sail.checked_mem_read (sail_amo_access sop aq rl) pbmt priv
      (ST.Physaddr pa) 8 aq (aq && rl) true false)
    state (Values.Ok (value, tt)) state trace ->
  sail_run handle
    (Sail.mem_read (sail_amo_access sop aq rl) pbmt priv
      (ST.Physaddr pa) 8 aq (aq && rl) true)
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

Lemma sail_board_amo_request_width sop aq rl pa w :
  sail_physical_width (sail_amo_write_request sop aq rl pa w) = Some w.
Proof.
  destruct w; reflexivity.
Qed.

Lemma sail_board_amo_request_address sop aq rl pa w :
  ram_address (sail_amo_write_request sop aq rl pa w) = pa.
Proof.
  unfold ram_address, sail_amo_write_request.
  cbn [SI.MemReq.address]. apply Z_to_bv_bv_unsigned.
Qed.

Lemma sail_board_amo_request_kind sop aq rl pa w :
  sail_physical_write_kind (sail_amo_write_request sop aq rl pa w) =
    Some (Some true).
Proof.
  unfold sail_physical_write_kind.
  rewrite sail_amo_write_request_atomic.
  destruct aq, rl; reflexivity.
Qed.

Lemma sail_board_amo_request_not_plain sop aq rl pa w :
  sail_nonstandard_scalar_write_bytes (sail_amo_write_request sop aq rl pa w) = None.
Proof.
  unfold sail_nonstandard_scalar_write_bytes.
  rewrite sail_amo_write_request_atomic.
  destruct aq, rl; reflexivity.
Qed.

(** The generated AMO announce request is acknowledged at the same board
    boundary while leaving all RAM and device state unchanged. *)
Lemma sail_board_amo_ram_announce_effect cfg s mem sop aq rl pa w :
  sail_scalar_physical_effects cfg _
    (SI.MemAddressAnnounce (sail_amo_write_request sop aq rl pa w)) (s, mem) =
  Some (tt, (s, mem)).
Proof.
  pose proof (sail_board_amo_request_width sop aq rl pa w) as Hwidth.
  pose proof (sail_board_amo_request_kind sop aq rl pa w) as Hkind.
  pose proof (sail_board_amo_request_not_plain sop aq rl pa w) as Hstandard.
  cbn [sail_scalar_physical_effects]. rewrite Hstandard.
  cbn [sail_physical_effects with_registers_and_bus]. now rewrite Hwidth, Hkind.
Qed.

(** Actual generated one-chunk AMO address announcement. This is the event
    issued by [write_ram_ea] before checked data writes. *)
Lemma sail_board_amo_announce_w8 cfg s mem sop aq rl pa :
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.write_ram_ea (sail_amo_write_kind_value aq rl)
      (sail_amo_access sop aq rl) (ST.Physaddr pa) 8)
    (s, mem) tt (s, mem)
    [SI.IEvent (SI.MemAddressAnnounce (sail_amo_write_request sop aq rl pa W8)) tt].
Proof.
  pose proof (sail_board_amo_ram_announce_effect cfg s mem sop aq rl pa W8) as Hannounce.
  destruct aq, rl.
  all: unfold Sail.write_ram_ea.
  all: cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
  all: eapply SailRunNext with (v := tt) (s1 := (s, mem)).
  all: try (rewrite ?autocast_refl, ?cast_N_refl; exact Hannounce).
  all: try apply SailRunRet.
Qed.

Theorem sail_amo_mem_write_ea_w8 {S} (handle : effect_handler_on S)
    (Hnoextra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    sop aq rl (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (pa : paddr) (state : S) (info : ST.Phys_Mem_Access_Info)
    tpma tpmp tmmio tannounce :
  sail_run handle
    (Sail.check_pma_with_pmp_priority
      (sail_amo_access sop aq rl) pbmt priv
      (ST.Physaddr pa) 8 true)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 8
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 8) ->
  sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) 8
      (sail_amo_access sop aq rl) priv)
    state None state tpmp ->
  sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 8)
    state false state tmmio ->
  sail_run handle
    (Sail.write_ram_ea (sail_amo_write_kind_value aq rl)
      (sail_amo_access sop aq rl) (ST.Physaddr pa) 8)
    state tt state tannounce ->
  exists trace, sail_run handle
    (Sail.mem_write_ea (ST.Physaddr pa) 8 priv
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

(** Concrete board RAM supplies the announcement and data, while the
    generated protection and aperture runs supply the checks in both calls. *)
Theorem sail_board_amo_announce_then_read_w8 bcfg s mem sop aq rl pa priv pbmt
    info tpma tpmp twritable treadable :
  (forall T (e : ST.exception) st,
    sail_scalar_physical_effects bcfg T (SI.ExtraOutcome e) st = None) ->
  Sail.is_aligned_paddr (ST.Physaddr pa) 8 = true ->
  range_contains (vb_ram_base bcfg) (vb_ram_size bcfg) pa W8 = true ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.check_pma_with_pmp_priority (sail_amo_access sop aq rl) pbmt priv
      (ST.Physaddr pa) 8 true)
    (s, mem) (Values.Ok info) (s, mem) tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 8
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 8) ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.pmpCheck (ST.Physaddr pa) 8 (sail_amo_access sop aq rl) priv)
    (s, mem) None (s, mem) tpmp ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.within_mmio_writable (ST.Physaddr pa) 8)
    (s, mem) false (s, mem) twritable ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.within_mmio_readable (ST.Physaddr pa) 8)
    (s, mem) false (s, mem) treadable ->
  exists tea tread,
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.mem_write_ea (ST.Physaddr pa) 8 priv (sail_amo_access sop aq rl)
        pbmt (aq && rl) rl true)
      (s, mem) (Values.Ok tt) (s, mem) tea /\
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.mem_read (sail_amo_access sop aq rl) pbmt priv (ST.Physaddr pa)
        8 aq (aq && rl) true)
      (s, mem) (Values.Ok (sail_amo_old_word (sail_main_ram mem) pa W8))
      (s, mem) tread.
Proof.
  intros Hnoextra Haligned Hrange Hpma Hsplit Hpmp Hwrite Hread.
  pose proof (sail_board_amo_announce_w8 bcfg s mem sop aq rl pa) as Hea.
  destruct (scalar_sail_board_amo_read_ram_w8 bcfg s mem sop aq rl pa Hrange)
    as [tdata Hdata].
  destruct (sail_amo_mem_write_ea_w8 _ Hnoextra sop aq rl priv pbmt pa
    (s, mem) info _ _ _ _ Hpma Hsplit Hpmp Hwrite Hea) as [tea Hannounce].
  destruct (sail_checked_mem_read_amo_w8_from_runs _ Hnoextra pa priv pbmt
    (s, mem) info sop aq rl _ _ _ _ _ Haligned Hpma Hsplit Hpmp Hread Hdata)
    as [tread Hchecked].
  exists tea, tread. split; [exact Hannounce |].
  now apply sail_mem_read_from_checked_amo_w8.
Qed.
