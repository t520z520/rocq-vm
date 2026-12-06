(** * One generated aligned checked read through the CLINT MMIO branch *)
From Stdlib Require Import ZArith Lia Ring.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT Interface RAM.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  Sv39EquivWalkRun Bitfield SailScalarPhysicalBus ScalarAccessClintObservation
  SailPhysicalBus ClintEquiv_Profile ScalarAccessTranslatedRamRead
  ScalarAccessVirtualRead ScalarAccessBoardClintLoadRoute BoardMmioTrace RamChunks.

Open Scope Z_scope.

Local Lemma scalar_clint_checked_add_zero (pa : paddr) :
  @add_vec_int 64 pa 0 = pa.
Proof.
  change (bv_add pa (Z_to_bv 64 0) = pa).
  apply bv_eq. rewrite bv_add_unsigned.
  change (bv_wrap 64 (bv_unsigned pa + 0) = bv_unsigned pa).
  rewrite Z.add_0_r. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma scalar_clint_uint64 (w : mword 64) :
  @Operators_mwords.uint 64 w = @bv_unsigned 64%N w.
Proof.
  unfold Operators_mwords.uint, MachineWord.MachineWord.word_to_N.
  cbn. apply Z2N.id, bv_unsigned_in_range.
Qed.

Local Lemma scalar_clint_split_aligned8 (pa : paddr) exp spl :
  Z.rem (bv_unsigned pa) 8 = 0 ->
  Sail.split_misaligned (ST.Physaddr pa) 8 exp spl = ST.returnM (1, 8).
Proof.
  intro Hrem. unfold Sail.split_misaligned.
  change (if 64 =? 32 then 34 else 64) with 64.
  rewrite scalar_clint_uint64, Hrem. cbn [Z.eqb orb]. rewrite orb_true_r. reflexivity.
Qed.

Local Lemma scalar_clint_register_run_embeds cfg mem A (m : ST.M A)
    s value trace :
  sail_run (with_registers reject_effects) m s value s trace ->
  sail_run (sail_scalar_physical_effects cfg) m (s, mem) value (s, mem) trace.
Proof.
  apply (sail_run_embed (with_registers reject_effects)
    (sail_scalar_physical_effects cfg) (fun sr => (sr, mem))).
  intros T oc sr ans sr' H. destruct oc; try discriminate H;
    cbn [with_registers reject_effects] in H; injection H as <- <-; reflexivity.
Qed.

Local Lemma scalar_clint_assert_true msg :
  ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM eq_refl.
Proof. reflexivity. Qed.

Local Lemma scalar_clint_bv0_unsigned (v : bv 0) : bv_unsigned v = 0.
Proof.
  pose proof (bv_unsigned_in_range 0 v) as Hv.
  change (0 <= bv_unsigned v < 1) in Hv. lia.
Qed.

Local Lemma scalar_clint_update_full (value : word64) :
  @update_subrange_vec_dec 64 (Sail.zeros' 64) 63 0 value = value.
Proof.
  change (@update_subrange_vec_dec 64 (Z_to_bv 64 0) 63 0 value = value).
  unfold update_subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
  unfold MachineWord.update_slice.
  change (bv_concat 64 (MachineWord.slice 0 (Z_to_bv 64 0) 64)
    (bv_concat 64 value (MachineWord.slice 0 (Z_to_bv 64 0) 0)) = value).
  apply bv_eq. rewrite (concat_unsigned_add 0 64), (concat_unsigned_add 64 0).
  rewrite !scalar_clint_bv0_unsigned.
  change (0 * 2 ^ 64 + (bv_unsigned value * 1 + 0) = bv_unsigned value).
  ring.
Qed.

Local Lemma scalar_clint_run_lift_then_catch4 {S A B C D R}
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

(** In the aligned W8 case, checked_mem_read performs its global PMA/PMP
    check, then its generated chunk PMP check, confirms the address is MMIO,
    and returns the value produced by the actual generated mmio_read. *)
Theorem sail_checked_mem_read_clint_w8_success {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (pa : paddr) (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (state : S) (info : ST.Phys_Mem_Access_Info) (value : mword 64)
    tpma tpmp tmmio tread :
  Sail.is_aligned_paddr (ST.Physaddr pa) 8 = true ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) pbmt priv (ST.Physaddr pa) 8 false)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 8
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 8) ->
  sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 8 (ST.Load ST.Data) priv)
    state None state tpmp ->
  sail_run handle (Sail.within_mmio_readable (ST.Physaddr pa) 8)
    state true state tmmio ->
  sail_run handle (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr pa) 8)
    state (Values.Ok value) state tread ->
  exists trace, sail_run handle
    (Sail.checked_mem_read (ST.Load ST.Data) pbmt priv (ST.Physaddr pa) 8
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
  rewrite scalar_clint_assert_true, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr]. change (0 * 8) with 0.
  rewrite !scalar_clint_checked_add_zero.
  eapply run_lift_then_catch3; [exact no_extra | exact Hpmp |].
  cbn beta iota zeta. rewrite mr_seq_return.
  eapply run_lift_then_catch3; [exact no_extra | exact Hmmio |].
  cbn beta iota zeta.
  (* The true MMIO arm lifts the generated device read.  Its successful value
     is written into the low and high slices of the one-chunk accumulator. *)
  eapply scalar_clint_run_lift_then_catch4; [exact no_extra | exact Hread |].
  cbn beta iota zeta. rewrite mr_bind_return.
  cbn [ST.Defs.bind ST.Defs.returnR ST.Defs.returnm ST.Interface.iMon_bind].
  rewrite scalar_clint_update_full. constructor.
Qed.

(** Concrete actual-handler specialization: the generated CLINT register read
    supplies the MMIO value, while PMA/PMP and the MMIO aperture checks remain
    explicit premises for the caller's board protection proof. *)
Theorem sail_board_clint_mtime_checked_read bcfg st s mem priv pbmt info
    tpma tpmp tmmio :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) pbmt priv
      (ST.Physaddr (Z_to_bv 64 0x0200BFF8)) 8 false)
    (s, mem) (Values.Ok info) (s, mem) tpma ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.pmpCheck (ST.Physaddr (Z_to_bv 64 0x0200BFF8)) 8 (ST.Load ST.Data) priv)
    (s, mem) None (s, mem) tpmp ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.within_mmio_readable (ST.Physaddr (Z_to_bv 64 0x0200BFF8)) 8)
    (s, mem) true (s, mem) tmmio ->
  exists trace, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.checked_mem_read (ST.Load ST.Data) pbmt priv
      (ST.Physaddr (Z_to_bv 64 0x0200BFF8)) 8 false false false false)
    (s, mem) (Values.Ok (clint_mtime st, tt)) (s, mem) trace.
Proof.
  intros Hhart Hclint Hpma Hpmp Hmmio.
  destruct (sail_clint_mtime_w8_board_observation st s Hhart Hclint)
    as [tmmio_read [Hread _]].
  pose proof (scalar_clint_register_run_embeds bcfg mem _ _ _ _ _ Hread) as Hread'.
  eapply sail_checked_mem_read_clint_w8_success with (info := info)
    (tpma := tpma) (tpmp := tpmp) (tmmio := tmmio) (tread := tmmio_read).
  - intros T e [regs physical]. cbn [sail_scalar_physical_effects sail_physical_effects
      with_registers_and_bus]. reflexivity.
  - unfold Sail.is_aligned_paddr. vm_compute. reflexivity.
  - exact Hpma.
  - apply scalar_clint_split_aligned8. vm_compute. reflexivity.
  - exact Hpmp.
  - exact Hmmio.
  - exact Hread'.
Qed.

(** Strip the generated checked-read metadata and follow the real bare/virtual
    translation result into Sail's [translate_and_read_value] body. *)
Theorem sail_board_clint_mtime_translate_and_read_value bcfg st s mem priv
    ttranslate info tpma tpmp tmmio :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.translateAddr (ST.Virtaddr (Z_to_bv 64 0x0200BFF8))
      (ST.Load ST.Data) priv)
    (s, mem)
    (Values.Ok (ST.Physaddr (Z_to_bv 64 0x0200BFF8), ST.PBMT_PMA, tt))
    (s, mem) ttranslate ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA priv
      (ST.Physaddr (Z_to_bv 64 0x0200BFF8)) 8 false)
    (s, mem) (Values.Ok info) (s, mem) tpma ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.pmpCheck (ST.Physaddr (Z_to_bv 64 0x0200BFF8)) 8 (ST.Load ST.Data) priv)
    (s, mem) None (s, mem) tpmp ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.within_mmio_readable (ST.Physaddr (Z_to_bv 64 0x0200BFF8)) 8)
    (s, mem) true (s, mem) tmmio ->
  exists trace, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.translate_and_read_value (ST.Virtaddr (Z_to_bv 64 0x0200BFF8)) 8
      (ST.Load ST.Data)
      {| ST.AccessInfo_eff_privilege := priv;
         ST.AccessInfo_pmlen := 0;
         ST.AccessInfo_as_guest := false |} false false false)
    (s, mem)
    (Values.Ok (ST.Physaddr (Z_to_bv 64 0x0200BFF8), clint_mtime st))
    (s, mem) (ttranslate ++ trace)%list.
Proof.
  intros Hhart Hclint Htranslate Hpma Hpmp Hmmio.
  destruct (sail_board_clint_mtime_checked_read bcfg st s mem priv ST.PBMT_PMA
    info tpma tpmp tmmio Hhart Hclint Hpma Hpmp Hmmio) as [tread Hchecked].
  pose proof (sail_mem_read_from_checked_scalar
    (sail_scalar_physical_effects bcfg) (Z_to_bv 64 0x0200BFF8) 8 priv ST.PBMT_PMA
    (s, mem) (clint_mtime st) tread Hchecked) as Hread.
  exists (tread ++ []). unfold Sail.translate_and_read_value.
  eapply sail_run_bind with (tr1 := ttranslate) (tr2 := tread ++ []);
    [exact Htranslate |].
  cbn beta iota zeta. cbn [ST.AccessInfo_eff_privilege].
  eapply sail_run_bind with (tr1 := tread) (tr2 := []);
    [exact Hread | constructor].
Qed.

(** Generated virtual wrapper for the aligned W8 mtime request. Trigger,
    active-paging, translation and post-trigger runs remain explicit; the
    concrete checked access above supplies [Hread]. *)
Theorem sail_board_clint_mtime_vmem_read_addr {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    st (va : ST.virtaddr) (ai : ST.AccessInfo) (state : S)
    priv post_priv paged tpriv tpaging ttranslate tpost :
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
    state priv state tpriv ->
  Sail.match_memory_trigger_before priv
    (ST.TriggerAddress (ST.TriggerAddress_Load, Sail.bits_of_virtaddr va, 8))
    (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.plat_misaligned_exception (ST.Load ST.Data) false = None ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr va) 8 = ST.returnM (8, 0) ->
  (paged && (0 >? 0))%bool = false ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    state paged state tpaging ->
  sail_run handle
    (Sail.translate_and_read_value va 8 (ST.Load ST.Data) ai false false false)
    state (Values.Ok (ST.Physaddr (Z_to_bv 64 0x0200BFF8), clint_mtime st))
    state ttranslate ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
    state post_priv state tpost ->
  Sail.match_memory_trigger_after post_priv
    (ST.TriggerLoadData (@existT Z
      (fun width => (mword 64 * mword (8 * width) * Z)%type) 8
      (Sail.bits_of_virtaddr va, clint_mtime st, 8)))
    (Sail.access_is_gva ai) = ST.returnM tt ->
  exists trace, sail_run handle
    (Sail.vmem_read_addr va 8 (ST.Load ST.Data) ai false false false)
    state (Values.Ok (clint_mtime st)) state trace.
Proof.
  intros Hpriv Hbefore Hmisaligned Hsplit Hsingle Hpaging Hread Hpost Hafter.
  destruct (sail_vmem_read_addr_single_fragment handle no_extra va W8 ai
    (ST.Physaddr (Z_to_bv 64 0x0200BFF8)) (clint_mtime st) state state priv post_priv
    paged 8 0 tpriv tpaging ttranslate tpost
    Hpriv Hbefore Hmisaligned Hsplit Hsingle Hpaging Hread Hpost Hafter)
    as [trace [Hrun _]].
  exists trace. exact Hrun.
Qed.

(** A RAM-only source prefix, such as instruction fetch plus Sv39 PTE reads,
    appends directly to the board CLINT load. Its MMIO projection contains
    precisely the mtime transaction because the prefix is in RAM. *)
Theorem scalar_sail_board_mtime_route_append ram_size sys s prefix :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys) s ->
  Forall (fun txn => req_in_range 0x80000000 ram_size (fst txn) = true) prefix ->
  bus_txns_step
    (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0))
    prefix sys sys ->
  bus_txns_step
    (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0))
    (prefix ++ [(BusLoad (Z_to_bv 64 0x0200BFF8) W8 RData,
      BusOk (clint_mtime (sys_clint sys)))]) sys sys /\
  board_mmio_trace (sail_rva20s64_board_config ram_size)
    (prefix ++ [(BusLoad (Z_to_bv 64 0x0200BFF8) W8 RData,
      BusOk (clint_mtime (sys_clint sys)))]) =
    [(BusLoad (Z_to_bv 64 0x0200BFF8) W8 RData,
      BusOk (clint_mtime (sys_clint sys)))] .
Proof.
  intros Hhart Hclint Hram Hprefix.
  pose proof (scalar_sail_board_mtime_load_route ram_size sys s Hhart Hclint) as Hdevice.
  assert (Hdevice_trace : bus_txns_step
    (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0))
    [(BusLoad (Z_to_bv 64 0x0200BFF8) W8 RData,
      BusOk (clint_mtime (sys_clint sys)))] sys sys).
  { econstructor; [exact Hdevice | constructor]. }
  split.
  - eapply bus_txns_step_append; [exact Hprefix | exact Hdevice_trace].
  - rewrite board_mmio_trace_app.
    rewrite (sail_board_ram_traffic_projects_empty ram_size prefix Hram).
    rewrite app_nil_l. rewrite scalar_sail_board_mtime_load_observation. reflexivity.
Qed.
