(** * Actual aligned W4 SC announcement and successful RAM write *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  LrScEquiv ScalarAccessWriteLoop MemComposition ScalarAccessVirtualRead
  ScalarAccessWritePacking SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed RamWriteAdapter
  ScalarAccessBoardScRamEffects ScalarAccessBoardScRamPolicy ScalarAccessBoardLrPma
  ScalarAccessBoardScWriteEa ScalarAccessBootPma ScalarAccessPmpScan
  ScalarAccessBoardClintCheckedRead SailCheckedRamRead MemComposition PmpEquiv HartStateEquiv Sv39EquivPmpScan.
From RocqVM.Base Require Import Platform.

Import ListNotations.
Open Scope Z_scope.

(** The actual generated one-chunk SC.W address announcement. *)
Lemma sail_board_sc_announce_w4 cfg s mem aq rl pa :
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.write_ram_ea (LrScEquiv.sail_sc_write_kind_value aq rl)
      (ST.StoreConditional (aq, rl, ST.Data)) (ST.Physaddr pa) 4)
    (s, mem) tt (s, mem)
    [SI.IEvent (SI.MemAddressAnnounce (LrScEquiv.sail_sc_write_request aq rl pa W4)) tt].
Proof.
  pose proof (sail_board_sc_ram_announce_effect cfg s mem aq rl pa W4) as Hannounce.
  destruct aq, rl.
  all: unfold Sail.write_ram_ea.
  all: cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
  all: eapply SailRunNext with (v := tt) (s1 := (s, mem)).
  all: try (rewrite ?autocast_refl, ?cast_N_refl; exact Hannounce).
  all: try apply SailRunRet.
Qed.

(** Actual generated write_ram event, retaining the exact four-byte update. *)
Lemma sail_board_sc_write_ram_w4 cfg s mem aq rl pa (data : word32) :
  range_contains (vb_ram_base cfg) (vb_ram_size cfg) pa W4 = true ->
  exists trace, sail_run (sail_scalar_physical_effects cfg)
    (Sail.write_ram (LrScEquiv.sail_sc_write_kind_value aq rl)
      (ST.StoreConditional (aq, rl, ST.Data)) (ST.Physaddr pa) 4 data tt)
    (s, mem) true
    (s, mkSailPhysicalMemory (sail_boot_rom mem)
      (apply_ram_write (sail_main_ram mem)
        (pa, W4, Z_to_bv 64
          (bv_unsigned (ST.Defs.bv_of_bytes (Sail.to_bytes_le 4 data)))))) trace.
Proof.
  intro Hrange.
  pose proof (sail_board_sc_ram_write_effect cfg s mem aq rl pa W4
    (ST.Defs.bv_of_bytes (Sail.to_bytes_le 4 data)) (Z_to_bv 0 0) Hrange) as Hwrite_event.
  pose proof (ScalarAccessWritePacking.sail_to_bytes_le_scalar_count
    4 data ltac:(lia)) as Hbytes.
  destruct aq, rl.
  all: eexists.
  all: unfold Sail.write_ram, Sail.__id.
  all: cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
  all: eapply SailRunNext with
    (v := inl (Some true))
    (s1 := (s, mkSailPhysicalMemory (sail_boot_rom mem)
      (apply_ram_write (sail_main_ram mem)
        (pa, W4, Z_to_bv 64
          (bv_unsigned (ST.Defs.bv_of_bytes (Sail.to_bytes_le 4 data))))))).
  all: try (rewrite ?autocast_refl, ?cast_N_refl; exact Hwrite_event).
  all: cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM
    Sail.__WriteRAM_Meta].
  all: constructor.
Qed.

(** Checked W4 SC write loop with one aligned fragment. *)
Theorem sail_checked_sc_ram_write_w4 {S} (handle : effect_handler_on S)
    (Hnoextra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    aq rl (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (pa : paddr) (state : S) (info : ST.Phys_Mem_Access_Info) tpma
    (data : word32) (state1 : S) tpmp tmmio twrite :
  sail_run handle
    (Sail.check_pma_with_pmp_priority
      (ST.StoreConditional (aq, rl, ST.Data)) pbmt priv
      (ST.Physaddr pa) 4 true)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 4
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 4) ->
  sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) 4
      (ST.StoreConditional (aq, rl, ST.Data)) priv)
    state None state tpmp ->
  sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 4)
    state false state tmmio ->
  sail_run handle
    (Sail.write_ram (LrScEquiv.sail_sc_write_kind_value aq rl)
      (ST.StoreConditional (aq, rl, ST.Data)) (ST.Physaddr pa) 4 data tt)
    state true state1 twrite ->
  exists trace, sail_run handle
    (Sail.checked_mem_write (ST.Physaddr pa) 4 data
      (ST.StoreConditional (aq, rl, ST.Data)) pbmt priv tt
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
        (ST.StoreConditional (aq, rl, ST.Data)) priv)
        (state_at i) None (state_at i) tp /\
      sail_run handle (Sail.within_mmio_writable addr 4)
        (state_at i) false (state_at i) tm /\
      sail_run handle
        (Sail.write_ram (LrScEquiv.sail_sc_write_kind_value aq rl)
          (ST.StoreConditional (aq, rl, ST.Data)) addr 4
          (@ScalarAccessWriteLoop.scalar_write_chunk 4 4 data i) tt)
        (state_at i) true (state_at (i + 1)) td).
  { intros i Hi. assert (i = 0) by lia. subst i.
    cbn [Z.mul]. rewrite ScalarAccessVirtualRead.add_addr_zero.
    unfold state_at. cbn [Z.eqb].
    exists tpmp, tmmio, twrite. split; [exact Hpmp |]. split; [exact Hmmio |].
    rewrite Hslice. exact Hwrite. }
  destruct (@ScalarAccessWriteLoop.scalar_write_loop_success S handle Hnoextra 4 0 4
      (LrScEquiv.sail_sc_write_kind_value aq rl)
      (ST.StoreConditional (aq, rl, ST.Data)) priv pa state state_at data tt
      0 0 1 (ST.Defs.Zwf_guarded 1) Hinitial Hchunks
      ltac:(lia) ltac:(lia) ltac:(lia)) as [tloop Hloop].
  unfold state_at in Hloop. cbn [Z.eqb] in Hloop.
  exists (tpma ++ tloop). unfold Sail.checked_mem_write.
  eapply run_lift_then_catch; [exact Hnoextra | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing].
  rewrite LrScEquiv.sail_sc_write_kind_exact.
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta. unfold ST.Defs.untilMT.
  exact Hloop.
Qed.

(** Concrete board handler corollary; all successful checks are explicit, and
    the resulting source RAM update is exactly the W4 write of [data]. *)
Theorem sail_board_checked_sc_ram_write_w4 cfg s mem aq rl
    (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (pa : paddr) (info : ST.Phys_Mem_Access_Info) tpma tpmp tmmio
    (data : word32) :
  range_contains (vb_ram_base cfg) (vb_ram_size cfg) pa W4 = true ->
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.check_pma_with_pmp_priority
      (ST.StoreConditional (aq, rl, ST.Data)) pbmt priv
      (ST.Physaddr pa) 4 true)
    (s, mkSailPhysicalMemory (sail_boot_rom mem) (sail_main_ram mem))
    (Values.Ok info)
    (s, mkSailPhysicalMemory (sail_boot_rom mem) (sail_main_ram mem)) tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 4
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 4) ->
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.pmpCheck (ST.Physaddr pa) 4
      (ST.StoreConditional (aq, rl, ST.Data)) priv)
    (s, mkSailPhysicalMemory (sail_boot_rom mem) (sail_main_ram mem)) None
    (s, mkSailPhysicalMemory (sail_boot_rom mem) (sail_main_ram mem)) tpmp ->
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.within_mmio_writable (ST.Physaddr pa) 4)
    (s, mkSailPhysicalMemory (sail_boot_rom mem) (sail_main_ram mem)) false
    (s, mkSailPhysicalMemory (sail_boot_rom mem) (sail_main_ram mem)) tmmio ->
  exists trace, sail_run (sail_scalar_physical_effects cfg)
    (Sail.checked_mem_write (ST.Physaddr pa) 4 data
      (ST.StoreConditional (aq, rl, ST.Data)) pbmt priv tt
      (andb aq rl) rl true)
    (s, mkSailPhysicalMemory (sail_boot_rom mem) (sail_main_ram mem))
    (Values.Ok true)
    (s, mkSailPhysicalMemory (sail_boot_rom mem)
      (apply_ram_write (sail_main_ram mem)
        (pa, W4, Z_to_bv 64 (bv_unsigned data)))) trace.
Proof.
  intro Hrange. intros Hpma Hsplit Hpmp Hmmio.
  destruct (sail_board_sc_write_ram_w4 cfg s
    (mkSailPhysicalMemory (sail_boot_rom mem) (sail_main_ram mem))
    aq rl pa data Hrange) as [twrite Hwrite].
  pose proof (ScalarAccessWritePacking.sail_to_bytes_le_scalar_count
    4 data ltac:(lia)) as Hbytes.
  change (bv_unsigned (ST.Defs.bv_of_bytes (Sail.to_bytes_le 4 data)) =
    bv_unsigned data) in Hbytes.
  rewrite Hbytes in Hwrite.
  assert (Hnoextra : forall T (e : ST.exception) st,
      sail_scalar_physical_effects cfg T (SI.ExtraOutcome e) st = None).
  { intros T e [regs memory]. reflexivity. }
  destruct (@sail_checked_sc_ram_write_w4 _
    (sail_scalar_physical_effects cfg) Hnoextra aq rl priv pbmt pa
    (s, mkSailPhysicalMemory (sail_boot_rom mem) (sail_main_ram mem)) info tpma
    data
    (s, mkSailPhysicalMemory (sail_boot_rom mem)
      (apply_ram_write (sail_main_ram mem) (pa, W4, Z_to_bv 64 (bv_unsigned data))))
    tpmp tmmio twrite Hpma Hsplit Hpmp Hmmio Hwrite) as [trace Hrun].
  exists trace. exact Hrun.
Qed.

(** The generated address phase with width 4. *)
Theorem sail_sc_mem_write_ea_w4 {S} (handle : effect_handler_on S)
    (Hnoextra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    aq rl (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (pa : paddr) (state : S) (info : ST.Phys_Mem_Access_Info)
    tpma tpmp tmmio tannounce :
  sail_run handle
    (Sail.check_pma_with_pmp_priority
      (ST.StoreConditional (aq, rl, ST.Data)) pbmt priv
      (ST.Physaddr pa) 4 true)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 4
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 4) ->
  sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) 4
      (ST.StoreConditional (aq, rl, ST.Data)) priv)
    state None state tpmp ->
  sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 4)
    state false state tmmio ->
  sail_run handle
    (Sail.write_ram_ea (LrScEquiv.sail_sc_write_kind_value aq rl)
      (ST.StoreConditional (aq, rl, ST.Data)) (ST.Physaddr pa) 4)
    state tt state tannounce ->
  exists trace, sail_run handle
    (Sail.mem_write_ea (ST.Physaddr pa) 4 priv
      (ST.StoreConditional (aq, rl, ST.Data)) pbmt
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
  rewrite LrScEquiv.sail_sc_write_kind_exact.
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

(** Fully profile-derived generated SC.W write phases on ordinary board RAM.
    The data is the width-indexed W4 Sail payload; consequently the RAM update
    writes exactly its low four bytes. *)
Theorem sail_board_sc_ram_w4_commit_from_profile ram_size cs s rom ram pa priv aq rl
    (data : word32) :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  let mem_final := mkSailPhysicalMemory rom
    (apply_ram_write ram (pa, W4, Z_to_bv 64 (bv_unsigned data))) in
  let handle := sail_scalar_physical_effects board in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  let sailpriv := pmp_sail_priv priv in
  0 < ram_size <= 0x80000000 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W4 = true ->
  is_aligned pa W4 = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa W4 AccStore = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists tea tw,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) 4 sailpriv kind ST.PBMT_PMA
      (aq && rl) rl true) (s, mem) (Values.Ok tt) (s, mem) tea /\
    sail_run handle (Sail.mem_write_value (ST.Physaddr pa) 4 data sailpriv kind ST.PBMT_PMA
      (aq && rl) rl true) (s, mem) (Values.Ok true) (s, mem_final) tw.
Proof.
  intros board mem mem_final handle kind sailpriv Hsize Hrange Halign Hrelated Hlegal
    Hpmp Htable Hhtif.
  set (info := ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0).
  destruct (sail_board_sc_ram_checks_from_profile ram_size cs s rom ram pa AW4 priv aq rl
    Hsize Hrange Halign Hrelated Hlegal Hpmp Htable)
    as (tpmp & tpma & Hpmp_run & Hpma_run).
  destruct (sail_lr_pma_priority_success handle kind ST.PBMT_PMA sailpriv
    (ST.Physaddr pa) 4 (s, mem) info tpma Hpma_run) as [tcheck Hcheck].
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) 4 0 ST.CannotSplit =
      ST.returnM (1, 4)).
  { assert (Hrem : Z.rem (bv_unsigned pa) 4 = 0).
    { unfold is_aligned in Halign. apply bool_decide_eq_true_1 in Halign.
      rewrite Z.rem_mod_nonneg; [exact Halign | | lia]. apply bv_unsigned_in_range. }
    apply sail_split_misaligned_aligned4. exact Hrem. }
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\
      bv_unsigned pa + 4 <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  destruct (sail_within_mmio_writable_non_mmio_width (vb_ram_base board)
    (vb_ram_size board) s ram pa 4 ltac:(lia) Hhtif
    ltac:(change (34340864 < bv_unsigned pa + 4); lia)
    ltac:(change (201326624 < bv_unsigned pa + 4); lia)) as [tmmio Hmmio].
  assert (Hmmio' : sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 4)
      (s, mem) false (s, mem) tmmio).
  { eapply ram_read_run_embeds_into_scalar_board with
      (sr := (s, ram)) (sr' := (s, ram)). exact Hmmio. }
  pose proof (sail_board_sc_announce_w4 board s mem aq rl pa) as Hannounce.
  destruct (sail_sc_mem_write_ea_w4 handle
    ltac:(intros T e [regs memory]; reflexivity) aq rl sailpriv ST.PBMT_PMA
    pa (s, mem) info tcheck tpmp tmmio _ Hcheck Hsplit Hpmp_run Hmmio' Hannounce)
    as [tea Hea].
  destruct (sail_board_checked_sc_ram_write_w4 board s mem aq rl sailpriv
    ST.PBMT_PMA pa info tcheck tpmp tmmio data Hrange Hcheck Hsplit Hpmp_run Hmmio')
    as [tw Hwrite].
  exists tea, (tw ++ []). split; [exact Hea |].
  unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
  eapply sail_run_bind; [exact Hwrite | constructor].
Qed.
