(** * Generated AMO.D commits to the scalar board's main RAM *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  ScalarAccessWriteLoop MemComposition ScalarAccessVirtualRead
  ScalarAccessWritePacking SailPhysicalBus SailScalarPhysicalBus RamWriteAdapter
  AmoEquivRam ScalarAccessBoardAmoRamRead.

Import ListNotations.
Open Scope Z_scope.

Lemma sail_board_amo_ram_write_effect cfg s mem sop aq rl pa w value tags :
  range_contains (vb_ram_base cfg) (vb_ram_size cfg) pa w = true ->
  sail_scalar_physical_effects cfg _
    (SI.MemWrite (sail_amo_write_request sop aq rl pa w) value tags) (s, mem) =
  Some (inl (Some true),
    (s, mkSailPhysicalMemory (sail_boot_rom mem)
      (apply_ram_write (sail_main_ram mem)
        (pa, w, Z_to_bv 64 (bv_unsigned value))))).
Proof.
  intro Hrange.
  pose proof (sail_board_amo_request_width sop aq rl pa w) as Hwidth.
  pose proof (sail_board_amo_request_address sop aq rl pa w) as Haddr.
  pose proof (sail_board_amo_request_kind sop aq rl pa w) as Hkind.
  pose proof (sail_board_amo_request_not_plain sop aq rl pa w) as Hstandard.
  cbn [sail_scalar_physical_effects]. rewrite Hstandard.
  cbn [sail_physical_effects with_registers_and_bus].
  rewrite Hwidth, Hkind. unfold sail_physical_ram. rewrite Haddr. now rewrite Hrange.
Qed.

Lemma sail_board_amo_write_ram_w8 cfg s mem sop aq rl pa (data : word64) :
  range_contains (vb_ram_base cfg) (vb_ram_size cfg) pa W8 = true ->
  exists trace, sail_run (sail_scalar_physical_effects cfg)
    (Sail.write_ram (sail_amo_write_kind_value aq rl)
      (sail_amo_access sop aq rl) (ST.Physaddr pa) 8 data tt)
    (s, mem) true
    (s, mkSailPhysicalMemory (sail_boot_rom mem)
      (apply_ram_write (sail_main_ram mem)
        (pa, W8,
          Z_to_bv 64
            (bv_unsigned
              (ST.Defs.bv_of_bytes (Sail.to_bytes_le 8 data)))))) trace.
Proof.
  intro Hrange.
  pose proof (sail_board_amo_ram_write_effect cfg s mem sop aq rl pa W8
    (ST.Defs.bv_of_bytes (Sail.to_bytes_le 8 data)) (Z_to_bv 0 0) Hrange) as Hwrite_event.
  pose proof (sail_to_bytes_le_scalar_count 8 data ltac:(lia)) as Hbytes.
  destruct aq, rl.
  all: eexists.
  all: unfold Sail.write_ram, Sail.__id.
  all: cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
  all: eapply SailRunNext with
    (v := inl (Some true))
    (s1 := (s, mkSailPhysicalMemory (sail_boot_rom mem)
      (apply_ram_write (sail_main_ram mem)
        (pa, W8,
          Z_to_bv 64
            (bv_unsigned
              (ST.Defs.bv_of_bytes (Sail.to_bytes_le 8 data))))))).
  all: try (rewrite ?autocast_refl, ?cast_N_refl; exact Hwrite_event).
  all: cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM
    Sail.__WriteRAM_Meta].
  all: constructor.
Qed.

Theorem sail_checked_amo_ram_write_w8 {S} (handle : effect_handler_on S)
    (Hnoextra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    sop aq rl (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (pa : paddr) (state : S) (info : ST.Phys_Mem_Access_Info) tpma
    (data : word64) (state1 : S) tpmp tmmio twrite :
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
    (Sail.write_ram (sail_amo_write_kind_value aq rl)
      (sail_amo_access sop aq rl) (ST.Physaddr pa) 8 data tt)
    state true state1 twrite ->
  exists trace, sail_run handle
    (Sail.checked_mem_write (ST.Physaddr pa) 8 data
      (sail_amo_access sop aq rl) pbmt priv tt
      (andb aq rl) rl true)
    state (Values.Ok true) state1 trace.
Proof.
  intros Hpma Hsplit Hpmp Hmmio Hwrite.
  assert (Hslice : @ScalarAccessWriteLoop.scalar_write_chunk 8 8 data 0 = data).
  { unfold ScalarAccessWriteLoop.scalar_write_chunk.
    exact (MemComposition.sail_subrange_full_width W8 data). }
  pose (state_at := fun i => if Z.eqb i 0 then state else state1).
  assert (Hinitial : state_at 0 = state) by (unfold state_at; reflexivity).
  assert (Hchunks : forall i, 0 <= i <= 0 ->
    let addr := ST.Physaddr (@add_vec_int 64 pa (i * 8)) in
    exists tp tm td,
      sail_run handle (Sail.pmpCheck addr 8
        (sail_amo_access sop aq rl) priv)
        (state_at i) None (state_at i) tp /\
      sail_run handle (Sail.within_mmio_writable addr 8)
        (state_at i) false (state_at i) tm /\
      sail_run handle
        (Sail.write_ram (sail_amo_write_kind_value aq rl)
          (sail_amo_access sop aq rl) addr 8
          (@ScalarAccessWriteLoop.scalar_write_chunk 8 8 data i) tt)
        (state_at i) true (state_at (i + 1)) td).
  { intros i Hi. assert (i = 0) by lia. subst i.
    cbn [Z.mul]. rewrite ScalarAccessVirtualRead.add_addr_zero.
    unfold state_at. cbn [Z.eqb].
    exists tpmp, tmmio, twrite. split; [exact Hpmp |]. split; [exact Hmmio |].
    rewrite Hslice. exact Hwrite. }
  destruct (@ScalarAccessWriteLoop.scalar_write_loop_success S handle Hnoextra 8 0 8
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

Theorem sail_board_amo_ram_commit_w8 cfg s mem sop aq rl
    (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (pa : paddr) (info : ST.Phys_Mem_Access_Info) tpma tpmp tmmio
    (data : word64) :
  range_contains (vb_ram_base cfg) (vb_ram_size cfg) pa W8 = true ->
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.check_pma_with_pmp_priority
      (sail_amo_access sop aq rl) pbmt priv
      (ST.Physaddr pa) 8 true)
    (s, mem)
    (Values.Ok info)
    (s, mem) tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 8
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 8) ->
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.pmpCheck (ST.Physaddr pa) 8
      (sail_amo_access sop aq rl) priv)
    (s, mem) None
    (s, mem) tpmp ->
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.within_mmio_writable (ST.Physaddr pa) 8)
    (s, mem) false
    (s, mem) tmmio ->
  exists trace, sail_run (sail_scalar_physical_effects cfg)
    (Sail.mem_write_value (ST.Physaddr pa) 8 data priv
      (sail_amo_access sop aq rl) pbmt (aq && rl) rl true)
    (s, mem)
    (Values.Ok true)
    (s, mkSailPhysicalMemory (sail_boot_rom mem)
      (mem_write_bytes (sail_main_ram mem) pa (word_to_le_bytes W8 data))) trace.
Proof.
  intro Hrange. intros Hpma Hsplit Hpmp Hmmio.
  destruct (sail_board_amo_write_ram_w8 cfg s mem sop aq rl pa data Hrange) as [twrite Hwrite].
  pose proof (ScalarAccessWritePacking.sail_to_bytes_le_scalar_count
    8 data ltac:(lia)) as Hbytes.
  change (bv_unsigned (ST.Defs.bv_of_bytes (Sail.to_bytes_le 8 data)) =
    bv_unsigned data) in Hbytes.
  rewrite Hbytes in Hwrite.
  assert (Hnoextra : forall T (e : ST.exception) st,
      sail_scalar_physical_effects cfg T (SI.ExtraOutcome e) st = None).
  { intros T e [regs memory]. reflexivity. }
  destruct (@sail_checked_amo_ram_write_w8 _
    (sail_scalar_physical_effects cfg) Hnoextra sop aq rl priv pbmt pa
    (s, mem) info tpma
    data
    (s, mkSailPhysicalMemory (sail_boot_rom mem)
      (apply_ram_write (sail_main_ram mem) (pa, W8, Z_to_bv 64 (bv_unsigned data))))
    tpmp tmmio twrite Hpma Hsplit Hpmp Hmmio Hwrite) as [trace Hrun].
  rewrite Z_to_bv_bv_unsigned in Hrun.
  exists (trace ++ []).
  unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
  eapply sail_run_bind; [exact Hrun | constructor].
Qed.
