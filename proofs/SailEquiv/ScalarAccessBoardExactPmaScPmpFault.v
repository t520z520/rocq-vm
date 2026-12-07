(** * Exact-PMA physical PMP denial for SC.W and SC.D *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed HartStateEquiv PmpEquiv LrScEquiv
  ScalarAccessBoardAtomicGeometry ScalarAccessBoardAtomicRamPolicy ScalarAccessScPma
  ScalarAccessPmaRangeComposition ScalarAccessPmpScan Sv39EquivPmpScan
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAtomicRam
  ScalarAccessBoardLrPma ScalarAccessBoardScWrite
  MemMisalignedMacro MemComposition ScalarAccessVirtualRead.

Import ListNotations.
Open Scope Z_scope.

(** On a matching reservation the generated announce loop performs its PMP
    check before attempting any write announcement. *)
Local Lemma sail_sc_mem_write_ea_pmp_denied {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    aq rl priv (pa : paddr) width (state : S) tcheck tpmp :
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  sail_run handle (Sail.check_pma_with_pmp_priority kind ST.PBMT_PMA priv (ST.Physaddr pa) width true)
    state (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) state tcheck ->
  Sail.split_misaligned (ST.Physaddr pa) width
    (ST.Phys_Mem_Access_Info_granule_size_exp (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0))
    (ST.Phys_Mem_Access_Info_splittable (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) =
    ST.returnM (1, width) ->
  sail_run handle (Sail.pmpCheck (ST.Physaddr pa) width kind priv)
    state (Some (ST.E_SAMO_Access_Fault tt)) state tpmp ->
  exists trace,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) width priv kind ST.PBMT_PMA
      (aq && rl) rl true)
      state (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) state trace.
Proof.
  intros kind Hcheck Hsplit Hpmp.
  eexists. unfold Sail.mem_write_ea.
  eapply run_lift_then_catch; [exact no_extra|exact Hcheck|].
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
  eapply run_lift_then_catch3; [exact no_extra|exact Hpmp|].
  cbn beta iota zeta. unfold ST.Defs.bind0.
  cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind].
  constructor.
Qed.

(** The exact RAM PMA allows a naturally aligned SC. PMP rejects both the
    reservation-miss permission check and the reservation-match announce. *)
Theorem sail_exact_board_sc_ram_pmp_denied ram_size cs s rom ram pa aw priv aq rl :
  let board := sail_rva20s64_board_config ram_size in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  0 < ram_size <= 0x80000000 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  is_aligned pa w = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa w AccStore = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  exists tmiss tmatch,
    sail_run handle (Sail.phys_access_check kind ST.PBMT_PMA (pmp_sail_priv priv)
      (ST.Physaddr pa) width true)
      (s, mem) (Values.Err (ST.E_SAMO_Access_Fault tt)) (s, mem) tmiss /\
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) width (pmp_sail_priv priv)
      kind ST.PBMT_PMA (aq && rl) rl true)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) tmatch.
Proof.
  intros board w width mem handle kind Hsize Hrange Halign Hrelated Hlegal Hdenied Htable.
  unfold range_contains in Hrange. apply bool_decide_eq_true_1 in Hrange as [Hlo Hhi].
  change (0x80000000 <= bv_unsigned pa) in Hlo.
  change (bv_unsigned pa + width <= 0x80000000 + ram_size) in Hhi.
  assert (Hwidth : 0 < width < 18446744073709551616).
  { destruct aw; [change (0 < 4 < 18446744073709551616)|
      change (0 < 8 < 18446744073709551616)]; lia. }
  destruct (sail_aligned_atomic_virtual_geometry pa aw Halign) as [Halign_virt _].
  assert (Halign_phys : Sail.is_aligned_paddr (ST.Physaddr pa) width = true) by exact Halign_virt.
  destruct (sail_exact_board_matching_ram_region ram_size s pa width Hsize ltac:(lia) Hlo Hhi Htable)
    as (region & Hregion & Hattrs).
  destruct (sail_sc_pma_check_selected s pa width aq rl region Hregion Halign_phys
    ltac:(rewrite Hattrs; reflexivity) ltac:(rewrite Hattrs; reflexivity)) as [tpma Hpma].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hpma) as Hpma_phys.
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa width priv AccStore
    Hrelated Hlegal ltac:(change (0 <= width < 18446744073709551616); lia)) as [tpmp Hscan].
  change (sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) width (ST.Store ST.Data) (pmp_sail_priv priv))
    (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) priv pa w AccStore))
    (s, mem) tpmp) in Hscan.
  rewrite Hdenied in Hscan.
  assert (Hpmp : sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) width kind (pmp_sail_priv priv))
    (s, mem) (Some (ST.E_SAMO_Access_Fault tt)) (s, mem) tpmp).
  { unfold kind. rewrite sail_sc_pmp_check_is_store. exact Hscan. }
  destruct (sail_lr_pma_priority_success handle kind ST.PBMT_PMA (pmp_sail_priv priv)
    (ST.Physaddr pa) width (s, mem) (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)
    tpma Hpma_phys) as [tcheck Hcheck].
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) width 0 ST.CannotSplit = ST.returnM (1, width)).
  { apply sail_split_misaligned_aligned.
    unfold is_aligned in Halign. apply bool_decide_eq_true_1 in Halign.
    rewrite Z.rem_mod_nonneg; [exact Halign | apply bv_unsigned_in_range | lia]. }
  destruct (sail_sc_mem_write_ea_pmp_denied handle ltac:(intros T e [regs ram']; reflexivity)
    aq rl (pmp_sail_priv priv) pa width (s, mem) tcheck tpmp Hcheck Hsplit Hpmp)
    as [tmatch Hmatch].
  exists (tpmp ++ []), tmatch. split; [|exact Hmatch].
  unfold Sail.phys_access_check. eapply sail_run_bind; [exact Hpmp|constructor].
Qed.

(** Once translation has selected the physical address, both reservation
    outcomes deliver the same virtual-address memory exception. *)
Theorem sail_exact_board_sc_translate_and_write_pmp_denied ram_size cs s translated rom ram
    va pa aw priv aq rl ai rsrv ttranslation taddress ttrap target outcome
    (data : mword (8 * width_bytes_Z (atomic_width_to_access aw))) :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  0 < ram_size <= 0x80000000 ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv priv ->
  R_sail_reservation rsrv translated ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  is_aligned pa w = true ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa w AccStore = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  sail_run handle (Sail.translateAddr va kind (ST.AccessInfo_eff_privilege ai))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttranslation ->
  sail_run handle (Sail.exception_vaddr ai va (ST.Physaddr pa) (ST.Physaddr pa))
    (translated, mem) target (translated, mem) taddress ->
  sail_run handle (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) target ai)
    (translated, mem) outcome (translated, mem) ttrap ->
  exists trace,
    sail_run handle (Sail.translate_and_write_value va width data kind ai (aq && rl) rl true)
      (s, mem) (Values.Err outcome) (translated, mem) trace.
Proof.
  intros board cfg w width mem handle kind Hsize Hai Hres Hrange Halign
    Hpmp Hlegal Hdenied Htable Htranslate Haddress Htrap.
  destruct (sail_exact_board_sc_ram_pmp_denied ram_size cs translated rom ram pa aw priv aq rl
    Hsize Hrange Halign Hpmp Hlegal Hdenied Htable) as (tmiss & tmatch_policy & Hmiss & Hmatch).
  destruct (scalar_sail_board_sc_match_reservation board translated mem rsrv pa eq_refl Hres)
    as [tmatch Hreservation].
  pose proof (ScalarAccessBoardScWrite.sail_sc_reservation_gate handle (ST.Physaddr pa)
    (translated, mem) (reservation_matches cfg rsrv pa) tmatch Hreservation) as Hgate.
  destruct (reservation_matches cfg rsrv pa).
  all: eexists; unfold Sail.translate_and_write_value.
  all: eapply sail_run_bind; [exact Htranslate|].
  all: cbn beta iota zeta.
  all: eapply sail_run_bind; [exact Hgate|].
  all: cbn beta iota zeta.
  - eapply sail_run_bind; [rewrite Hai; exact Hmatch|].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Haddress|].
    eapply sail_run_bind; [exact Htrap|constructor].
  - eapply sail_run_bind; [rewrite Hai; exact Hmiss|].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Haddress|].
    eapply sail_run_bind; [exact Htrap|constructor].
Qed.
