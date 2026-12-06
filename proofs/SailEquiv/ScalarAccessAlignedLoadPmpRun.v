(** * Generated naturally aligned LOAD denied by PMP after a positive PMA check *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv MemComposition
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  HartStateEquiv Sv39EquivPmpScan ScalarAccessPmpScan ScalarAccessDataPmaAccess
  ScalarAccessPmaRangeComposition ScalarAccessGeometry ScalarAccessReadPmpFault
  ScalarAccessFaultAddress ScalarAccessSourceGeometry ScalarAccessVirtualRead ScalarAccessAlignedVirtualLoad
  ScalarAccessTrapHandler ClockBridge PCBridge.

Import ListNotations.
Open Scope Z_scope.

(** Only the PMA check at the denied access matters here. In particular,
    the generated and source maps can differ outside the accessed range. *)
Theorem sail_aligned_load_pmp_denied_from_board board rom ram cs s eff pa w :
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let width := width_bytes_Z w in
  is_aligned pa w = true ->
  scalar_data_pma_allows s false pa width ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = false ->
  exists trace,
    sail_run handle
      (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
        (ST.Physaddr pa) width false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace.
Proof.
  intros mem handle width Haligned [tpma Hpma] Hrelation Hlegal Hdenied.
  set (split := if Sail.is_aligned_paddr (ST.Physaddr pa) width
    then ST.CannotSplit else ST.CanSplit).
  set (info := ST.Build_Phys_Mem_Access_Info split 0).
  assert (Hwidth : 0 < width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hbound : 0 <= width < bv_modulus 64).
  { change (0 <= width < 18446744073709551616). lia. }
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa width eff
    AccLoad Hrelation Hlegal Hbound) as [tpmp Hscan].
  change (sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) width (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) eff pa w AccLoad))
    (s, mem) tpmp) in Hscan.
  rewrite Hdenied in Hscan.
  assert (Hcheck : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) width false) (s, mem) (Values.Ok info) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (v := Values.Ok info) (s1 := (s, mem)) (tr1 := tpma) (tr2 := []).
    - exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
        board mem _ _ _ _ _ _ Hpma).
    - constructor. }
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) width
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, width)).
  { apply sail_split_misaligned_aligned.
    unfold is_aligned in Haligned. apply bool_decide_eq_true_1 in Haligned.
    rewrite Z.rem_mod_nonneg; [exact Haligned | apply bv_unsigned_in_range | lia]. }
  assert (Hzero : @add_vec_int 64 pa (0 * width) = pa).
  { change (0 * width) with 0. rewrite sail_scalar_address_offset. apply bv_add_Z_0. }
  destruct (sail_checked_scalar_ram_read_first_pmp_fault handle
    ltac:(intros T e [regs ram']; reflexivity) width 0%nat width (pmp_sail_priv eff)
    ST.PBMT_PMA pa (s, mem) info (tpma ++ []) 0 (ST.E_Load_Access_Fault tt)
    tpmp (fun _ => Sail.zeros' (8 * width)) ltac:(cbn; lia) Hcheck Hsplit)
    as [trace Hread].
  - now rewrite Hzero.
  - intros i Hi. lia.
  - rewrite Hzero in Hread. exists trace.
    replace trace with ((trace ++ []) ++ []) by now rewrite !app_nil_r.
    unfold Sail.mem_read, Sail.mem_read_priv_meta.
    eapply sail_run_bind with (tr1 := trace ++ []) (tr2 := []).
    + eapply sail_run_bind with (tr1 := trace) (tr2 := []); [exact Hread | constructor].
    + constructor.
Qed.

Lemma sail_bare_aligned_load_fault_address board s mem ai (addr : paddr) tpaging :
  let handle := sail_scalar_physical_effects board in
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) false (s, mem) tpaging ->
  exists trace, sail_run handle
    (Sail.exception_vaddr ai (ST.Virtaddr addr) (ST.Physaddr addr) (ST.Physaddr addr))
    (s, mem) addr (s, mem) trace.
Proof.
  intros handle Hpaging. unfold Sail.exception_vaddr.
  assert (Hslice : @subrange_vec_dec 64 addr (Sail.xlen - 1) 0 = addr).
  { change (Sail.xlen - 1) with (8 * 1 * width_bytes_Z W8 - 1).
    pose proof (MemComposition.sail_subrange_full_width W8 addr) as Hfull.
    now rewrite autocast_refl in Hfull. }
  eexists. eapply sail_run_bind; [exact Hpaging |].
  cbn beta iota zeta.
  set (r := ST.R_list_PMA_Region ST.pma_regions).
  eapply sail_run_bind with (v := ST.register_lookup r s) (s1 := (s, mem)).
  - econstructor; [reflexivity | constructor].
  - cbn beta iota zeta. rewrite Hslice. unfold Sail.plat_invalid_physical_address.
    destruct (Sail.is_valid_physaddr _ _); constructor.
Qed.

Theorem sail_vmem_read_aligned_load_pmp_denied board pre translated rom ram va pa w ai
    paged tpage ttrans tread taddr :
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let ctx := scalar_fault_context true false va (Sail.zeros' 5) in
  is_aligned va w = true ->
  Sail.access_is_gva ai = false ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (pre, mem) paged (pre, mem) tpage ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle
    (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (ST.AccessInfo_eff_privilege ai)
      (ST.Physaddr pa) (width_bytes_Z w) false false false)
    (translated, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (translated, mem) tread ->
  sail_run handle
    (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr pa))
    (translated, mem) va (translated, mem) taddr ->
  exists trace, sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
    (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
    (translated, mem) trace.
Proof.
  intros mem handle ctx Halign Hgva Hpage Htranslate Hread Haddress.
  set (outcome := ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)).
  assert (Htrap : exists trace, sail_run handle
    (Sail.memory_exception (ST.E_Load_Access_Fault tt) va ai) (translated, mem)
    outcome (translated, mem) trace).
  { assert (Hctx : Sail.mem_exception_context (ST.E_Load_Access_Fault tt) va ai = ctx).
    { exact (scalar_fault_mem_context true false va ai Hgva). }
    unfold Sail.memory_exception, Sail.trap, outcome, sail_priv_reg, sail_pc.
    rewrite Hctx. eexists. econstructor; [reflexivity |]. econstructor; [reflexivity | constructor]. }
  destruct Htrap as [ttrap Htrap].
  pose proof (sail_translate_and_read_scalar_physical_fault handle va pa pa (width_bytes_Z w)
    ai ST.PBMT_PMA tt (ST.E_Load_Access_Fault tt) va outcome
    (pre, mem) (translated, mem) (translated, mem) (translated, mem) (translated, mem)
    ttrans tread taddr ttrap Htranslate Hread Haddress Htrap) as Hread_virtual.
  destruct (sail_scalar_virtual_ranges_agree va paged w) as (first & second & Hsplit & Hplan).
  assert (Hsingle : (paged && (second >? 0))%bool = false).
  { rewrite Z.gtb_ltb. rewrite (scalar_virtual_ranges_aligned va w paged Halign) in Hplan.
    destruct (paged && (0 <? second))%bool; [discriminate Hplan | reflexivity]. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg pre).
  assert (Hpre : exists trace,
    sail_run handle (ST.Defs.read_reg reg) (pre, mem) current (pre, mem) trace).
  { eexists. econstructor; [reflexivity | constructor]. }
  destruct Hpre as [tpre Hpre].
  eexists. exact (sail_vmem_read_addr_single_fragment_fault handle
    ltac:(intros T e [regs ram']; reflexivity) (ST.Virtaddr va) w ai
    (pre, mem) (translated, mem) current paged first second outcome tpre tpage _
    Hpre ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl
    Hsplit Hsingle Hpage Hread_virtual).
Qed.
