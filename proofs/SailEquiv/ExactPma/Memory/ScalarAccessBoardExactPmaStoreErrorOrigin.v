(** * Relate the origin of an actual generated STORE error *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv
  ScalarAccessPointerMask ScalarMstatusModePreservation
  ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessBoardExactPmaStoreSetupInversion ScalarAccessVirtualWriteErrorInversion
  ScalarAccessGeometry MemComposition ScalarAccessVirtualWriteInversion
  ScalarAccessVirtualWriteSplitInversion ScalarAccessTranslateWriteFaultInversion.

Open Scope Z_scope.

Theorem scalar_exact_board_store_virtual_error_inversion ram_size h body mem rs
    (imm : mword 12) w (data : mword (8 * width_bytes_Z w)) outcome final trace :
  let board := sail_rva20s64_board_config ram_size in
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let info := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let va := ST.Virtaddr (bv_add (read_xreg h rs) (sext64 imm)) in
  R_hart h body ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled body eff ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
      data (ST.Store ST.Data) false false false)
    (body, mem) (Values.Err outcome) final trace ->
  exists error t_paging t_write,
    sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege info))
      (body, mem) (translation_active cs eff) (body, mem) t_paging /\
    sail_run handle (Sail.vmem_write_addr va (width_bytes_Z w) data (ST.Store ST.Data) info false false false)
      (body, mem) (Values.Err error) final t_write /\
    outcome = Sail.with_excinst_offset error va.
Proof.
  intros board handle cs eff info va Hhart Hpaging Hsatp Hstatus Hpmm Hrun.
  assert (Hno_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs ram]. reflexivity. }
  destruct (sail_vmem_write_error_inversion handle Hno_extra _ _ _ _ _ _ _ _ Hrun)
    as (ai & configured & t_info & Hinfo &
      [(address_error & t_addr & Haddr & _)
      | (actual_va & addressed & write_error & t_addr & t_write & Haddr & Hwrite & Houtcome & _)]).
  - destruct (sail_exact_board_store_setup_inversion ram_size h body mem w rs imm
      ai (ST.Ext_DataAddr_Error address_error) configured final t_info t_addr
      Hhart Hpaging Hsatp Hstatus Hpmm Hinfo Haddr) as (_ & _ & Himpossible & _).
    discriminate Himpossible.
  - destruct (sail_exact_board_store_setup_inversion ram_size h body mem w rs imm
      ai (ST.Ext_DataAddr_OK actual_va) configured addressed t_info t_addr
      Hhart Hpaging Hsatp Hstatus Hpmm Hinfo Haddr)
      as (Hai & _ & Haddress & Haddressed & t_paging & Hpaged).
    injection Haddress as Haddress. subst ai actual_va addressed.
    exists write_error, t_paging, t_write. exact (conj Hpaged (conj Hwrite Houtcome)).
Qed.

Theorem scalar_exact_board_store_virtual_error_is_trap ram_size h body mem rs
    (imm : mword 12) w (data : mword (8 * width_bytes_Z w)) outcome final trace :
  let board := sail_rva20s64_board_config ram_size in
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  R_hart h body ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled body eff ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
      data (ST.Store ST.Data) false false false)
    (body, mem) (Values.Err outcome) final trace ->
  exists privilege context pc, outcome = ST.Trap (privilege, context, pc).
Proof.
  intros board handle cs eff Hhart Hpaging Hsatp Hstatus Hpmm Hrun.
  destruct (scalar_exact_board_store_virtual_error_inversion ram_size h body mem rs imm w data
    outcome final trace Hhart Hpaging Hsatp Hstatus Hpmm Hrun)
    as (error & t_paging & t_write & Hpaged & Hwrite & Hresult).
  subst outcome.
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (width := width_bytes_Z w).
  set (info := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}) in *.
  set (paged := translation_active cs eff) in *.
  set (first := scalar_first_page_bytes (bv_unsigned va) width).
  set (second := width - first).
  assert (Hwidth : 1 <= width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  pose proof (sail_scalar_page_split va width Hwidth) as Hsplit.
  change (Sail.split_on_page_boundary (Sail.bits_of_virtaddr (ST.Virtaddr va)) width =
    ST.returnM (first, second)) in Hsplit.
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg body).
  assert (Hpre : exists pre, sail_run handle (ST.Defs.read_reg reg) (body, mem) current (body, mem) pre).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpre as [pre Hpre].
  assert (Hwith_offset : forall value, (exists p c pc, value = ST.Trap (p, c, pc)) ->
    exists p c pc, Sail.with_excinst_offset value (ST.Virtaddr va) = ST.Trap (p, c, pc)).
  { intros value (p & c & pc & ->). cbn [Sail.with_excinst_offset].
    lazymatch goal with
    | |- exists p c pc, ST.Trap (?vp, ?vc, ?vpc) = ST.Trap (p, c, pc) =>
        exists vp, vc, vpc; reflexivity
    end. }
  apply Hwith_offset.
  destruct (paged && (second >? 0))%bool eqn:Hfragments.
  - apply Bool.andb_true_iff in Hfragments as [Hactive Hsecond].
    apply Z.gtb_lt in Hsecond.
    assert (Hbounds : 0 < first < width).
    { pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)) as Hroom.
      unfold second, first, scalar_first_page_bytes in *. lia. }
    change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege info))
      (body, mem) paged (body, mem) t_paging) in Hpaged.
    rewrite Hactive in Hpaged.
    destruct (sail_vmem_write_addr_two_fragments_inversion
      board (ST.Virtaddr va) w info first data (Values.Err error) (body, mem) final
      current pre t_paging t_write Hbounds Hpre
      ltac:(apply MemComposition.memory_trigger_before_disabled)
      eq_refl Hsplit Hpaged Hwrite)
      as [(fault & tlow & Hfault & Hreported & _)
        | (mid & commit & tlow & high_result & thigh & Hlow & Hfault & Hreported & _)].
    + injection Hreported as ->.
      exact (sail_translate_and_write_regular_error_is_trap handle _ _ _ _ _ _ _ _ Hfault).
    + destruct high_result as [success|fault]; [discriminate|].
      injection Hreported as ->.
      exact (sail_translate_and_write_regular_error_is_trap handle _ _ _ _ _ _ _ _ Hfault).
  - destruct (sail_vmem_write_addr_single_fragment_inversion
      board (ST.Virtaddr va) w info data (Values.Err error) (body, mem) final
      current paged first second pre t_paging t_write Hpre
      ltac:(apply MemComposition.memory_trigger_before_disabled)
      eq_refl Hsplit Hfragments Hpaged Hwrite) as (write_trace & Hfragment & _).
    exact (sail_translate_and_write_regular_error_is_trap handle _ _ _ _ _ _ _ _ Hfragment).
Qed.
