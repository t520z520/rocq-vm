(** * Classify failed split LOADs after related address setup *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv
  ScalarAccessPointerMask ScalarMstatusModePreservation
  ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessSourceGeometry MemComposition
  ScalarAccessVirtualReadSplitInversion ScalarAccessVirtualReadErrorInversion
  ScalarAccessReadErrorInversion ScalarAccessBoardExactPmaLoadSetupInversion.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_split_load_error_is_trap
    h s rom ram rs (imm : mword 12) w first outcome final trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  R_hart h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  translation_active cs eff = true ->
  0 < first < width_bytes_Z w ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr (ST.Virtaddr va)) (width_bytes_Z w) =
    ST.returnM (first, width_bytes_Z w - first) ->
  sail_run handle
    (Sail.vmem_read (ST.Regidx rs) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
      (ST.Load ST.Data) false false false)
    (s, mem) (Values.Err outcome) final trace ->
  exists privilege context pc, outcome = ST.Trap (privilege, context, pc).
Proof.
  intros board handle cs eff va mem Hhart Hpaging Hsatp Hstatus Hpmm Hactive Hbounds Hsplit Hrun.
  assert (Hno_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs ram']. reflexivity. }
  destruct (sail_vmem_read_error_inversion handle Hno_extra _ _ _ _ _ _ _ Hrun)
    as (ai & configured & t_info & Hinfo &
      [(address_error & t_addr & Haddr & _)
      | (actual_va & addressed & read_error & t_addr & t_read & Haddr & Hread & Houtcome & _)]).
  - destruct (sail_exact_board_load_setup_inversion 0x80000000 h s mem w rs imm
      ai (ST.Ext_DataAddr_Error address_error) configured final t_info t_addr
      Hhart Hpaging Hsatp Hstatus Hpmm Hinfo Haddr) as (_ & _ & Himpossible & _).
    discriminate Himpossible.
  - destruct (sail_exact_board_load_setup_inversion 0x80000000 h s mem w rs imm
      ai (ST.Ext_DataAddr_OK actual_va) configured addressed t_info t_addr
      Hhart Hpaging Hsatp Hstatus Hpmm Hinfo Haddr)
      as (Hai & _ & Haddress & Haddressed & t_paging & Hpaged).
    injection Haddress as Haddress. subst ai actual_va addressed.
    set (info := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}) in *.
    change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege info))
      (s, mem) (translation_active cs eff) (s, mem) t_paging) in Hpaged.
    rewrite Hactive in Hpaged.
    set (reg := ST.R_Privilege ST.cur_privilege).
    set (current := ST.register_lookup reg s).
    assert (Hpre : exists pre, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) pre).
    { eexists. econstructor; [reflexivity|constructor]. }
    destruct Hpre as [pre Hpre].
    destruct (sail_vmem_read_addr_two_fragments_inversion
      board (ST.Virtaddr va) w info first (Values.Err read_error) (s, mem) final
      current pre t_paging t_read Hbounds Hpre
      ltac:(apply MemComposition.memory_trigger_before_disabled)
      eq_refl Hsplit Hpaged ltac:(intros; apply MemComposition.memory_trigger_after_disabled) Hread)
      as [(pa_low & low_data & pa_high & high_data & mid & tlow & thigh & post_priv & tpost
        & Hlow_run & Hhigh_run & Hpost_run & Himpossible & Htrace)
        | [(fault & read_trace & Hfragment & Hresult)
          | (pa & low & intermediate & tlow & fault & read_trace & Hlow & Hfragment & Hresult)]];
      try discriminate Himpossible.
    all: injection Hresult as Hresult; subst read_error.
    all: destruct (scalar_translate_and_read_error_is_trap handle _ _ _ _ _ _ _ Hfragment)
      as (privilege & context & pc & ->).
    all: subst outcome; cbn [Sail.with_excinst_offset].
    all: lazymatch goal with
    | |- exists p c q, ST.Trap (?pv, ?ctx, ?addr) = ST.Trap (p, c, q) =>
        exists pv, ctx, addr; reflexivity
    end.
Qed.
