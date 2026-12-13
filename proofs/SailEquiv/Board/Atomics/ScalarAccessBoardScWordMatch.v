(** * Generated Bare SC.W after a matching reservation *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import Ast CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv HartStateEquiv
  XRegBridge LrScEquiv SailPhysicalBus SailScalarPhysicalBus ScalarAccessPaging
  ScalarAccessBareTranslation ScalarAccessBoardScWrite ScalarAccessBoardScVmemWrite
  ScalarAccessBoardScVmemExec ScalarAccessBoardLrReservationState
  ScalarAccessPmaRangeComposition SailPostlude ScalarAccessLoadState.

Open Scope Z_scope.

Theorem sail_board_bare_sc_vmem_match_w4 board h s mem mem_final pa aq rl rs1
    (data : word32) tinfo taddr tea twrite_value :
  let cs := hart_csr h in
  let cfg := board_to_platform_cfg board 0 in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let handle := sail_scalar_physical_effects board in
  let va := ST.Virtaddr pa in
  (forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None) ->
  scalar_paging_registers cs eff s ->
  translation_active cs eff = false ->
  cfg_rsrv_exp cfg = 3%N ->
  R_sail_reservation (hart_reservation h) s ->
  reservation_matches cfg (hart_reservation h) pa = true ->
  Sail.is_aligned_vaddr va 4 = true ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr va) 4 = ST.returnM (4, 0) ->
  sail_run handle (Sail.default_access_info kind) (s, mem) ai (s, mem) tinfo ->
  sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) kind ai 4)
    (s, mem) (ST.Ext_DataAddr_OK va) (s, mem) taddr ->
  sail_run handle
    (Sail.mem_write_ea (ST.Physaddr pa) 4 (pmp_sail_priv eff) kind ST.PBMT_PMA
      (aq && rl) rl true)
    (s, mem) (Values.Ok tt) (s, mem) tea ->
  sail_run handle
    (Sail.mem_write_value (ST.Physaddr pa) 4 data (pmp_sail_priv eff) kind ST.PBMT_PMA
      (aq && rl) rl true)
    (s, mem) (Values.Ok true) (s, mem_final) twrite_value ->
  exists trace, sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (Sail.zeros' 64) 4 data kind (aq && rl) rl true)
    (s, mem) (Values.Ok true) (s, mem_final) trace.
Proof.
  intros cs cfg eff kind ai handle va Hnoextra Hprofile Hbare Hgranule Hreservation
    Hmatched Halign Hsplit Hinfo Haddr Hannounce Hcommit.
  destruct (sail_scalar_translate_bare board cs eff pa kind s mem Hprofile Hbare
    ltac:(unfold kind; reflexivity)) as [ttranslate Htranslate].
  destruct (scalar_sail_board_sc_match_reservation board s mem
    (hart_reservation h) pa Hgranule Hreservation) as [tmatch Hmatch].
  change (sail_run handle (Sail.match_reservation pa) (s, mem)
    (reservation_matches cfg (hart_reservation h) pa) (s, mem) tmatch) in Hmatch.
  rewrite Hmatched in Hmatch.
  pose proof (sail_sc_translate_and_write_match handle va (ST.Physaddr pa)
     ST.PBMT_PMA W4 aq rl ai data (s, mem) (s, mem) (s, mem) (s, mem_final)
     true ttranslate tmatch tea twrite_value Htranslate Hmatch Hannounce Hcommit) as Hwrite.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile)
    as [tpaging Hpaging].
  rewrite Hbare in Hpaging.
  set (priv_reg := ST.R_Privilege ST.cur_privilege).
  set (priv := ST.register_lookup priv_reg s).
  assert (Hpriv : exists tpriv, sail_run handle (ST.Defs.read_reg priv_reg)
    (s, mem) priv (s, mem) tpriv).
  { unfold priv, handle. eexists. eapply SailRunNext; [reflexivity | constructor]. }
  destruct Hpriv as [tpriv Hpriv].
  destruct (sail_vmem_write_addr_aligned_sc handle Hnoextra va W4 ai aq rl data
    (s, mem) (s, mem_final) priv false 4 0 tpriv tpaging _ Hpriv
    ltac:(unfold Sail.match_memory_trigger_before; rewrite sail_sdtrig_disabled; reflexivity)
    Halign Hsplit Hpaging Hwrite) as (twrite & Hwrite_addr & _).
  exists (tinfo ++ taddr ++ twrite)%list.
  exact (sail_vmem_write_sc_success handle Hnoextra (ST.Regidx rs1) (Sail.zeros' 64)
    W4 aq rl va ai data (s, mem) (s, mem) (s, mem_final) true tinfo taddr twrite
    Hinfo Haddr Hwrite_addr).
Qed.
