(** * Generated paged SC.D after a matching reservation *)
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

Theorem sail_board_paged_sc_vmem_match_w8 board h s mem mem_final (va_bits pa : paddr) aq rl rs1
    (data : word64) tinfo taddr ttranslate tea twrite_value :
  let cs := hart_csr h in
  let cfg := board_to_platform_cfg board 0 in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let handle := sail_scalar_physical_effects board in
  let va := ST.Virtaddr va_bits in
  (forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None) ->
  scalar_paging_registers cs eff s ->
  translation_active cs eff = true ->
  cfg_rsrv_exp cfg = 3%N ->
  R_sail_reservation (hart_reservation h) s ->
  reservation_matches cfg (hart_reservation h) pa = true ->
  Sail.is_aligned_vaddr va 8 = true ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr va) 8 = ST.returnM (8, 0) ->
  sail_run handle (Sail.translateAddr va kind (ST.AccessInfo_eff_privilege ai))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s, mem) ttranslate ->
  sail_run handle (Sail.default_access_info kind) (s, mem) ai (s, mem) tinfo ->
  sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) kind ai 8)
    (s, mem) (ST.Ext_DataAddr_OK va) (s, mem) taddr ->
  sail_run handle
    (Sail.mem_write_ea (ST.Physaddr pa) 8 (pmp_sail_priv eff) kind ST.PBMT_PMA
      (aq && rl) rl true)
    (s, mem) (Values.Ok tt) (s, mem) tea ->
  sail_run handle
    (Sail.mem_write_value (ST.Physaddr pa) 8 data (pmp_sail_priv eff) kind ST.PBMT_PMA
      (aq && rl) rl true)
    (s, mem) (Values.Ok true) (s, mem_final) twrite_value ->
  exists trace, sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (Sail.zeros' 64) 8 data kind (aq && rl) rl true)
    (s, mem) (Values.Ok true) (s, mem_final) trace.
Proof.
  intros cs cfg eff kind ai handle va Hnoextra Hprofile Hpaged Hgranule Hreservation
    Hmatched Halign Hsplit Htranslate Hinfo Haddr Hannounce Hcommit.
  destruct (scalar_sail_board_sc_match_reservation board s mem
    (hart_reservation h) pa Hgranule Hreservation) as [tmatch Hmatch].
  change (sail_run handle (Sail.match_reservation pa) (s, mem)
    (reservation_matches cfg (hart_reservation h) pa) (s, mem) tmatch) in Hmatch.
  rewrite Hmatched in Hmatch.
  pose proof (sail_sc_translate_and_write_match handle va (ST.Physaddr pa)
     ST.PBMT_PMA W8 aq rl ai data (s, mem) (s, mem) (s, mem) (s, mem_final)
     true ttranslate tmatch tea twrite_value Htranslate Hmatch Hannounce Hcommit) as Hwrite.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile)
    as [tpaging Hpaging].
  rewrite Hpaged in Hpaging.
  set (priv_reg := ST.R_Privilege ST.cur_privilege).
  set (priv := ST.register_lookup priv_reg s).
  assert (Hpriv : exists tpriv, sail_run handle (ST.Defs.read_reg priv_reg)
    (s, mem) priv (s, mem) tpriv).
  { unfold priv, handle. eexists. eapply SailRunNext; [reflexivity | constructor]. }
  destruct Hpriv as [tpriv Hpriv].
  destruct (sail_vmem_write_addr_aligned_sc handle Hnoextra va W8 ai aq rl data
    (s, mem) (s, mem_final) priv true 8 0 tpriv tpaging _ Hpriv
    ltac:(unfold Sail.match_memory_trigger_before; rewrite sail_sdtrig_disabled; reflexivity)
    Halign Hsplit Hpaging Hwrite) as (twrite & Hwrite_addr & _).
  exists (tinfo ++ taddr ++ twrite)%list.
  exact (sail_vmem_write_sc_success handle Hnoextra (ST.Regidx rs1) (Sail.zeros' 64)
    W8 aq rl va ai data (s, mem) (s, mem) (s, mem_final) true tinfo taddr twrite
    Hinfo Haddr Hwrite_addr).
Qed.

(** The cached translation is also used on a reservation miss: permissions
    are checked, but no address announcement or RAM write takes place. *)
Theorem sail_board_paged_sc_vmem_miss_w8 board h s mem (va_bits pa : paddr) aq rl rs1
    (data : word64) tinfo taddr ttranslate tpolicy :
  let cs := hart_csr h in
  let cfg := board_to_platform_cfg board 0 in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let handle := sail_scalar_physical_effects board in
  let va := ST.Virtaddr va_bits in
  (forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None) ->
  scalar_paging_registers cs eff s ->
  translation_active cs eff = true ->
  cfg_rsrv_exp cfg = 3%N ->
  R_sail_reservation (hart_reservation h) s ->
  reservation_matches cfg (hart_reservation h) pa = false ->
  Sail.is_aligned_vaddr va 8 = true ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr va) 8 = ST.returnM (8, 0) ->
  sail_run handle (Sail.translateAddr va kind (ST.AccessInfo_eff_privilege ai))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s, mem) ttranslate ->
  sail_run handle (Sail.default_access_info kind) (s, mem) ai (s, mem) tinfo ->
  sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) kind ai 8)
    (s, mem) (ST.Ext_DataAddr_OK va) (s, mem) taddr ->
  sail_run handle
    (Sail.phys_access_check kind ST.PBMT_PMA (pmp_sail_priv eff) (ST.Physaddr pa) 8 true)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0))
    (s, mem) tpolicy ->
  exists trace, sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (Sail.zeros' 64) 8 data kind (aq && rl) rl true)
    (s, mem) (Values.Ok false) (s, mem) trace.
Proof.
  intros cs cfg eff kind ai handle va Hnoextra Hprofile Hpaged Hgranule Hreservation
    Hmiss Halign Hsplit Htranslate Hinfo Haddr Hpolicy.
  destruct (scalar_sail_board_sc_match_reservation board s mem
    (hart_reservation h) pa Hgranule Hreservation) as [tmatch Hmatch].
  change (sail_run handle (Sail.match_reservation pa) (s, mem)
    (reservation_matches cfg (hart_reservation h) pa) (s, mem) tmatch) in Hmatch.
  rewrite Hmiss in Hmatch.
  pose proof (sail_sc_translate_and_write_miss handle va (ST.Physaddr pa)
    ST.PBMT_PMA W8 aq rl ai data (s, mem) (s, mem) _ ttranslate tmatch tpolicy
    Htranslate Hmatch Hpolicy) as Hwrite.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile)
    as [tpaging Hpaging].
  rewrite Hpaged in Hpaging.
  set (priv_reg := ST.R_Privilege ST.cur_privilege).
  set (priv := ST.register_lookup priv_reg s).
  assert (Hpriv : exists tpriv, sail_run handle (ST.Defs.read_reg priv_reg)
    (s, mem) priv (s, mem) tpriv).
  { unfold priv, handle. eexists. eapply SailRunNext; [reflexivity | constructor]. }
  destruct Hpriv as [tpriv Hpriv].
  destruct (sail_vmem_write_addr_aligned_sc handle Hnoextra va W8 ai aq rl data
    (s, mem) (s, mem) priv true 8 0 tpriv tpaging _ Hpriv
    ltac:(unfold Sail.match_memory_trigger_before; rewrite sail_sdtrig_disabled; reflexivity)
    Halign Hsplit Hpaging Hwrite) as (twrite & Hwrite_addr & _).
  exists (tinfo ++ taddr ++ twrite)%list.
  exact (sail_vmem_write_sc_success handle Hnoextra (ST.Regidx rs1) (Sail.zeros' 64)
    W8 aq rl va ai data (s, mem) (s, mem) (s, mem) false tinfo taddr twrite
    Hinfo Haddr Hwrite_addr).
Qed.
