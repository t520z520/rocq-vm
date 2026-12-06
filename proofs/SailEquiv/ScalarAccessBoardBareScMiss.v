(** * A generated Bare SC.D reservation miss with checked RAM permissions *)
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

Theorem sail_board_bare_sc_vmem_miss_w8 board h s mem pa aq rl rs1 (data : word64)
    tinfo taddr tpolicy :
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
  reservation_matches cfg (hart_reservation h) pa = false ->
  Sail.is_aligned_vaddr va 8 = true ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr va) 8 = ST.returnM (8, 0) ->
  sail_run handle (Sail.default_access_info kind) (s, mem) ai (s, mem) tinfo ->
  sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) kind ai 8)
    (s, mem) (ST.Ext_DataAddr_OK va) (s, mem) taddr ->
  sail_run handle
    (Sail.phys_access_check kind ST.PBMT_PMA (pmp_sail_priv eff) (ST.Physaddr pa) 8 true)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) (s, mem) tpolicy ->
  exists trace, sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (Sail.zeros' 64) 8 data kind (aq && rl) rl true)
    (s, mem) (Values.Ok false) (s, mem) trace.
Proof.
  intros cs cfg eff kind ai handle va Hnoextra Hprofile Hbare Hgranule Hreservation
    Hmiss Halign Hsplit Hinfo Haddr Hpolicy.
  destruct (sail_scalar_translate_bare board cs eff pa kind s mem Hprofile Hbare
    ltac:(unfold kind; reflexivity)) as [ttranslate Htranslate].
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
  rewrite Hbare in Hpaging.
  set (priv_reg := ST.R_Privilege ST.cur_privilege).
  set (priv := ST.register_lookup priv_reg s).
  assert (Hpriv : exists tpriv, sail_run handle (ST.Defs.read_reg priv_reg)
    (s, mem) priv (s, mem) tpriv).
  { unfold priv, handle. eexists. eapply SailRunNext; [reflexivity | constructor]. }
  destruct Hpriv as [tpriv Hpriv].
  destruct (sail_vmem_write_addr_aligned_sc handle Hnoextra va W8 ai aq rl data
    (s, mem) (s, mem) priv false 8 0 tpriv tpaging _ Hpriv
    ltac:(unfold Sail.match_memory_trigger_before; rewrite sail_sdtrig_disabled; reflexivity)
    Halign Hsplit Hpaging Hwrite) as (twrite & Hwrite_addr & _).
  exists (tinfo ++ taddr ++ twrite)%list.
  exact (sail_vmem_write_sc_success handle Hnoextra (ST.Regidx rs1) (Sail.zeros' 64)
    W8 aq rl va ai data (s, mem) (s, mem) (s, mem) false tinfo taddr twrite
    Hinfo Haddr Hwrite_addr).
Qed.

Theorem sail_board_sc_exec_w8 board h s mem mem_final aq rl rs1 rs2 rd success tvmem :
  let handle := sail_scalar_physical_effects board in
  let result := sail_sc_result_value success in
  R_hart h s ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (Sail.zeros' 64) 8 (read_xreg h rs2)
      (ST.StoreConditional (aq, rl, ST.Data)) (aq && rl) rl true)
    (s, mem) (Values.Ok success) (s, mem_final) tvmem ->
  exists trace,
    sail_run handle
      (Sail.execute_STORECON aq rl (ST.Regidx rs2) (ST.Regidx rs1) 8 (ST.Regidx rd))
      (s, mem) Sail.RETIRE_SUCCESS
      (sail_xwrite (scalar_sail_set_reservation s None) rd result, mem_final) trace /\
    R_hart (write_xreg (set_reservation h None) rd result)
      (sail_xwrite (scalar_sail_set_reservation s None) rd result).
Proof.
  intros handle result Hrelated Hvmem.
  destruct (sail_rX_bits_runs reject_effects s rs2) as [tread Hread].
  pose proof (R_hart_xregs h s Hrelated rs2) as Hsrc.
  rewrite <- Hsrc in Hread.
  destruct (sail_wX_bits_runs reject_effects s rd result) as [twrite Hwrite].
  set (written := sail_xwrite s rd result).
  assert (Hclear : exists tr, sail_run (with_registers reject_effects)
    (Sail.cancel_reservation tt) written tt (scalar_sail_set_reservation written None) tr).
  { unfold Sail.cancel_reservation, scalar_sail_set_reservation.
    eexists. econstructor; [reflexivity | constructor]. }
  destruct Hclear as [tclear Hclear].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hread) as Hread'.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem_final _ _ _ _ _ _ Hwrite) as Hwrite'.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem_final _ _ _ _ _ _ Hclear) as Hclear'.
  destruct (sail_execute_storecon_w8_from_vmem handle aq rl rs1 rs2 rd (read_xreg h rs2)
    (s, mem) (s, mem_final) (written, mem_final)
    (scalar_sail_set_reservation written None, mem_final) success tread tvmem twrite tclear Hread' Hvmem Hwrite' Hclear') as [trace Hrun].
  assert (Hcommute : scalar_sail_set_reservation written None =
      sail_xwrite (scalar_sail_set_reservation s None) rd result).
  { unfold written, scalar_sail_set_reservation, sail_reservation_addr_reg, sail_xwrite.
    destruct (sail_xreg rd); [destruct s |]; reflexivity. }
  rewrite Hcommute in Hrun.
  exists trace. split; [exact Hrun |].
  apply R_hart_write_xreg. now apply scalar_R_hart_set_reservation.
Qed.

Theorem sail_board_sc_miss_exec_w8 board h s mem aq rl rs1 rs2 rd tvmem :
  let handle := sail_scalar_physical_effects board in
  let result := sail_sc_result_value false in
  R_hart h s ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (Sail.zeros' 64) 8 (read_xreg h rs2)
      (ST.StoreConditional (aq, rl, ST.Data)) (aq && rl) rl true)
    (s, mem) (Values.Ok false) (s, mem) tvmem ->
  exists trace,
    sail_run handle
      (Sail.execute_STORECON aq rl (ST.Regidx rs2) (ST.Regidx rs1) 8 (ST.Regidx rd))
      (s, mem) Sail.RETIRE_SUCCESS
      (sail_xwrite (scalar_sail_set_reservation s None) rd result, mem) trace /\
    R_hart (write_xreg (set_reservation h None) rd result)
      (sail_xwrite (scalar_sail_set_reservation s None) rd result).
Proof.
  exact (sail_board_sc_exec_w8 board h s mem mem aq rl rs1 rs2 rd false tvmem).
Qed.
