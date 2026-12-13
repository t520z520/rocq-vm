(** * An SC.W reservation-query counterexample for the architectural relation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Ast CSR FloatOps Hart PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv LrScEquiv SailPostlude XRegBridge PmpEquiv SailScalarPhysicalBus
  ScalarAccessBoardLrReservationState ScalarAccessPaging ScalarAccessBareTranslation
  ScalarAccessBoardScWrite ScalarAccessBoardScVmemWrite ScalarAccessBoardScVmemExec
  ScalarAccessBoardBareScMiss ScalarAccessBoardScWordMiss ScalarAccessPmaRangeComposition.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_reservation_irrelevant_R_hart h s reservation :
  R_hart (set_reservation h reservation) s -> R_hart h s.
Proof.
  destruct h.
  destruct 1 as [Hp Hx Hpriv Hmc Hsc Hex Hcnt Hci Hfp Hfc Hpmp Hw Hb].
  constructor; try assumption. destruct Hb; constructor; assumption.
Qed.

(** The architectural relation does not constrain Sail's reservation register.
    Replacing only that register preserves [R_hart], even though the source
    reservation query at its own reserved address is true and Sail's actual
    generated matcher returns false. *)
Theorem scalar_arch_relation_allows_scw_reservation_disagreement cfg h s pa :
  R_hart h s ->
  hart_reservation h = Some pa ->
  cfg_rsrv_exp cfg = 3%N ->
  exists altered trace,
    R_hart h altered /\
    reservation_matches cfg (hart_reservation h) pa = true /\
    sail_run (with_registers reject_effects) (Sail.match_reservation pa)
      altered false altered trace.
Proof.
  intros Hrelated Hsource_res Hgranule.
  set (altered := scalar_sail_set_reservation s None).
  assert (Hrelated_set : R_hart (set_reservation h None) altered).
  { unfold altered. now apply scalar_R_hart_set_reservation. }
  assert (Hrelated_altered : R_hart h altered).
  { unfold altered in *. now apply scalar_reservation_irrelevant_R_hart in Hrelated_set. }
  assert (Hnone : R_sail_reservation None altered).
  { unfold R_sail_reservation, altered, scalar_sail_set_reservation.
    rewrite register_lookup_set_same. reflexivity. }
  destruct (sail_match_reservation_runs cfg None altered pa Hgranule Hnone)
    as [trace Hrun].
  change (sail_run (with_registers reject_effects) (Sail.match_reservation pa)
    altered (reservation_matches cfg None pa) altered trace) in Hrun.
  rewrite reservation_matches_none in Hrun.
  exists altered, trace. split; [exact Hrelated_altered|].
  split; [|exact Hrun].
  rewrite Hsource_res. apply reservation_matches_self.
Qed.

(** A real source SC.W instruction takes the success rule when the source
    reservation is at the translated physical address. *)
Theorem scalar_source_scw_success_step `{FloatOps} cfg irqs mtime h fetch_bus data_bus
    len raw tlb1 ic aq rl rd rs1 rs2 pa tlb2 attrs
    (emit : HartOutcome -> HartEvent -> HartOutcome * HartEvent) :
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_using translate_addr_direct cfg h fetch_bus
    (FetchOk len raw (Some (I_SC AW4 aq rl rd rs1 rs2)) tlb1 ic) ->
  hart_sbuf h = [] ->
  is_aligned (read_xreg h rs1) W4 = true ->
  translate_addr_direct cfg (hart_csr h) tlb1 (hart_priv h) AccStore
    (read_xreg h rs1) data_bus (TransOk pa tlb2) ->
  pmp_check (csr_pmp (hart_csr h)) (effective_priv (hart_csr h) (hart_priv h) AccStore)
    pa W4 AccStore = true ->
  pma_check_access cfg pa W4 AccStore true false = Some attrs ->
  hart_reservation h = Some pa ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type emit cfg irqs mtime h
    (emit HRetired (HBus (fetch_bus ++ data_bus ++
      [(BusStore pa W4 (read_xreg h rs2), BusOk (Z_to_bv 64 0))])))
    (retire_to
      (write_xreg
        (set_reservation (set_icache (set_tlb h tlb2) ic) None)
        rd (Z_to_bv 64 0))
      (bv_add_Z (hart_pc h) len)).
Proof.
  intros Hwait Hpending Hfetch Hbuffer Halign Htranslate Hpmp Hpma Hreservation.
  assert (Hmatch : reservation_matches cfg (hart_reservation h) pa = true).
  { rewrite Hreservation. apply reservation_matches_self. }
  exact (@StepUsing_SC_Success _ translate_addr_direct (HartOutcome * HartEvent)%type emit
    cfg irqs mtime h fetch_bus data_bus len raw tlb1 ic AW4 aq rl rd rs1 rs2 pa tlb2 attrs
    (Z_to_bv 64 0) Hwait Hpending Hfetch Hbuffer Halign Htranslate Hpmp Hpma Hmatch).
Qed.

(** With the same architectural relation, the actual generated SC.W body can
    take the failed-reservation path after Sail's reservation register is
    cleared. The explicit setup/check runs are the normal Bare W4 inputs to
    that body; no source/Sail reservation relation is assumed. *)
Theorem scalar_arch_relation_allows_scw_actual_generated_miss board h s mem pa
    aq rl rs1 rs2 rd tinfo taddr tpolicy :
  let data := read_xreg h rs2 in
  let cfg := board_to_platform_cfg board 0 in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let altered := scalar_sail_set_reservation s None in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let handle := sail_scalar_physical_effects board in
  R_hart h s ->
  hart_reservation h = Some pa ->
  cfg_rsrv_exp cfg = 3%N ->
  scalar_paging_registers cs eff altered ->
  translation_active cs eff = false ->
  Sail.is_aligned_vaddr (ST.Virtaddr pa) 4 = true ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr (ST.Virtaddr pa)) 4 = ST.returnM (4, 0) ->
  sail_run handle (Sail.default_access_info kind) (altered, mem) ai (altered, mem) tinfo ->
  sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) kind ai 4)
    (altered, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr pa)) (altered, mem) taddr ->
  sail_run handle
    (Sail.phys_access_check kind ST.PBMT_PMA (pmp_sail_priv eff) (ST.Physaddr pa) 4 true)
    (altered, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0))
    (altered, mem) tpolicy ->
  exists tmatch tvmem texecute,
    sail_run handle (Sail.match_reservation pa) (altered, mem)
      false (altered, mem) tmatch /\
    sail_run handle
      (Sail.vmem_write (ST.Regidx rs1) (Sail.zeros' 64) 4 (bv_extract 0 32 data)
        kind (aq && rl) rl true)
      (altered, mem) (Values.Ok false) (altered, mem) tvmem /\
    sail_run handle
      (Sail.execute_STORECON aq rl (ST.Regidx rs2) (ST.Regidx rs1) 4 (ST.Regidx rd))
      (altered, mem) Sail.RETIRE_SUCCESS
      (sail_xwrite (scalar_sail_set_reservation altered None) rd
        (sail_sc_result_value false), mem) texecute /\
    R_hart h altered /\
    reservation_matches cfg (hart_reservation h) pa = true.
Proof.
  intros data cfg cs eff altered kind ai handle Hrelated Hsource_res Hgranule Hpaging Hbare
    Halign Hsplit Hinfo Haddr Hpolicy.
  assert (Hrelated_set : R_hart (set_reservation h None) altered).
  { unfold altered. now apply scalar_R_hart_set_reservation. }
  assert (Hrelated_altered : R_hart h altered).
  { unfold altered in *. now apply scalar_reservation_irrelevant_R_hart in Hrelated_set. }
  assert (Hnone : R_sail_reservation None altered).
  { unfold R_sail_reservation, altered, scalar_sail_set_reservation.
    rewrite register_lookup_set_same. reflexivity. }
  destruct (sail_scalar_translate_bare board cs eff pa kind altered mem Hpaging Hbare
      ltac:(unfold kind; reflexivity)) as [ttranslate Htranslate].
  destruct (scalar_sail_board_sc_match_reservation board altered mem None pa Hgranule Hnone)
    as [tmatch Hmatch].
  change (sail_run handle (Sail.match_reservation pa) (altered, mem)
    (reservation_matches cfg None pa) (altered, mem) tmatch) in Hmatch.
  rewrite reservation_matches_none in Hmatch.
  pose proof (sail_sc_translate_and_write_miss handle (ST.Virtaddr pa) (ST.Physaddr pa)
    ST.PBMT_PMA W4 aq rl ai (bv_extract 0 32 data) (altered, mem) (altered, mem)
    _ ttranslate tmatch tpolicy Htranslate Hmatch Hpolicy) as Hwrite.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff altered Hpaging)
    as [tpaging Hpaging_run].
  rewrite Hbare in Hpaging_run.
  set (priv_reg := ST.R_Privilege ST.cur_privilege).
  set (priv := ST.register_lookup priv_reg altered).
  assert (Hpriv : exists tr, sail_run handle (ST.Defs.read_reg priv_reg)
    (altered, mem) priv (altered, mem) tr).
  { unfold priv, handle. eexists. eapply SailRunNext; [reflexivity | constructor]. }
  destruct Hpriv as [tpriv Hpriv].
  destruct (sail_vmem_write_addr_aligned_sc handle
    ltac:(intros T e [regs memory]; reflexivity) (ST.Virtaddr pa) W4 ai aq rl
    (bv_extract 0 32 data) (altered, mem) (altered, mem) priv false 4 0 tpriv tpaging _ Hpriv
    ltac:(unfold Sail.match_memory_trigger_before; rewrite sail_sdtrig_disabled; reflexivity)
    Halign Hsplit Hpaging_run Hwrite) as (twrite & Hwrite_addr & _).
  pose proof (sail_vmem_write_sc_success handle
    ltac:(intros T e [regs memory]; reflexivity) (ST.Regidx rs1) (Sail.zeros' 64)
    W4 aq rl (ST.Virtaddr pa) ai (bv_extract 0 32 data)
    (altered, mem) (altered, mem) (altered, mem) false tinfo taddr twrite
    Hinfo Haddr Hwrite_addr) as Hvmem.
  set (tvmem := (tinfo ++ taddr ++ twrite)%list).
  destruct (sail_board_sc_exec_w4 board h altered mem mem aq rl rs1 rs2 rd false tvmem
    Hrelated_altered Hvmem) as (texecute & Hexecute & _).
  exists tmatch, tvmem, texecute. split; [exact Hmatch|].
  split; [exact Hvmem|]. split; [exact Hexecute|].
  split; [exact Hrelated_altered|].
  rewrite Hsource_res. apply reservation_matches_self.
Qed.
