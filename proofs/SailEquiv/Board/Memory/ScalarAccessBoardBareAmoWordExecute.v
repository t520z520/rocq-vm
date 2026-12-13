(** * Generated Bare AMO.W body and architectural writeback *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart IntArith PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv MachineRegisterEquiv
  ScalarAccessLoadState XRegBridge IrqEquivTimerProfile ScalarAccessPaging
  ScalarAccessPointerMask ScalarAccessPmaRangeComposition ScalarAccessBoardAtomicGeometry
  Sv39EquivPmpScan ScalarAccessBootPma AmoEquivRam ScalarAccessBoardAmoSetup
  ScalarAccessBoardAmoWordRamPolicy ScalarAccessBoardAmoRamWordExecute AmoEquiv_Op.

Open Scope Z_scope.

(** The only architectural register effect of the successful body is
    writing the loaded word to rd after sign-extension. The RAM result is the source AMO
    operation on that same word and the original rs2 value. *)
Theorem scalar_sail_execute_board_bare_amo_w ram_size h s rom ram op aq rl rs1 rs2 rd :
  let board := sail_rva20s64_board_config ram_size in
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccAMO in
  let addr := read_xreg h rs1 in
  let old := sail_amo_old_word ram addr W4 in
  let ret := vm_amo_return AW4 old in
  let body := sail_xwrite s rd ret in
  let new := eval_amo AW4 op old (read_xreg h rs2) in
  let final_ram := mem_write_bytes ram addr (word_to_le_bytes W4 new) in
  R_hart h s ->
  0 < ram_size <= 0x80000000 ->
  range_contains (vb_ram_base board) (vb_ram_size board) addr W4 = true ->
  is_aligned addr W4 = true ->
  Sail._get_Mstatus_MPV (csr_mstatus cs) = Z_to_bv 1 0 ->
  (bv_bit (csr_mstatus cs) mstatus_MPRV_bit = true ->
    exists p, priv_of_bv (bv_extract 11 2 (csr_mstatus cs)) = Some p) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  scalar_paging_registers cs eff s ->
  translation_active cs eff = false ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff addr W4 AccAMO = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists trace,
    sail_run handle
      (Sail.execute_AMO (sail_amoop_of_vm op) aq rl
        (ST.Regidx rs2) (ST.Regidx rs1) 4 (ST.Regidx rd))
      (s, mkSailPhysicalMemory rom ram) Sail.RETIRE_SUCCESS
      (body, mkSailPhysicalMemory rom final_ram) trace /\
    R_hart (write_xreg h rd ret) body.
Proof.
  intros board handle cs priv eff addr old ret body new final_ram Hrel Hsize Hrange
    Halign Hmpv Hmpp HS Hpmm Hprofile Hbare Hlegal Hallow Htable Hhtif.
  pose (sop := sail_amoop_of_vm op).
  pose (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  pose (mem := mkSailPhysicalMemory rom ram).
  pose (mem_final := mkSailPhysicalMemory rom final_ram).
  assert (Hx : R_xregs h s) by exact (rh_xregs h s Hrel).
  assert (Hcur : ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = pmp_sail_priv priv)
    by exact (rh_privilege h s Hrel).
  pose proof (R_mc_mstatus cs s (rh_machine_csrs h s Hrel)) as Hstatus.
  (* The generated ext_data_get_addr ignores its width, so this run also
     supplies the word-sized address calculation. *)
  destruct (sail_board_bare_amo_d_setup board h s mem sop aq rl rs1 Hx Hstatus Hcur
    Hmpv Hmpp HS Hpmm Hprofile Hbare)
    as (ti & ta & tp & ttranslate & Hinfo & Haddr & Hpriv & Htranslate).
  destruct (sail_board_amo_w_checks_from_profile ram_size cs s rom ram addr eff sop aq rl
    Hsize Hrange Halign (rh_pmp h s Hrel) Hlegal Hallow Htable Hhtif)
    as (tpma & tpmp & twritable & treadable & Haligned & Hsplit & Hpma & Hpmp & Hwrite & Hread).
  destruct (sail_aligned_atomic_virtual_geometry addr AW4 Halign) as [Hv _].
  destruct (sail_rX_bits_runs reject_effects s rs2) as [tsrc Hsrc].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsrc) as Hsrc_board.
  rewrite <- (Hx rs2) in Hsrc_board.
  destruct (sail_wX_bits_runs reject_effects s rd ret) as [trd Hrd].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem_final _ _ _ _ _ _ Hrd) as Hrd_board.
  assert (Hpost : exists trace, sail_run handle
      (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
      (body, mem_final) (pmp_sail_priv priv) (body, mem_final) trace).
  { eexists. eapply SailRunNext with (v := pmp_sail_priv priv) (s1 := (body, mem_final)).
    - change (Some (ST.register_lookup (ST.R_Privilege ST.cur_privilege) body, (body, mem_final)) =
        Some (pmp_sail_priv priv, (body, mem_final))).
      unfold body. rewrite sail_xwrite_lookup_other_bucket by (intros; discriminate).
      now rewrite Hcur.
    - constructor. }
  destruct Hpost as [tpost Hpost].
  destruct (scalar_sail_execute_board_amo_w_from_runs board op aq rl rs1 rs2 rd ai
    (ST.Virtaddr addr) addr ST.PBMT_PMA (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)
    (pmp_sail_priv priv) (pmp_sail_priv priv) (read_xreg h rs2)
    s s s s body mem mem ti ta tp ttranslate tsrc trd tpost tpma tpmp twritable treadable
    Hv Haligned Hrange Hinfo Haddr Hpriv Htranslate Hpma Hsplit Hpmp Hwrite Hread
    Hsrc_board Hrd_board Hpost) as (tea & tread & twrite & Hrun).
  eexists. split; [exact Hrun |].
  now apply R_hart_write_xreg.
Qed.
