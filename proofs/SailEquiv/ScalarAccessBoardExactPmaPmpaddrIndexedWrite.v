(** * Exact board clocked retirement of indexed PMP address writes *)
From Stdlib Require Import List ZArith Lia Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv IrqEquivUpdateFull
  SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessBoardClockSchedule
  ScalarAccessBoardControls ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaPmpCsrRound
  ScalarAccessPmaRangeComposition ScalarAccessMachineStatusWriteHart MisaPreservation
  PmpEquivTor ScalarAccessPmpaddrWriteExact ScalarAccessPmpaddrWriteRelation ScalarAccessPmpaddrIndexedCsr
  ScalarAccessPmpaddrIndexedWriteBody.

Import ListNotations.
Open Scope Z_scope.


Theorem scalar_exact_board_pmpaddr_indexed_csrrw_from_matched_fetch `{FloatOps}
    sys h s step_no index (Hindex : (index < 16)%nat) (operand rd : reg_id) (immediate : bool) tlb' ic txns fetched tf cs' :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let raw := scalar_pmpaddr_indexed_csrrw_word index operand rd immediate in
  let source_insn := scalar_pmpaddr_indexed_csrrw_source_insn index operand rd immediate in
  let sail_insn := scalar_pmpaddr_indexed_csrrw_sail_insn index operand rd immediate in
  let cs := hart_csr h in
  let value := scalar_status_operand h immediate operand in
  let old := scalar_pmpaddr_indexed_csrrw_old index Hindex h rd in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_write := write_xreg (set_csr h_read cs') rd old in
  let retired := retire_to h_write (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  (index = 15%nat -> Sail.pmpTORLocked (sail_pmpcfg s 16) = false) ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  hart_priv h = PrivM ->
  csr_write cs PrivM (scalar_pmpaddr_indexed_csr index) value = Some cs' ->
  scalar_exact_board_fetch_match h sampled rom ram txns
    (FetchOk 4 raw (Some source_insn) tlb' ic) (ST.F_Base raw) tlb' fetched tf ->
  Forall scalar_ram_load_store_success txns ->
  sail_run (with_registers reject_effects) (Sail.ext_decode raw) fetched sail_insn fetched [] ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram s_irq sampled handle mem bus raw source_insn sail_insn
    cs value old h_read h_write retired h_final sys_final
    Hboundary Htail Hwait Hnone Hmachine Hwrite Hmatch Hsafe Hdecode.
  destruct (scalar_pmpaddr_indexed_csr_write_frame _ _ _ _ Hindex Hwrite) as (_ & Hcount & Hsw & Hstce).
  set (update := fun initial => scalar_sail_pmpaddr_write_state initial (Z.of_nat index) value).
  apply (scalar_exact_board_pmp_csr_from_matched_fetch sys h s step_no rd old raw source_insn
    sail_insn tlb' ic txns fetched tf cs' update Hboundary Hwait Hnone Hcount Hsw Hstce);
    try assumption.
  - intros r initial Haddr _. unfold update. now apply scalar_sail_pmpaddr_write_lookup_other.
  - intro Hfetch.
    pose proof (scalar_pmpaddr_indexed_csrrw_source_retires cfg irqs mtime h txns raw tlb' ic
      index Hindex operand rd immediate cs' Hmachine Hwait Hnone Hwrite Hfetch) as Hsource.
    assert (Hretire : retire_csr_to cs (scalar_pmpaddr_indexed_csr index) true
      h_write (bv_add_Z (hart_pc h) 4) = retired).
    { unfold retired, retire_csr_to, retire_to, bump_counters.
      assert (Hcsr : hart_csr h_write = cs').
      { unfold h_write. rewrite MisaPreservation.write_xreg_preserves_csr. reflexivity. }
      rewrite Hcsr, Hcount.
      do 16 (destruct index as [|index]; [reflexivity|]). lia. }
    change (hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
      (retire_csr_to cs (scalar_pmpaddr_indexed_csr index) true
        h_write (bv_add_Z (hart_pc h) 4))) in Hsource.
    rewrite Hretire in Hsource. exact Hsource.
  - intros initial Hcfg Hrelated body.
    assert (Hguard : index = 15%nat -> Sail.pmpTORLocked (sail_pmpcfg initial 16) = false).
    { unfold sail_pmpcfg. rewrite Hcfg. exact Htail. }
    exact (scalar_sail_pmpaddr_indexed_csrrw_hart_body board mem h_read initial
      index Hindex operand rd immediate cs' Hrelated Hmachine Hguard Hwrite).
Qed.
