(** * Ordinary generated LOAD errors carry an architectural trap *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv ScalarAccessGeometry
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation ScalarAccessPointerMask
  ScalarAccessBoardExactPmaLoadErrorOrigin ScalarAccessBoardExactPmaSplitLoadErrorOrigin.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_load_virtual_error_is_trap
    h s rom ram rs (imm : mword 12) w outcome final trace :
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
  sail_run handle
    (Sail.vmem_read (ST.Regidx rs) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
      (ST.Load ST.Data) false false false)
    (s, mem) (Values.Err outcome) final trace ->
  exists privilege context pc, outcome = ST.Trap (privilege, context, pc).
Proof.
  intros board handle cs eff va mem Hhart Hpaging Hsatp Hstatus Hpmm Hrun.
  set (width := width_bytes_Z w).
  set (room := 4096 - bv_unsigned va mod 4096).
  assert (Hwidth : 1 <= width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)) as Hroom.
  destruct (translation_active cs eff && (room <? width))%bool eqn:Hsplit.
  - apply Bool.andb_true_iff in Hsplit as [Hactive Hcross].
    apply Z.ltb_lt in Hcross.
    assert (Hbounds : 0 < room < width) by (unfold room; lia).
    pose proof (sail_scalar_page_split va width Hwidth) as Hsplit_page.
    unfold scalar_first_page_bytes in Hsplit_page. fold room in Hsplit_page.
    rewrite Z.min_r in Hsplit_page by lia.
    exact (scalar_exact_board_split_load_error_is_trap h s rom ram rs imm w room
      outcome final trace Hhart Hpaging Hsatp Hstatus Hpmm Hactive Hbounds Hsplit_page Hrun).
  - assert (Hplan : scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)]).
    { change ((if translation_active cs eff && (room <? width) then
          [(va, Z.to_nat room); (bv_add_Z va room, width_bytes w - Z.to_nat room)%nat]
        else [(va, width_bytes w)]) = [(va, width_bytes w)]).
      now rewrite Hsplit. }
    exact (scalar_exact_board_single_fragment_load_error_is_trap h s rom ram rs imm w
      outcome final trace Hhart Hpaging Hsatp Hstatus Hpmm Hplan Hrun).
Qed.
