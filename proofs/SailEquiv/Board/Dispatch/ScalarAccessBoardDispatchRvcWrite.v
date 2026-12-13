(** * Clocked integer writeback for a compressed instruction and its generated expansion *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv LrScEquiv WfiBoundary
  ClockBridge JumpAlignment DecodedBaseALU RvcDecode RvcAddiComposition RvcEquiv_AluMacro
  ExecEquiv_Upper SailIrqUpdate IrqEquivTimerProfile
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessActiveRvc ScalarAccessBoardMisaProfile
  ScalarAccessBoardClockMisaProfile ScalarAccessBoardClockSchedule ScalarAccessBoardReservationProfile
  ScalarAccessBoardClockedIntWrite ScalarAccessBoardFetchReplay.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_dispatch_rvc_write `{FloatOps}
    sys h s step_no txns half tlb ic insn body rd :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  rvc_alu_encoding half insn body rd ->
  scalar_board_fetch_replay sys h txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
    (ST.F_RVC half) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board cfg irqs mtime mem Hprofile Hwait Hnone [_ Hdecode Hsail_decode Hlower] [Htrace [_ Hreplay]].
  pose proof (scalar_board_reachable_profile_misa sys h s (proj1 Hprofile)) as Hmisa.
  assert (Hfetch := Hreplay).
  rewrite Hdecode in Hfetch.
  destruct (scalar_sail_board_clocked_int_write_from_fetch 0x80000000 sys h s step_no 2 (zext32 half)
    (vm_rvc_body body rd) (sail_rvc_body body rd) (ST.F_RVC half) rd (rvc_body_value body h)
    tlb ic txns Hprofile Hwait Hnone
    ltac:(intros sampled Hhart Hcache Hcontrols _;
      destruct (Hfetch sampled Hhart Hcache Hcontrols)
        as (Hsource & Hbus & fetched & tf & Hgenerated & _ & Htlb & Hframe);
      split; [exact Hsource|]; split; [exact Hbus|];
      exists fetched, tf; exact (conj Hgenerated (conj Htlb Hframe)))
    ltac:(intros sampled fetched result td tf te _ Hmisa_fetched Hlanding Hdispatch Hgenerated Hexec;
      assert (HC : sail_misa_c_enabled fetched)
        by (change (Sail._get_Misa_C (ST.register_lookup sail_r_misa fetched) = Z_to_bv 1 1);
          rewrite Hmisa_fetched, Hmisa; apply bv_eq; reflexivity);
      assert (Hreenter : sail_run (sail_scalar_physical_effects board)
        (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
        (sampled, mem) false (sampled, mem) [])
        by (rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any; constructor);
      destruct (sail_scalar_run_hart_active_rvc_redirect board mem sampled fetched step_no half insn
        (sail_rvc_body body rd) Sail.RETIRE_SUCCESS result false td [] tf te
        HC (Hsail_decode fetched HC) Hlower Hdispatch Hreenter Hgenerated Hlanding Hexec)
        as (tr & Hrun);
      eexists _, tr; exact Hrun)
    (fun sd Hb => execute_rvc_body reject_effects body h sd rd (R_hart_xregs _ _ Hb))
    ltac:(intro Hf; destruct body as [c|imm];
      [eapply StepUsing_IntALU; [exact Hwait|exact Hnone|exact Hf|];
       destruct c; cbn [vm_rvc_body vm_base_alu rvc_body_value base_alu_value];
       [left|right; left|right; right; right; left|left|right; right; left|right; right; left];
       do 3 eexists; now split
      |exact (StepUsing_UpperImm _ _ _ cfg irqs mtime h txns 2 (zext32 half) tlb ic rd
          (upper_imm imm) false Hwait Hnone Hf)]) Htrace)
    as (s' & trace & _ & _ & _ & Hround & [_ Hreservation] & Hsaved).
  eexists _, _, s'. exact (conj Hround (conj Hsaved Hreservation)).
Qed.

Lemma scalar_rvc_c_addi_encoding half imm rd :
  rvc_ci_fields half imm rd ->
  ST.Regidx rd <> ST.Regidx rvc_x0 ->
  rvc_alu_encoding half (ST.C_ADDI (imm, ST.Regidx rd))
    (RvcBaseALU (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd)) rd.
Proof.
  intros Hfields Hnonzero. constructor.
  - unfold is_compressed. now rewrite (rvc_ci_low2 _ _ _ Hfields).
  - cbn [vm_rvc_body vm_base_alu]. rewrite <- sext64_sign_extend12.
    now apply vm_decode_c_ci.
  - intros fetched HC. now apply sail_decode_c_addi_runs.
  - apply sail_execute_c_addi.
Qed.
