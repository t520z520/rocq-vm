(** * Clocked retirement of the canonical C.NOP from matched fetch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SailIrqUpdate ClockBridge PCBridge LrScEquiv
  WfiBoundary JumpAlignment XRegBridge IrqEquivTimerProfile RvcComposition RvcDecode
  ScalarAccessPmaRangeComposition ScalarAccessBoardCNop ScalarAccessBoardMisaProfile
  ScalarAccessBoardClockMisaProfile ScalarAccessBoardClockSchedule ScalarAccessBoardReservationProfile
  ScalarAccessBoardClockedIntWrite ScalarAccessBoardFetchReplay.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_dispatch_c_nop `{FloatOps} sys h s step_no txns half tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let handle := sail_scalar_physical_effects board in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  half = scalar_board_c_nop_half ->
  scalar_board_fetch_replay sys h txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
    (ST.F_RVC half) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board cfg irqs mtime mem handle Hprofile Hwait Hnone -> [Htrace [_ Hreplay]].
  rewrite scalar_board_c_nop_decodes in Hreplay.
  pose proof (scalar_board_reachable_profile_misa sys h s (proj1 Hprofile)) as Hmisa.
  destruct (scalar_sail_board_clocked_int_write_from_fetch 0x80000000 sys h s step_no 2
    (zext32 scalar_board_c_nop_half) scalar_board_c_nop_vm_instr (ST.C_NOP scalar_board_c_nop_imm)
    (ST.F_RVC scalar_board_c_nop_half) rvc_x0 (Z_to_bv 64 0) tlb ic txns Hprofile Hwait Hnone
    ltac:(intros sampled Hhart Hcache Hcontrols _;
      destruct (Hreplay sampled Hhart Hcache Hcontrols)
        as (Hsource & Hbus & fetched & tf & Hgenerated & _ & Htlb & Hframe);
      split; [exact Hsource|]; split; [exact Hbus|];
      exists fetched, tf; exact (conj Hgenerated (conj Htlb Hframe)))
    ltac:(intros sampled fetched result td tf te _ Hmisa_fetched Hlanding Hdispatch Hgenerated Hexec;
      assert (HC : sail_misa_c_enabled fetched)
        by (change (Sail._get_Misa_C (ST.register_lookup sail_r_misa fetched) = Z_to_bv 1 1);
            rewrite Hmisa_fetched, Hmisa; apply bv_eq; reflexivity);
      assert (Hreenter : sail_run handle
        (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
        (sampled, mem) false (sampled, mem) [])
        by (rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any;
          exact (@SailRunRet _ handle bool false (sampled, mem)));
      destruct (scalar_board_run_hart_active_c_nop board mem sampled fetched step_no
        td [] tf HC Hdispatch Hreenter Hgenerated Hlanding) as [tr Hactive];
      set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2));
      destruct (sail_execute_c_nop_body reject_effects body scalar_board_c_nop_imm) as [tr' Hexec_regs];
      pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hexec_regs)
        as Hexec_body;
      destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hexec Hexec_body) as [_ [Hstate _]];
      inversion Hstate; subst; eexists _, tr; exact Hactive)
    ltac:(intros body _; rewrite scalar_board_c_nop_sail_write_is_identity;
      apply sail_execute_c_nop_body)
    ltac:(intro Hf; eapply StepUsing_IntALU; [exact Hwait|exact Hnone|exact Hf|];
      left; exists AluADD, rvc_x0, (Z_to_bv 64 0); split; [reflexivity|];
      unfold read_xreg, write_xreg; cbn; reflexivity) Htrace)
    as (final & trace & _ & _ & _ & Hround & [_ Hreservation] & Hsaved).
  eexists _, _, final. exact (conj Hround (conj Hsaved Hreservation)).
Qed.
