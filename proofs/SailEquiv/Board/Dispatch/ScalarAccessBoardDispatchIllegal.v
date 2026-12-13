(** * Clocked board dispatch of a decoded illegal encoding *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv MachineRegisterEquiv
  SailPostlude FenceEquiv ActiveOpImm RvcAddiComposition JumpAlignment ClockBridge LrScEquiv WfiBoundary
  ScalarAccessIllegalDispatch ScalarAccessBoardIllegalDecode ScalarAccessBoardFetchReplay
  ActualResetRHart ScalarAccessBoardInitialBare BoardCurrentPcAlignment BoardTrapVectorModes
  BoardMstatusGvaPreservation BoardMstatusSdPreservation ScalarMstatusModePreservation
  ScalarAccessBoardClockProfile ScalarAccessBoardClockMisaProfile ScalarAccessBoardMisaProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardReservationProfile ScalarAccessBoardBoundary
  ScalarAccessBoardFetchTotal ScalarAccessSourceBoardMacro.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_sail_illegal_decode fetch_result fetched : Prop :=
  match fetch_result with
  | ST.F_Base raw => exists trace, sail_run (with_registers reject_effects)
      (Sail.ext_decode raw) fetched (ST.ILLEGAL raw) fetched trace
  | ST.F_RVC half => exists trace, sail_run (with_registers reject_effects)
      (Sail.ext_decode_compressed half) fetched (ST.C_ILLEGAL half) fetched trace
  | _ => False
  end.

Theorem scalar_sail_board_dispatch_illegal_from_source `{FloatOps}
    initial_ram disk sectors sys h s step_no txns len raw decoded tlb ic result :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after) sys0 sys ->
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  scalar_board_fetch_replay sys h txns (FetchOk len raw decoded tlb ic) result tlb ->
  (forall fetched, R_hart (set_tlb h tlb) fetched -> scalar_sail_illegal_decode result fetched) ->
  (fetch_instr_direct (board_to_platform_cfg board 0) h txns (FetchOk len raw decoded tlb ic) ->
    let trapped := apply_trap (set_icache (set_tlb h tlb) ic) false
      (exception_code ExcIllegalInstr) (zext64 raw) in
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun result event => (result, event)) (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) h
      (HTrap false (exception_code ExcIllegalInstr) (zext64 raw), HBus txns) trapped) ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board sys0 Hreach [Hprofile Hreservation] Hwait Hnone [Htrace [Hshape Hfetch]] Hdecode Hsource.
  pose proof (proj1 (proj1 Hprofile)) as Hboundary.
  pose proof (scalar_boundary_hart0 _ _ _ Hboundary) as Hlookup.
  unfold sys0, scalar_board_reset_sys in Hreach.
  pose proof (reachable_board_current_pc_legal board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys 0%nat h eq_refl Hreach Hlookup) as Hepc.
  pose proof (reachable_system_mstatus_sd_synced board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hsd.
  pose proof (reachable_system_scalar_mstatus_mode_legal board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hmode.
  pose proof (reachable_board_hart_gva_clear board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hgva.
  destruct (reachable_system_trap_vector_modes_supported board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as [HM HS].
  destruct (scalar_board_reachable_profile_guards sys h s Hprofile)
    as (Hzero & _ & _ & _ & _ & _ & _ & _ & Hs & _).
  assert (HC : forall fetched, R_hart (set_tlb h tlb) fetched -> sail_misa_c_enabled fetched).
  { intros fetched Hrel. change (Sail._get_Misa_C (ST.register_lookup SailPostlude.sail_misa_reg fetched) = Z_to_bv 1 1).
    pose proof (scalar_board_reachable_profile_misa sys h s Hprofile) as Hmisa.
    change (ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa) in Hmisa.
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hrel)).
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _
      (scalar_boundary_hart_related _ _ _ Hboundary))) in Hmisa.
    change (csr_misa (hart_csr (set_tlb h tlb))) with (csr_misa (hart_csr h)).
    rewrite Hmisa. apply bv_eq. reflexivity. }
  assert (Hfetch_kind :
    (exists half, result = ST.F_RVC half /\ len = 2 /\ raw = zext32 half) \/
    (result = ST.F_Base raw /\ len = 4)).
  { inversion Hshape; subst; [left; eauto|now right]. }
  destruct (scalar_sail_board_illegal_macro_from_fetch 0x80000000 sys h s step_no txns len raw decoded tlb ic
    result Hboundary Hs Hwait Hnone Hfetch
    ltac:(intros sampled fetched tf td tr Hrel Hread Hirq Hreenter Hlanding;
      destruct Hfetch_kind as [(half & -> & -> & ->)|[-> ->]];
      [destruct (sail_scalar_active_compressed_illegal board _ sampled fetched step_no half
        td tr tf (HC fetched Hrel) (Hdecode fetched Hrel) Hirq Hreenter Hread Hlanding) as [trace Hrun];
        eexists _, trace; split; [|exact Hrun]; reflexivity
      |destruct (sail_scalar_active_base_illegal board _ sampled fetched step_no raw
        td tr tf (Hdecode fetched Hrel) Hirq Hreenter Hread Hlanding) as [trace Hrun];
        eexists _, trace; split; [|exact Hrun];
        change (@Sail.zero_extend' 32 32 raw = raw);
        apply bv_eq; unfold Sail.zero_extend', Operators_mwords.zero_extend;
        cbn; apply bv_wrap_small, bv_unsigned_in_range])
    Hsource Htrace Hepc Hsd ltac:(intros _; exact (conj (proj1 Hmode) Hgva))
    ltac:(destruct (_ && _); [now apply stvec_mode_supported_values |
      now apply mtvec_mode_supported_values]) (proj1 (scalar_board_clock_filter_bits_clear s _ Hzero)))
    as (final & trace & _ & _ & _ & Hexecution & _ & Hcontrols & Hreserve_final).
  assert (Hclocked := scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hexecution Hcontrols).
  lazymatch type of Hclocked with
  | scalar_board_clocked_macro_execution _ _ _ _ _ ?sys' ?h' _ =>
      exists sys', h', final
  end.
  split; [exact Hclocked |]. split.
  - apply R_wfi_boundary_active. unfold apply_trap. destruct (take_trap _ _ _ _ _ _) as [[? ?] ?].
    reflexivity.
  - unfold R_sail_reservation in *. rewrite Hreserve_final, Hreservation.
    unfold apply_trap. destruct (take_trap _ _ _ _ _ _) as [[? ?] ?]. reflexivity.
Qed.

Theorem scalar_sail_board_dispatch_illegal `{FloatOps}
    initial_ram disk sectors sys h s step_no txns len raw tlb ic result :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after) sys0 sys ->
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  scalar_board_fetch_replay sys h txns (FetchOk len raw None tlb ic) result tlb ->
  (forall fetched, R_hart (set_tlb h tlb) fetched -> scalar_sail_illegal_decode result fetched) ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board sys0 Hreach Hprofile Hwait Hnone Hreplay Hdecode.
  eapply (scalar_sail_board_dispatch_illegal_from_source initial_ram disk sectors sys h s step_no
    txns len raw None tlb ic result Hreach Hprofile Hwait Hnone Hreplay Hdecode).
  intro Hfetch. eapply StepUsing_IllegalInstr; eassumption.
Qed.
