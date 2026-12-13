(** * Configuration and device frame of the clocked Machine sync endpoint *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge PCBridge ClockBridge FenceEquiv LrScEquiv
  EcallEbreakEquiv EcallEbreakEquiv_ActiveMacro SailBoardInputs
  IrqEquivUpdateFull IrqEquivSourceMipBridge SailIrqUpdate SigEquiv
  ScalarAccessBoardControls ScalarAccessSourceBoardMacro
  ScalarAccessOrdinaryTrapBoardFrame ScalarAccessTrappedMacro
  ScalarAccessUpdateMip ScalarAccessResetSyncEndpointFields.

Open Scope Z_scope.

Theorem scalar_reset_sync_board_frame sys trapped s k :
  let irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state irq in
  let pc := sail_pc sampled in
  let body := put_sail_nextpc sampled (@add_vec_int 64 pc 4) in
  let final := scalar_reset_sync_sail_endpoint body pc k in
  R_sail_board_devices sys s ->
  R_sail_board_devices (scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys)))
    final /\
  scalar_board_controls_preserved s final /\
  ST.register_lookup sail_tlb_reg final = ST.register_lookup sail_tlb_reg s /\
  ST.register_lookup sail_reservation_addr_reg final =
    ST.register_lookup sail_reservation_addr_reg s /\
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final =
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s /\
  sail_mip_raw final = sail_mip_raw irq.
Proof.
  intros irq sampled pc body final Hdevices.
  assert (Hbody : forall r,
      ST.register_beq r sail_nextpc_reg = false ->
      ST.register_beq r sail_minstret_increment_reg = false ->
      ST.register_lookup r body = ST.register_lookup r irq).
  { intros r Hnext Hsample. unfold body, put_sail_nextpc, sampled.
    now rewrite register_lookup_set_other, sample_retirement_lookup_other. }
  assert (Horiginal : forall r, ST.register_beq r r_mip = false ->
      ST.register_lookup r irq = ST.register_lookup r s).
  { intros r Hr. unfold irq. now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (Hbody_pc : sail_pc body = pc).
  { unfold body, pc. apply sail_pc_put_nextpc. }
  assert (Hbody_devices : R_sail_board_devices sys body).
  { destruct Hdevices as [[Hsoft Hcompare Htime] Hsig]. constructor.
    - constructor; rewrite Hbody, Horiginal by reflexivity; assumption.
    - unfold R_sail_sig in *. rewrite !Hbody, !Horiginal by reflexivity. exact Hsig. }
  destruct (scalar_address_trap_board_frame sys trapped (sys_ram sys) body
    PrivM (sync_instruction_cause k) (sync_instruction_tval k pc) (Z_to_bv 64 0)
    false Hbody_devices) as (Hdev & Hcontrols & Htlb & Hmip).
  cbv zeta iota in Hdev, Hcontrols, Htlb, Hmip.
  rewrite Hbody_pc in Hdev, Hcontrols, Htlb, Hmip.
  split; [exact Hdev|].
  split.
  { intros r Hin. unfold final, scalar_reset_sync_sail_endpoint.
    rewrite (Hcontrols r Hin).
    unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      rewrite Hbody, Horiginal by reflexivity; reflexivity. }
  split.
  { unfold final, scalar_reset_sync_sail_endpoint.
    rewrite Htlb, Hbody, Horiginal by reflexivity. reflexivity. }
  split.
  { unfold final, scalar_reset_sync_sail_endpoint.
    rewrite scalar_trap_macro_lookup_other by reflexivity.
    rewrite sync_write_state_frame by discriminate.
    rewrite Hbody, Horiginal by reflexivity. reflexivity. }
  split.
  { unfold final, scalar_reset_sync_sail_endpoint.
    rewrite scalar_trap_macro_lookup_other by reflexivity.
    rewrite sync_write_state_frame by discriminate.
    rewrite Hbody, Horiginal by reflexivity. reflexivity. }
  unfold final, scalar_reset_sync_sail_endpoint.
  unfold sail_mip_raw in *. rewrite Hmip, Hbody by reflexivity. reflexivity.
Qed.
