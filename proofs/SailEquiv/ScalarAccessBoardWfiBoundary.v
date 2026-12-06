(** * Board-boundary frames for WFI wait entry *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge FenceEquiv ClockBridge SailBoardInputs
  PCBridge ClintEquiv_Profile ScalarAccessBoardCachePostlude ScalarAccessBoardControls
  ScalarAccessBoardSoftwareMip ScalarAccessDirectTranslationCache ScalarAccessUpdateMip
  IrqEquivSourceMipBridge HartStateEquiv WfiEquiv
  ScalarAccessBoardBoundary ScalarAccessSourceBoardMacro SigEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.

(** The generated wait-state write changes only HartState in the Sail state. *)
Lemma scalar_wfi_wait_state_preserves_board_devices sys s info :
  R_sail_board_devices sys s ->
  R_sail_board_devices sys (sail_wfi_wait_state s info).
Proof.
  intros [Hclint Hsig]. constructor.
  - destruct Hclint as [Hmsip Hcmp Htime]. constructor;
      unfold sail_wfi_wait_state;
      rewrite register_lookup_set_other by reflexivity; assumption.
  - unfold R_sail_sig in *. destruct Hsig as [Hmsip [Hmeip [Hseip Hssip]]].
    unfold sail_wfi_wait_state. repeat split;
      rewrite register_lookup_set_other by reflexivity; assumption.
Qed.

(** The WFI clock suffix advances source CLINT time and Sail mcycle together. *)
Theorem scalar_wfi_entry_ticks_board_devices sys s info harts rom ram :
  R_sail_board_devices sys s ->
  R_sail_board_devices
    (BuildSysState harts rom ram (clint_tick (sys_clint sys))
      (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys))
    (tick_clock_state (sail_wfi_wait_state s info)).
Proof.
  intro Hdevices.
  pose proof (scalar_wfi_wait_state_preserves_board_devices sys s info Hdevices) as Hwait.
  destruct Hwait as [Hclint Hsig]. constructor.
  - now apply clint_clock_tick_preserves_R_hart_zero.
  - unfold R_sail_sig in *. rewrite !tick_clock_lookup_other by reflexivity. exact Hsig.
Qed.

Lemma scalar_wfi_entry_direct_cache_frame tlb s info :
  R_scalar_direct_translation_cache tlb s ->
  R_scalar_direct_translation_cache tlb (tick_clock_state (sail_wfi_wait_state s info)).
Proof.
  intro Hcache. apply scalar_direct_cache_lookup_frame with (s := s).
  - unfold sail_wfi_wait_state.
    rewrite tick_clock_lookup_other by reflexivity.
    rewrite register_lookup_set_other by reflexivity. reflexivity.
  - exact Hcache.
Qed.

Lemma scalar_wfi_entry_direct_cache_frame_from_body tlb s body info :
  ST.register_lookup sail_tlb_reg body = ST.register_lookup sail_tlb_reg s ->
  R_scalar_direct_translation_cache tlb s ->
  R_scalar_direct_translation_cache tlb (tick_clock_state (sail_wfi_wait_state body info)).
Proof.
  intros Htlb Hcache. apply scalar_direct_cache_lookup_frame with (s := s).
  - unfold sail_wfi_wait_state.
    rewrite tick_clock_lookup_other by reflexivity.
    rewrite register_lookup_set_other by reflexivity. exact Htlb.
  - exact Hcache.
Qed.

Lemma scalar_wfi_entry_controls_frame s body info :
  scalar_board_controls_preserved s body ->
  scalar_board_controls_preserved s (tick_clock_state (sail_wfi_wait_state body info)).
Proof.
  intros Hcontrols r Hin. unfold scalar_board_control_registers in Hin.
  repeat destruct Hin as [<-|Hin]; try contradiction;
    unfold sail_wfi_wait_state;
    rewrite tick_clock_lookup_other, register_lookup_set_other by reflexivity;
    apply Hcontrols; simpl; tauto.
Qed.

Lemma scalar_wfi_entry_mip_raw_frame s info :
  sail_mip_raw (tick_clock_state (sail_wfi_wait_state s info)) = sail_mip_raw s.
Proof.
  unfold sail_mip_raw, sail_wfi_wait_state.
  rewrite tick_clock_lookup_other by reflexivity.
  rewrite register_lookup_set_other by reflexivity. reflexivity.
Qed.

Lemma scalar_wfi_entry_software_mip_frame cs s info :
  scalar_mip_software_frame cs s ->
  scalar_mip_software_frame (bump_counters false cs)
    (tick_clock_state (sail_wfi_wait_state s info)).
Proof.
  intro Hsoftware.
  eapply scalar_software_mip_frame_congr with (cs := cs) (s := s).
  - reflexivity.
  - reflexivity.
  - apply scalar_wfi_entry_mip_raw_frame.
  - exact Hsoftware.
Qed.

(** The callback/sample/nextPC portion of the WFI body preserves the
    software-owned MIP projection. The callback has already been accounted
    for in [s_irq] and its software frame. *)
Lemma scalar_wfi_body_software_mip_frame cs s_irq sampled body :
  scalar_mip_software_frame cs s_irq ->
  sampled = sample_retirement_state s_irq ->
  body = put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4) ->
  scalar_mip_software_frame cs body.
Proof.
  intros Hsoftware -> ->.
  eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq).
  - reflexivity.
  - reflexivity.
  - unfold sail_mip_raw, put_sail_nextpc.
    rewrite register_lookup_set_other by reflexivity.
    now rewrite sample_retirement_lookup_other by reflexivity.
  - exact Hsoftware.
Qed.

(** Source WFI entry changes only mcycle in the CSR record. *)
Lemma scalar_wfi_entry_csr_frame cfg h len :
  cfg_wfi_is_nop cfg = false ->
  hart_csr (enter_wfi cfg h len) = bump_counters false (hart_csr h).
Proof. intro Hnop. unfold enter_wfi. now rewrite Hnop. Qed.

(** Assemble the WFI specific device clock with the common board boundary
    constructor. The remaining arguments are the pointwise TLB/control/MIP
    frames supplied by the fetch and WFI body. *)
Theorem scalar_board_wfi_boundary_after_postlude sys h s h' final body info :
  let sys' := scalar_source_board_tick
    (scalar_source_board h' sys (sys_ram sys)) in
  R_scalar_board_boundary sys h s ->
  final = tick_clock_state (sail_wfi_wait_state body info) ->
  hart_sbuf h' = [] ->
  R_hart h' final ->
  R_sail_board_devices sys body ->
  R_scalar_direct_translation_cache (hart_tlb h') final ->
  scalar_board_controls_preserved s final ->
  scalar_mip_software_frame (hart_csr h') final ->
  R_scalar_board_boundary sys' h' final.
Proof.
  intros sys' Hboundary Hfinal Hempty Hhart Hdevices Hcache Hcontrols Hmip.
  eapply scalar_board_boundary_after_ram_step with (ram' := sys_ram sys).
  - exact Hboundary.
  - exact Hempty.
  - exact Hhart.
  - unfold sys'.
    change (R_sail_board_devices
      (BuildSysState (<[0%nat := h']> (sys_harts sys)) (sys_rom sys) (sys_ram sys)
        (clint_tick (sys_clint sys)) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys))
      final).
    rewrite Hfinal. eapply scalar_wfi_entry_ticks_board_devices; exact Hdevices.
  - exact Hcache.
  - exact Hcontrols.
  - exact Hmip.
Qed.
