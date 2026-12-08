(** * Restore the exact board boundary after a scheduled WFI trap *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge HartStateEquiv FenceEquiv
  SailBoardInputs WfiBoundary LrScEquiv BoardMisaPreservation
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardControls ScalarAccessBoardClockProfile
  ScalarAccessSourceBoardMacro ScalarAccessBoardCachePostlude
  ScalarAccessBoardSoftwareMip ScalarAccessUpdateMip IrqEquivSourceMipBridge SailIrqUpdate.

Open Scope Z_scope.

Theorem scalar_exact_board_rebuild_boundary_after_scheduled_trap
    ram_size sys h s irq final code tval :
  let after := apply_trap h false code tval in
  let next := scalar_source_board_tick (scalar_source_board after sys (sys_ram sys)) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  R_hart after final ->
  R_sail_board_devices (scalar_source_board_tick sys) final ->
  scalar_board_controls_preserved s final ->
  ST.register_lookup sail_tlb_reg final = ST.register_lookup sail_tlb_reg s ->
  ST.register_lookup sail_reservation_addr_reg final = ST.register_lookup sail_reservation_addr_reg s ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final =
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s ->
  sail_mip_raw final = sail_mip_raw irq ->
  scalar_mip_software_frame (hart_csr h) irq ->
  R_scalar_exact_board_boundary ram_size next after final.
Proof.
  intros after next Hinitial Hhart Hdevices Hcontrols Htlb Hreservation Hhartid Hmip Hsoftware.
  destruct Hinitial as [Hsingle Hhart0 Hsbuf Hbefore Hdev_before Hcache
    Hboard Hsw_before Hwait Hreserve Hclock Hmisa Hid].
  assert (Hframe :
    hart_tlb after = hart_tlb h /\
    hart_reservation after = hart_reservation h /\
    csr_mip_sw (hart_csr after) = csr_mip_sw (hart_csr h) /\
    sstc_enabled (hart_csr after) = sstc_enabled (hart_csr h) /\
    hart_wait after = false /\ csr_misa (hart_csr after) = csr_misa (hart_csr h)).
  { unfold after, apply_trap, take_trap. cbn beta zeta.
    destruct (_ && _)%bool; repeat split; reflexivity. }
  destruct Hframe as (Htlb_frame & Hreserve_frame & Hsw_frame & Hstce_frame & Hactive & Hmisa_frame).
  constructor.
  - intros hid Hhid.
    change ((<[0%nat := after]> (sys_harts sys)) !! hid = None).
    rewrite lookup_insert_ne by congruence. now apply Hsingle.
  - change ((<[0%nat := after]> (sys_harts sys)) !! 0%nat = Some after).
    apply lookup_insert_eq.
  - exact (R_hart_sbuf_nil _ _ Hhart).
  - exact Hhart.
  - destruct Hdevices as [Hclint Hsig]. constructor; assumption.
  - rewrite Htlb_frame. exact (scalar_direct_cache_lookup_frame _ _ _ Htlb Hcache).
  - eapply scalar_exact_board_sv39_controls_frame; [|exact Hboard].
    intros r Hin. apply Hcontrols.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. simpl in *. tauto.
  - exact (scalar_software_mip_frame_congr _ _ _ _ Hsw_frame Hstce_frame Hmip Hsoftware).
  - now apply R_wfi_boundary_active.
  - unfold R_sail_reservation in *. now rewrite Hreservation, Hreserve_frame.
  - exact (scalar_board_clock_filters_preserved _ _ Hcontrols Hclock).
  - intros hid hh Hlookup.
    change ((<[0%nat := after]> (sys_harts sys)) !! hid = Some hh) in Hlookup.
    destruct (decide (hid = 0%nat)) as [->|Hnonzero].
    + rewrite lookup_insert_eq in Hlookup. injection Hlookup as Heq. subst hh.
      rewrite Hmisa_frame. exact (Hmisa _ _ Hhart0).
    + rewrite lookup_insert_ne in Hlookup by congruence.
      exact (Hmisa _ _ Hlookup).
  - now rewrite Hhartid.
Qed.
