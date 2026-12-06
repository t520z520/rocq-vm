(** * Shared scalar boundary state for the one-hart Sail board *)
From Stdlib Require Import List.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge HartStateEquiv
  SailBoardInputs ScalarAccessSourceBoardMacro ScalarAccessBoardControls
  ScalarAccessBoardTranslationProfile ScalarAccessUpdateMip ScalarAccessDirectTranslationCache.

Import ListNotations.

Record R_scalar_board_boundary (sys : SysState) (h : HartState) (s : ST.regstate) : Prop := {
  scalar_boundary_single_hart : scalar_source_single_hart sys;
  scalar_boundary_hart0 : sys_harts sys !! 0%nat = Some h;
  scalar_boundary_sbuf_empty : hart_sbuf h = [];
  scalar_boundary_hart_related : R_hart h s;
  scalar_boundary_devices_related : R_sail_board_devices sys s;
  scalar_boundary_direct_cache : R_scalar_direct_translation_cache (hart_tlb h) s;
  scalar_boundary_controls : scalar_board_sv39_controls s;
  scalar_boundary_software_mip : scalar_mip_software_frame (hart_csr h) s
}.

Theorem scalar_board_boundary_after_ram_step sys h s h' s' ram' :
  let sys' := scalar_source_board_tick (scalar_source_board h' sys ram') in
  R_scalar_board_boundary sys h s ->
  hart_sbuf h' = [] ->
  R_hart h' s' ->
  R_sail_board_devices sys' s' ->
  R_scalar_direct_translation_cache (hart_tlb h') s' ->
  scalar_board_controls_preserved s s' ->
  scalar_mip_software_frame (hart_csr h') s' ->
  R_scalar_board_boundary sys' h' s'.
Proof.
  intros sys' Hin Hbuf Hhart Hdevices Hcache Hcontrols Hmip. constructor; try assumption.
  - intros hid Hhid.
    change (<[0%nat := h']> (sys_harts sys) !! hid = None).
    rewrite lookup_insert_ne by congruence. now apply (scalar_boundary_single_hart _ _ _ Hin).
  - change (<[0%nat := h']> (sys_harts sys) !! 0%nat = Some h'). apply lookup_insert_eq.
  - exact (scalar_board_sv39_controls_frame s s' Hcontrols (scalar_boundary_controls _ _ _ Hin)).
Qed.
