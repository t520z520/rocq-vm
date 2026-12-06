(** * Silent source I-cache eviction before a matched Sail-board macro *)
From Stdlib Require Import Relations Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv ScalarAccessSourceBoardMacro
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition.

Lemma scalar_icache_eviction_preserves_hart_relation h s cache :
  R_hart h s -> R_hart (set_icache h cache) s.
Proof.
  destruct 1 as [Hpc Hx Hpriv Hmc Hsc Hext Hcounters Hinh Hfp Hfcsr Hpmp Hwait Hboundary].
  destruct Hboundary. constructor; try assumption. constructor; assumption.
Qed.

Theorem scalar_sail_board_icache_eviction `{FloatOps} ram_size sys h s cache :
  let board := sail_rva20s64_board_config ram_size in
  let h0 := set_icache h cache in
  let sys0 := scalar_source_board h0 sys (sys_ram sys) in
  cache ⊆ hart_icache h ->
  R_scalar_board_boundary sys h s ->
  sys_step board sys EvSilent sys0 /\ R_scalar_board_boundary sys0 h0 s.
Proof.
  intros board h0 sys0 Hsubset Hrel.
  destruct Hrel as [Hsingle Hhart Hempty Harch Hdev Htlb Hcfg Hmip].
  split.
  - unfold sys0, scalar_source_board.
    eapply Sys_HartInternal with (hid := 0%nat) (h := h); [exact Hhart|].
    change (hart_step_direct (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) h HInternal h0).
    exact (@StepUsing_ICacheEvict H translate_addr_direct HartEvent (fun _ ev => ev)
      (board_to_platform_cfg board 0) (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      h cache Hsubset).
  - constructor; try assumption.
    + intros hid Hhid. unfold sys0, scalar_source_board. cbn [sys_harts].
      rewrite lookup_insert_ne by congruence. now apply Hsingle.
    + unfold sys0, scalar_source_board. cbn [sys_harts]. apply lookup_insert_eq.
    + now apply scalar_icache_eviction_preserves_hart_relation.
    + destruct Hdev. constructor; assumption.
Qed.

(** The source can evict an arbitrary subset of cached instructions before
    an otherwise matched macro. The Sail run and clock schedule stay the
    same, and the added source step contributes no bus request. *)
Theorem scalar_sail_board_macro_after_icache_eviction `{FloatOps}
    ram_size step_no sys h s cache sys' h' s' :
  let board := sail_rva20s64_board_config ram_size in
  let h0 := set_icache h cache in
  let sys0 := scalar_source_board h0 sys (sys_ram sys) in
  cache ⊆ hart_icache h ->
  R_scalar_board_boundary sys h s ->
  scalar_board_macro_execution board step_no sys0 h0 s sys' h' s' ->
  scalar_board_macro_execution board step_no sys h s sys' h' s'.
Proof.
  intros board h0 sys0 Hsubset Hstart [Hschedule Hsail Hboundary].
  destruct (scalar_sail_board_icache_eviction ram_size sys h s cache Hsubset Hstart)
    as (Hevict & Hrelated).
  constructor.
  - eapply rt_trans with (y := sys0); [apply rt_step; exact Hevict | exact Hschedule].
  - exact Hsail.
  - intros _. now apply Hboundary.
Qed.
