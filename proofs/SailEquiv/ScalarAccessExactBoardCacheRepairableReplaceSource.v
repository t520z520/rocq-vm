(** Replace the handwritten trace of a cache-repairable RAM round at the same endpoint. *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Platform Types.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaCacheRepairableRound.

Open Scope Z_scope.

Theorem scalar_exact_board_cache_repairable_replace_source `{FloatOps}
    (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z)
    i sys h s waiting sys1 h1 s1 trace canonical actual :
  let board := sail_rva20s64_board_config 0x80000000 in
  scalar_exact_board_cache_repairable_round initial_ram disk sectors
    i sys h s waiting sys1 h1 s1 trace canonical ->
  hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
    (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    h (sys_ram sys) actual h1 (sys_ram sys1) ->
  macro_boundary_outcome actual = macro_boundary_outcome canonical ->
  scalar_exact_board_cache_repairable_round initial_ram disk sectors
    i sys h s waiting sys1 h1 s1 trace actual.
Proof.
  intros board Hcanonical Hsource Houtcome.
  destruct Hcanonical as [_ Hobserved Hclock Hboundary Hcontrols].
  constructor.
  - exact Hsource.
  - rewrite Houtcome. exact Hobserved.
  - exact Hclock.
  - exact Hboundary.
  - exact Hcontrols.
Qed.
