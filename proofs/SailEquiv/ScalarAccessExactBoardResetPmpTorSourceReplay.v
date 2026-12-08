(** * Source-labelled execution of the concrete six-round TOR image *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessExactBoardResetPmpTorImage
  ScalarAccessExactBoardResetPmpTorLabelled.

Open Scope Z_scope.

Theorem scalar_exact_board_reset_pmp_tor_source_labelled_replay `{FloatOps}
    (disk : gmap Z byte) (sectors : Z) :
  exists sysf hf observations,
    scalar_exact_board_source_labelled_schedule
      (scalar_board_reset_sys 0x80000000 scalar_reset_pmp_tor_image disk sectors)
      scalar_board_reset_hart observations sysf hf /\
    sys_ram sysf = scalar_reset_pmp_tor_image.
Proof.
  destruct (scalar_exact_board_reset_pmp_tor_labelled_replay disk sectors)
    as (boundaries & trapped & sysf & hf & observations & Htrace & _ & _ & _ & Hmemory & _).
  exists sysf, hf, observations.
  split.
  - exact (scalar_exact_board_mmio_trace_schedule_projects_source _ _ _ _ _ _ _ _ _ _ _ Htrace).
  - pose proof (f_equal sail_main_ram Hmemory) as Hram.
    change (scalar_reset_pmp_tor_image = sys_ram sysf) in Hram.
    now symmetry.
Qed.
