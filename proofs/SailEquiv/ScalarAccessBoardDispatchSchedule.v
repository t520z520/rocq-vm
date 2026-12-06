(** * Replay a covered Sail schedule using board fetch dispatch *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardReservationReplay ScalarAccessBoardDispatchCoverage.

Open Scope Z_scope.

Local Lemma scalar_board_dispatch_ram_size : 4 <= 0x80000000 <= 0x80000000.
Proof. lia. Qed.

Section DispatchSchedule.
Context `{FloatOps} (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition realize_scalar_schedule_from_fetch_dispatch
    (Hsuccess : scalar_board_successful_fetch_coverage initial_ram disk sectors)
    admissible inputs boundaries sf memf :=
  @realize_scalar_board_schedule_in_relaxed_board_from_active_reservation_coverage
    _ 0x80000000 initial_ram disk sectors admissible inputs boundaries sf memf
    scalar_board_dispatch_ram_size
    (scalar_board_active_coverage_from_fetch_dispatch initial_ram disk sectors Hsuccess).

End DispatchSchedule.
