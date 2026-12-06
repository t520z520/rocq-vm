(** * Soundness of the runner's RAM route with reservation snooping *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RunnerSystemSchedule RunnerRamSound.

Open Scope Z_scope.

Theorem exec_bus_route_ram_sound board master req exec sys response exec' :
  vb_ram_base board + vb_ram_size board <= bv_modulus 64 ->
  req_in_range (vb_rom_base board) (vb_rom_size board) req = false ->
  req_in_range (vb_clint_base board) (vb_clint_size board) req = false ->
  req_in_sail_sig_range board req = false ->
  req_in_range (vb_plic_base board) (vb_plic_size board) req = false ->
  req_in_range (vb_uart_base board) (vb_uart_size board) req = false ->
  req_in_range (vb_blk_base board) (vb_blk_size board) req = false ->
  req_in_range (vb_ram_base board) (vb_ram_size board) req = true ->
  runner_state_agrees exec sys ->
  exec_bus_route board master req exec = (response, exec') ->
  exists sys', bus_route_step board master req sys response sys' /\ runner_state_agrees exec' sys'.
Proof.
  intros Hnowrap Hrom Hclint Hsig Hplic Huart Hblk Hram Hrelated Hrun.
  unfold exec_bus_route in Hrun. rewrite Hrom, Hclint, Hsig, Hplic, Huart, Hblk, Hram in Hrun.
  destruct (exec_ram_step (vb_ram_base board) (vb_ram_size board) req (esys_ram exec))
    as [bus_response fast] eqn:Hram_run.
  injection Hrun as <- <-.
  destruct (exec_ram_step_sound _ _ _ _ _ _ _ Hnowrap
    (runner_ram_agrees _ _ Hrelated) Hram_run) as (ram & Hbus & Hmemory).
  eexists. split; [eapply Route_RAM; eassumption|].
  destruct Hrelated as [Hharts ? ? ? ? ? ? ?].
  constructor; simpl; try assumption. now rewrite Hharts.
Qed.

Local Lemma runner_request_outside_low_aperture base size req :
  base + size < 0x80000000 ->
  req_in_range 0x80000000 (bv_modulus 64) req = true ->
  req_in_range base size req = false.
Proof.
  intros Htop Hram.
  destruct req as [pa w kind|pa w data|pa w op data];
    cbn [req_in_range] in *; unfold range_contains in *; apply bool_decide_false;
    apply bool_decide_eq_true_1 in Hram as [Hlo Hrest];
    intros [_ Hhi];
    assert (0 < width_bytes_Z w) by (destruct w; vm_compute; reflexivity);
    lia.
Qed.

Theorem exec_sail_board_ram_route_sound ram_size master req exec sys response exec' :
  let board := sail_rva20s64_board_config ram_size in
  0 < ram_size <= 0x80000000 ->
  req_in_range (vb_ram_base board) (vb_ram_size board) req = true ->
  runner_state_agrees exec sys ->
  exec_bus_route board master req exec = (response, exec') ->
  exists sys', bus_route_step board master req sys response sys' /\ runner_state_agrees exec' sys'.
Proof.
  intros board Hsize Hrange Hrelated Hrun.
  assert (Hhigh : req_in_range 0x80000000 (bv_modulus 64) req = true).
  { unfold board, sail_rva20s64_board_config in Hrange.
    destruct req as [pa w kind|pa w data|pa w op data];
      cbn [vb_ram_base vb_ram_size req_in_range] in *; unfold range_contains in *;
      apply bool_decide_eq_true_1 in Hrange as [Hstart Hend];
      apply bool_decide_true; split; try exact Hstart;
      change (bv_unsigned pa + width_bytes_Z w <= 0x80000000 + 18446744073709551616);
      lia. }
  eapply exec_bus_route_ram_sound; try eassumption.
  - change (0x80000000 + ram_size <= 18446744073709551616). lia.
  - change (req_in_range 0x1000 0x1000 req = false).
    apply runner_request_outside_low_aperture; [lia|exact Hhigh].
  - change (req_in_range 0x02000000 0xC0000 req = false).
    apply runner_request_outside_low_aperture; [lia|exact Hhigh].
  - change (req_in_range sail_sig_base sail_sig_size req = false).
    apply runner_request_outside_low_aperture; [unfold sail_sig_base, sail_sig_size; lia|exact Hhigh].
  - change (req_in_range 0 0 req = false).
    apply runner_request_outside_low_aperture; [lia|exact Hhigh].
  - change (req_in_range 0 0 req = false).
    apply runner_request_outside_low_aperture; [lia|exact Hhigh].
  - change (req_in_range 0 0 req = false).
    apply runner_request_outside_low_aperture; [lia|exact Hhigh].
Qed.
