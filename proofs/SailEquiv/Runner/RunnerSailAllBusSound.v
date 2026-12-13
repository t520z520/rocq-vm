(** * All configured Sail board runner requests follow the source bus *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner FastMem.
From RocqVMProofs.SailEquiv Require Import RunnerSystemSchedule RunnerRamRouteSound
  RunnerSailBoardBusSound RunnerStoreChunksSound RunnerAtomicStepSound.

Open Scope Z_scope.

Local Lemma runner_zero_aperture_request req base :
  req_in_range base 0 req = false.
Proof.
  destruct req as [pa w k | pa w data | pa w op data];
    unfold req_in_range, range_contains;
    destruct w; cbv [width_bytes_Z width_bytes]; apply bool_decide_false; lia.
Qed.

Local Lemma runner_sail_board_nonload_route_sound ram_size master req exec sys resp exec' :
  (match req with BusLoad _ _ _ => False | _ => True end) ->
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  exec_bus_route (sail_rva20s64_board_config ram_size) master req exec = (resp, exec') ->
  exists sys',
    bus_route_step (sail_rva20s64_board_config ram_size) master req sys resp sys' /\
    runner_state_agrees exec' sys'.
Proof.
  intros Hnonload Hrange Hstate Hroute.
  pose proof Hroute as Hroute_original.
  destruct Hstate as [Hharts Hrom Hram Hclint Huart0 Huart Hblk Hsig].
  unfold exec_bus_route in Hroute.
  unfold sail_rva20s64_board_config in Hroute.
  cbn [vb_rom_base vb_rom_size vb_clint_base vb_clint_size vb_clint_profile
    vb_num_harts vb_sail_profile vb_plic_base vb_plic_size vb_uart_base
    vb_uart_size vb_blk_base vb_blk_size vb_ram_base vb_ram_size] in Hroute.
  destruct (req_in_range 0x1000 0x1000 req) eqn:Hrom_range.
  - assert (Hrom_step : exec_rom_step 0x1000 0x1000 req (esys_rom exec) =
      (BusFault, esys_rom exec)) by (destruct req; [contradiction | reflexivity | reflexivity]).
    rewrite Hrom_step in Hroute.
    injection Hroute as <- <-.
    exists (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys)
      (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)). split.
    + eapply Route_ROM; [exact Hrom_range |].
      apply Rom_Fault. destruct req; [contradiction | exact I | exact I].
    + constructor; simpl; assumption.
  - destruct (req_in_range 0x02000000 0xC0000 req) eqn:Hclint_range.
    + destruct (sail_clint_transaction 0x02000000 0xC0000 req (esys_clint exec))
        as [clint_resp clint'] eqn:Hclint_step.
      injection Hroute as <- <-.
      exists (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) clint'
        (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)). split.
      * eapply Route_CLINT; [exact Hclint_range |].
        unfold sail_rva20s64_board_config.
        cbn [vb_clint_profile vb_clint_base vb_clint_size vb_num_harts clint_profile_step].
        rewrite <- Hclint. exact Hclint_step.
      * constructor; simpl; try assumption; reflexivity.
    + fold (sail_rva20s64_board_config ram_size) in Hroute.
      set (board := sail_rva20s64_board_config ram_size) in *.
      destruct (req_in_sail_sig_range board req) eqn:Hsig_range.
      * destruct (sail_sig_transaction req (esys_sig exec)) as [sig_resp sig'] eqn:Hsig_step.
        injection Hroute as <- <-.
        exists (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys)
          (sys_plic sys) (sys_uart sys) (sys_blk sys) sig'). split.
        -- eapply Route_SailSig; [exact Hsig_range|].
           cbn [sail_sig_bus_step]. now rewrite <- Hsig.
        -- constructor; simpl; try assumption; reflexivity.
      * pose proof (runner_zero_aperture_request req 0) as Hzero. rewrite Hzero in Hroute.
        destruct (req_in_range 0x80000000 ram_size req) eqn:Hram_range.
        -- eapply exec_bus_route_ram_sound with (board := board) (master := master)
             (req := req) (exec := exec) (sys := sys) (response := resp) (exec' := exec').
           ++ exact Hrange.
           ++ exact Hrom_range.
           ++ exact Hclint_range.
           ++ exact Hsig_range.
           ++ exact Hzero.
           ++ exact Hzero.
           ++ exact Hzero.
           ++ exact Hram_range.
           ++ exact (Build_runner_state_agrees _ _ Hharts Hrom Hram Hclint Huart0 Huart Hblk Hsig).
           ++ exact Hroute_original.
        -- injection Hroute as <- <-. exists sys. split.
           ++ apply Route_Unmapped; assumption.
           ++ exact (Build_runner_state_agrees _ _ Hharts Hrom Hram Hclint Huart0 Huart Hblk Hsig).
Qed.

Theorem runner_sail_board_bus_route_sound ram_size master req exec sys resp exec' :
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  exec_bus_route (sail_rva20s64_board_config ram_size) master req exec = (resp, exec') ->
  exists sys',
    bus_route_step (sail_rva20s64_board_config ram_size) master req sys resp sys' /\
    runner_state_agrees exec' sys'.
Proof.
  destruct req as [pa w k | pa w data | pa w op data].
  - apply runner_sail_board_load_route_sound.
  - now apply runner_sail_board_nonload_route_sound.
  - now apply runner_sail_board_nonload_route_sound.
Qed.

Lemma runner_sail_board_data_stores_match ram_size master :
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_data_stores_match (sail_rva20s64_board_config ram_size) master.
Proof.
  intros Hrange pa w data exec sys resp exec' Hrelated Hrun.
  eapply runner_sail_board_bus_route_sound; eassumption.
Qed.

Lemma runner_sail_board_atomic_routes_match ram_size hid h atomic tlb fetch_exec :
  0x80000000 + ram_size <= bv_modulus 64 ->
  let board := sail_rva20s64_board_config ram_size in
  runner_atomic_route_profile board (board_to_platform_cfg board hid) (MasterHart hid) h atomic tlb fetch_exec.
Proof.
  intros Hrange board pa tlb2 mid attrs sys response exec' Hchecked Hrelated Hrun.
  eapply runner_sail_board_bus_route_sound; eassumption.
Qed.
