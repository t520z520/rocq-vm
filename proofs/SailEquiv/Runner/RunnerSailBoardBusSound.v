(** * Runner bus-route soundness for Sail-board reads *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner FastMem.
From RocqVMProofs.SailEquiv Require Import RunnerSystemSchedule RunnerRamSound.
From RocqVMProofs.SailEquiv Require Import RunnerRamRouteSound.

Open Scope Z_scope.

Local Lemma runner_modulus64_large : (8192 <= bv_modulus 64)%Z.
Proof.
  change (8192 <= 2 ^ 64)%Z.
  assert (Hpow : (2 ^ 64 = 18446744073709551616)%Z) by reflexivity.
  rewrite Hpow. lia.
Qed.

Local Lemma runner_zero_aperture_load pa w k base :
  req_in_range base 0 (BusLoad pa w k) = false.
Proof.
  unfold req_in_range, range_contains. destruct w; cbv [width_bytes_Z width_bytes].
  all: apply bool_decide_false; lia.
Qed.

Local Lemma runner_snoop_all_harts_load bcfg master pa w k harts :
  snoop_all_harts bcfg master (BusLoad pa w k) harts = harts.
Proof.
  unfold snoop_all_harts. apply map_eq. intros hid.
  rewrite map_lookup_imap. destruct (harts !! hid) as [h|] eqn:Hh; [|reflexivity].
  unfold snoop_hart_reservation, bus_req_write_range. reflexivity.
Qed.

Local Lemma runner_rom_load_agrees base size pa w k exec mem resp exec' :
  base + size <= bv_modulus 64 ->
  range_contains base size pa w = true ->
  runner_memory_agrees exec mem ->
  exec_rom_step base size (BusLoad pa w k) exec = (resp, exec') ->
  resp = BusOk (le_bytes_to_word64 (mem_read_bytes mem pa (width_bytes w))) /\
  exec' = exec /\ rom_bus_step base size (BusLoad pa w k) mem resp mem.
Proof.
  intros Hboard Hrange Hmemory Hrun.
  assert (Hbound : bv_unsigned pa + Z.of_nat (width_bytes w) <= bv_modulus 64).
  { unfold range_contains in Hrange. apply bool_decide_eq_true_1 in Hrange.
    unfold width_bytes_Z in Hrange. destruct Hrange as [_ Hrange].
    unfold width_bytes_Z. lia. }
  cbn [exec_rom_step] in Hrun. rewrite Hrange in Hrun. inversion Hrun; subst.
  split.
  - rewrite (runner_read_bytes_agree _ _ _ _ Hmemory Hbound). reflexivity.
  - split; [reflexivity|].
    rewrite (runner_read_bytes_agree _ _ _ _ Hmemory Hbound).
    econstructor. exact Hrange.
Qed.

(** A generated bus read on the Sail board follows the same routed transition
    as the relational machine. This covers the W8/RPTW and W2/RFetch callbacks
    used by the translation and fetch soundness proofs. *)
Theorem runner_sail_board_load_route_sound ram_size master pa w k exec sys resp exec' :
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  exec_bus_route (sail_rva20s64_board_config ram_size) master (BusLoad pa w k) exec =
    (resp, exec') ->
  exists sys',
    bus_route_step (sail_rva20s64_board_config ram_size) master (BusLoad pa w k)
      sys resp sys' /\ runner_state_agrees exec' sys'.
Proof.
  intros Hram_nonwrap Hstate Hroute.
  pose proof Hroute as Hroute_original.
  destruct Hstate as [Hharts Hrom Hram Hclint Hplic Huar Hblk Hsig].
  unfold exec_bus_route in Hroute.
  unfold sail_rva20s64_board_config in Hroute.
  cbn [vb_rom_base vb_rom_size vb_clint_base vb_clint_size vb_clint_profile
    vb_num_harts vb_sail_profile vb_plic_base vb_plic_size vb_uart_base
    vb_uart_size vb_blk_base vb_blk_size vb_ram_base vb_ram_size] in Hroute.
  unfold req_in_range in Hroute.
  cbn [req_in_sail_sig_range] in Hroute.
  destruct (range_contains 0x1000 0x1000 pa w) eqn:Hrom_range.
  - destruct (exec_rom_step 0x1000 0x1000 (BusLoad pa w k) (esys_rom exec))
      as [rom_resp rom'] eqn:Hrom_step.
    destruct (runner_rom_load_agrees 0x1000 0x1000 pa w k (esys_rom exec)
      (sys_rom sys) rom_resp rom' runner_modulus64_large
      Hrom_range Hrom Hrom_step)
      as [Hresp [-> Hbus]].
    injection Hroute as Hroute_resp Hroute_exec.
    exists (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys)
      (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)). split.
    + rewrite <- Hroute_resp.
      eapply (Route_ROM (sail_rva20s64_board_config ram_size) master
        (BusLoad pa w k) sys rom_resp (sys_rom sys)); [exact Hrom_range|exact Hbus].
    + rewrite <- Hroute_exec. constructor; simpl; assumption.
  - destruct (range_contains 0x02000000 0xC0000 pa w) eqn:Hclint_range.
    + destruct (sail_clint_transaction 0x02000000 0xC0000 (BusLoad pa w k)
        (esys_clint exec)) as [clint_resp clint'] eqn:Hclint_step.
      inversion Hroute; subst.
      exists (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) clint'
        (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)). split.
      * econstructor; [exact Hclint_range|].
        unfold sail_rva20s64_board_config.
        cbn [vb_clint_profile vb_clint_base vb_clint_size vb_num_harts clint_profile_step].
        rewrite <- Hclint. exact Hclint_step.
      * constructor; simpl; try assumption; reflexivity.
    + destruct (range_contains sail_sig_base sail_sig_size pa w) eqn:Hsig_range.
      * destruct (sail_sig_transaction (BusLoad pa w k) (esys_sig exec))
          as [sig_resp sig'] eqn:Hsig_step.
        unfold req_in_sail_sig_range in Hroute.
        cbn [vb_sail_profile] in Hroute.
        unfold req_in_range in Hroute.
        rewrite Hsig_range in Hroute.
        injection Hroute as Hroute_resp Hroute_exec.
        exists (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys)
          (sys_plic sys) (sys_uart sys) (sys_blk sys) sig'). split.
        -- econstructor.
           ++ unfold req_in_sail_sig_range. cbn [sail_rva20s64_board_config]. exact Hsig_range.
           ++ cbn [sail_sig_bus_step]. rewrite <- Hsig, <- Hroute_resp. exact Hsig_step.
        -- rewrite <- Hroute_exec. constructor; simpl; try assumption; reflexivity.
      * assert (Hzero : range_contains 0 0 pa w = false).
        { change (req_in_range 0 0 (BusLoad pa w k) = false).
          apply runner_zero_aperture_load. }
        unfold req_in_sail_sig_range in Hroute.
        cbn [vb_sail_profile] in Hroute.
        unfold req_in_range in Hroute.
        rewrite Hsig_range in Hroute.
        rewrite Hzero in Hroute.
        destruct (range_contains 0x80000000 ram_size pa w) eqn:Hram_range.
        -- eapply exec_bus_route_ram_sound with
             (board := sail_rva20s64_board_config ram_size)
             (master := master) (req := BusLoad pa w k)
             (exec := exec) (sys := sys) (response := resp) (exec' := exec').
           ++ change (0x80000000 + ram_size <= bv_modulus 64). exact Hram_nonwrap.
           ++ change (req_in_range 0x1000 0x1000 (BusLoad pa w k) = false).
              exact Hrom_range.
           ++ change (req_in_range 0x02000000 0xC0000 (BusLoad pa w k) = false).
              exact Hclint_range.
           ++ change (req_in_sail_sig_range (sail_rva20s64_board_config ram_size)
                (BusLoad pa w k) = false).
              unfold req_in_sail_sig_range. cbn [sail_rva20s64_board_config vb_sail_profile].
              unfold req_in_range. exact Hsig_range.
           ++ change (req_in_range 0 0 (BusLoad pa w k) = false). exact Hzero.
           ++ change (req_in_range 0 0 (BusLoad pa w k) = false). exact Hzero.
           ++ change (req_in_range 0 0 (BusLoad pa w k) = false). exact Hzero.
           ++ exact Hram_range.
           ++ exact (Build_runner_state_agrees _ _ Hharts Hrom Hram Hclint Hplic Huar Hblk Hsig).
           ++ exact Hroute_original.
        -- inversion Hroute; subst. exists sys. split.
           ++ econstructor.
              ** unfold req_in_sail_sig_range. cbn [sail_rva20s64_board_config vb_sail_profile].
                 unfold req_in_range. exact Hsig_range.
              ** exact Hrom_range.
              ** exact Hclint_range.
              ** change (range_contains 0 0 pa w = false). exact Hzero.
              ** change (range_contains 0 0 pa w = false). exact Hzero.
              ** change (range_contains 0 0 pa w = false). exact Hzero.
              ** exact Hram_range.
           ++ exact (Build_runner_state_agrees _ _ Hharts Hrom Hram Hclint Hplic Huar Hblk Hsig).
Qed.
