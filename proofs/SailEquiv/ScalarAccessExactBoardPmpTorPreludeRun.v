(** * Consecutive actual exact-board Machine rounds in the TOR prelude *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus SailMacro MacroSchedule BareFetch PCBridge XRegBridge
  PrivEquiv_MretSret ScalarAccessEpcWrite ScalarAccessExactBoardPmpCsrCertifiedReplay
  ScalarAccessExactBoardPmpTorPreludePhases ScalarAccessExactBoardPmpTorPreludeEndpoint
  ScalarAccessExactBoardPmpTorPreludeReady.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem scalar_exact_board_tor_ready_round cs cs' k i s rom ram :
  let board := sail_rva20s64_board_config 0x80000000 in
  let mem := mkSailPhysicalMemory rom ram in
  input_tick i = (fun _ => true) ->
  scalar_tor_machine_ready cs s ->
  csr_write cs PrivM (scalar_tor_prelude_csr k) (scalar_tor_prelude_value k s) = Some cs' ->
  Z.rem (bv_unsigned (sail_pc s)) 4 = 0 ->
  ram_word32 ram (sail_pc s) = scalar_tor_prelude_word k ->
  Sail.isRVC (@subrange_vec_dec 32 (scalar_tor_prelude_word k) 15 0) = ST.returnM false ->
  range_contains (vb_ram_base board) (vb_ram_size board) (sail_pc s) W4 = true ->
  pmp_check (csr_pmp cs) PrivM (sail_pc s) W4 AccFetch = true ->
  (k = TorPreludeTarget ->
   epc_aligned (ST.register_lookup SailPostlude.sail_misa_reg s) (scalar_epc_lookup s false)) ->
  scalar_exact_board_csr_round_phases 0x80000000 i s mem (scalar_tor_prelude_csr k)
    (scalar_tor_prelude_operand k) (Z_to_bv 5 0) (scalar_tor_prelude_immediate k) ST.CSRRW /\
  exists s_irq ti trace,
    let final := scalar_tor_prelude_endpoint k s_irq in
    sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti /\
    sail_macro_step (sail_scalar_physical_effects board)
      (input_step_no i) (input_exit_wait i) (input_tick i) s mem false final mem trace /\
    scalar_tor_machine_ready cs' final /\
    sail_pc final = @add_vec_int 64 (sail_pc s) 4 /\
    sail_xread final (Z_to_bv 5 5) = sail_xread s (Z_to_bv 5 5) /\
    scalar_epc_lookup final false =
      match k with
      | TorPreludeTarget => legalize_epc (sail_xread s (Z_to_bv 5 5))
      | _ => scalar_epc_lookup s false
      end.
Proof.
  cbn zeta.
  intros Htick Hready Hwrite Halign Hword Hrvc Hrange Hpmp Hepc.
  set (board := sail_rva20s64_board_config 0x80000000) in *.
  set (mem := mkSailPhysicalMemory rom ram) in *.
  pose proof (scalar_tor_ready_aligned_domain cs s ram Hready Halign
    ltac:(now rewrite Hword) Hrange Hpmp) as Hdomain.
  pose proof (scalar_tor_machine_ready_misa _ _ Hready) as HS.
  destruct (scalar_exact_board_tor_prelude_round cs i s rom ram k Htick HS
    (scalar_tor_machine_ready_priv _ _ Hready) (scalar_tor_machine_ready_active _ _ Hready)
    (scalar_tor_machine_ready_trigger _ _ Hready) (scalar_tor_machine_ready_mie _ _ Hready)
    (scalar_tor_machine_ready_elp _ _ Hready) Halign Hword Hdomain Hepc)
    as (Hphase & s_irq & ti & trace & Hupdate & Hrun).
  split; [exact Hphase|]. exists s_irq, ti, trace.
  exact (conj Hupdate (conj Hrun
    (conj (scalar_tor_prelude_endpoint_ready k cs cs' s mem s_irq ti Hready Hupdate Hwrite)
      (conj (scalar_tor_prelude_round_pc board k s mem s_irq ti HS Hupdate)
        (conj (scalar_tor_prelude_round_x5 board k s mem s_irq ti HS Hupdate)
          (scalar_tor_prelude_round_mepc board k s mem s_irq ti HS Hupdate)))))).
Qed.
