(** * Two actual aligned instructions after a configured board prefix *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailPhysicalBus
  SailScalarPhysicalBus MacroSchedule PCBridge ClockBridge SailIrqUpdate IrqEquivTimerProfile
  BareFetch PrivEquiv_MretSret TrapEquivEntry TrapEquivSupervisor
  ScalarAccessPrivPmpDenied ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessExactBoardBareFetchSlot16Trace ScalarAccessExactBoardPmpCsrWithMretReplay
  ScalarAccessExactBoardAlignedMretWitness ScalarAccessExactBoardAlignedPmpDenialWitness
  ScalarAccessExactBoardMretUserPrefix.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_aligned_mret_user_pmp_denial_extends_configured_prefix
    `{FloatOps} (initial_ram : RamState) (disk : gmap Z byte) sectors
    prefix prefix_boundaries s rom ram iret icsr cs_m cs_u target operand rd immediate op dest :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let phases := scalar_exact_board_pmp_csr_or_mret_phases initial_ram disk sectors in
  let mem := mkSailPhysicalMemory rom ram in
  sail_macro_schedule handle phases s0 (board_memory sys0) prefix prefix_boundaries s mem ->
  input_exit_wait iret = false ->
  input_tick iret = (fun _ => true) ->
  input_exit_wait icsr = false ->
  input_tick icsr = (fun _ => true) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  bv_extract 11 2 (ST.register_lookup mstatus_reg s) = Z_to_bv 2 0 ->
  bv_bit (ST.register_lookup mstatus_reg s) 39 = false ->
  bv_bit (ST.register_lookup SailPostlude.sail_misa_reg s) 20 = true ->
  epc_aligned (ST.register_lookup SailPostlude.sail_misa_reg s) (ST.register_lookup mepc_reg s) ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  ST.register_lookup r_mie s = sail_zero64 ->
  Z.rem (bv_unsigned (sail_pc s)) 4 = 0 ->
  ram_word32 ram (sail_pc s) = Z_to_bv 32 0x30200073 ->
  scalar_exact_board_bare_ram_fetch_domain 0x80000000 cs_m PrivM s ram ->
  scalar_priv_pmp_denied target PrivU ->
  (forall user trace,
    sail_macro_step handle (input_step_no iret) (input_exit_wait iret) (input_tick iret)
      s mem false user mem trace ->
    ST.register_lookup sail_priv_reg user = ST.User ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa user)) ('b"1") = true /\
    ST.register_lookup SailPostlude.sail_hart_state_reg user = ST.HART_ACTIVE tt /\
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg user = None /\
    ST.register_lookup (ST.R_bitvector_1 ST.elp) user = ('b"0") /\
    ST.register_lookup r_mie user = sail_zero64 /\
    Z.rem (bv_unsigned (sail_pc user)) 4 = 0 /\
    ram_word32 ram (sail_pc user) = scalar_priv_pmp_word target operand rd immediate op /\
    scalar_exact_board_bare_ram_fetch_domain 0x80000000 cs_u PrivU user ram /\
    (let cause := exception_code ExcIllegalInstr in
     let delegated := bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) user) (Z.to_N cause) in
     Sail.tvec_addr
       (if delegated then ST.register_lookup sail_stvec_reg user else ST.register_lookup sail_mtvec_reg user)
       (Z_to_bv 64 cause) = Some dest)) ->
  exists user trapped t_ret t_csr,
    sail_macro_schedule handle phases s0 (board_memory sys0)
      (prefix ++ [iret; icsr])
      (prefix_boundaries ++ [(false, user, mem, t_ret); (false, trapped, mem, t_csr)])
      trapped mem /\
    ST.register_lookup sail_priv_reg user = ST.User.
Proof.
  intros sys0 s0 phases mem Hprefix Hexit_m Htick_m Hexit_u Htick_u HS Hactive Htrigger Hpriv
    Hmpp Hmpv Hu Halign Help Hmie Hpc Hword Hdomain Htarget Hnext.
  assert (Hmpp_valid : bv_extract 11 2 (ST.register_lookup mstatus_reg s) <> Z_to_bv 2 2).
  { rewrite Hmpp. discriminate. }
  pose proof (scalar_exact_board_aligned_mret_phases_from_configured_state iret s rom ram cs_m
    Hexit_m Htick_m HS Hactive Htrigger Hpriv Hmpp_valid Hmpv Hu Halign Help Hmie Hpc Hword Hdomain) as Hmret.
  refine (scalar_exact_board_mret_user_pmp_denial_extends_configured_prefix
    initial_ram disk sectors prefix prefix_boundaries s mem iret icsr
    Hprefix Hmpp Hmret Hexit_u Htick_u _).
  intros user trace Hrun Huser.
  destruct (Hnext user trace Hrun Huser)
    as (HS_u & Hactive_u & Htrigger_u & Help_u & Hmie_u & Hpc_u & Hword_u & Hdomain_u & Hvec).
  exact (scalar_exact_board_aligned_user_pmp_denied_phases_from_configured_state
    icsr user rom ram cs_u target operand rd immediate op dest
    HS_u Hactive_u Htrigger_u Huser Help_u Hmie_u Hpc_u Hword_u Htarget Hdomain_u Hvec).
Qed.
