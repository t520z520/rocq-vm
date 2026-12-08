(** * Construct the aligned MRET and User PMP denial entirely from incoming state *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailPhysicalBus
  SailScalarPhysicalBus MacroSchedule PCBridge ClockBridge SailIrqUpdate IrqEquivTimerProfile
  BareFetch FetchWordAgreement CsrRegMcountinhibit CsrMacroMcountinhibit PrivEquiv_MretSret TrapEquivEntry TrapEquivSupervisor
  ScalarAccessPrivPmpDenied ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessExactBoardBareFetchSlot16Trace ScalarAccessExactBoardPmpCsrWithMretReplay
  ScalarAccessExactBoardAlignedMretWitness ScalarAccessExactBoardAlignedMretDenialEntry
  ScalarAccessExactBoardMretUserBareDomain
  ScalarAccessExactBoardMretUserPrefix.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_aligned_mret_user_pmp_denial_from_incoming_state
    `{FloatOps} (initial_ram : RamState) (disk : gmap Z byte) sectors
    prefix prefix_boundaries s rom ram iret icsr cs target operand rd immediate op dest :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let phases := scalar_exact_board_pmp_csr_or_mret_phases initial_ram disk sectors in
  let mem := mkSailPhysicalMemory rom ram in
  let epc := ST.register_lookup mepc_reg s in
  let cause := exception_code ExcIllegalInstr in
  let delegated := bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s) (Z.to_N cause) in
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
  scalar_exact_board_bare_ram_fetch_domain 0x80000000 cs PrivM s ram ->
  scalar_priv_pmp_denied target PrivU ->
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = csr_satp cs ->
  satp_mode (csr_satp cs) = 0 ->
  Sail._get_Mstatus_SXL (ST.register_lookup mstatus_reg s) = MachineWord.N_to_word 2 2 ->
  Z.rem (bv_unsigned epc) 4 = 0 ->
  ram_word32 ram epc = scalar_priv_pmp_word target operand rd immediate op ->
  range_contains (vb_ram_base board) (vb_ram_size board) epc W4 = true ->
  pmp_check (csr_pmp cs) PrivU epc W4 AccFetch = true ->
  Sail.tvec_addr
    (if delegated then ST.register_lookup sail_stvec_reg s else ST.register_lookup sail_mtvec_reg s)
    (Z_to_bv 64 cause) = Some dest ->
  exists user trapped t_ret t_csr,
    sail_macro_schedule handle phases s0 (board_memory sys0)
      (prefix ++ [iret; icsr])
      (prefix_boundaries ++ [(false, user, mem, t_ret); (false, trapped, mem, t_csr)])
      trapped mem /\
    ST.register_lookup sail_priv_reg user = ST.User.
Proof.
  intros sys0 s0 phases mem epc cause delegated Hprefix Hexit_m Htick_m Hexit_u Htick_u HS Hactive
    Htrigger Hpriv Hmpp Hmpv Hu Halign Help Hmie Hpc Hword Hdomain Htarget
    Hsatp Hsatpmode Hsxl Hpc_u Hword_u Hrange Hpmp Hvec.
  assert (Hmpp_valid : bv_extract 11 2 (ST.register_lookup mstatus_reg s) <> Z_to_bv 2 2).
  { rewrite Hmpp. discriminate. }
  pose proof (scalar_exact_board_aligned_mret_phases_from_configured_state iret s rom ram cs
    Hexit_m Htick_m HS Hactive Htrigger Hpriv Hmpp_valid Hmpv Hu Halign Help Hmie Hpc Hword Hdomain) as Hmret.
  refine (scalar_exact_board_mret_user_pmp_denial_extends_configured_prefix
    initial_ram disk sectors prefix prefix_boundaries s mem iret icsr
    Hprefix Hmpp Hmret Hexit_u Htick_u _).
  intros user trace Hrun Huser.
  destruct Hdomain as (_ & Hrel & Hlegal & _ & _ & Htable & Hhtif & _).
  assert (Hbase : Sail.isRVC (@subrange_vec_dec 32 (ram_word32 ram epc) 15 0) = ST.returnM false).
  { rewrite <- sf_sail_word_agrees. apply sail_isRVC_ram_word_base.
    rewrite Hword_u. unfold scalar_priv_pmp_word.
    destruct immediate; [apply encode_csr_imm_low_two | apply encode_csr_reg_low_two]. }
  pose proof (scalar_exact_board_mret_prepares_user_bare_fetch_domain iret s rom ram cs user trace
    Hmret Hrun Hrel Hlegal Hsatp Hsatpmode Hsxl Htable Hhtif Hpc_u Hbase Hrange Hpmp) as Hdomain_u.
  exact (scalar_exact_board_aligned_mret_prepares_user_pmp_denial
    iret icsr s rom ram cs target operand rd immediate op dest user trace
    Hmret Hrun Huser Hmie Hpc_u Hword_u Htarget Hvec Hdomain_u).
Qed.
