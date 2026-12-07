(** * Exact-PMA replay of raw Zbs BEXT instructions *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast Hart Decode FloatOps IntArith.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivTimerProfile
  IrqEquivUpdateFull MacroSchedule BExtEquiv_Zbs ScalarAccessBoardBitmanip
  ScalarAccessZbsBextDecode ScalarAccessZbsBextSourceDecode ScalarAccessBoardExactPmaZbbZbs
  ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_zbs_register_eval (raw : word32) b (h : HartState) :=
  eval_bitmanip_bin (scalar_zbs_register_op b)
    (read_xreg h (bv_extract 15 5 raw)) (read_xreg h (bv_extract 20 5 raw)).

Lemma scalar_exact_board_zbs_register_bext_decoded s raw :
  scalar_zbs_register_word raw ST.BEXT ->
  scalar_exact_board_bitmanip_decoded s raw (bv_extract 7 5 raw)
    (scalar_zbs_register_source raw ST.BEXT) (scalar_zbs_register_target raw ST.BEXT)
    (scalar_zbs_register_eval raw ST.BEXT).
Proof.
  intro Hfields. split.
  - exists (bv_extract 15 5 raw).
    unfold scalar_zbs_register_source, scalar_zbs_register_target, scalar_zbs_register_eval.
    apply ScalarZbsRegister. right; left. split; reflexivity.
  - split; [now apply scalar_zbs_register_source_decode |].
    exists s, []. split; [reflexivity |]. split; [|constructor].
    rewrite scalar_zbs_register_sail_decode_bext by exact Hfields. constructor.
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_zbs_register_bext_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists raw fetched trace,
    scalar_zbs_register_word raw ST.BEXT /\
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace).

Definition scalar_exact_board_decoded_bext_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists raw rd rs1 rs2 fetched trace,
    decode32 raw = Some (I_Bitmanip BmBEXT rd rs1 rs2) /\
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_zbs_register_bext_round i sys h s :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_zbs_register_bext_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final.
Proof.
  intros Hrelated (Hwait & Hticks & Hactive & Hdispatch & raw & fetched & trace & Hfields & Hfetch).
  apply (scalar_exact_board_bitmanip_round initial_ram disk sectors i sys h s Hrelated).
  refine (conj Hwait (conj Hticks (conj Hactive (conj Hdispatch _)))).
  exists raw, (bv_extract 7 5 raw), (scalar_zbs_register_source raw ST.BEXT),
    (scalar_zbs_register_target raw ST.BEXT), (scalar_zbs_register_eval raw ST.BEXT), fetched, trace.
  split; [now apply scalar_exact_board_zbs_register_bext_decoded | exact Hfetch].
Qed.

Theorem scalar_exact_board_decoded_bext_round i sys h s :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_decoded_bext_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final.
Proof.
  intros Hrelated
    (Hwait & Hticks & Hactive & Hdispatch & raw & rd & rs1 & rs2 & fetched & trace & Hdecode & Hfetch).
  apply (scalar_exact_board_zbs_register_bext_round i sys h s Hrelated).
  refine (conj Hwait (conj Hticks (conj Hactive (conj Hdispatch _)))).
  exists raw, fetched, trace. split; [|exact Hfetch].
  exact (proj1 (scalar_decoded_bext_fields raw rd rs1 rs2 Hdecode)).
Qed.

End Replay.
