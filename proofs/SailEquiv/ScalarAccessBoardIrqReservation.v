(** * Reservation preservation across machine and supervisor interrupt macros *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  PCBridge ClockBridge LrScEquiv IrqEquivTrapBoundary IrqEquivSelect
  IrqEquivPriorityDispatch IrqEquivTimerProfile IrqEquivUpdateFull ScalarAccessUpdateMip
  ScalarAccessMachineIrqHandler ScalarAccessMachineIrqHart ScalarAccessSupervisorInterruptRun
  ScalarAccessBoardBoundary ScalarAccessBoardMachineIrq ScalarAccessBoardSupervisorIrq
  SailPhysicalBus SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Lemma scalar_irq_source_reservation h code :
  hart_reservation (apply_trap h true code (Z_to_bv 64 0)) = hart_reservation h.
Proof.
  unfold apply_trap.
  destruct (take_trap (hart_csr h) (hart_priv h) (hart_pc h) true code (Z_to_bv 64 0))
    as [[pm pc] cs].
  reflexivity.
Qed.

Local Lemma scalar_irq_sample_reservation s :
  ST.register_lookup sail_reservation_addr_reg
    (sample_retirement_state (sail_mip_before_callback s)) =
  ST.register_lookup sail_reservation_addr_reg s.
Proof.
  now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
    by reflexivity.
Qed.

Local Lemma scalar_irq_postlude_reservation s :
  ST.register_lookup sail_reservation_addr_reg (tick_clock_state (interrupt_try_step_state s)) =
  ST.register_lookup sail_reservation_addr_reg s.
Proof.
  rewrite tick_clock_lookup_other by reflexivity.
  unfold interrupt_try_step_state, put_sail_pc.
  now rewrite SailPostlude.sail_postlude_dispatch_lookup_other, register_lookup_set_other
    by reflexivity.
Qed.

Lemma scalar_machine_irq_reservation_frame h s irq :
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let next := apply_trap h true (interrupt_code irq) (Z_to_bv 64 0) in
  let inner := machine_irq_post_state (sail_interrupt_of irq) sampled (hart_pc h) in
  let final := tick_clock_state (interrupt_try_step_state (put_sail_nextpc inner (hart_pc next))) in
  R_sail_reservation (hart_reservation h) s ->
  R_sail_reservation (hart_reservation next) final.
Proof.
  intros sampled next inner final Hreservation.
  unfold R_sail_reservation in *. unfold final, next.
  rewrite scalar_irq_source_reservation, scalar_irq_postlude_reservation.
  unfold put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
  unfold inner. rewrite machine_irq_post_state_frame by discriminate.
  unfold sampled. now rewrite scalar_irq_sample_reservation.
Qed.

Lemma scalar_supervisor_irq_reservation_frame h s irq :
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let next := apply_trap h true (interrupt_code irq) (Z_to_bv 64 0) in
  let inner := supervisor_interrupt_store_state sampled (hart_priv h) (sail_pc sampled)
    (Sail.interruptType_bits_forwards (sail_interrupt_of irq)) in
  let final := tick_clock_state (interrupt_try_step_state (put_sail_nextpc inner (hart_pc next))) in
  R_sail_reservation (hart_reservation h) s ->
  R_sail_reservation (hart_reservation next) final.
Proof.
  intros sampled next inner final Hreservation.
  unfold R_sail_reservation in *. unfold final, next.
  rewrite scalar_irq_source_reservation, scalar_irq_postlude_reservation.
  unfold put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
  unfold inner. rewrite supervisor_interrupt_store_state_frame by discriminate.
  unfold sampled. now rewrite scalar_irq_sample_reservation.
Qed.

Local Lemma scalar_irq_reservation_from_canonical_run
    board step_no s mem canonical canonical_trace waiting final final_mem trace rsrv :
  sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
    s mem false canonical mem canonical_trace ->
  sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
    s mem waiting final final_mem trace ->
  R_sail_reservation rsrv canonical ->
  R_sail_reservation rsrv final.
Proof.
  intros Hcanonical Hrun Hreservation.
  destruct (sail_macro_step_deterministic (sail_scalar_physical_effects board)
    step_no false (fun _ => true) s mem false canonical mem canonical_trace
    waiting final final_mem trace Hcanonical Hrun) as (_ & Hstate & _).
  now rewrite <- Hstate.
Qed.

(** The actual generated macro reaches the reservation-preserving canonical
    machine interrupt state, by determinism of the same board handler. *)
Theorem scalar_sail_board_machine_irq_preserves_reservation `{FloatOps}
    ram_size sys h s step_no irq waiting final final_mem trace :
  let board := sail_rva20s64_board_config ram_size in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = Some irq ->
  sail_target_of_source_irq (hart_csr h) (hart_priv h) irq = ST.Machine ->
  (bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 \/
   bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  bv_bit (csr_mstatus (hart_csr h)) 39 = false ->
  bv_bit (csr_mstatus (hart_csr h)) 38 = false ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s) ST.Machine = ('b"0") ->
  R_sail_reservation (hart_reservation h) s ->
  sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
    s mem waiting final final_mem trace ->
  R_sail_reservation (hart_reservation (apply_trap h true (interrupt_code irq) (Z_to_bv 64 0))) final.
Proof.
  intros board irqs mtime mem Hboundary HS Hwait Hselected Htarget Hvec Hepc
    Hmpv Hgva Hsd Hfilter Hreservation Hrun.
  destruct (scalar_sail_board_machine_interrupt_macro ram_size sys h s step_no irq
    Hboundary HS Hwait Hselected Htarget Hvec Hepc Hmpv Hgva Hsd Hfilter)
    as (canonical_trace & _ & Hcanonical & _).
  eapply scalar_irq_reservation_from_canonical_run; [exact Hcanonical|exact Hrun|].
  exact (scalar_machine_irq_reservation_frame h s irq Hreservation).
Qed.

(** Delegated interrupts use the same frame through the supervisor handler. *)
Theorem scalar_sail_board_supervisor_irq_preserves_reservation `{FloatOps}
    ram_size sys h s step_no irq waiting final final_mem trace :
  let board := sail_rva20s64_board_config ram_size in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = Some irq ->
  sail_target_of_source_irq (hart_csr h) (hart_priv h) irq = ST.Supervisor ->
  (bv_extract 0 2 (csr_stvec (hart_csr h)) = Z_to_bv 2 0 \/
   bv_extract 0 2 (csr_stvec (hart_csr h)) = Z_to_bv 2 1) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s) ST.Supervisor = ('b"0") ->
  R_sail_reservation (hart_reservation h) s ->
  sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
    s mem waiting final final_mem trace ->
  R_sail_reservation (hart_reservation (apply_trap h true (interrupt_code irq) (Z_to_bv 64 0))) final.
Proof.
  intros board irqs mtime mem Hboundary HS Hwait Hselected Htarget Hvec Hepc
    Hsd Hfilter Hreservation Hrun.
  destruct (scalar_sail_board_supervisor_interrupt_macro ram_size sys h s step_no irq
    Hboundary HS Hwait Hselected Htarget Hvec Hepc Hsd Hfilter)
    as (canonical_trace & _ & Hcanonical & _).
  eapply scalar_irq_reservation_from_canonical_run; [exact Hcanonical|exact Hrun|].
  exact (scalar_supervisor_irq_reservation_frame h s irq Hreservation).
Qed.
