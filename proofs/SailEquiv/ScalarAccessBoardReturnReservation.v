(** * Typed LR reservation frame for the actual matched-fetch xRET macros *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  PCBridge ClockBridge TryStepSuccess HartStateEquiv LrScEquiv FenceEquiv
  PrivEquiv_MretSret PrivEquiv_MretSretMacro ScalarAccessReturnBody
  ScalarAccessBoardReturn ScalarAccessBoardIntWrite ScalarAccessUpdateMip
  ScalarAccessPmaRangeComposition ScalarAccessSampledNoIrq SailIrqUpdate
  ScalarAccessBoardBoundary ScalarAccessFetchDataFrame SailScalarPhysicalBus SailPhysicalBus
  ScalarAccessBoardPostlude IrqEquivUpdateFull IrqEquivTimerProfile ScalarAccessRetiredMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Lemma scalar_return_hart_reservation h sret :
  hart_reservation (scalar_return_hart h sret) = hart_reservation h.
Proof.
  unfold scalar_return_hart. destruct sret.
  - destruct (exec_sret (hart_csr h)) as [[priv pc] cs]. reflexivity.
  - destruct (exec_mret (hart_csr h)) as [[priv pc] cs]. reflexivity.
Qed.

Local Lemma scalar_return_reservation_frame h s sret tlb ic fetched body :
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let body_in := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let returned := scalar_return_hart (set_icache (set_tlb h tlb) ic) sret in
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) ->
  (forall r, ST.R_bitvector_64 ST.mstatus <> r -> ST.R_bitvector_64 ST.hstatus <> r ->
    ST.R_Privilege ST.cur_privilege <> r -> ST.R_bitvector_64 ST.nextPC <> r ->
    ST.register_lookup r body = ST.register_lookup r body_in) ->
  R_sail_reservation (hart_reservation h) s ->
  R_sail_reservation (hart_reservation (set_csr returned (bump_counters true (hart_csr returned))))
    (tick_clock_state (successful_try_step_state body)).
Proof.
  intros sampled body_in returned Hfetch Hbody Hreservation.
  change (R_sail_reservation (hart_reservation returned) (tick_clock_state (successful_try_step_state body))).
  unfold returned. rewrite scalar_return_hart_reservation.
  change (R_sail_reservation (hart_reservation h) (tick_clock_state (successful_try_step_state body))).
  unfold R_sail_reservation in Hreservation |- *.
  rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
  rewrite Hbody by discriminate.
  unfold body_in, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
  rewrite Hfetch by discriminate.
  unfold sampled.
  now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
    by reflexivity.
Qed.

(** The original fetch and return certificates suffice to relate the reservation
    of any actual macro starting at the same board boundary. *)
Theorem scalar_sail_board_return_macro_preserves_reservation `{FloatOps}
    ram_size sys h s step_no (sret : bool) tlb ic fetched fetch_trace
    waiting final final_mem trace :
  let board := sail_rva20s64_board_config ram_size in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let h_read := set_icache (set_tlb h tlb) ic in
  let returned := scalar_return_hart h_read sret in
  let h_final := set_csr returned (bump_counters true (hart_csr returned)) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
    (sampled, mem) (ST.F_Base (scalar_return_raw sret)) (fetched, mem) fetch_trace ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) ->
  (sret = false ->
    hart_priv h = PrivM /\
    bv_extract 11 2 (csr_mstatus (hart_csr h)) <> Z_to_bv 2 2 /\
    bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
    bv_bit (csr_misa (hart_csr h)) 20 = true /\
    mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) /\
    epc_aligned (csr_misa (hart_csr h)) (csr_mepc (hart_csr h))) ->
  (sret = true ->
    (hart_priv h = PrivM \/
      (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TSR_bit = false)) /\
    bv_bit (csr_misa (hart_csr h)) 18 = true /\
    mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) /\
    epc_aligned (csr_misa (hart_csr h)) (csr_sepc (hart_csr h))) ->
  R_sail_reservation (hart_reservation h) s ->
  sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
    s mem waiting final final_mem trace ->
  R_sail_reservation (hart_reservation h_final) final.
Proof.
  intros board irqs mtime mem s_irq sampled h_read returned h_final
    Hboundary HS Hwait Hpending Hfetch Hfetch_frame Hmret Hsret Hreservation Hrun.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdevices Hcache Hcontrols Hsoftware].
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s mem
    Hrel HS Hdevices Hsoftware) as (tirq & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hpending) as (td & Hdispatch).
  set (body_in := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched body_in tlb ic
    Hirq_rel Hfetch_frame ltac:(intros; reflexivity))
    as (_ & Hlanding & Hbody_related & _ & _).
  destruct (scalar_return_body_state_certificate h_read body_in sret Hbody_related
    Hmret Hsret) as (body & tbody & Hexecute & _ & Hbody_hart & Hbody_frame).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hexecute) as Hphysical.
  assert (Hmisa_fetch : ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s).
  { rewrite Hfetch_frame by discriminate. unfold sampled, s_irq.
    rewrite sample_retirement_lookup_other by reflexivity.
    now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  assert (Hdecode : forall sd,
      ST.register_lookup sail_r_misa sd = ST.register_lookup sail_r_misa s ->
      exists tr, sail_run (with_registers reject_effects) (Sail.ext_decode (scalar_return_raw sret))
        sd (scalar_return_sail_instruction sret) sd tr).
  { intros sd _. rewrite scalar_return_decode_sail. eexists. constructor. }
  destruct (scalar_sail_base_write_active board mem s sampled fetched body step_no (scalar_return_raw sret)
    (scalar_return_sail_instruction sret) td fetch_trace tbody Hdecode Hmisa_fetch Hlanding
    Hdispatch Hfetch Hphysical) as (info & ta & Hactive_run).
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hactive_irq.
  assert (Hwait_return : hart_wait returned = false).
  { unfold returned, scalar_return_hart. destruct sret; exact Hwait. }
  assert (Hbody_active : ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt).
  { pose proof (R_hart_active returned _ Hbody_hart Hwait_return) as Hactive_pc.
    unfold put_sail_pc in Hactive_pc.
    now rewrite register_lookup_set_other in Hactive_pc by reflexivity. }
  assert (Hbody_no_trigger : ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None).
  { destruct (R_hart_boundary_rel returned (put_sail_pc body (sail_nextpc body)) Hbody_hart)
      as [_ Htrig _ _].
    rewrite <- Htrig. unfold put_sail_pc.
    symmetry. apply register_lookup_set_other. reflexivity. }
  destruct (sail_scalar_macro_retired_from_active board step_no false s mem s_irq body mem
    info tirq ta Hirq Hactive_irq Hactive_run Hbody_active Hbody_no_trigger) as (canonical_trace & Hmacro).
  destruct (sail_macro_step_deterministic (sail_scalar_physical_effects board)
    step_no false (fun _ => true) s mem false (tick_clock_state (successful_try_step_state body))
    mem canonical_trace waiting final final_mem trace Hmacro Hrun) as (_ & Heq & _).
  rewrite <- Heq.
  exact (scalar_return_reservation_frame h s sret tlb ic fetched body
    Hfetch_frame Hbody_frame Hreservation).
Qed.
