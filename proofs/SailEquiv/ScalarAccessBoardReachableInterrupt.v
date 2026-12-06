(** * Pending interrupt macro from a reachable source-board state *)
From Stdlib Require Import Relations.Relation_Operators ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge HartStateEquiv MachineRegisterEquiv
  ScalarAccessBoardPendingInterrupt BoardMisaPreservation BoardMstatusSdPreservation
  ScalarMstatusModePreservation BoardMstatusGvaPreservation BoardTrapVectorModes SailPostlude
  ScalarAccessBoardBoundary IrqEquivPriorityDispatch SeqMacroOutcome SailMacro
  ScalarAccessSourceBoardMacro SailPhysicalBus SailScalarPhysicalBus ScalarAccessBoardBoundaryComposition
  DirectRelaxedHartStep BoundaryOutcomeAgreement.

Open Scope Z_scope.

(** Reachability supplies the stable architectural CSR conditions needed by
    the paired pending-interrupt macro. Current-PC legalization is an explicit
    premise for entry to the trap handler. *)
Theorem scalar_sail_board_pending_interrupt_from_reachable `{FloatOps}
    ram_size pc dtb ram disk sectors sys h s step_no irq :
  let board := sail_rva20s64_board_config ram_size in
  clos_refl_trans SysState
    (fun before after => exists ev, sys_step board before ev after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  sys_harts sys !! 0%nat = Some h ->
  R_scalar_board_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = Some irq ->
  legalize_epc (hart_pc h) = hart_pc h ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    (sail_target_of_source_irq (hart_csr h) (hart_priv h) irq) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h (sys_ram sys)
      (mkHartMacroObservation
        (HTrap true (interrupt_code irq) (Z_to_bv 64 0)) [])
      (apply_trap h true (interrupt_code irq) (Z_to_bv 64 0)) (sys_ram sys) /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) false final
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) false trace
      (HTrap true (interrupt_code irq) (Z_to_bv 64 0)) /\
    scalar_board_macro_execution board step_no sys h s
      (scalar_source_board_tick
        (scalar_source_board (apply_trap h true (interrupt_code irq) (Z_to_bv 64 0))
          sys (sys_ram sys)))
      (apply_trap h true (interrupt_code irq) (Z_to_bv 64 0)) final /\
    clos_refl_trans SysState
      (fun before after => sys_step board before EvSilent after)
      sys
      (scalar_source_board_tick
        (scalar_source_board (apply_trap h true (interrupt_code irq) (Z_to_bv 64 0))
          sys (sys_ram sys))) /\
    R_scalar_board_boundary
      (scalar_source_board_tick
        (scalar_source_board (apply_trap h true (interrupt_code irq) (Z_to_bv 64 0))
          sys (sys_ram sys)))
      (apply_trap h true (interrupt_code irq) (Z_to_bv 64 0)) final.
Proof.
  intros board Hreachable Hlookup Hboundary Hwait Hselected Hlegal Hfilter.
  pose proof (scalar_boundary_hart_related _ _ _ Hboundary) as Hrelated.
  pose proof (R_hart_machine_csrs _ _ Hrelated) as Hmachine_csrs.
  pose proof (reachable_system_misa_profile board pc dtb ram disk sectors sys
    Hreachable) as Hmisa_map.
  pose proof (reachable_system_scalar_mstatus_mode_legal board pc dtb ram disk sectors
    sys Hreachable) as Hmode_map.
  pose proof (reachable_system_mstatus_sd_synced board pc dtb ram disk sectors
    sys Hreachable) as Hsd_map.
  pose proof (reachable_system_trap_vector_modes_supported board pc dtb ram disk sectors
    sys Hreachable) as Hvector_map.
  pose proof (reachable_board_hart_gva_clear board pc dtb ram disk sectors
    sys Hreachable 0%nat h Hlookup) as Hgva.
  pose proof (Hmisa_map 0%nat h Hlookup) as Hmisa.
  pose proof (Hmode_map 0%nat h Hlookup) as Hmode.
  pose proof (Hsd_map 0%nat h Hlookup) as Hsd.
  destruct (Hvector_map 0%nat h Hlookup) as [Hmtvec Hstvec].
  unfold scalar_mstatus_mode_legal in Hmode.
  assert (HS : @eq_vec 1
      (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) s))
      ('b"1") = true).
  { change (@eq_vec 1
      (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg s))
      ('b"1") = true).
    rewrite (R_mc_misa _ _ Hmachine_csrs), Hmisa. vm_compute; reflexivity. }
  assert (Hmachine : forall (Ht : sail_target_of_source_irq
      (hart_csr h) (hart_priv h) irq = ST.Machine),
      (bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 \/
       bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1) /\
      bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
      bv_bit (csr_mstatus (hart_csr h)) 38 = false).
  { intros Ht. split.
    - now apply mtvec_mode_supported_values.
    - split; [exact (proj1 Hmode)|exact Hgva]. }
  assert (Hsupervisor : forall (Ht : sail_target_of_source_irq
      (hart_csr h) (hart_priv h) irq = ST.Supervisor),
      bv_extract 0 2 (csr_stvec (hart_csr h)) = Z_to_bv 2 0 \/
      bv_extract 0 2 (csr_stvec (hart_csr h)) = Z_to_bv 2 1).
  { intros _. now apply stvec_mode_supported_values. }
  destruct (scalar_sail_board_pending_interrupt_macro
      ram_size sys h s step_no irq Hboundary HS Hwait Hselected
      Hmachine Hsupervisor Hlegal Hsd Hfilter)
    as (final & trace & Hsource & Hsail & Hobs & Hexecution & Hschedule
      & Hboundary' & Hsource_unique & Hsail_unique).
  exists final, trace. split; [exact Hsource|]. split; [exact Hsail|].
  split; [exact Hobs|]. split; [exact Hexecution|]. split; [exact Hschedule|].
  exact Hboundary'.
Qed.
