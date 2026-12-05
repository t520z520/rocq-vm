From Stdlib Require Import List ZArith.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Decode CSR FloatOps Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SeqMacro
  PCBridge HartStateEquiv InitHartEquiv InitBootArgsEquiv FetchWitness BareFetch
  StoreBuffer RamReadAdapter StepEquiv ClockBridge SailRunDeterminism
  WfiEquiv WfiEquiv_EntryMacro PrivEquiv_MretSretMacro.

Import ListNotations.
Open Scope Z_scope.

(* Concrete machine-mode WFI boot fixture.  The instruction is WFI and the
   configured memory and interrupt state are deliberately quiet. *)
Definition wfi_agree_hart := init_hart_state entry sail_boot_dtb 0%nat.
Definition wfi_agree_regs := sail_boot_state [ram_region] entry sail_boot_dtb 0%nat.
Definition wfi_agree_ram :=
  load_bytes_at entry (map (Z_to_bv 8) [0x73; 0; 0x50; 0x10]) empty_ram.
Definition wfi_agree_bus := ram_bus_step 0x80000000 0x1000.
Definition wfi_agree_handler :=
  with_registers_and_bus (with_plain_ram_reads 0x80000000 0x1000 reject_effects).

Lemma wfi_agree_initial_boundary :
  R_bare_boundary wfi_agree_hart wfi_agree_regs /\
  hart_tlb wfi_agree_hart = ∅ /\ hart_icache wfi_agree_hart = ∅.
Proof.
  split; [apply sail_boot_bare_boundary |]. split; reflexivity.
Qed.

(* Construct the actual RAM-backed macro step.  In particular, this proof
   applies [Step_WFI] from the current Hart.v and ends at [enter_wfi], whose
   PC remains at the WFI instruction while the hart is parked. *)
Lemma wfi_actual_vm_macro :
  exists h',
    @hart_seq_macro_step SailFloatOps sail_rva20s64_platform empty_irq_lines
      (Z_to_bv 64 0) RamState wfi_agree_bus wfi_agree_hart wfi_agree_ram
      (fetch32_txns wfi_agree_ram entry) h' wfi_agree_ram /\
    hart_pc h' = entry /\ hart_wait h' = true /\
    csr_mcycle (hart_csr h') = bv_add_Z (csr_mcycle (hart_csr wfi_agree_hart)) 1 /\
    csr_minstret (hart_csr h') = csr_minstret (hart_csr wfi_agree_hart).
Proof.
  destruct (fetch32_bare_ram sail_rva20s64_platform wfi_agree_hart wfi_agree_ram
    0x80000000 0x1000) as (ic & Hfetch & Hbus).
  1-7: vm_compute; first [reflexivity | split; [reflexivity | discriminate]].
  assert (Hinstruction : decode32 (ram_word32 wfi_agree_ram entry) = Some I_WFI)
    by (vm_compute; reflexivity).
  change (fetch_instr sail_rva20s64_platform wfi_agree_hart
    (fetch32_txns wfi_agree_ram entry)
    (FetchOk 4 (ram_word32 wfi_agree_ram entry)
      (decode32 (ram_word32 wfi_agree_ram entry))
      (hart_tlb wfi_agree_hart) ic)) in Hfetch.
  rewrite Hinstruction in Hfetch.
  assert (Hstep : @hart_step SailFloatOps sail_rva20s64_platform empty_irq_lines
      (Z_to_bv 64 0) wfi_agree_hart (HBus (fetch32_txns wfi_agree_ram entry))
      (enter_wfi sail_rva20s64_platform
        (set_icache (set_tlb wfi_agree_hart (hart_tlb wfi_agree_hart)) ic) 4)).
  { eapply Step_WFI.
    - vm_compute; reflexivity.
    - vm_compute; reflexivity.
    - exact Hfetch.
    - left; vm_compute; reflexivity. }
  set (h1 := enter_wfi sail_rva20s64_platform
        (set_icache (set_tlb wfi_agree_hart (hart_tlb wfi_agree_hart)) ic) 4).
  exists (set_sbuf h1 []). split.
  - replace (fetch32_txns wfi_agree_ram entry) with
      (hart_event_txns (HBus (fetch32_txns wfi_agree_ram entry)) ++ map drain_txn (hart_sbuf h1))
      by reflexivity.
    econstructor; [reflexivity | now constructor | exact Hbus | constructor].
  - split; [|split; [|split]].
    + unfold h1, enter_wfi, tick_waiting_hart. vm_compute; reflexivity.
    + unfold h1, enter_wfi, tick_waiting_hart. vm_compute; reflexivity.
    + unfold h1, enter_wfi, tick_waiting_hart. vm_compute; reflexivity.
    + unfold h1, enter_wfi, tick_waiting_hart. vm_compute; reflexivity.
Qed.

Module SI := ST.Interface.
Local Definition observe_sail_wfi (waiting : bool) (sr : ST.regstate * RamState)
    (_ : list (SI.iEvent (fun _ => ST.exception))) : option (bool * Z * Z * Z * bool) :=
  let s := fst sr in
  Some (waiting, bv_unsigned (sail_pc s),
    bv_unsigned (ST.register_lookup ClockBridge.sail_mcycle_reg s),
    bv_unsigned (ST.register_lookup ClockBridge.sail_minstret_reg s),
    clock_gate s (ST.register_lookup ClockBridge.sail_priv_reg s)).

Local Lemma wfi_handler_frames_ram T oc sr v sr' :
  wfi_agree_handler T oc sr = Some (v, sr') -> snd sr' = snd sr.
Proof.
  destruct sr as [s ram]. destruct oc; cbn [wfi_agree_handler
    with_registers_and_bus with_plain_ram_reads reject_effects]; intro H;
    try discriminate H; try solve [inversion H; reflexivity].
  match type of H with
  | context [plain_ram_read_access ?base ?size ?req] =>
    destruct (plain_ram_read_access base size req) as [[[pa w] kind]|]
  end; inversion H; reflexivity.
Qed.

Local Lemma wfi_agree_try_step exit_wait :
  exists s' tr,
    sail_run wfi_agree_handler (Sail.try_step 0 exit_wait)
      (wfi_agree_regs, wfi_agree_ram) true (s', wfi_agree_ram) tr /\
    bv_unsigned (sail_pc s') = 0x80000000 /\
    bv_unsigned (ST.register_lookup ClockBridge.sail_mcycle_reg s') = 0 /\
    bv_unsigned (ST.register_lookup ClockBridge.sail_minstret_reg s') = 0 /\
    clock_gate s' (ST.register_lookup ClockBridge.sail_priv_reg s') = true.
Proof.
  assert (Hobserved : observe_run observe_sail_wfi
      (run_sail 1024 wfi_agree_handler (Sail.try_step 0 exit_wait)
        (wfi_agree_regs, wfi_agree_ram)) = Some (true, 0x80000000, 0, 0, true)).
  { destruct exit_wait; vm_compute; reflexivity. }
  apply observe_run_success in Hobserved as (res & [s' b'] & tr & Hrun & Hpc).
  cbn in Hpc. injection Hpc as Hwaiting Hpc Hcycle Hret Hclock. subst res.
  pose proof (run_sail_sound _ _ _ _ _ _ _ Hrun) as Hsail.
  pose proof (sail_run_preserves snd wfi_agree_handler wfi_handler_frames_ram
    _ _ _ _ _ Hsail) as Hram. cbn in Hram. subst b'.
  exists s', tr. repeat split; assumption.
Qed.

Local Lemma wfi_agree_sail_macro exit_wait :
  exists s' tr,
    sail_macro_step wfi_agree_handler 0 exit_wait (fun _ => true)
      wfi_agree_regs wfi_agree_ram true s' wfi_agree_ram tr /\
    sail_pc s' = entry /\
    bv_unsigned (ST.register_lookup ClockBridge.sail_mcycle_reg s') = 1 /\
    bv_unsigned (ST.register_lookup ClockBridge.sail_minstret_reg s') = 0.
Proof.
  destruct (wfi_agree_try_step exit_wait) as
    (s' & tr & Hsail & Hpc & Hcycle & Hret & Hclock).
  destruct (sail_tick_clock_exact reject_effects s') as [tr_tick Htick].
  assert (Htick_bus : sail_run wfi_agree_handler (Sail.tick_clock tt)
    (s', wfi_agree_ram) tt (tick_clock_state s', wfi_agree_ram) tr_tick).
  { eapply (sail_run_embed (with_registers reject_effects) wfi_agree_handler
      (fun r => (r, wfi_agree_ram))); [|exact Htick].
    intros T oc s v s1 Hr. destruct oc;
      cbn [with_registers reject_effects] in Hr; try discriminate Hr;
      inversion Hr; reflexivity. }
  exists (tick_clock_state s'), (tr ++ tr_tick ++ []).
  split.
  - unfold sail_macro_step, sail_macro_program.
    eapply sail_run_bind; [exact Hsail |].
    eapply sail_run_bind; [exact Htick_bus | constructor].
  - split.
    + unfold sail_pc. rewrite tick_clock_lookup_other by reflexivity. now apply bv_eq.
    + split.
      * rewrite tick_clock_mcycle, Hclock.
        assert (Hcy0 : ST.register_lookup ClockBridge.sail_mcycle_reg s' = Z_to_bv 64 0)
          by (apply bv_eq; exact Hcycle).
        rewrite Hcy0. reflexivity.
      * now rewrite tick_clock_preserves_minstret.
Qed.

(* The concrete RAM macro outcomes agree on the architectural wait and PC
   projections.  The Sail branch includes its scheduled clock tick; the VM
   branch's [enter_wfi] accounts for the corresponding waiting cycle. *)
Theorem wfi_machine_macro_agreement exit_wait :
  exists h' s' tr ts,
    R_bare_boundary wfi_agree_hart wfi_agree_regs /\
    @hart_seq_macro_step SailFloatOps sail_rva20s64_platform empty_irq_lines
      (Z_to_bv 64 0) RamState wfi_agree_bus wfi_agree_hart wfi_agree_ram
      ts h' wfi_agree_ram /\
    sail_macro_step wfi_agree_handler 0 exit_wait (fun _ => true)
      wfi_agree_regs wfi_agree_ram true s' wfi_agree_ram tr /\
    hart_pc h' = sail_pc s' /\ hart_wait h' = true /\
    csr_mcycle (hart_csr h') = ST.register_lookup ClockBridge.sail_mcycle_reg s' /\
    csr_minstret (hart_csr h') = ST.register_lookup ClockBridge.sail_minstret_reg s'.
Proof.
  destruct wfi_actual_vm_macro as (h' & Hvm & Hpc & Hwait & Hcy & Hret).
  destruct (wfi_agree_sail_macro exit_wait)
    as (s' & tr & Hsail & Hsailpc & Hsailcy & Hsailret).
  exists h', s', tr, (fetch32_txns wfi_agree_ram entry).
  split; [apply sail_boot_bare_boundary |].
  split; [exact Hvm |].
  split; [exact Hsail |].
  split; [rewrite Hpc, Hsailpc; reflexivity |].
  split; [exact Hwait |].
  split.
  - rewrite Hcy. apply bv_eq.
    change (1 = bv_unsigned (ST.register_lookup ClockBridge.sail_mcycle_reg s')).
    symmetry. exact Hsailcy.
  - rewrite Hret. apply bv_eq.
    change (0 = bv_unsigned (ST.register_lookup ClockBridge.sail_minstret_reg s')).
    symmetry. exact Hsailret.
Qed.

(* The same clean boundary refutes a fixed no-tick policy while the
   correspondence observes mcycle. *)
Theorem wfi_machine_macro_without_tick_disagrees exit_wait :
  exists h' ts,
    R_hart wfi_agree_hart wfi_agree_regs /\
    @hart_seq_macro_step SailFloatOps sail_rva20s64_platform empty_irq_lines
      (Z_to_bv 64 0) RamState wfi_agree_bus wfi_agree_hart wfi_agree_ram
      ts h' wfi_agree_ram /\
    (forall wait s' ram' tr,
      sail_macro_step wfi_agree_handler 0 exit_wait (fun _ => false)
        wfi_agree_regs wfi_agree_ram wait s' ram' tr -> ~ R_hart h' s').
Proof.
  destruct wfi_actual_vm_macro as (h' & Hvm & _ & _ & Hvmcy & _).
  destruct (wfi_agree_try_step exit_wait) as (sw & tw & Htry & _ & Hsailcy & _).
  assert (Hmacro : sail_macro_step wfi_agree_handler 0 exit_wait (fun _ => false)
    wfi_agree_regs wfi_agree_ram true sw wfi_agree_ram (tw ++ [])).
  { unfold sail_macro_step, sail_macro_program.
    eapply sail_run_bind; [exact Htry | constructor]. }
  exists h', (fetch32_txns wfi_agree_ram entry).
  split.
  - apply R_bare_boundary_hart, sail_boot_bare_boundary.
  - split; [exact Hvm |].
    intros wait s' ram' tr Hsail Hrel.
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsail Hmacro)
      as (_ & Hstate & _ & _).
    subst s'.
    pose proof (f_equal bv_unsigned (R_hart_mcycle h' sw Hrel)) as Hcycle.
    rewrite Hvmcy in Hcycle.
    change (1 = bv_unsigned (ST.register_lookup ClockBridge.sail_mcycle_reg sw)) in Hcycle.
    rewrite Hsailcy in Hcycle.
    change (1 = 0) in Hcycle. discriminate.
Qed.

Local Definition saved_wfi_info : ST.instr_info :=
  {| ST.instr_info_fetch_privilege := ST.Machine;
     ST.instr_info_fetch_trigger_reentrance := false;
     ST.instr_info_fetched_instruction := ST.WFI tt;
     ST.instr_info_executed_instruction := Some (ST.WFI tt);
     ST.instr_info_instbits := Z_to_bv 32 0x10500073;
     ST.instr_info_compressed := false |}.
Local Definition wrong_saved_regs :=
  put_sail_nextpc (sail_wfi_wait_state wfi_agree_regs saved_wfi_info)
    (Z_to_bv 64 0x80000008).
Local Definition waiting_hart := set_wait wfi_agree_hart true.
Local Definition forced_exit := with_wfi_exit empty_irq_lines true.
Local Definition woken_hart := step_waiting_wfi forced_exit (Z_to_bv 64 0) waiting_hart.
Local Definition inspect_wake_pc (w : bool) (sr : ST.regstate * RamState)
    (_ : list (ST.Interface.iEvent (fun _ => ST.exception))) : option (bool * Z) :=
  Some (w, bv_unsigned (sail_pc (fst sr))).

Theorem unsafe_wfi_saved_target_refutes_architectural_match :
  R_hart waiting_hart wrong_saved_regs /\
  @hart_seq_macro_step SailFloatOps sail_rva20s64_platform forced_exit
    (Z_to_bv 64 0) RamState wfi_agree_bus waiting_hart wfi_agree_ram
    [] woken_hart wfi_agree_ram /\
  (forall w s' ram' tr,
    sail_macro_step wfi_agree_handler 0 true (fun _ => true)
      wrong_saved_regs wfi_agree_ram w s' ram' tr ->
    ~ R_hart woken_hart s').
Proof.
  split.
  - apply R_hart_put_sail_nextpc, R_hart_set_wfi_wait, R_bare_boundary_hart.
    exact (proj1 wfi_agree_initial_boundary).
  - split.
    + change (@hart_seq_macro_step SailFloatOps sail_rva20s64_platform forced_exit
        (Z_to_bv 64 0) RamState wfi_agree_bus waiting_hart wfi_agree_ram
        (hart_event_txns HInternal ++ map drain_txn (hart_sbuf woken_hart))
        (set_sbuf woken_hart []) wfi_agree_ram).
      econstructor; [reflexivity | apply BoundaryWait; reflexivity | constructor | constructor].
    + assert (Hobs : observe_run inspect_wake_pc
        (run_sail 1024 wfi_agree_handler
          (sail_macro_program 0 true (fun _ => true))
          (wrong_saved_regs, wfi_agree_ram)) = Some (false, 0x80000008)).
      { vm_compute. reflexivity. }
      apply observe_run_success in Hobs as (result & [s0 ram0] & tr0 & Hrun & Hpc).
      cbn in Hpc. injection Hpc as Hresult Hpc. subst result.
      pose proof (run_sail_sound _ _ _ _ _ _ _ Hrun) as Hknown.
      change (sail_macro_step wfi_agree_handler 0 true (fun _ => true)
        wrong_saved_regs wfi_agree_ram false s0 ram0 tr0) in Hknown.
      intros w s' ram' tr Hsail Hrel.
      destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsail Hknown)
        as (_ & -> & _ & _).
      pose proof (R_hart_pc _ _ Hrel) as Hpc_rel. unfold R_pc in Hpc_rel.
      rewrite <- Hpc_rel in Hpc. vm_compute in Hpc. discriminate.
Qed.
