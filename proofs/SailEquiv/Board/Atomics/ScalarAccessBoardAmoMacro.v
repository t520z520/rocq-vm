(** * Clocked AMO.W/D with a successful Bare RAM transaction *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  HartStateEquiv MachineRegisterEquiv XRegBridge FenceEquiv ClockBridge
  IrqEquivTimerProfile IrqEquivUpdateFull ScalarAccessBoardBoundary
  ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile
  ScalarAccessBoardLrMacro LrScEquiv ScalarAccessSourceRamTrace ScalarAccessDirectTranslationCache
  ScalarAccessBoardLrReservationState AmoEquivRam AmoEquiv_Op.
From RocqVM.ISA Require Import IntArith.
Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_amo_ram_width aw :
  (atomic_width_to_access aw = W4 /\ aw = AW4) \/
  (atomic_width_to_access aw = W8 /\ aw = AW8).
Proof. destruct aw; [left|right]; split; reflexivity. Qed.

Theorem scalar_sail_board_amo_macro_from_fetch `{FloatOps} ram_size sys h s step_no
    (raw : word32) (aw : AtomicWidth) (op : AmoOp) (aq rl : bool) rd rs1 rs2 tlb' ic fetch_bus :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let w := atomic_width_to_access aw in
  let source_insn := I_AMO aw op aq rl rd rs1 rs2 in
  let sail_insn := ST.AMO (sail_amoop_of_vm op, aq, rl, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w, ST.Regidx rd) in
  let eff := effective_priv cs priv AccAMO in
  let pa := read_xreg h rs1 in
  let old := sail_amo_old_word ram pa w in
  let value := vm_amo_return aw old in
  let data := read_xreg h rs2 in
  let ram_final := mem_write_bytes ram pa (word_to_le_bytes w (eval_amo aw op old data)) in
  let mem_final := mkSailPhysicalMemory rom ram_final in
  let transaction := (BusAMO pa w op data, BusOk old) in
  let txns := fetch_bus ++ [transaction] in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_reserved := set_reservation h_read (hart_reservation h) in
  let h_write := write_xreg h_reserved rd value in
  let retired := retire_to h_write (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram_final) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  translation_active cs eff = false ->
  is_aligned pa w = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  pmp_check (csr_pmp cs) eff pa w AccAMO = true ->
  pma_check_access cfg pa w AccAMO false false = Some pma_ram_attrs ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus fetch_bus ram ram /\
    exists fetched trace decode_trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched decode_trace) ->
  (forall body, R_hart h_read body -> scalar_board_controls_preserved s body ->
    ST.register_lookup sail_reservation_addr_reg body = ST.register_lookup sail_reservation_addr_reg s ->
    exists trace, sail_run handle (Sail.execute sail_insn)
      (body, mem) Sail.RETIRE_SUCCESS
      (sail_xwrite (scalar_sail_set_reservation body (hart_reservation h)) rd value, mem_final) trace) ->
  Forall scalar_ram_load_store_success fetch_bus ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram_final /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem_final trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final /\
    R_sail_reservation (hart_reservation h_final) final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv w source_insn sail_insn
    eff pa old value data ram_final mem_final transaction txns h_read h_reserved h_write retired
    h_final sys_final Hsize Hboundary HS Hwait Hnone Hbare Halign Hrange Hpmp Hpma
    Hfetch Hexec Hsuccess Hcy Hir.
  assert (Hkeep : set_reservation h_read (hart_reservation h) = h_read).
  { unfold h_read. now destruct h. }
  eapply (scalar_sail_board_atomic_macro_from_fetch_and_data_translation
     ram_size sys h s step_no raw source_insn sail_insn rd value (hart_reservation h)
     tlb' tlb' ic fetch_bus [transaction] ram_final Hsize Hboundary HS Hwait Hnone Hfetch);
    [ | | | |exact Hcy|exact Hir].
  - intros body Hrelated Hcontrols Hcache Hres.
    destruct (Hexec body Hrelated Hcontrols Hres) as [trace Hrun].
    exists body, trace. split; [exact Hcache|]. split; [intros; reflexivity|exact Hrun].
  - intros Hfetch_source Hsbuf.
    change (hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h
      (HRetired, HBus (fetch_bus ++ [transaction])) retired).
    unfold retired, h_write, h_reserved. rewrite Hkeep.
    replace (fetch_bus ++ [transaction]) with (fetch_bus ++ [] ++ [transaction]) by reflexivity.
    exact (@StepUsing_AMO H translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h fetch_bus [] 4 raw tlb' ic
      aw op aq rl rd rs1 rs2 pa tlb' pma_ram_attrs old Hwait Hnone Hfetch_source Hsbuf
      Halign (TransDirect_Bare cfg cs tlb' priv AccAMO pa Hbare) Hpmp Hpma).
  - exact (@BusTxns_Cons RamState bus (BusAMO pa w op data) (BusOk old)
      [] ram ram_final ram_final
      (Ram_AMO (vb_ram_base board) (vb_ram_size board) pa w op data ram aw Hrange (scalar_amo_ram_width aw))
      (@BusTxns_Nil RamState bus ram_final)).
  - apply Forall_app. split.
    + eapply Forall_impl; [|exact Hsuccess]. intros txn Htxn. exact (proj2 Htxn).
    + exact (@Forall_cons BusTxn (fun t => exists result, snd t = BusOk result)
        transaction [] (ex_intro _ old eq_refl) (@Forall_nil BusTxn _)).
Qed.

Definition scalar_sail_board_amo_d_macro_from_fetch `{FloatOps} ram_size sys h s step_no
    raw op aq rl rd rs1 rs2 tlb ic fetch_bus :=
  scalar_sail_board_amo_macro_from_fetch ram_size sys h s step_no
    raw AW8 op aq rl rd rs1 rs2 tlb ic fetch_bus.
