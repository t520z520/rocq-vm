(** * Low and high translation faults through the actual Sail exception delivery *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv MachineRegisterEquiv ClockBridge
  SeqMacroOutcome BoundaryOutcomeAgreement BareFetch RamChunks
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro
  ScalarAccessBoardTranslationProfile ScalarAccessSourceRamTrace
  ScalarAccessBoardLowFetchFault ScalarAccessBoardHighFetchFault
  ScalarAccessOrdinaryTrapHandler ScalarAccessBoardFaultBoundary
  ScalarAccessBoardSourceFaultDenial ScalarAccessBoardSourceTranslationFault
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan JumpAlignment
  IrqEquivTimerProfile.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_sail_fetch_exception (exc : Exception) : ST.ExceptionType :=
  match exc with
  | ExcInstrAccessFault => ST.E_Fetch_Access_Fault tt
  | _ => ST.E_Fetch_Page_Fault tt
  end.

Local Lemma scalar_sv39_fetch_walk_exception cfg cs eff va level table txns result err :
  sv39_ptw cfg cs eff AccFetch va level table txns result err ->
  forall exc, err = Some exc ->
    scalar_address_exception exc (scalar_sail_fetch_exception exc).
Proof.
  induction 1; intros exc Heq; try discriminate;
    try solve [inversion Heq; subst exc; constructor].
  now apply IHsv39_ptw.
Qed.

Lemma scalar_direct_fetch_translation_exception cfg cs tlb priv pc txns exc :
  translate_addr_direct cfg cs tlb priv AccFetch pc txns (TransFault exc) ->
  scalar_address_exception exc (scalar_sail_fetch_exception exc).
Proof.
  inversion 1; subst; try solve [constructor].
  eapply scalar_sv39_fetch_walk_exception; [eassumption|reflexivity].
Qed.

Local Lemma scalar_address_exception_unique exc a b :
  scalar_address_exception exc a -> scalar_address_exception exc b -> a = b.
Proof. destruct 1; inversion 1; reflexivity. Qed.

Section Requests.
Context (ram_size : Z) (h : HartState) (ram : RamState).
Let board := sail_rva20s64_board_config ram_size.
Let cfg := board_to_platform_cfg board 0.
Let pc := hart_pc h.
Let cs := hart_csr h.
Let priv := hart_priv h.
Let base := vb_ram_base board.
Let size := vb_ram_size board.
Let bus := ram_bus_step base size.

Inductive scalar_translated_fetch_fault_request : list BusTxn -> Exception -> vaddr -> TlbState -> Prop :=
| ScalarTranslatedLowFetchFault walk exc :
    (Z.rem (bv_unsigned pc) 4 = 0 \/ Z.rem (bv_unsigned pc) 4 = 2) ->
    translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc walk (TransFault exc) ->
    bus_txns_step bus walk ram ram ->
    scalar_translated_fetch_fault_request walk exc pc (hart_tlb h)
| ScalarTranslatedHighFetchFault low high exc pa tlb1 :
    Z.rem (bv_unsigned pc) 4 = 2 ->
    is_compressed (ram_half ram pa) = false ->
    translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc low (TransOk pa tlb1) ->
    translate_addr_direct cfg cs tlb1 priv AccFetch (bv_add_Z pc 2) high (TransFault exc) ->
    bus_txns_step bus low ram ram ->
    bus_txns_step bus high ram ram ->
    range_contains base size pa W2 = true ->
    pmp_check (csr_pmp cs) priv pa W2 AccFetch = true ->
    scalar_translated_fetch_fault_request ((low ++ [ram_read_txn ram RFetch (pa, W2)]) ++ high)
      exc (bv_add_Z pc 2) tlb1.
End Requests.

Theorem scalar_sail_board_translation_fetch_fault_macro `{FloatOps}
    ram_size sys h s step_no txns exc fva tlb' :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let rom := sys_rom sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let code := exception_code exc in
  let outcome := HTrap false code fva in
  let delegated := (negb (bool_decide (priv = PrivM)) &&
    bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let target_priv := if delegated then ST.Supervisor else ST.Machine in
  let htrap := apply_trap (set_tlb h tlb') false code fva in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_misa_c_enabled s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pte_pma_denial_reflects_to_sail cfg ->
  scalar_translated_fetch_fault_request ram_size h ram txns exc fva tlb' ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    target_priv = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation outcome txns) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace outcome /\
    scalar_board_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_board_boundary sys_final htrap final.
Proof.
  intros board cfg irqs mtime ram rom handle mem bus cs priv code outcome delegated vec
    target_priv htrap sys_final Hsize Hboundary HS HC Hwait Hnone Hpaging Hsatp Hlegal
    Hreflect Hrequest HEPC Hsd Hmachine Hvec Hclock.
  assert (Hkind : scalar_address_exception exc (scalar_sail_fetch_exception exc)).
  { destruct Hrequest; eapply scalar_direct_fetch_translation_exception; eassumption. }
  eapply (scalar_sail_board_fetch_fault_macro_from_fetch ram_size sys h s step_no txns
    exc (scalar_sail_fetch_exception exc) fva tlb' Hboundary HS Hwait Hnone Hkind);
    try eassumption.
  - intros sampled Hhart Hcache Hcontrols.
    assert (HC' : sail_misa_c_enabled sampled).
    { unfold sail_misa_c_enabled in *.
      pose proof (R_mc_misa _ _ (R_hart_machine_csrs _ _
        (scalar_boundary_hart_related _ _ _ Hboundary))) as Hmisa.
      now rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hhart)), <- Hmisa. }
    destruct Hrequest as [walk fault Hrem Hsource Hbus' |
      low high fault pa tlb1 Hrem Hbase Hlow Hhigh Hlow_bus Hhigh_bus Hrange Hpmp].
    + assert (Halignment : Z.rem (bv_unsigned (hart_pc h)) 4 = 0 \/
        (Z.rem (bv_unsigned (hart_pc h)) 4 = 2 /\ sail_misa_c_enabled sampled)).
      { destruct Hrem; auto. }
      destruct (scalar_sail_board_low_fetch_translation_fault ram_size 0 h sampled rom ram walk fault
        Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hreflect Halignment Hsource Hbus')
        as (Hsource_fetch & trace & context & Hfetch & _ & kind & Hkind' & ->).
      rewrite (scalar_address_exception_unique _ _ _ Hkind' Hkind) in Hfetch.
      split; [exact Hsource_fetch|]. split; [exact Hbus'|].
      exists sampled, trace. split; [exact Hfetch|]. split.
      * now replace (set_tlb h (hart_tlb h)) with h by (destruct h; reflexivity).
      * exact (conj Hcache (fun _ _ => eq_refl)).
    + destruct (scalar_sail_board_high_fetch_translation_fault ram_size 0 h sampled rom ram
        pa tlb1 low high fault Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hreflect
        Hrem HC' Hbase Hlow Hhigh Hlow_bus Hhigh_bus Hrange Hpmp)
        as (Hsource_fetch & Hbus' & fetched & trace & context & Hfetch & _ &
          Hrelated & Hcache' & Hframe & kind & Hkind' & ->).
      rewrite (scalar_address_exception_unique _ _ _ Hkind' Hkind) in Hfetch.
      split; [exact Hsource_fetch|]. split; [exact Hbus'|].
      exists fetched, trace. exact (conj Hfetch (conj Hrelated (conj Hcache' Hframe))).
  - destruct Hrequest as [walk fault Hrem Hsource Hbus' |
      low high fault pa tlb1 Hrem Hbase Hlow Hhigh Hlow_bus Hhigh_bus Hrange Hpmp].
    + exact (scalar_sail_board_fault_translation_trace_success ram_size 0 cs (hart_tlb h)
        priv AccFetch (hart_pc h) walk fault ram Hsize Hsource Hbus').
    + repeat rewrite Forall_app. repeat split.
      * eapply scalar_direct_success_translation_load_store_trace; exact Hlow.
      * constructor; [apply scalar_ram_read_txn_success|constructor].
      * exact (scalar_sail_board_fault_translation_trace_success ram_size 0 cs tlb1
          priv AccFetch (bv_add_Z (hart_pc h) 2) high fault ram Hsize Hhigh Hhigh_bus).
Qed.
