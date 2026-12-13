(** * Bare board fetch adapter for the integer-write macro *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SeqMacroOutcome HartStateEquiv XRegBridge
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge MacroSchedule SailBoardInputs
  IrqEquivUpdateFull BoundaryOutcomeAgreement ScalarAccessMacroObservation ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardIntWrite ScalarAccessBoardBareFetch BareFetch RamChunks StoreBuffer
  MisaPreservation IrqEquivTimerProfile FenceEquiv ScalarAccessBoardControls ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  DecodedBaseALU RvcBaseHalfwordFamilies StepEquiv.

Import ListNotations.
Open Scope Z_scope.

(** The actual Bare fetch determines the fetch transaction list, cache result,
    and generated `F_Base` result. The instruction's decode, execute, and
    source-step facts remain reusable obligations for the selected base op. *)
Theorem scalar_sail_board_bare_int_write_macro `{FloatOps} ram_size sys h s step_no
    (source_insn : Instr) (sail_insn : ST.instruction) rd value :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let pc := hart_pc h in
  let raw := ram_word32 ram pc in
  let hi := bv_add_Z pc 2 in
  let tlb' := hart_tlb h in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) pc (ram_half ram pc))
    hi (ram_half ram hi) in
  let txns := [ram_read_txn ram RFetch (pc, W2); ram_read_txn ram RFetch (hi, W2)] in
  let s_irq := sail_mip_before_callback s in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_write := write_xreg h_read rd value in
  let retired := retire_to h_write (bv_add_Z pc 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  4 <= ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  translation_active (hart_csr h) (hart_priv h) = false ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  bv_extract 0 2 raw = Z_to_bv 2 3 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp (hart_csr h)) (hart_priv h) pc W4 AccFetch = true ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  decode32 raw = Some source_insn ->
  Forall scalar_ram_load_store_success txns ->
  (forall fetched,
    ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      fetched sail_insn fetched trace) ->
  (forall sampled fetched result td tf te,
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) ->
    ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s ->
    ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
    sail_run (sail_scalar_physical_effects board)
      (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mkSailPhysicalMemory rom ram) None
      (sampled, mkSailPhysicalMemory rom ram) td ->
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (sampled, mkSailPhysicalMemory rom ram) (ST.F_Base raw)
      (fetched, mkSailPhysicalMemory rom ram) tf ->
    sail_run (sail_scalar_physical_effects board) (Sail.execute sail_insn)
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4),
        mkSailPhysicalMemory rom ram) Sail.RETIRE_SUCCESS
      (result, mkSailPhysicalMemory rom ram) te ->
    exists info trace, sail_run (sail_scalar_physical_effects board)
      (Sail.run_hart_active step_no) (sampled, mkSailPhysicalMemory rom ram)
      (ST.Step_Execute (Sail.RETIRE_SUCCESS, info))
      (result, mkSailPhysicalMemory rom ram) trace) ->
  (forall body, R_xregs h body ->
    exists trace, sail_run (with_registers reject_effects) (Sail.execute sail_insn)
      body Sail.RETIRE_SUCCESS (sail_xwrite body rd value) trace) ->
  (fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns) retired) ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s (mkSailPhysicalMemory rom ram) false final (mkSailPhysicalMemory rom ram) trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s (mkSailPhysicalMemory rom ram) false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final.
Proof.
  intros board cfg irqs mtime rom ram pc raw hi tlb' ic txns s_irq h_read h_write
    retired h_final sys_final Hsize Hboundary HS Hwait Hnone Hprofile Hsatp Hbare
    Halign Hword Hrange Hpmp Hlegal Hdecode Htrace Hactive Hexecute Hsource Hcycle Hretire.
  assert (Hfetch_opcode : forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) txns ram ram /\
    exists fetched tr,
      sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
        (sampled, mkSailPhysicalMemory rom ram) (ST.F_Base raw)
        (fetched, mkSailPhysicalMemory rom ram) tr /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg ->
        ST.register_lookup r fetched = ST.register_lookup r sampled)).
  { intros sampled Hsample Hcache Hcontrols Hmisa.
    destruct Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmte].
    destruct (scalar_sail_board_bare_fetch32 ram_size 0 h sampled rom ram
      ltac:(lia) Hsample
      (scalar_paging_registers_from_hart h sampled (hart_priv h) Hsample Hprofile Hsatp)
      Hbare Halign Hword Hrange Hpmp Hlegal Hpma Hhtif)
      as (Hsource_fetch & Hbus & tf & Hfetch).
    change (fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb' ic))
      in Hsource_fetch.
    rewrite Hdecode in Hsource_fetch.
    split; [exact Hsource_fetch|]. split; [exact Hbus|].
    exists sampled, tf. split; [exact Hfetch|]. split; [exact Hcache|].
    intros r _. reflexivity. }
  eapply scalar_sail_board_int_write_macro_from_fetch; eauto.
Qed.


(** Fully assembled decoded base-ALU case. Supplying the encoded instruction
    word selects the operation; the Sail decode, execute, source step, and
    two successful Bare RAM fetch requests are discharged here. *)
Theorem scalar_sail_board_bare_base_alu_macro `{FloatOps} ram_size sys h s step_no
    (c : BaseALU) rd :
  let board := sail_rva20s64_board_config ram_size in
  let pc := hart_pc h in
  let raw := ram_word32 (sys_ram sys) pc in
  4 <= ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  translation_active (hart_csr h) (hart_priv h) = false ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  bv_extract 0 2 raw = Z_to_bv 2 3 ->
  raw = encode_base_alu c rd ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp (hart_csr h)) (hart_priv h) pc W4 AccFetch = true ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) (sail_mip_before_callback s))
    (ST.register_lookup sail_priv_reg (sail_mip_before_callback s)) = ('b"0") ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) (sail_mip_before_callback s))
    (ST.register_lookup sail_priv_reg (sail_mip_before_callback s)) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct
      (board_to_platform_cfg board 0) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h (sys_ram sys)
      (mkHartMacroObservation HRetired
        [ram_read_txn (sys_ram sys) RFetch (pc, W2);
         ram_read_txn (sys_ram sys) RFetch (bv_add_Z pc 2, W2)])
      (set_sbuf (retire_to
        (write_xreg (set_icache (set_tlb h (hart_tlb h))
          (icache_insert_half (icache_insert_half (hart_icache h) pc
            (ram_half (sys_ram sys) pc)) (bv_add_Z pc 2)
            (ram_half (sys_ram sys) (bv_add_Z pc 2))))
          rd (base_alu_value c h)) (bv_add_Z pc 4)) []) (sys_ram sys) /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) false final
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s
      (scalar_source_board_tick
        (scalar_source_board
          (set_sbuf (retire_to
            (write_xreg (set_icache (set_tlb h (hart_tlb h))
              (icache_insert_half (icache_insert_half (hart_icache h) pc
                (ram_half (sys_ram sys) pc)) (bv_add_Z pc 2)
                (ram_half (sys_ram sys) (bv_add_Z pc 2))))
              rd (base_alu_value c h)) (bv_add_Z pc 4)) []) sys (sys_ram sys)))
      (set_sbuf (retire_to
        (write_xreg (set_icache (set_tlb h (hart_tlb h))
          (icache_insert_half (icache_insert_half (hart_icache h) pc
            (ram_half (sys_ram sys) pc)) (bv_add_Z pc 2)
            (ram_half (sys_ram sys) (bv_add_Z pc 2))))
          rd (base_alu_value c h)) (bv_add_Z pc 4)) []) final /\
    R_scalar_board_boundary
      (scalar_source_board_tick
        (scalar_source_board
          (set_sbuf (retire_to
            (write_xreg (set_icache (set_tlb h (hart_tlb h))
              (icache_insert_half (icache_insert_half (hart_icache h) pc
                (ram_half (sys_ram sys) pc)) (bv_add_Z pc 2)
                (ram_half (sys_ram sys) (bv_add_Z pc 2))))
              rd (base_alu_value c h)) (bv_add_Z pc 4)) []) sys (sys_ram sys)))
      (set_sbuf (retire_to
        (write_xreg (set_icache (set_tlb h (hart_tlb h))
          (icache_insert_half (icache_insert_half (hart_icache h) pc
            (ram_half (sys_ram sys) pc)) (bv_add_Z pc 2)
            (ram_half (sys_ram sys) (bv_add_Z pc 2))))
          rd (base_alu_value c h)) (bv_add_Z pc 4)) []) final.
Proof.
  intros board pc raw Hsize Hboundary HS Hwait Hnone Hprofile Hsatp Hbare
    Halign Hword Hraw Hrange Hpmp Hlegal Hcycle Hretire.
  destruct (encode_base_alu_decode c rd) as [Hvm Hsail].
  rewrite <- Hraw in Hvm, Hsail.
  assert (Hfetch_low : bv_extract 0 2 raw = Z_to_bv 2 3).
  { rewrite Hraw. apply encode_base_alu_low_two. }
  eapply scalar_sail_board_bare_int_write_macro with
    (source_insn := vm_base_alu c rd) (sail_insn := sail_base_alu c rd)
    (rd := rd) (value := base_alu_value c h).
  - exact Hsize.
  - exact Hboundary.
  - exact HS.
  - exact Hwait.
  - exact Hnone.
  - exact Hprofile.
  - exact Hsatp.
  - exact Hbare.
  - exact Halign.
  - exact Hfetch_low.
  - exact Hrange.
  - exact Hpmp.
  - exact Hlegal.
  - exact Hvm.
  - repeat (constructor; [apply scalar_ram_read_txn_success|]). constructor.
  - intros fetched _. exists [].
    change (sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      fetched (sail_base_alu c rd) fetched []).
    rewrite Hsail. constructor.
  - intros sampled fetched result td tf te Hframe Hmisa Hlanding Hdispatch Hfetch Hexec.
    eapply scalar_sail_base_write_active with
      (mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
      (sampled := sampled) (fetched := fetched) (result := result)
      (step_no := step_no) (raw := raw) (insn := sail_base_alu c rd)
      (td := td) (tf := tf) (te := te); try eassumption.
    intros sd _. exists [].
    change (sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      sd (sail_base_alu c rd) sd []).
    rewrite Hsail. constructor.
  - intros body HR. destruct (execute_base_alu_body reject_effects c h body rd HR)
      as [tr Hrun]. now exists tr.
  - intro Hfetch. eapply StepUsing_IntALU; [exact Hwait|exact Hnone|exact Hfetch|].
    destruct c; cbn [vm_base_alu base_alu_value].
    + left. do 3 eexists. now split.
    + right; left. do 3 eexists. now split.
    + right; right; right; left. do 3 eexists. now split.
    + left. do 3 eexists. now split.
    + right; right; left. do 3 eexists. now split.
    + right; right; left. do 3 eexists. now split.
  - exact Hcycle.
  - exact Hretire.
Qed.
