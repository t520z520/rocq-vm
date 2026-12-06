(** * Translated compressed integer retirement with the board clock *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge FenceEquiv
  SeqMacroOutcome BoundaryOutcomeAgreement RamChunks BareFetch SailIrqUpdate
  ScalarAccessMacroObservation ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessUpdateMip
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  JumpAlignment RvcDecode RvcAddiComposition DecodedBaseALU ExecEquiv_Upper IrqEquivTimerProfile IrqEquivUpdateFull
  ScalarAccessBoardIntWrite ScalarAccessFetchRvc ScalarAccessFetchAlignedRvc ScalarAccessActiveRvc.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_rvc_fetch_permitted base size cs priv (pc : vaddr) pa : Prop :=
  (Z.rem (bv_unsigned pc) 4 = 0 /\ range_contains base size pa W4 = true /\
    pmp_check (csr_pmp cs) priv pa W4 AccFetch = true) \/
  (Z.rem (bv_unsigned pc) 4 = 2 /\ range_contains base size pa W2 = true /\
    pmp_check (csr_pmp cs) priv pa W2 AccFetch = true).

Theorem scalar_sail_board_rvc_int_write_macro `{FloatOps} ram_size sys h s step_no
    insn body rd pa tlb' walk :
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
  let lo := ram_half ram pa in
  let ic := icache_insert_half (hart_icache h) pa lo in
  let txns := walk ++ [ram_read_txn ram RFetch (pa, W2)] in
  let h_final := set_sbuf (retire_rvc_body h body rd tlb' ic) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_misa_c_enabled s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_compressed lo = true ->
  decode16 lo = Some (vm_rvc_body body rd) ->
  (forall fetched, sail_misa_c_enabled fetched ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode_compressed lo)
      fetched insn fetched trace) ->
  Sail.execute insn = ST.returnM (ST.ExecuteAs (sail_rvc_body body rd)) ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch (hart_pc h) walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  scalar_rvc_fetch_permitted (vb_ram_base board) (vb_ram_size board) cs priv (hart_pc h) pa ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv lo ic txns h_final
    sys_final Hsize Hboundary Hpaging Hsatp HS HC Hwait Hnone Hlegal Hcompressed Hdecode
    Hdecode_run Hlower Htrans Hwalk Hpermitted Hcy Hir.
  eapply (scalar_sail_board_int_write_macro_from_fetch ram_size sys h s step_no 2
    (BitOps.zext32 lo) (vm_rvc_body body rd) (sail_rvc_body body rd) (ST.F_RVC lo)
    rd (rvc_body_value body h) tlb' ic txns Hboundary HS Hwait Hnone); try eassumption.
  - intros sampled Hhart Hcache Hcontrols Hmisa.
    assert (HC' : sail_misa_c_enabled sampled).
    { unfold sail_r_misa in Hmisa. unfold sail_misa_c_enabled, SailPostlude.sail_misa_reg in *. now rewrite Hmisa. }
    destruct Hpermitted as [(Halign & Hrange & Hpmp)|(Halign & Hrange & Hpmp)].
    1: pose proof (scalar_sail_board_aligned_rvc_fetch_from_source ram_size 0 h sampled rom ram pa tlb' walk
        Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Halign HC' Hcompressed
        Htrans Hwalk Hrange Hpmp) as Hmatched.
    2: pose proof (scalar_sail_board_rvc_fetch_from_source ram_size 0 h sampled rom ram pa tlb' walk
        Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Halign HC' Hcompressed
        Htrans Hwalk Hrange Hpmp) as Hmatched.
    all: destruct Hmatched as (Hsource & Hbus & fetched & tf & Hfetch & _ & Hcache' & Hframe).
    all: change (fetch_instr_direct cfg h txns (FetchOk 2 (BitOps.zext32 lo) (decode16 lo) tlb' ic))
      in Hsource.
    all: rewrite Hdecode in Hsource; split; [exact Hsource|]; split; [exact Hbus|];
      exists fetched, tf; split; [exact Hfetch|]; now split.
  - intros sampled fetched result td tf te _ Hmisa Hlanding Hdispatch Hfetch Hexec.
    assert (HC' : sail_misa_c_enabled fetched).
    { unfold sail_r_misa in Hmisa. unfold sail_misa_c_enabled, SailPostlude.sail_misa_reg in *. now rewrite Hmisa. }
    assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
    { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
    destruct (sail_scalar_run_hart_active_rvc_redirect board mem sampled fetched step_no lo insn
      (sail_rvc_body body rd) Sail.RETIRE_SUCCESS result false td [] tf te
      HC' (Hdecode_run fetched HC') Hlower Hdispatch Hreenter Hfetch Hlanding Hexec) as (tr & Hrun).
    exists (active_rvc_redirect_info lo sampled insn (sail_rvc_body body rd) false), tr.
    exact Hrun.
  - intros sd. apply execute_rvc_body.
  - intro Hfetch. destruct body as [c|imm].
    + eapply StepUsing_IntALU; [exact Hwait|exact Hnone|exact Hfetch|].
      destruct c; cbn [vm_rvc_body vm_base_alu rvc_body_value base_alu_value].
      * left. do 3 eexists. now split.
      * right; left. do 3 eexists. now split.
      * right; right; right; left. do 3 eexists. now split.
      * left. do 3 eexists. now split.
      * right; right; left. do 3 eexists. now split.
      * right; right; left. do 3 eexists. now split.
    + exact (StepUsing_UpperImm _ _ _ cfg irqs mtime h txns 2 (BitOps.zext32 lo) tlb' ic rd
        (upper_imm imm) false Hwait Hnone Hfetch).
  - unfold txns. apply Forall_app. split.
    + eapply scalar_direct_success_translation_load_store_trace; eassumption.
    + constructor; [apply scalar_ram_read_txn_success|constructor].
Qed.

Corollary scalar_sail_board_c_addi_macro `{FloatOps} ram_size sys h s step_no
    (imm : bv 6) rd pa tlb' walk :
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
  let lo := ram_half ram pa in
  let body := RvcBaseALU (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd) in
  let ic := icache_insert_half (hart_icache h) pa lo in
  let txns := walk ++ [ram_read_txn ram RFetch (pa, W2)] in
  let h_final := set_sbuf (retire_rvc_body h body rd tlb' ic) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_misa_c_enabled s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  rvc_ci_fields lo imm rd ->
  ST.Regidx rd <> ST.Regidx rvc_x0 ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch (hart_pc h) walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  scalar_rvc_fetch_permitted (vb_ram_base board) (vb_ram_size board) cs priv (hart_pc h) pa ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv lo body ic txns h_final
    sys_final Hsize Hboundary Hpaging Hsatp HS HC Hwait Hnone Hlegal Hfields Hrd
    Htrans Hwalk Hpermitted Hcy Hir.
  eapply (scalar_sail_board_rvc_int_write_macro ram_size sys h s step_no
    (ST.C_ADDI (imm, ST.Regidx rd)) body rd pa tlb' walk
    Hsize Hboundary Hpaging Hsatp HS HC Hwait Hnone Hlegal); try eassumption.
  - change (is_compressed lo = true). unfold is_compressed. rewrite (rvc_ci_low2 _ _ _ Hfields). reflexivity.
  - unfold body. cbn [vm_rvc_body vm_base_alu].
    rewrite <- sext64_sign_extend12. now apply vm_decode_c_ci.
  - intros fetched HC'. now apply sail_decode_c_addi_runs.
  - apply sail_execute_c_addi.
Qed.
