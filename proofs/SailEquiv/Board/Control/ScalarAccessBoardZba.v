(** * Zba register arithmetic after a matched Sail-board fetch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart IntArith FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv XRegBridge PCBridge ClockBridge FenceEquiv
  SeqMacro SeqMacroOutcome BoundaryOutcomeAgreement IrqEquivTimerProfile IrqEquivUpdateFull
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardTranslationProfile
  ScalarAccessDirectTranslationCache ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessBoardIntWrite BExtEquiv_Zba.

Open Scope Z_scope.

(** The ordinary XLEN form covers SH1ADD, SH2ADD and SH3ADD. The UW form
    also includes ADD.UW, where the shift amount is zero. *)
Inductive R_scalar_zba_register (rs1 rs2 rd : reg_id) : BitmanipBinOp -> ST.instruction -> Prop :=
| ScalarZbaRegister shamt op :
    vm_brop_zba_rtype shamt op ->
    R_scalar_zba_register rs1 rs2 rd op
      (ST.ZBA_RTYPE (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, shamt))
| ScalarZbaRegisterUW shamt op :
    vm_brop_zba_rtypeuw shamt op ->
    R_scalar_zba_register rs1 rs2 rd op
      (ST.ZBA_RTYPEUW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, shamt)).

Lemma sail_scalar_execute_zba_register fallback h s rs1 rs2 rd op sail_insn :
  R_scalar_zba_register rs1 rs2 rd op sail_insn ->
  R_xregs h s ->
  exists trace, sail_run (with_registers fallback) (Sail.execute sail_insn)
    s Sail.RETIRE_SUCCESS
    (sail_xwrite s rd (eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2))) trace.
Proof.
  intros Hop Hregs.
  destruct Hop as [shamt op Hkind | shamt op Hkind].
  - destruct (execute_zba_rtype_agrees fallback h s rs1 rs2 rd shamt op Hregs Hkind)
      as (trace & Hexecute & _).
    now exists trace.
  - destruct (execute_zba_rtypeuw_agrees fallback h s rs1 rs2 rd shamt op Hregs Hkind)
      as (trace & Hexecute & _).
    now exists trace.
Qed.

(** The matched fetch supplies the actual base word and its source
    translation trace. The generated decoder identifies the Sail operation
    before the shared board shell executes it. *)
Theorem scalar_sail_board_zba_register_macro_from_fetch `{FloatOps}
    ram_size sys h s step_no (raw : word32) (op : BitmanipBinOp)
    (rs1 rs2 rd : reg_id) (sail_insn : ST.instruction) tlb' ic txns :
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
  let value := eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2) in
  let h_read := set_icache (set_tlb h tlb') ic in
  let retired := retire_to (write_xreg h_read rd value) (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  R_scalar_zba_register rs1 rs2 rd op sail_insn ->
  Sail.ext_decode raw = ST.returnM sail_insn ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (I_Bitmanip op rd rs1 rs2)) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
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
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv value h_read
    retired h_final sys_final Hboundary HS Hwait Hnone Hkind Hdecode Hfetch_op
    Htrace Hcycle Hretire.
  assert (Hsail_decode : forall fetched,
    ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      fetched sail_insn fetched trace).
  { intros fetched _. rewrite Hdecode. eexists. constructor. }
  apply (scalar_sail_board_int_write_macro_from_fetch ram_size sys h s step_no
    4 raw (I_Bitmanip op rd rs1 rs2) sail_insn (ST.F_Base raw) rd value tlb' ic txns
    Hboundary HS Hwait Hnone); try assumption.
  - intros sampled Hrel Hcache Hcontrols _. exact (Hfetch_op sampled Hrel Hcache Hcontrols).
  - intros sampled fetched result td tf te _ Hmisa Hlanding Hdispatch Hfetch Hexec.
    exact (scalar_sail_base_write_active board mem s sampled fetched result step_no raw
      sail_insn td tf te Hsail_decode Hmisa Hlanding Hdispatch Hfetch Hexec).
  - intros body Hregs. exact (sail_scalar_execute_zba_register reject_effects h body
      rs1 rs2 rd op sail_insn Hkind Hregs).
  - intro Hfetch. eapply StepUsing_IntALU; [exact Hwait | exact Hnone | exact Hfetch |].
    right. right. right. right. right. right. left.
    exists op, rs1, rs2. split; reflexivity.
Qed.
