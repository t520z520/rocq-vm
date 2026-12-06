(** * Clocked board retirement for matched Zbb and Zbs instructions *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From Riscv Require riscv_extras.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart IntArith FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv XRegBridge PCBridge ClockBridge FenceEquiv
  SeqMacro SeqMacroOutcome BoundaryOutcomeAgreement IrqEquivTimerProfile IrqEquivUpdateFull
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardTranslationProfile
  ScalarAccessDirectTranslationCache ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessBoardIntWrite BExtEquiv_Zba BExtEquiv_Zbb BExtEquiv_ZbbUnary BExtEquiv_Zbs.

Open Scope Z_scope.

Lemma execute_slliuw_agrees fallback h s rs1 rd (sh : mword 6) :
  R_xregs h s ->
  exists trace, sail_run (with_registers fallback)
    (Sail.execute_SLLIUW sh (ST.Regidx rs1) (ST.Regidx rd)) s Sail.RETIRE_SUCCESS
    (sail_xwrite s rd (eval_bitmanip_bin BmSLLIUW (read_xreg h rs1) (zext64 sh))) trace.
Proof.
  intros Hregs.
  change (exists trace, sail_run (with_registers fallback)
    (sail_xunary rs1 rd (fun x => riscv_extras.shift_bits_left
      (Sail.zero_extend' 64 (@subrange_vec_dec 64 x 31 0)) sh)) s Sail.RETIRE_SUCCESS
    (sail_xwrite s rd (eval_bitmanip_bin BmSLLIUW (read_xreg h rs1) (zext64 sh))) trace).
  assert (Heval : forall x : word64,
      riscv_extras.shift_bits_left (Sail.zero_extend' 64 (@subrange_vec_dec 64 x 31 0)) sh =
      eval_bitmanip_bin BmSLLIUW x (zext64 sh)).
  { intros x. cbn [eval_bitmanip_bin].
    unfold riscv_extras.shift_bits_left. rewrite zba_sail_zero_extend_low32,
      zext64_low6_word. change (int_of_mword false sh) with (@uint 6 sh).
    rewrite uint_mword.
    apply sail_shiftl64.
    pose proof (bv_unsigned_in_range 6 sh). lia. }
  destruct (sail_xunary_agrees fallback h s rs1 rd
    (fun x => riscv_extras.shift_bits_left (Sail.zero_extend' 64 (@subrange_vec_dec 64 x 31 0)) sh)
    Hregs) as (trace & Hexecute & _).
  rewrite Heval in Hexecute. now exists trace.
Qed.

Inductive R_scalar_bitmanip (rs1 rd : reg_id) : Instr -> ST.instruction -> (HartState -> word64) -> Prop :=
| ScalarZbbRegister rs2 b op :
    vm_brop_zbb_all b op ->
    R_scalar_bitmanip rs1 rd (I_Bitmanip op rd rs1 rs2)
      (ST.ZBB_RTYPE (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, b))
      (fun h => eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2))
| ScalarZbbWord rs2 b op :
    vm_bropw_zbb b op ->
    R_scalar_bitmanip rs1 rd (I_Bitmanip op rd rs1 rs2)
      (ST.ZBB_RTYPEW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, b))
      (fun h => eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2))
| ScalarZbsRegister rs2 b op :
    vm_brop_zbs_all b op ->
    R_scalar_bitmanip rs1 rd (I_Bitmanip op rd rs1 rs2)
      (ST.ZBS_RTYPE (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, b))
      (fun h => eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2))
| ScalarZbsImmediate sh a op :
    vm_biop_zbs a op ->
    R_scalar_bitmanip rs1 rd (I_BitmanipImm op rd rs1 (zext64 sh))
      (ST.ZBS_IOP (sh, ST.Regidx rs1, ST.Regidx rd, a))
      (fun h => eval_bitmanip_bin op (read_xreg h rs1) (zext64 sh))
| ScalarRotateImmediate sh :
    R_scalar_bitmanip rs1 rd (I_BitmanipImm BmROR rd rs1 (zext64 sh))
      (ST.RORI (sh, ST.Regidx rs1, ST.Regidx rd))
      (fun h => eval_bitmanip_bin BmROR (read_xreg h rs1) (zext64 sh))
| ScalarRotateWordImmediate sh :
    R_scalar_bitmanip rs1 rd (I_BitmanipImm BmRORW rd rs1 (zext64 sh))
      (ST.RORIW (sh, ST.Regidx rs1, ST.Regidx rd))
      (fun h => eval_bitmanip_bin BmRORW (read_xreg h rs1) (zext64 sh))
| ScalarZbaShiftUnsignedWord sh :
    R_scalar_bitmanip rs1 rd (I_BitmanipImm BmSLLIUW rd rs1 (zext64 sh))
      (ST.SLLIUW (sh, ST.Regidx rs1, ST.Regidx rd))
      (fun h => eval_bitmanip_bin BmSLLIUW (read_xreg h rs1) (zext64 sh))
| ScalarZbbExtend b op :
    vm_extop_zbb b op ->
    R_scalar_bitmanip rs1 rd (I_BitmanipUn op rd rs1)
      (ST.ZBB_EXTOP (ST.Regidx rs1, ST.Regidx rd, b))
      (fun h => eval_bitmanip_un op (read_xreg h rs1))
| ScalarZbbCLZ :
    R_scalar_bitmanip rs1 rd (I_BitmanipUn BmCLZ rd rs1)
      (ST.CLZ (ST.Regidx rs1, ST.Regidx rd))
      (fun h => eval_bitmanip_un BmCLZ (read_xreg h rs1))
| ScalarZbbCTZ :
    R_scalar_bitmanip rs1 rd (I_BitmanipUn BmCTZ rd rs1)
      (ST.CTZ (ST.Regidx rs1, ST.Regidx rd))
      (fun h => eval_bitmanip_un BmCTZ (read_xreg h rs1))
| ScalarZbbCPOP :
    R_scalar_bitmanip rs1 rd (I_BitmanipUn BmCPOP rd rs1)
      (ST.CPOP (ST.Regidx rs1, ST.Regidx rd))
      (fun h => eval_bitmanip_un BmCPOP (read_xreg h rs1))
| ScalarZbbCLZW :
    R_scalar_bitmanip rs1 rd (I_BitmanipUn BmCLZW rd rs1)
      (ST.CLZW (ST.Regidx rs1, ST.Regidx rd))
      (fun h => eval_bitmanip_un BmCLZW (read_xreg h rs1))
| ScalarZbbCTZW :
    R_scalar_bitmanip rs1 rd (I_BitmanipUn BmCTZW rd rs1)
      (ST.CTZW (ST.Regidx rs1, ST.Regidx rd))
      (fun h => eval_bitmanip_un BmCTZW (read_xreg h rs1))
| ScalarZbbCPOPW :
    R_scalar_bitmanip rs1 rd (I_BitmanipUn BmCPOPW rd rs1)
      (ST.CPOPW (ST.Regidx rs1, ST.Regidx rd))
      (fun h => eval_bitmanip_un BmCPOPW (read_xreg h rs1))
| ScalarZbbORCB :
    R_scalar_bitmanip rs1 rd (I_BitmanipUn BmORCB rd rs1)
      (ST.ORCB (ST.Regidx rs1, ST.Regidx rd))
      (fun h => eval_bitmanip_un BmORCB (read_xreg h rs1))
| ScalarZbbREV8 :
    R_scalar_bitmanip rs1 rd (I_BitmanipUn BmREV8 rd rs1)
      (ST.REV8 (ST.Regidx rs1, ST.Regidx rd))
      (fun h => eval_bitmanip_un BmREV8 (read_xreg h rs1)).

Lemma sail_scalar_execute_bitmanip fallback h s rs1 rd source_insn sail_insn eval :
  R_scalar_bitmanip rs1 rd source_insn sail_insn eval ->
  R_xregs h s ->
  exists trace, sail_run (with_registers fallback) (Sail.execute sail_insn)
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (eval h)) trace.
Proof.
  intros Hkind Hregs. destruct Hkind.
  - destruct (execute_zbb_rtype_all_agrees fallback h s rs1 rs2 rd b op Hregs H) as (trace & Hexecute & _).
    now exists trace.
  - destruct (execute_zbb_rtypew_agrees fallback h s rs1 rs2 rd b op Hregs H) as (trace & Hexecute & _).
    now exists trace.
  - destruct (execute_zbs_rtype_all_agrees fallback h s rs1 rs2 rd b op Hregs H) as (trace & Hexecute & _).
    now exists trace.
  - destruct (execute_zbs_iop_agrees fallback h s rs1 rd sh a op Hregs H) as (trace & Hexecute & _).
    now exists trace.
  - destruct (execute_rori_agrees fallback h s rs1 rd sh Hregs) as (trace & Hexecute & _).
    now exists trace.
  - destruct (execute_roriw_agrees fallback h s rs1 rd sh Hregs) as (trace & Hexecute & _).
    now exists trace.
  - exact (execute_slliuw_agrees fallback h s rs1 rd sh Hregs).
  - destruct (execute_zbb_extop_agrees fallback h s rs1 rd b op Hregs H) as (trace & Hexecute & _).
    now exists trace.
  - destruct (execute_clz_agrees fallback h s rs1 rd Hregs) as (trace & Hexecute & _).
    now exists trace.
  - destruct (execute_ctz_agrees fallback h s rs1 rd Hregs) as (trace & Hexecute & _).
    now exists trace.
  - destruct (execute_cpop_agrees fallback h s rs1 rd Hregs) as (trace & Hexecute & _).
    now exists trace.
  - destruct (execute_clzw_agrees fallback h s rs1 rd Hregs) as (trace & Hexecute & _).
    now exists trace.
  - destruct (execute_ctzw_agrees fallback h s rs1 rd Hregs) as (trace & Hexecute & _).
    now exists trace.
  - destruct (execute_cpopw_agrees fallback h s rs1 rd Hregs) as (trace & Hexecute & _).
    now exists trace.
  - destruct (execute_orcb_agrees fallback h s rs1 rd Hregs) as (trace & Hexecute & _).
    now exists trace.
  - destruct (execute_rev8_agrees fallback h s rs1 rd Hregs) as (trace & Hexecute & _).
    now exists trace.
Qed.

Theorem scalar_sail_board_bitmanip_macro_from_fetch `{FloatOps}
    ram_size sys h s step_no (raw : word32) (rs1 rd : reg_id)
    source_insn sail_insn eval tlb' ic txns :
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
  let value := eval h in
  let h_read := set_icache (set_tlb h tlb') ic in
  let retired := retire_to (write_xreg h_read rd value) (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  R_scalar_bitmanip rs1 rd source_insn sail_insn eval ->
  (forall fetched,
    ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      fetched sail_insn fetched trace) ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) /\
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
  apply (scalar_sail_board_int_write_macro_from_fetch ram_size sys h s step_no
    4 raw source_insn sail_insn (ST.F_Base raw) rd value tlb' ic txns
    Hboundary HS Hwait Hnone); try assumption.
  - intros sampled Hrel Hcache Hcontrols _. exact (Hfetch_op sampled Hrel Hcache Hcontrols).
  - intros sampled fetched result td tf te _ Hmisa Hlanding Hdispatch Hfetch Hexec.
    exact (scalar_sail_base_write_active board mem s sampled fetched result step_no raw
      sail_insn td tf te Hdecode Hmisa Hlanding Hdispatch Hfetch Hexec).
  - intros body Hregs. exact (sail_scalar_execute_bitmanip reject_effects h body
      rs1 rd source_insn sail_insn eval Hkind Hregs).
  - intro Hfetch. eapply StepUsing_IntALU; [exact Hwait | exact Hnone | exact Hfetch |].
    do 6 right. unfold value. destruct Hkind.
    all: first [left; do 3 eexists; split; reflexivity
      | right; left; do 3 eexists; split; reflexivity
      | right; right; do 2 eexists; split; reflexivity].
Qed.
