(** * Reflect an exact-board aligned floating-point RAM read and complete writeback *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv ScalarAccessDirectTranslationCache
  ScalarMstatusModePreservation ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessPointerMask Sv39EquivPmpScan ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessSourceRamTrace ScalarAccessReadRam ScalarAccessExecuteLoadInversion
  ScalarAccessBoardExactPmaLoadSetupInversion ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardExactPmaAlignedVirtualReadFromRamBase ScalarAccessFpLoadExecution
  RamChunks FenceEquiv SailRunDeterminism ScalarAccessFpLoadInversion
  ScalarAccessFpLoadRamBody FloatEquiv_Freg FloatEquiv_Dirty ScalarAccessActiveBaseInversion ActiveOpImm ClockBridge PCBridge.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_fp_reflected_aligned_load h body rom ram fmt rs rd
    (imm : bv 12) (final : ST.regstate * SailPhysicalMemory) : Prop :=
  let w := scalar_fp_access_width fmt in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  exists pa tlb' walk translated,
    let reads := [ram_read_txn ram RData (pa, w)] in
    let bytes := mem_read_bytes ram pa (width_bytes w) in
    let value := match fmt with
      | Fp32 => box_f32 (bv_extract 0 32 (le_bytes_to_word64 bytes))
      | Fp64 => le_bytes_to_word64 bytes
      end in
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') /\
    load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w
      (walk ++ reads) (LoadOk bytes tlb') /\
    bus_txns_step bus (walk ++ reads) ram ram /\
    Forall scalar_ram_load_store_success (walk ++ reads) /\
    fst final = fp_dirty_fd (fp_write_freg translated rd value) /\
    R_hart (write_freg (set_tlb h tlb') rd value) (fst final) /\
    snd final = mkSailPhysicalMemory rom ram /\
    R_scalar_direct_translation_cache tlb' translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r body).

Theorem scalar_exact_board_fp_aligned_ram_load_body
    h body rom ram fmt (rs : reg_id) (rd : freg_id) (imm : bv 12)
    payload read_final read_trace :
  let w := scalar_fp_access_width fmt in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  R_hart h body ->
  R_scalar_direct_translation_cache (hart_tlb h) body ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled body eff ->
  scalar_exact_board_sv39_controls 0x80000000 body ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va w = true ->
  (forall walk pa tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle
    (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
      (ST.Load ST.Data) false false false)
    (body, mem) (Ok payload) read_final read_trace ->
  exists final trace,
    sail_run handle (Sail.execute (scalar_sail_fp_load fmt imm rs rd))
      (body, mem) Sail.RETIRE_SUCCESS (final, mem) trace /\
    scalar_exact_board_fp_reflected_aligned_load h body rom ram fmt rs rd imm (final, mem).
Proof.
  intros w cs priv eff va mem Hhart Hcache Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hlegal Haligned Hram_base Hrun.
  assert (Hno_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs ram']. reflexivity. }
  destruct (sail_vmem_read_success_inversion handle Hno_extra _ _ _ _ _ _ _ Hrun)
    as (ai & address & configured & addressed & ti & ta & tr & Hinfo & Haddr & Hread & _).
  destruct (sail_exact_board_load_setup_inversion 0x80000000 h body mem w rs imm
    ai (ST.Ext_DataAddr_OK address) configured addressed ti ta
    Hhart Hpaging Hsatp Hstatus Hpmm Hinfo Haddr)
    as (Hai & Hconfigured & Haddress & Haddressed & _).
  injection Haddress as Haddress. subst ai address addressed.
  set (info := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}) in Hread.
  destruct (scalar_exact_board_aligned_ram_load_reflects_from_ram_base
    h body rom ram va w info payload read_final tr Hhart Hcache Hpaging Hsatp
    Hcontrols Hlegal Haligned eq_refl Hram_base Hread)
    as (pa & tlb' & walk & translated & t_translation & _ & Htranslation
      & _ & Hframe & Hload & Hbus & Hsuccess & Hpayload & Hstate & Hrelated & Htranslated_cache).
  subst payload read_final.
  destruct (scalar_fp_ram_load_body_agrees board mem
    (set_tlb h tlb') body translated fmt imm rs rd ram pa read_trace Hrelated Hrun)
    as (final & trace & Hexecute & Hwrite & Hfinal).
  exists final, trace. split; [exact Hexecute|].
  exists pa, tlb', walk, translated.
  exact (conj Htranslation (conj Hload (conj Hbus (conj Hsuccess
    (conj Hwrite (conj Hfinal (conj eq_refl (conj Htranslated_cache Hframe)))))))).
Qed.

Theorem scalar_exact_board_fp_aligned_execute_load_reflects
    h body rom ram fmt (rs : reg_id) (rd : freg_id) (imm : bv 12)
    outcome final trace :
  let w := scalar_fp_access_width fmt in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  R_hart h body ->
  R_scalar_direct_translation_cache (hart_tlb h) body ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled body eff ->
  scalar_exact_board_sv39_controls 0x80000000 body ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va w = true ->
  (forall walk pa tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle (Sail.execute (scalar_sail_fp_load fmt imm rs rd))
    (body, mem) outcome final trace ->
  (outcome = Sail.RETIRE_SUCCESS /\
    scalar_exact_board_fp_reflected_aligned_load h body rom ram fmt rs rd imm final) \/
  (exists error, outcome = error /\
    sail_run handle
      (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
        (ST.Load ST.Data) false false false)
      (body, mem) (Err error) final trace).
Proof.
  intros w cs priv eff va mem Hhart Hcache Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hlegal Haligned Hram_base Hrun.
  destruct (scalar_sail_fp_load_run_inversion handle fmt imm rs rd
    (body, mem) outcome final trace Hrun) as (accessed & [payload|error] & read_trace & Hread & Hout).
  - destruct (scalar_exact_board_fp_aligned_ram_load_body h body rom ram fmt rs rd imm
      payload accessed read_trace Hhart Hcache Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal
      Haligned Hram_base Hread) as (checked & checked_trace & Hchecked & Hreflect).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hchecked)
      as (Hsuccess & -> & _).
    now left.
  - destruct Hout as (Herror & -> & ->). right. now exists error.
Qed.


Theorem scalar_exact_board_fp_aligned_active_load_reflects
    h s fetched rom ram step_no fmt rs rd (imm : bv 12) raw reentrant
    t_irq t_reenter t_fetch t_decode observed final trace :
  let w := scalar_fp_access_width fmt in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let instruction := scalar_sail_fp_load fmt imm rs rd in
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_irq ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  sail_run handle (Sail.ext_decode raw) (fetched, mem) instruction (fetched, mem) t_decode ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  R_hart h body ->
  R_scalar_direct_translation_cache (hart_tlb h) body ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled body eff ->
  scalar_exact_board_sv39_controls 0x80000000 body ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va w = true ->
  (forall walk pa tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle (Sail.run_hart_active step_no) (s, mem) observed final trace ->
  (exists t_exec,
    sail_run handle (Sail.execute instruction)
      (body, mem) Sail.RETIRE_SUCCESS final t_exec /\
    observed = ST.Step_Execute
      (ST.Retire_Success tt, active_base_instruction_info s raw instruction reentrant) /\
    scalar_exact_board_fp_reflected_aligned_load h body rom ram fmt rs rd imm final) \/
  (exists error executed t_exec,
    sail_run handle
      (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
        (ST.Load ST.Data) false false false)
      (body, mem) (Err error) executed t_exec /\
    match error with
    | ST.ExecuteAs _ => True
    | _ => observed = ST.Step_Execute
          (error, active_base_instruction_info s raw instruction reentrant) /\ final = executed
    end).
Proof.
  intros w cs priv eff va mem body instruction Hirq Hreenter Hfetch Hdecode Help Hhart Hcache
    Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal Haligned Hram_base Hrun.
  destruct (sail_run_hart_active_matched_base_execution_inversion board step_no s mem
    fetched mem fetched mem raw instruction reentrant t_irq t_reenter t_fetch t_decode observed final trace
    Hirq Hreenter Hfetch Hdecode Help Hrun) as (executed & outcome & t_exec & Hexec & Hexit).
  destruct (scalar_exact_board_fp_aligned_execute_load_reflects h body rom ram
    fmt rs rd imm outcome executed t_exec Hhart Hcache Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hlegal Haligned Hram_base Hexec)
    as [(Hsuccess & Hdata) | (error & Heq & Herror)].
  - left. subst outcome.
    change (observed = ST.Step_Execute
      (ST.Retire_Success tt, active_base_instruction_info s raw instruction reentrant) /\
      final = executed) in Hexit.
    destruct Hexit as (Hobserved & Hfinal). subst executed.
    exists t_exec. exact (conj Hexec (conj Hobserved Hdata)).
  - right. subst outcome. eauto.
Qed.
