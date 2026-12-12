(** * Relate a floating-point read in one misaligned RAM fragment *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv MachineRegisterEquiv PmpEquiv ScalarAccessDirectTranslationCache
  ScalarMstatusModePreservation ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessPointerMask Sv39EquivPmpScan ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaLoadSetupInversion
  ScalarAccessBoardExactPmaVirtualReadReflect ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardExactPmaFpSplitLoadBody
  ScalarAccessExecuteLoadInversion ScalarAccessMisalignedRam ScalarAccessFpLoadExecution
  ScalarAccessFpLoadInversion ScalarAccessFpLoadRamBody ScalarAccessFpLoadValue
  ScalarAccessFpMoveState ScalarAccessFpSignState FenceEquiv FloatEquiv_Freg FloatEquiv_Dirty RamChunks.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_fp_reflected_misaligned_load h body rom ram fmt rs rd
    (imm : bv 12) (final : ST.regstate * SailPhysicalMemory) : Prop :=
  let w := scalar_fp_access_width fmt in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  exists pa tlb walk reads translated,
    let bytes := mem_read_bytes ram pa (width_bytes w) in
    let value := scalar_fp_load_bytes_value fmt bytes in
    let txns := walk ++ reads in
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb) /\
    load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w txns
      (LoadOk bytes tlb) /\
    bus_txns_step bus txns ram ram /\
    Forall scalar_ram_load_store_success txns /\
    fst final = fp_dirty_fd (fp_write_freg translated rd value) /\
    R_hart (write_freg (set_tlb h tlb) rd value) (fst final) /\
    snd final = mkSailPhysicalMemory rom ram /\
    R_scalar_direct_translation_cache tlb translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r body).

Theorem scalar_exact_board_fp_misaligned_execute_load_reflects
    h body rom ram fmt (rs : reg_id) (rd : freg_id) (imm : bv 12) outcome final trace :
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
  is_aligned va w = false ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  (forall walk pa tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle (Sail.execute (scalar_sail_fp_load fmt imm rs rd))
    (body, mem) outcome final trace ->
  (outcome = Sail.RETIRE_SUCCESS /\
    scalar_exact_board_fp_reflected_misaligned_load h body rom ram fmt rs rd imm final) \/
  (exists error, outcome = error /\
    sail_run handle
      (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
        (ST.Load ST.Data) false false false)
      (body, mem) (Err error) final trace).
Proof.
  intros w cs priv eff va mem Hhart Hcache Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hlegal Hmisaligned Hranges Hroute Hrun.
  destruct (scalar_sail_fp_load_run_inversion handle fmt imm rs rd
    (body, mem) outcome final trace Hrun) as (accessed & [payload|error] & read_trace & Hread & Hout).
  2: { destruct Hout as (Herror & -> & ->). right. now exists error. }
  assert (Hno_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs ram']. reflexivity. }
  destruct (sail_vmem_read_success_inversion handle Hno_extra _ _ _ _ _ _ _ Hread)
    as (ai & address & configured & addressed & ti & ta & tr & Hinfo & Haddr & Hdata & _).
  destruct (sail_exact_board_load_setup_inversion 0x80000000 h body mem w rs imm
    ai (ST.Ext_DataAddr_OK address) configured addressed ti ta
    Hhart Hpaging Hsatp Hstatus Hpmm Hinfo Haddr)
    as (Hai & _ & Haddress & Haddressed & _).
  injection Haddress as Haddress. subst ai address addressed.
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}) in Hdata.
  destruct (scalar_exact_board_single_fragment_misaligned_ram_load_reflects
    h body rom ram va w ai payload accessed tr Hhart Hcache Hpaging Hsatp Hcontrols Hlegal
    Hmisaligned Hranges eq_refl Hroute Hdata)
    as (pa & tlb & walk & reads & translated & t_translation & _ & Htranslation
      & _ & Hframe & Hload & Hbus & Hsuccess & Hpayload & Hstate & Htranslated & Htranslated_cache).
  subst payload accessed.
  set (bytes := mem_read_bytes ram pa (width_bytes w)) in *.
  set (value := scalar_fp_load_bytes_value fmt bytes).
  destruct (scalar_exact_board_fp_load_body_from_bytes (set_tlb h tlb) body translated mem fmt
    imm rs rd bytes read_trace (length_mem_read_bytes ram pa (width_bytes w))
    Htranslated Hread) as (full_trace & Hexecute & Hwritten).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hexecute) as (Houtcome & -> & _).
  left. split; [exact Houtcome|].
  exists pa, tlb, walk, reads, translated.
  cbn beta zeta. split; [exact Htranslation|].
  split; [exact Hload|]. split; [exact Hbus|]. split; [exact Hsuccess|].
  split; [reflexivity|]. split; [exact Hwritten|]. split; [reflexivity|].
  exact (conj Htranslated_cache Hframe).
Qed.
