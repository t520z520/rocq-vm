(** * Relate a floating-point read across two translated RAM pages *)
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
  ScalarAccessBoardExactPmaSplitLoadReadReflect ScalarAccessBoardExactPmaSplitLoadExecutionReflect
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

Lemma scalar_fp_load_bytes_payload32 bytes :
  length bytes = 4%nat ->
  Z_to_bv 32 (little_endian_to_bv 8 bytes) =
    bv_extract 0 32 (le_bytes_to_word64 bytes).
Proof.
  intro Hlength.
  pose proof (little_endian_to_bv_bound 8 bytes) as Hbound.
  rewrite Hlength in Hbound.
  unfold le_bytes_to_word64.
  apply bv_eq. rewrite bv_extract_unsigned, Z.shiftr_0_r.
  set (raw := little_endian_to_bv 8 bytes) in *.
  change (0 <= raw < 4294967296) in Hbound.
  assert (H32 : 0 <= raw < bv_modulus 32) by exact Hbound.
  assert (H64 : 0 <= raw < bv_modulus 64).
  { change (0 <= raw < 18446744073709551616). lia. }
  change (bv_unsigned (Z_to_bv 32 raw) = bv_wrap 32 (bv_unsigned (Z_to_bv 64 raw))).
  rewrite (Z_to_bv_small 32 raw H32), (Z_to_bv_small 64 raw H64).
  symmetry. apply bv_wrap_small. exact H32.
Qed.

Definition scalar_fp_load_bytes_value fmt bytes :=
  match fmt with
  | Fp32 => box_f32 (bv_extract 0 32 (le_bytes_to_word64 bytes))
  | Fp64 => le_bytes_to_word64 bytes
  end.

Lemma scalar_exact_board_fp_load_body_from_bytes
    h body translated mem fmt (imm : bv 12) (rs : reg_id) (rd : freg_id) bytes read_trace :
  let w := scalar_fp_access_width fmt in
  let value := scalar_fp_load_bytes_value fmt bytes in
  length bytes = width_bytes w ->
  R_hart h translated ->
  sail_run handle
    (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
      (ST.Load ST.Data) false false false)
    (body, mem) (Ok (Z_to_bv _ (little_endian_to_bv 8 bytes))) (translated, mem) read_trace ->
  exists full_trace,
    sail_run handle (Sail.execute (scalar_sail_fp_load fmt imm rs rd))
      (body, mem) Sail.RETIRE_SUCCESS (fp_dirty_fd (fp_write_freg translated rd value), mem) full_trace /\
    R_hart (write_freg h rd value) (fp_dirty_fd (fp_write_freg translated rd value)).
Proof.
  intros w value Hlen Hhart Hread.
  assert (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg translated) = false).
  { change (Sail.privLevel_is_virtual
      (ST.register_lookup SailPostlude.sail_priv_reg translated) = false).
    pose proof (R_hart_privilege _ _ Hhart) as Hpriv. unfold R_privilege in Hpriv.
    rewrite Hpriv. destruct (hart_priv h); reflexivity. }
  destruct fmt.
  - change (length bytes = 4%nat) in Hlen.
    change (sail_run handle
      (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) 4 (ST.Load ST.Data) false false false) (body, mem) (Ok (Z_to_bv 32 (little_endian_to_bv 8 bytes)))
      (translated, mem) read_trace) in Hread.
    rewrite (scalar_fp_load_bytes_payload32 bytes Hlen) in Hread.
    destruct (scalar_sail_fp_load_success_physical board mem body translated Fp32 imm rs rd
      _ _ Hread Hvirt) as (full_trace & Hexecute).
    exists full_trace. split; [exact Hexecute|].
    exact (scalar_fp_load32_writeback_agrees h translated rd bytes Hhart).
  - destruct (scalar_sail_fp_load_success_physical board mem body translated Fp64 imm rs rd
      _ _ Hread Hvirt) as (full_trace & Hexecute).
    change (Z_to_bv 64 (little_endian_to_bv 8 bytes)) with (le_bytes_to_word64 bytes) in Hexecute.
    rewrite ScalarAccessFpMoveState.scalar_sail_nan_box64 in Hexecute.
    exists full_trace. split; [exact Hexecute|].
    exact (scalar_fp_write_freg_hart_agrees h translated rd _ Hhart).
Qed.

Definition scalar_exact_board_fp_reflected_split_load h body rom ram fmt rs rd
    (imm : bv 12) first (final : ST.regstate * SailPhysicalMemory) : Prop :=
  let w := scalar_fp_access_width fmt in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let va_high := @add_vec_int 64 va first in
  exists pa_low pa_high mid_tlb final_tlb walk_low reads_low walk_high reads_high translated,
    let bytes := mem_read_bytes ram pa_low (Z.to_nat first) ++
      mem_read_bytes ram pa_high (Z.to_nat (width_bytes_Z w - first)) in
    let value := scalar_fp_load_bytes_value fmt bytes in
    let txns := (walk_low ++ reads_low) ++ (walk_high ++ reads_high) in
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
    translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk_high (TransOk pa_high final_tlb) /\
    load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w txns
      (LoadOk bytes final_tlb) /\
    bus_txns_step bus txns ram ram /\
    Forall scalar_ram_load_store_success txns /\
    fst final = fp_dirty_fd (fp_write_freg translated rd value) /\
    R_hart (write_freg (set_tlb h final_tlb) rd value) (fst final) /\
    snd final = mkSailPhysicalMemory rom ram /\
    R_scalar_direct_translation_cache final_tlb translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r body).

Theorem scalar_exact_board_fp_split_execute_load_reflects
    h body rom ram fmt (rs : reg_id) (rd : freg_id) (imm : bv 12) first outcome final trace :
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
  0 < first < width_bytes_Z w ->
  @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
    ST.returnM (first, width_bytes_Z w - first) ->
  translation_active cs eff = true ->
  scalar_exact_board_split_load_ram_permissions h body rom ram va w first ->
  sail_run handle (Sail.execute (scalar_sail_fp_load fmt imm rs rd))
    (body, mem) outcome final trace ->
  (outcome = Sail.RETIRE_SUCCESS /\
    scalar_exact_board_fp_reflected_split_load h body rom ram fmt rs rd imm first final) \/
  (exists error, outcome = error /\
    sail_run handle
      (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
        (ST.Load ST.Data) false false false)
      (body, mem) (Err error) final trace).
Proof.
  intros w cs priv eff va mem Hhart Hcache Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hlegal Hbounds Hsplit Hactive Hpermissions Hrun.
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
  destruct Hpermissions as (Hlow & Hhigh).
  destruct (scalar_exact_board_split_load_read_reflects h body rom ram va w ai
    first payload accessed tr Hbounds Hsplit Hactive Hhart Hcache Hpaging Hsatp
    Hcontrols Hlegal eq_refl Hlow Hhigh Hdata)
    as (pa_low & pa_high & mid_tlb & final_tlb & walk_low & reads_low & walk_high
      & reads_high & mid_regs & translated & Htranslation_low & Htranslation_high & Hload & Hbus
      & Hsuccess & Hpayload & Hstate & _ & _ & Htranslated & Htranslated_cache & Hframe).
  subst payload accessed.
  set (bytes := mem_read_bytes ram pa_low (Z.to_nat first) ++
    mem_read_bytes ram pa_high (Z.to_nat (width_bytes_Z w - first))) in *.
  set (value := scalar_fp_load_bytes_value fmt bytes).
  destruct (scalar_exact_board_fp_load_body_from_bytes (set_tlb h final_tlb) body translated mem fmt
    imm rs rd bytes read_trace (scalar_ram_split_load_bytes_length ram pa_low pa_high w first Hbounds)
    Htranslated Hread) as (full_trace & Hexecute & Hwritten).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hexecute) as (Houtcome & -> & _).
  left. split; [exact Houtcome|].
  exists pa_low, pa_high, mid_tlb, final_tlb, walk_low, reads_low, walk_high, reads_high, translated.
  cbn beta zeta. split; [exact Htranslation_low|]. split; [exact Htranslation_high|].
  split; [exact Hload|]. split; [exact Hbus|]. split; [exact Hsuccess|].
  split; [reflexivity|]. split; [exact Hwritten|]. split; [reflexivity|].
  exact (conj Htranslated_cache Hframe).
Qed.
