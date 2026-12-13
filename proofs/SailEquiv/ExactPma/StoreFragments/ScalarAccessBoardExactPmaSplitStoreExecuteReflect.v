(** * Reflect an actual split STORE instruction and its committed RAM contents *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv
  ScalarAccessPointerMask ScalarMstatusModePreservation
  ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache Sv39EquivPmpScan ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessExecuteStore ScalarAccessStoreMacro ScalarAccessBoardExactPmaStoreExecutionInversion
  ScalarAccessBoardExactPmaSplitStoreWriteReflect.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_split_store_ram_containment h ram (va : vaddr) w first bytes : Prop :=
  let cs := hart_csr h in
  let priv := hart_priv h in
  let va_high := @add_vec_int 64 va first in
  let len_low := Z.to_nat first in
  let len_high := Z.to_nat (width_bytes_Z w - first) in
  (forall pa_low walk_low mid_tlb,
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
    bus_txns_step bus walk_low ram ram ->
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low len_low = true) /\
  (forall pa_low walk_low mid_tlb,
    let mid_ram := mem_write_bytes ram pa_low (firstn len_low bytes) in
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
    bus_txns_step bus walk_low ram ram ->
    forall pa_high walk_high final_tlb,
      translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high final_tlb) ->
      bus_txns_step bus walk_high mid_ram mid_ram ->
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high len_high = true).

(** Both served fragments start in RAM. The second walk uses the first commit. *)
Definition scalar_exact_board_split_store_ram_base h ram (va : vaddr) first bytes : Prop :=
  let cs := hart_csr h in
  let priv := hart_priv h in
  let va_high := @add_vec_int 64 va first in
  let len_low := Z.to_nat first in
  (forall pa_low walk_low mid_tlb,
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
    bus_txns_step bus walk_low ram ram ->
    0x80000000 <= bv_unsigned pa_low) /\
  (forall pa_low walk_low mid_tlb,
    let mid_ram := mem_write_bytes ram pa_low (firstn len_low bytes) in
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
    bus_txns_step bus walk_low ram ram ->
    forall pa_high walk_high final_tlb,
      translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high final_tlb) ->
      bus_txns_step bus walk_high mid_ram mid_ram ->
      0x80000000 <= bv_unsigned pa_high).

Lemma scalar_exact_board_split_store_ram_containment_implies_ram_base h ram va w first bytes :
  scalar_exact_board_split_store_ram_containment h ram va w first bytes ->
  scalar_exact_board_split_store_ram_base h ram va first bytes.
Proof.
  intros [Hlow Hhigh]. split.
  - intros pa_low walk_low mid_tlb Htranslate Hwalk.
    specialize (Hlow pa_low walk_low mid_tlb Htranslate Hwalk).
    unfold sail_physical_byte_range in Hlow. apply bool_decide_eq_true_1 in Hlow.
    exact (proj1 Hlow).
  - intros pa_low walk_low mid_tlb mid_ram Htranslate_low Hwalk_low pa_high walk_high final_tlb
      Htranslate_high Hwalk_high.
    specialize (Hhigh pa_low walk_low mid_tlb Htranslate_low Hwalk_low
      pa_high walk_high final_tlb Htranslate_high Hwalk_high).
    unfold sail_physical_byte_range in Hhigh. apply bool_decide_eq_true_1 in Hhigh.
    exact (proj1 Hhigh).
Qed.

Theorem scalar_exact_board_split_store_execute_reflects
    h body rom ram w rs1 rs2 (imm : mword 12) first outcome final trace :
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  let width := width_bytes_Z w in
  let data := scalar_store_payload w (read_xreg h rs2) in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let info := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  R_hart h body ->
  R_scalar_direct_translation_cache (hart_tlb h) body ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled body eff ->
  scalar_exact_board_sv39_controls 0x80000000 body ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first) ->
  translation_active cs eff = true ->
  scalar_exact_board_split_store_ram_base h ram va first bytes ->
  sail_run handle (Sail.execute_STORE imm (ST.Regidx rs2) (ST.Regidx rs1) width)
    (body, mem) outcome final trace ->
  (exists t_write,
    sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) info false false false)
      (body, mem) (Values.Ok true) final t_write /\
    outcome = Sail.RETIRE_SUCCESS /\
    scalar_exact_board_split_store_reflection 0x80000000 h body rom ram va w first bytes final) \/
  (exists error t_virtual,
    sail_run handle
      (Sail.vmem_write (ST.Regidx rs1) (Sail.sign_extend' 64 imm) width data (ST.Store ST.Data) false false false)
      (body, mem) (Values.Err error) final t_virtual /\ outcome = error).
Proof.
  intros cs eff va mem width data bytes info Hhart Hcache Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hlegal Hbounds Hsplit Hactive Hcontained Hrun.
  destruct (sail_exact_board_store_execute_inversion 0x80000000 h body mem w rs1 rs2 imm
    outcome final trace Hhart Hpaging Hsatp Hstatus Hpmm Hrun)
    as [(stored & t_source & t_info & t_addr & t_write & t_paging
      & _ & _ & _ & _ & Hwrite & Houtcome & _)
      | (error & t_source & t_virtual & _ & Herror & Houtcome & _)].
  2: right; now exists error, t_virtual.
  left.
  assert (Hbytes : bv_to_little_endian width 8 (bv_unsigned data) = bytes).
  { unfold width, data, bytes. exact (scalar_store_payload_agrees w (read_xreg h rs2)). }
  destruct Hcontained as (Hcontained_low & Hcontained_high).
  assert (Hhigh : forall pa_low walk_low mid_tlb,
    let mid_ram := mem_write_bytes ram pa_low (firstn (Z.to_nat first)
      (bv_to_little_endian width 8 (bv_unsigned data))) in
    translate_addr_direct cfg cs (hart_tlb h) (hart_priv h) AccStore va walk_low (TransOk pa_low mid_tlb) ->
    bus_txns_step bus walk_low ram ram ->
    forall pa_high walk_high final_tlb,
      translate_addr_direct cfg cs mid_tlb (hart_priv h) AccStore
        (@add_vec_int 64 va first) walk_high (TransOk pa_high final_tlb) ->
      bus_txns_step bus walk_high mid_ram mid_ram ->
      0x80000000 <= bv_unsigned pa_high).
  { rewrite Hbytes. exact Hcontained_high. }
  destruct (scalar_exact_board_split_store_write_reflects_reported
    0x80000000 h body rom ram va w info first data stored final t_write ltac:(lia)
    Hbounds Hsplit Hactive Hhart Hcache Hpaging Hsatp Hcontrols Hlegal eq_refl
    Hcontained_low Hhigh Hwrite) as (Hstored & Hreflection).
  subst stored.
  change (scalar_exact_board_split_store_reflection 0x80000000 h body rom ram va w first
    (bv_to_little_endian width 8 (bv_unsigned data)) final) in Hreflection.
  rewrite Hbytes in Hreflection.
  exists t_write. exact (conj Hwrite (conj Houtcome Hreflection)).
Qed.
