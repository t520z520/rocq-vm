(** * Aligned SIG word reads with address translation disabled *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv MemComposition
  SailPhysicalBus SailScalarPhysicalBus Sv39EquivPmpScan ScalarAccessSourceGeometry ClintEquiv_Profile
  ScalarAccessVirtualRead ScalarAccessAlignedVirtualLoad ScalarAccessAlignedSource ScalarAccessTranslatedAlignment
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAlignedLoad
  ScalarAccessBoardExactPmaClintTranslatedAlignedLoadSuccessPhysical
  ScalarAccessBoardExactPmaClintApertureAlignedLoad ScalarAccessBareTranslation
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation ScalarAccessBoardExactPmaTranslatedRangePairLoadBody
  ScalarAccessSetupPmm
  ScalarAccessBoardExactPmaClintTranslatedAlignedLoadSuccessSetup
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessDirectTranslationCache
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadPhysical
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadPhysical
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource
  SigVersionFixture BoardMmioTrace RamChunks.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.


Definition scalar_bare_sig_word_pa (platform : bool) :=
  if platform then scalar_sig_platform_load_pa else scalar_sig_version_load_pa.

Definition scalar_bare_sig_word_value (platform : bool) :=
  if platform then scalar_sig_platform_load_value else scalar_sig_version_load_value.

Local Lemma scalar_bare_sig_word_source platform cs priv tlb sys :
  let pa := scalar_bare_sig_word_pa platform in
  let v := scalar_bare_sig_word_value platform in
  let txn := (BusLoad pa W4 RData, BusOk v) in
  translation_active cs (effective_priv cs priv AccLoad) = false ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa W4 AccLoad = true ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb pa W4 [txn]
    (LoadOk (word_to_le_bytes W4 v) tlb) /\
  bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys /\
  board_mmio_trace board [txn] = [txn].
Proof.
  intros pa v txn Hbare Hallow.
  assert (Haligned : is_aligned pa W4 = true) by (destruct platform; reflexivity).
  assert (Htranslate : translate_addr_direct cfg cs tlb priv AccLoad pa [] (TransOk pa tlb)).
  { now apply TransDirect_Bare. }
  split.
  - unfold load_scalar_using. rewrite Haligned, andb_false_r.
    assert (Hchunks : split_access_chunks pa W4 = [(pa,W4)]) by (destruct platform; reflexivity).
    rewrite Hchunks.
    rewrite <- (app_nil_r [txn]), <- (app_nil_r (word_to_le_bytes W4 v)).
    eapply LoadChunks_Step with (tlb1 := tlb) (res2 := LoadOk [] tlb).
    + change (load_chunk_using translate_addr_direct cfg cs priv [] tlb pa W4 ([] ++ [txn])
        (LoadOk (word_to_le_bytes W4 v) tlb)).
      eapply LoadChunk_IoOk with (attrs := pma_mmio_attrs).
      * exact Htranslate.
      * exact Hallow.
      * destruct platform; reflexivity.
      * reflexivity.
      * reflexivity.
    + constructor.
  - split; [|destruct platform; reflexivity].
    econstructor; [|constructor].
    destruct platform.
    + destruct sys. eapply Route_SailSig; reflexivity.
    + exact (sail_board_version_route 0x80000000 (MasterHart 0) sys).
Qed.

Theorem scalar_exact_board_bare_sig_word_load_body h sys platform (imm : mword 12) (rs : reg_id) :
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  va = scalar_bare_sig_word_pa platform ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff va W4 AccLoad = true ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_translated_range_pair_body sys h W4 imm rs (hart_tlb h)
    (fun _ _ devices => devices = [(BusLoad va W4 RData, BusOk (scalar_bare_sig_word_value platform))]).
Proof.
  intros va cs eff Hva Hbare Hallow Hpaging Hsatp Hstatus Hlegal
    s Hhart Hcache HS Hpmm Hhartid Hclint [Hregions Hhtif Huser Hsse Hpbmt].
  set (mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)).
  set (width := width_bytes_Z W4).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (sail_scalar_access_setup_from_pmm_profile board h s mem false W4 rs imm
    Hhart Hstatus Hprofile HS Hpmm) as (ti & ta & tpage & Hinfo & Haddress & Hpage).
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) (translation_active cs eff) (s, mem) tpage) in Hpage.
  rewrite Hbare in Hpage.
  destruct (sail_scalar_translate_bare board cs eff va (ST.Load ST.Data) s mem
    Hprofile Hbare eq_refl) as (ttrans & Htranslate).
  set (v := scalar_bare_sig_word_value platform).
  set (payload := Z_to_bv 32 (bv_unsigned v)).
  assert (Hread : exists tread, sail_run handle
    (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr va) 4 false false false) (s, mem) (Values.Ok payload) (s, mem) tread).
  { rewrite Hva. rewrite Hva in Hallow.
    destruct platform.
    - exact (scalar_exact_board_sig_platform_load_physical cs eff sys s
        Hhartid Hregions (R_hart_pmp _ _ Hhart) Hlegal Hallow).
    - exact (scalar_exact_board_sig_version_load_physical cs eff sys s
        Hhartid Hregions (R_hart_pmp _ _ Hhart) Hlegal Hallow). }
  destruct Hread as (tread & Hread).
  assert (Hvalue : sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Ok (ST.Physaddr va, payload)) (s, mem) (ttrans ++ (tread ++ []))).
  { unfold Sail.translate_and_read_value.
    eapply sail_run_bind with (tr1 := ttrans) (tr2 := tread ++ []); [exact Htranslate|].
    cbn beta iota zeta.
    eapply sail_run_bind with (tr1 := tread) (tr2 := []); [exact Hread|constructor]. }
  destruct (sail_scalar_virtual_ranges_agree va false W4) as (first & second & Hsplit & Hplan).
  assert (Hsingle : (false && (second >? 0))%bool = false).
  { reflexivity. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (before := ST.register_lookup reg s).
  assert (Hbefore : exists t, sail_run handle (ST.Defs.read_reg reg) (s, mem) before (s, mem) t).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hbefore as (tbefore & Hbefore).
  destruct (sail_vmem_read_addr_single_fragment handle ltac:(intros T e [regs physical]; reflexivity)
    (ST.Virtaddr va) W4 ai (ST.Physaddr va) payload (s, mem) (s, mem) before before false first second
    tbefore tpage (ttrans ++ (tread ++ [])) tbefore Hbefore
    ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl Hsplit Hsingle Hpage Hvalue
    Hbefore ltac:(apply MemComposition.memory_trigger_after_disabled)) as (trace & Hvirtual & _).
  set (txn := (BusLoad va W4 RData, BusOk v)).
  destruct (scalar_bare_sig_word_source platform cs (hart_priv h) (hart_tlb h) sys
    Hbare ltac:(now rewrite <- Hva)) as (Hload & Hbus & Hprojection).
  rewrite <- Hva in Hload, Hbus, Hprojection.
  exists s, (word_to_le_bytes W4 v), [txn], [txn], ti, ta, trace.
  split; [reflexivity |].
  split; [apply length_word_to_le_bytes |].
  split; [exact Hinfo |]. split; [exact Haddress |]. split.
  - assert (Hpayload : Z_to_bv 32 (little_endian_to_bv 8 (word_to_le_bytes W4 v)) = payload)
      by (destruct platform; reflexivity).
    exact (eq_ind_r (fun x => sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok x) (s, mem) trace) Hvirtual Hpayload).
  - split; [exact Hload |]. split; [exact Hbus |]. split; [exact Hprojection |].
    replace (set_tlb h (hart_tlb h)) with h by (destruct h; reflexivity).
    exact (conj Hhart (conj Hcache (fun _ _ => eq_refl))).
Qed.
