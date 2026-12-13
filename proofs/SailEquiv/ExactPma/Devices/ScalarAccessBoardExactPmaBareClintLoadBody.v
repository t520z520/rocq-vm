(** * Aligned CLINT reads with address translation disabled *)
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
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessDirectTranslationCache.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_bare_clint_aligned_load_body h sys w (imm : mword 12) (rs : reg_id) :
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  scalar_clint_window va (width_bytes_Z w) ->
  ~ scalar_clint_native_register_rejected va w ->
  is_aligned va w = true ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff va w AccLoad = true ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_translated_range_pair_body sys h w imm rs (hart_tlb h)
    (fun _ _ devices => exists v, devices = [(BusLoad va w RData, BusOk v)]).
Proof.
  intros va cs eff Hwindow Haccepted Halign Hbare Hallow Hpaging Hsatp Hstatus Hlegal
    s Hhart Hcache HS Hpmm Hhartid Hclint [Hregions Hhtif Huser Hsse Hpbmt].
  set (mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)).
  set (width := width_bytes_Z w).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (sail_scalar_access_setup_from_pmm_profile board h s mem false w rs imm
    Hhart Hstatus Hprofile HS Hpmm) as (ti & ta & tpage & Hinfo & Haddress & Hpage).
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) (translation_active cs eff) (s, mem) tpage) in Hpage.
  rewrite Hbare in Hpage.
  destruct (sail_scalar_translate_bare board cs eff va (ST.Load ST.Data) s mem
    Hprofile Hbare eq_refl) as (ttrans & Htranslate).
  pose proof (ScalarAccessAlignedSource.scalar_aligned_remainder va w Halign) as Hrem.
  destruct (scalar_exact_board_clint_aligned_physical_load_success va w cs eff sys s
    Hwindow Hrem Haccepted Hhartid Hclint Hregions (R_hart_pmp _ _ Hhart) Hlegal Hallow)
    as (payload & tread & Hread & Hresponse).
  assert (Hvalue : sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Ok (ST.Physaddr va, payload)) (s, mem) (ttrans ++ (tread ++ []))).
  { unfold Sail.translate_and_read_value.
    eapply sail_run_bind with (tr1 := ttrans) (tr2 := tread ++ []); [exact Htranslate|].
    cbn beta iota zeta.
    eapply sail_run_bind with (tr1 := tread) (tr2 := []); [exact Hread|constructor]. }
  destruct (sail_scalar_virtual_ranges_agree va false w) as (first & second & Hsplit & Hplan).
  assert (Hsingle : (false && (second >? 0))%bool = false).
  { reflexivity. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (before := ST.register_lookup reg s).
  assert (Hbefore : exists t, sail_run handle (ST.Defs.read_reg reg) (s, mem) before (s, mem) t).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hbefore as (tbefore & Hbefore).
  destruct (sail_vmem_read_addr_single_fragment handle ltac:(intros T e [regs physical]; reflexivity)
    (ST.Virtaddr va) w ai (ST.Physaddr va) payload (s, mem) (s, mem) before before false first second
    tbefore tpage (ttrans ++ (tread ++ [])) tbefore Hbefore
    ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl Hsplit Hsingle Hpage Hvalue
    Hbefore ltac:(apply MemComposition.memory_trigger_after_disabled)) as (trace & Hvirtual & _).
  assert (Hstart : bv_unsigned va < 0x020C0000).
  { unfold scalar_clint_window in Hwindow. destruct w; cbv [width width_bytes_Z width_bytes] in Hwindow; lia. }
  assert (Hend : 0x02000000 < bv_unsigned va + width_bytes_Z w).
  { unfold scalar_clint_window in Hwindow. destruct w; cbv [width_bytes_Z width_bytes]; lia. }
  destruct (scalar_exact_board_clint_aperture_aligned_load va w cs (hart_priv h) (hart_tlb h) sys
    Hstart Hend Halign Hbare) as (txns & result & Hload & Hbus & Hcase).
  cbv beta iota zeta in Hcase. fold eff in Hcase.
  rewrite Hallow in Hcase.
  destruct (sail_clint_register_width 0xC0000 (bv_unsigned va - 0x02000000) w)
    as [native |] eqn:Hdecode.
  2: { exact (False_rect _ (Haccepted Hdecode)). }
  destruct Hcase as (value & Hactual & -> & ->).
  assert (Hsame : value = bv_zero_extend 64 payload) by congruence.
  subst value.
  set (v := bv_zero_extend 64 payload).
  set (txn := (BusLoad va w RData, BusOk v)).
  exists s, (word_to_le_bytes w v), [txn], [txn], ti, ta, trace.
  split; [exists v; reflexivity |].
  split; [apply length_word_to_le_bytes |].
  split; [exact Hinfo |]. split; [exact Haddress |]. split.
  - exact (eq_ind_r (fun x => sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok x) (s, mem) trace) Hvirtual
      (ScalarAccessBoardExactPmaClintTranslatedAlignedLoadSuccessSetup.scalar_load_bytes_reconstruct_payload w payload)).
  - split; [exact Hload |]. split; [exact Hbus |].
    split; [exact (scalar_exact_board_clint_singleton_load_projection va w (BusOk v) Hwindow) |].
    replace (set_tlb h (hart_tlb h)) with h by (destruct h; reflexivity).
    exact (conj Hhart (conj Hcache (fun _ _ => eq_refl))).
Qed.
