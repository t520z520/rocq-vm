(** * Reflect translation faults of an actual split RAM LOAD *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv ClockBridge PCBridge FenceEquiv
  SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache Sv39EquivPmpScan Sv39EquivWalkRun
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaSplitLoadReadReflect
  ScalarAccessBoardExactPmaLoadTranslationErrorReflect
  ScalarAccessVirtualReadSplitInversion ScalarAccessVirtualReadSplitFault
  ScalarAccessVirtualRamReadSplit ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad
  ScalarAccessMisalignedRam MemComposition RamChunks
  ScalarAccessPointerMask ScalarMstatusModePreservation
  ScalarAccessVirtualReadErrorInversion ScalarAccessBoardExactPmaLoadSetupInversion.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

(** A fragment with successful translation can still fail while reading
    physical memory. Preserve the actual failing read and trap subruns. *)
Definition scalar_load_fragment_physical_error va width ai start error final trace : Prop :=
  let actual_eff := ST.AccessInfo_eff_privilege ai in
  let av := ST.Virtaddr va in
  exists pa pbmt translated t_translate fault_pa exception read_state t_read
      fault_va addressed t_addr t_trap,
    sail_run handle (Sail.translateAddr av (ST.Load ST.Data) actual_eff)
      start (Values.Ok (pa, pbmt, tt)) translated t_translate /\
    sail_run handle (Sail.mem_read (ST.Load ST.Data) pbmt actual_eff pa width false false false)
      translated (Values.Err (fault_pa, exception)) read_state t_read /\
    sail_run handle (Sail.exception_vaddr ai av pa fault_pa)
      read_state fault_va addressed t_addr /\
    sail_run handle (Sail.memory_exception exception fault_va ai)
      addressed error final t_trap /\
    trace = t_translate ++ t_read ++ t_addr ++ t_trap.

Definition scalar_exact_board_split_load_fault_observation
    h s rom ram (va : vaddr) w ai first error final trace : Prop :=
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let mem := mkSailPhysicalMemory rom ram in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let lo := Z.to_nat first in
  let hi := Z.to_nat second in
  exists tpre tpaging,
    sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
      (s, mem) (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s) (s, mem) tpre /\
    sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
      (s, mem) true (s, mem) tpaging /\
    ((exists tlow,
        trace = tpre ++ tpaging ++ tlow /\
        sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) first
          (ST.Load ST.Data) ai false false false) (s, mem) (Values.Err error) final tlow /\
        ((exists context exc walk t_translate t_trap,
            sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data)
              (ST.AccessInfo_eff_privilege ai))
              (s, mem) (Values.Err (context, tt)) (s, mem) t_translate /\
            tlow = t_translate ++ t_trap /\
            Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) t_translate = walk /\
            translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransFault exc) /\
            load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w walk
              (LoadFault exc va (hart_tlb h)) /\
            bus_txns_step bus walk ram ram /\
            error = ST.Trap (ST.register_lookup sail_priv_reg s, context, sail_pc s) /\
            sail_exception_outcome context = HTrap false (exception_code exc) va /\
            final = (s, mem)) \/
         scalar_load_fragment_physical_error va first ai (s, mem) error final tlow)) \/
     (exists pa_low (low : mword (8 * first)) mid_regs mid_tlb walk_low reads_low tlow thigh,
        trace = tpre ++ tpaging ++ tlow ++ thigh /\
        sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) first
          (ST.Load ST.Data) ai false false false)
          (s, mem) (Values.Ok (ST.Physaddr pa_low, low)) (mid_regs, mem) tlow /\
        sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va_high) second
          (ST.Load ST.Data) ai false false false)
          (mid_regs, mem) (Values.Err error) final thigh /\
        translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
        scalar_read_ranges translate_addr_direct cfg cs priv [] (hart_tlb h) [(va, lo)]
          (walk_low ++ reads_low) (LoadOk (mem_read_bytes ram pa_low lo) mid_tlb) /\
        bus_txns_step bus (walk_low ++ reads_low) ram ram /\
        R_hart (set_tlb h mid_tlb) mid_regs /\
        R_scalar_direct_translation_cache mid_tlb mid_regs /\
        (forall r, r <> sail_tlb_reg -> ST.register_lookup r mid_regs = ST.register_lookup r s) /\
        ((exists context exc walk_high t_translate t_trap,
            let txns := (walk_low ++ reads_low) ++ walk_high in
            sail_run handle (Sail.translateAddr (ST.Virtaddr va_high) (ST.Load ST.Data)
              (ST.AccessInfo_eff_privilege ai))
              (mid_regs, mem) (Values.Err (context, tt)) (mid_regs, mem) t_translate /\
            thigh = t_translate ++ t_trap /\
            Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) t_translate = walk_high /\
            translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk_high (TransFault exc) /\
            load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w txns
              (LoadFault exc va_high mid_tlb) /\
            bus_txns_step bus walk_high ram ram /\
            bus_txns_step bus txns ram ram /\
            error = ST.Trap (ST.register_lookup sail_priv_reg mid_regs, context, sail_pc mid_regs) /\
            sail_exception_outcome context = HTrap false (exception_code exc) va_high /\
            final = (mid_regs, mem)) \/
         scalar_load_fragment_physical_error va_high second ai (mid_regs, mem) error final thigh))).

Theorem scalar_exact_board_split_load_read_addr_fault_reflects
    h s rom ram (va : vaddr) w ai first error final trace :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let mem := mkSailPhysicalMemory rom ram in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let lo := Z.to_nat first in
  let hi := Z.to_nat second in
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  (forall pa data low_end low_trace,
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) first
      (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok (ST.Physaddr pa, data)) low_end low_trace ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Err error) final trace ->
  scalar_exact_board_split_load_fault_observation h s rom ram va w ai first error final trace.
Proof.
  intros cs priv eff mem width second va_high lo hi Hbounds Hsplit Hactive Hhart Hcache
    Hpaging Hsatp Hcontrols Hlegal Hinfo Hallow_low Hrun.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (Hwidth : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hlo_nat : Z.of_nat lo = first) by (unfold lo; apply Z2Nat.id; lia).
  assert (Hhi_nat : Z.of_nat hi = second) by (unfold hi; apply Z2Nat.id; unfold second; lia).
  assert (Hlo : (1 <= lo <= 8)%nat) by (split; apply Nat2Z.inj_le; rewrite Hlo_nat; lia).
  destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hplan).
  fold width in Hcomputed. rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
  assert (Hsecond : (0 <? second) = true) by (apply Z.ltb_lt; unfold second; lia).
  rewrite Hsecond in Hplan. change (true && true)%bool with true in Hplan.
  assert (Hodd : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan. discriminate Hplan. }
  assert (Hsource_iff : forall txns result,
    load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w txns result <->
    scalar_read_ranges translate_addr_direct cfg cs priv [] (hart_tlb h)
      [(va, lo); (va_high, hi)] txns result).
  { intros txns result. unfold lo, hi, va_high.
    rewrite <- Hplan, <- Hactive.
    apply load_scalar_using_misaligned_ranges; [reflexivity|exact Hodd]. }
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s
    (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp)) as [tpage Hpage].
  rewrite <- Hinfo, Hactive in Hpage.
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists tpre, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) tpre)
    by (eexists; econstructor; [reflexivity|constructor]).
  destruct Hpre as [tpre Hpre].
  assert (Hno_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs ram']. reflexivity. }
  assert (Hbefore : Sail.match_memory_trigger_before current
    (ST.TriggerAddress (ST.TriggerAddress_Load, va, width)) (Sail.access_is_gva ai) = ST.returnM None)
    by (apply MemComposition.memory_trigger_before_disabled).
  destruct (sail_vmem_read_addr_two_fragments_inversion
    board (ST.Virtaddr va) w ai first (Values.Err error) (s, mem) final
    current tpre tpage trace Hbounds Hpre Hbefore eq_refl Hsplit Hpage
    ltac:(intros; apply MemComposition.memory_trigger_after_disabled) Hrun)
    as [(pa_low & low & pa_high & high & mid & tlow & thigh & post_priv & tpost
      & _ & _ & _ & Himpossible & _)
      | [(fault & tlow & Hlow & Hresult)
        | ([pa_low] & low & mid & tlow & fault & thigh & Hlow & Hhigh & Hresult)]].
  - discriminate Himpossible.
  - injection Hresult as <-.
    pose proof (sail_vmem_read_addr_two_fragments_low_fault handle Hno_extra
      (ST.Virtaddr va) w ai first (s, mem) final current error tpre tpage tlow
      Hbounds Hpre Hbefore eq_refl Hsplit Hpage Hlow) as Hcanonical.
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hcanonical) as (_ & _ & Htrace).
    exists tpre, tpage. split; [exact Hpre|]. split; [exact Hpage|]. left.
    exists tlow. split; [exact Htrace|]. split; [exact Hlow|].
    pose proof Hlow as Hlow_nat. rewrite <- Hlo_nat in Hlow_nat.
    destruct (scalar_exact_board_load_fragment_error_reflects_translation
      0x80000000 h s rom ram va lo ai error final tlow
      Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo Hlow_nat)
      as [(context & exc & walk & t_translate & t_trap & Htranslated & _ & Hpiece_trace
        & Hend & Herr & Hlabel & Hsource & Hwalk & Hproject & Hrange) | Hphysical].
    + left. exists context, exc, walk, t_translate, t_trap.
      split; [exact Htranslated|]. split; [exact Hpiece_trace|].
      split; [exact Hproject|]. split; [exact Hsource|]. split.
      * apply (proj2 (Hsource_iff _ _)). exact (Hrange [] [(va_high, hi)]).
      * exact (conj Hwalk (conj Herr (conj Hlabel Hend))).
    + right. unfold scalar_load_fragment_physical_error. rewrite <- Hlo_nat. exact Hphysical.
  - injection Hresult as <-.
    pose proof (sail_vmem_read_addr_two_fragments_high_fault handle Hno_extra
      (ST.Virtaddr va) w ai first (ST.Physaddr pa_low) low (s, mem) mid final current error
      tpre tpage tlow thigh Hbounds Hpre Hbefore eq_refl Hsplit Hpage Hlow Hhigh) as Hcanonical.
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hcanonical) as (_ & _ & Htrace).
    pose proof (Hallow_low pa_low low mid tlow Hlow) as Hbase.
    destruct (ScalarAccessBoardExactPmaSplitLoadReadReflect.scalar_exact_board_load_fragment_read_reflects_at_width
      h s rom ram va pa_low lo ai first low mid tlow Hlo_nat Hlo Hhart Hcache Hpaging Hsatp
      Hcontrols Hlegal Hinfo Hbase Hlow)
      as (mid_regs & mid_tlb & walk_low & reads_low & Htrans_low & Hrange_low & Hbus_low &
        _ & _ & Hmid & Hmid_rel & Hmid_cache & Hframe).
    subst mid.
    pose proof (scalar_exact_board_sv39_controls_after_translation 0x80000000 s mid_regs
      Hframe Hcontrols) as Hcontrols_high.
    pose proof Hhigh as Hhigh_nat.
    change (sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va_high) second
      (ST.Load ST.Data) ai false false false)
      (mid_regs, mem) (Values.Err error) final thigh) in Hhigh_nat.
    rewrite <- Hhi_nat in Hhigh_nat.
    destruct (scalar_exact_board_load_fragment_error_reflects_translation 0x80000000
      (set_tlb h mid_tlb) mid_regs rom ram va_high hi ai error final thigh
      Hsize Hmid_rel Hmid_cache Hpaging Hsatp Hcontrols_high Hlegal Hinfo Hhigh_nat)
      as [(context & exc & walk_high & t_translate & t_trap & Htranslated & _ & Hpiece_trace
        & Hend & Herr & Hlabel & Hsource & Hwalk & Hproject & Hrange) | Hphysical].
    all: exists tpre, tpage; split; [exact Hpre|]; split; [exact Hpage|]; right;
      exists pa_low, low, mid_regs, mid_tlb, walk_low, reads_low, tlow, thigh;
      split; [exact Htrace|]; split; [exact Hlow|]; split; [exact Hhigh|];
      split; [exact Htrans_low|]; split; [exact Hrange_low|]; split; [exact Hbus_low|];
      split; [exact Hmid_rel|]; split; [exact Hmid_cache|]; split; [exact Hframe|].
    + left. exists context, exc, walk_high, t_translate, t_trap.
      split; [exact Htranslated|]. split; [exact Hpiece_trace|].
      split; [exact Hproject|]. split; [exact Hsource|]. split.
      * apply (proj2 (Hsource_iff _ _)).
        exact (ScalarAccessVirtualRamReadSplit.scalar_read_ranges_cons_success
          translate_addr_direct cfg cs priv [] (hart_tlb h) mid_tlb va lo (walk_low ++ reads_low)
          (mem_read_bytes ram pa_low lo) [(va_high, hi)] walk_high _ Hrange_low (Hrange [] [])).
      * split; [exact Hwalk|]. split.
        -- exact (bus_txns_step_append bus (walk_low ++ reads_low) walk_high ram ram ram Hbus_low Hwalk).
        -- exact (conj Herr (conj Hlabel Hend)).
    + right.
      change (scalar_load_fragment_physical_error va_high second ai (mid_regs, mem) error final thigh).
      rewrite <- Hhi_nat. exact Hphysical.
Qed.

Lemma scalar_split_load_reported_trap priv context pc va :
  exists reported,
    Sail.with_excinst_offset (ST.Trap (priv, context, pc)) (ST.Virtaddr va) =
      ST.Trap (priv, reported, pc) /\
    sail_exception_outcome reported = sail_exception_outcome context.
Proof. destruct context. cbn [Sail.with_excinst_offset]. eexists. split; reflexivity. Qed.

Theorem scalar_exact_board_split_load_virtual_translation_fault_reflects
    h s rom ram rs (imm : mword 12) w first outcome final trace :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  let width := width_bytes_Z w in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first) ->
  translation_active cs eff = true ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  (forall pa data low_end low_trace,
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) first
      (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok (ST.Physaddr pa, data)) low_end low_trace ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle
    (Sail.vmem_read (ST.Regidx rs) (Sail.sign_extend' 64 imm) width
      (ST.Load ST.Data) false false false)
    (s, mem) (Values.Err outcome) final trace ->
  exists error t_info t_addr t_read,
    sail_run handle (Sail.default_access_info (ST.Load ST.Data))
      (s, mem) ai (s, mem) t_info /\
    sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs) (Sail.sign_extend' 64 imm)
      (ST.Load ST.Data) ai width) (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr va)) (s, mem) t_addr /\
    sail_run handle (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err error) final t_read /\
    outcome = Sail.with_excinst_offset error (ST.Virtaddr va) /\
    trace = t_info ++ t_addr ++ t_read /\
    scalar_exact_board_split_load_fault_observation h s rom ram va w ai first error final t_read.
Proof.
  intros cs priv eff va mem width ai Hbounds Hsplit Hactive Hhart Hcache Hpaging Hsatp
    Hcontrols Hlegal Hstatus Hpmm Hallow_low Hrun.
  assert (Hno_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs ram']. reflexivity. }
  destruct (sail_vmem_read_error_inversion handle Hno_extra _ _ _ _ _ _ _ Hrun)
    as (actual_info & configured & t_info & Hinfo &
      [(address_error & t_addr & Haddr & _)
      | (actual_va & addressed & error & t_addr & t_read & Haddr & Hread & Houtcome & Htrace)]).
  - destruct (sail_exact_board_load_setup_inversion 0x80000000 h s mem w rs imm
      actual_info (ST.Ext_DataAddr_Error address_error) configured final t_info t_addr
      Hhart Hpaging Hsatp Hstatus Hpmm Hinfo Haddr) as (_ & _ & Himpossible & _).
    discriminate Himpossible.
  - destruct (sail_exact_board_load_setup_inversion 0x80000000 h s mem w rs imm
      actual_info (ST.Ext_DataAddr_OK actual_va) configured addressed t_info t_addr
      Hhart Hpaging Hsatp Hstatus Hpmm Hinfo Haddr)
      as (Hai & Hconfigured & Haddress & Haddressed & _).
    injection Haddress as Haddress. subst actual_info actual_va configured addressed.
    exists error, t_info, t_addr, t_read.
    split; [exact Hinfo|]. split; [exact Haddr|]. split; [exact Hread|].
    split; [exact Houtcome|]. split; [exact Htrace|].
    exact (scalar_exact_board_split_load_read_addr_fault_reflects h s rom ram va w ai
      first error final t_read Hbounds Hsplit Hactive Hhart Hcache Hpaging Hsatp
      Hcontrols Hlegal eq_refl Hallow_low Hread).
Qed.
