(** * Successful translation followed by a scalar PMA access fault *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv PCBridge
  ClockBridge HartStateEquiv SailPhysicalBus SailScalarPhysicalBus
  Sv39EquivPmpScan
  ScalarAccessSailPma ScalarAccessPmaDenial ScalarAccessSailPmaFault ScalarAccessFaultAddress
  ScalarAccessSourceGeometry ScalarAccessVirtualRead ScalarAccessVirtualWrite
  BoundaryOutcomeAgreement MemComposition.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_fault_address_at_start va pa :
  scalar_fault_address va pa pa = va.
Proof. unfold scalar_fault_address. rewrite Z.sub_diag. apply bv_add_Z_0. Qed.

Local Lemma scalar_one_virtual_fragment va paged w :
  scalar_virtual_ranges paged va w = [(va, width_bytes w)] ->
  exists first second,
    Sail.split_on_page_boundary (Sail.bits_of_virtaddr (ST.Virtaddr va))
      (width_bytes_Z w) =
      ST.returnM (first, second) /\
    (paged && (second >? 0))%bool = false.
Proof.
  intros Hranges.
  destruct (sail_scalar_virtual_ranges_agree va paged w) as (first & second & Hsplit & Hplan).
  exists first, second. split; [exact Hsplit|].
  rewrite Z.gtb_ltb. rewrite Hranges in Hplan.
  destruct (paged && (0 <? second))%bool; [discriminate Hplan | reflexivity].
Qed.

Local Lemma scalar_mem_read_fault_from_checked {S}
    (handle : effect_handler_on S) priv pa width state state' trace :
  sail_run handle
    (Sail.checked_mem_read (ST.Load ST.Data) ST.PBMT_PMA priv
      (ST.Physaddr pa) width false false false false)
    state (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) state' trace ->
  exists read_trace, sail_run handle
    (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA priv
      (ST.Physaddr pa) width false false false)
    state (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) state' read_trace.
Proof.
  intro Hchecked. eexists. unfold Sail.mem_read, Sail.mem_read_priv_meta.
  eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hchecked |].
    cbn [Sail.MemoryOpResult_drop_meta]. constructor.
  - constructor.
Qed.

(** A single virtual fragment translates successfully, then its generated
    physical load is denied by PMA. The source relation reports the original
    virtual address and carries only the translation's walk transactions;
    Sail reaches the matching virtual access fault without changing memory. *)
Theorem scalar_virtual_load_pma_denial_agrees
    bcfg cfg translate cs priv tlb tlb' s s' rom ram
    (va : vaddr) (pa : paddr) (w : AccessWidth) ai walk paging_trace translate_trace
    fault_paging_trace :
  let eff := effective_priv cs priv AccLoad in
  let len := width_bytes w in
  let width := width_bytes_Z w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects bcfg in
  let paged := translation_active cs eff in
  let ctx := Sail.mem_exception_context (pmp_sail_fault AccLoad) va ai in
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  cfg_sail_scalar_access cfg = true ->
  is_aligned va w = false ->
  scalar_virtual_ranges true va w = [(va, len)] ->
  paged = true ->
  translate cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) paging_trace ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', mem) translate_trace ->
  Forall2 R_scalar_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s') ->
  R_pmp cs s' ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pma_check_range cfg pa width AccLoad false false = None ->
  paddr_valid pa = true ->
  bv_unsigned pa + width < 2 ^ 64 ->
  sail_run handle
    (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s', mem) true (s', mem) fault_paging_trace ->
  Sail.match_memory_trigger_before (ST.register_lookup
      (ST.R_Privilege ST.cur_privilege) s)
    (ST.TriggerAddress (ST.TriggerAddress_Load, Sail.bits_of_virtaddr (ST.Virtaddr va), width))
    (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.plat_misaligned_exception (ST.Load ST.Data) false = None ->
  exists trace,
    load_scalar_using translate cfg cs priv [] tlb va w walk
      (LoadFault ExcLoadAccessFault va tlb') /\
    sail_exception_outcome ctx = HTrap false (exception_code ExcLoadAccessFault) va /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s', ctx, sail_pc s')))
      (s', mem) trace.
Proof.
  intros eff len width mem handle paged ctx Hpriv Hpolicy Hmisaligned Hranges
    Hpaged Hsource Hpaging Htranslate Hregions Hpmp Hlegal Hpma Hvalid Hbound
    Hfaultpaging Hbefore HmisalignedException.
  destruct (scalar_one_virtual_fragment va true w Hranges)
    as (first & second & Hsplit & Hsingle).
  assert (Hwidth_nat : Z.of_nat len = width).
  { unfold len, width, width_bytes_Z. destruct w; reflexivity. }
  assert (Hsource_pma : pma_check_range cfg pa (Z.of_nat len) AccLoad false false = None).
  { now rewrite Hwidth_nat. }
  assert (Hsource_load : load_scalar_using translate cfg cs priv [] tlb va w walk
      (LoadFault ExcLoadAccessFault va tlb')).
  { change (translation_active cs (effective_priv cs priv AccLoad) = true) in Hpaged.
    unfold load_scalar_using. rewrite Hpolicy, Hmisaligned. cbn [negb andb].
    rewrite Hpaged, Hranges. eapply ScalarReadRangesPmaFault; eauto. }
  rewrite <- Hpriv in Htranslate.
  assert (Hscalarwidth : 0 < width_bytes_Z w <= 8).
  { destruct w; cbv [width_bytes_Z width_bytes]; lia. }
  destruct (sail_effective_load_pma_denial_from_tables cfg bcfg cs s' mem pa width
      priv Hregions Hscalarwidth Hbound Hvalid Hpma Hpmp Hlegal)
    as [tcheck Hchecked].
  destruct (scalar_mem_read_fault_from_checked handle (pmp_sail_priv eff) pa width
      (s', mem) (s', mem) tcheck Hchecked) as [tread Hread].
  rewrite <- Hpriv in Hread.
  pose proof (sail_scalar_fault_address_paged handle ai va pa pa (s', mem)
      fault_paging_trace Hfaultpaging) as Haddress.
  rewrite scalar_fault_address_at_start in Haddress.
  set (outcome := ST.Trap (ST.register_lookup sail_priv_reg s', ctx, sail_pc s')).
  assert (Htrap : exists ttrap, sail_run handle
      (Sail.memory_exception (ST.E_Load_Access_Fault tt) va ai) (s', mem)
      outcome (s', mem) ttrap).
  { unfold Sail.memory_exception, Sail.trap, outcome, sail_priv_reg, sail_pc.
    eexists. econstructor; [reflexivity |]. econstructor; [reflexivity | constructor]. }
  destruct Htrap as [ttrap Htrap].
  assert (Htranslate_read : exists touter, sail_run handle
      (Sail.translate_and_read_value (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (s', mem) touter).
  { eexists. eapply sail_translate_and_read_scalar_physical_fault with
      (pa := pa) (fault := pa) (pbmt := ST.PBMT_PMA) (meta := tt)
      (e := ST.E_Load_Access_Fault tt) (target := va)
      (translated := (s', mem)) (checked := (s', mem))
      (addressed := (s', mem)) (final := (s', mem))
      (translate_trace := translate_trace) (read_trace := tread)
      (address_trace := fault_paging_trace) (trap_trace := ttrap).
    - exact Htranslate.
    - exact Hread.
    - exact Haddress.
    - exact Htrap. }
  destruct Htranslate_read as [touter Houter].
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hprivread : exists tr, sail_run handle (ST.Defs.read_reg reg)
      (s, mem) current (s, mem) tr).
  { eexists. econstructor; [reflexivity | constructor]. }
  destruct Hprivread as [tp Hprivread].
  exists (tp ++ paging_trace ++ touter)%list. split.
  - exact Hsource_load.
  - split.
    + unfold sail_exception_outcome, ctx. reflexivity.
    + eapply sail_vmem_read_addr_single_fragment_fault with
      (priv := current) (first := first) (second := second)
      (tpriv := tp) (tpaging := paging_trace) (ttranslate := touter).
      * intros T e [regs ram']. reflexivity.
      * exact Hprivread.
      * exact Hbefore.
      * exact HmisalignedException.
      * exact Hsplit.
      * exact Hsingle.
      * exact Hpaging.
      * exact Houter.
Qed.

(** Store counterpart: the successful translation is followed by a generated
    `mem_write_ea` PMA error. The scalar store buffer and RAM remain unchanged,
    and the generated wrapper reports the original virtual address. *)
Theorem scalar_virtual_store_pma_denial_agrees
    bcfg cfg translate cs priv sbuf tlb tlb' s s' rom ram
    (va : vaddr) (pa : paddr) (w : AccessWidth)
    (data : mword (8 * width_bytes_Z w)) ai walk paging_trace translate_trace
    fault_paging_trace :
  let eff := effective_priv cs priv AccStore in
  let len := width_bytes w in
  let width := width_bytes_Z w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects bcfg in
  let paged := translation_active cs eff in
  let bytes := bv_to_little_endian width 8 (bv_unsigned data) in
  let ctx := Sail.mem_exception_context (pmp_sail_fault AccStore) va ai in
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  cfg_sail_scalar_access cfg = true ->
  is_aligned va w = false ->
  scalar_virtual_ranges true va w = [(va, len)] ->
  paged = true ->
  translate cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) paging_trace ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', mem) translate_trace ->
  Forall2 R_scalar_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s') ->
  R_pmp cs s' ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pma_check_range cfg pa width AccStore false false = None ->
  paddr_valid pa = true ->
  bv_unsigned pa + width < 2 ^ 64 ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s', mem) true (s', mem) fault_paging_trace ->
  Sail.match_memory_trigger_before (ST.register_lookup
      (ST.R_Privilege ST.cur_privilege) s)
    (ST.TriggerStore (@existT Z
      (fun fragment_width => (mword 64 * mword (8 * fragment_width) * Z)%type)
      (width_bytes_Z w)
      (Sail.bits_of_virtaddr (ST.Virtaddr va), data, width_bytes_Z w)))
    (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.plat_misaligned_exception (ST.Store ST.Data) false = None ->
  exists trace,
    store_scalar_using translate cfg cs priv sbuf tlb va w bytes walk
      (StoreFault ExcStoreAccessFault va sbuf tlb') /\
    sail_exception_outcome ctx = HTrap false (exception_code ExcStoreAccessFault) va /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
      (s, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s', ctx, sail_pc s')))
      (s', mem) trace.
Proof.
  intros eff len width mem handle paged bytes ctx Hpriv Hpolicy Hmisaligned Hranges
    Hpaged Hsource Hpaging Htranslate Hregions Hpmp Hlegal Hpma Hvalid Hbound
    Hfaultpaging Hbefore HmisalignedException.
  destruct (scalar_one_virtual_fragment va true w Hranges)
    as (first & second & Hsplit & Hsingle).
  assert (Hwidth_nat : Z.of_nat len = width).
  { unfold len, width, width_bytes_Z. destruct w; reflexivity. }
  assert (Hsource_pma : pma_check_range cfg pa (Z.of_nat len) AccStore false false = None).
  { now rewrite Hwidth_nat. }
  assert (Hsource_store : store_scalar_using translate cfg cs priv sbuf tlb va w bytes walk
      (StoreFault ExcStoreAccessFault va sbuf tlb')).
  { change (translation_active cs (effective_priv cs priv AccStore) = true) in Hpaged.
    unfold store_scalar_using. rewrite Hpolicy, Hmisaligned. cbn [negb andb].
    rewrite Hpaged, Hranges. eapply ScalarWriteRangesPmaFault; eauto. }
  rewrite <- Hpriv in Htranslate.
  assert (Hscalarwidth : 0 < width_bytes_Z w <= 8).
  { destruct w; cbv [width_bytes_Z width_bytes]; lia. }
  destruct (sail_effective_store_pma_denial_from_tables cfg bcfg cs s' mem pa width
      priv Hregions Hscalarwidth Hbound Hvalid Hpma Hpmp Hlegal)
    as [twrite Hwrite].
  fold eff in Hwrite.
  rewrite <- Hpriv in Hwrite.
  pose proof (sail_scalar_fault_address_paged handle ai va pa pa (s', mem)
      fault_paging_trace Hfaultpaging) as Haddress.
  rewrite scalar_fault_address_at_start in Haddress.
  set (outcome := ST.Trap (ST.register_lookup sail_priv_reg s', ctx, sail_pc s')).
  assert (Htrap : exists ttrap, sail_run handle
      (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) va ai) (s', mem)
      outcome (s', mem) ttrap).
  { unfold Sail.memory_exception, Sail.trap, outcome, sail_priv_reg, sail_pc.
    eexists. econstructor; [reflexivity |]. econstructor; [reflexivity | constructor]. }
  destruct Htrap as [ttrap Htrap].
  assert (Htranslate_write : exists touter, sail_run handle
      (Sail.translate_and_write_value (ST.Virtaddr va) width data
        (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (s', mem) touter).
  { eexists. eapply sail_translate_and_write_scalar_announce_fault with
      (pa := pa) (fault := pa) (pbmt := ST.PBMT_PMA) (meta := tt)
      (e := ST.E_SAMO_Access_Fault tt) (target := va)
      (translated := (s', mem)) (checked := (s', mem))
      (addressed := (s', mem)) (final := (s', mem))
      (translate_trace := translate_trace) (announce_trace := twrite)
      (address_trace := fault_paging_trace) (trap_trace := ttrap).
    - exact Htranslate.
    - exact Hwrite.
    - exact Haddress.
    - exact Htrap. }
  destruct Htranslate_write as [touter Houter].
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hprivread : exists tr, sail_run handle (ST.Defs.read_reg reg)
      (s, mem) current (s, mem) tr).
  { eexists. econstructor; [reflexivity | constructor]. }
  destruct Hprivread as [tp Hprivread].
  exists (tp ++ paging_trace ++ touter)%list. split.
  - exact Hsource_store.
  - split.
    + unfold sail_exception_outcome, ctx. reflexivity.
    + destruct (sail_vmem_write_addr_single_fragment handle
        ltac:(intros T e [regs ram']; reflexivity)
        (ST.Virtaddr va) w ai data (s, mem) (s', mem) current true first second
        tp paging_trace touter Hprivread Hbefore HmisalignedException Hsplit Hsingle
        Hpaging Houter) as (trace & Hvirtual & Htrace).
      rewrite Htrace in Hvirtual. exact Hvirtual.
Qed.
