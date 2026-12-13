(** * Reflect aligned FP LOAD PMA/PMP faults to their served scalar fault *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge
  SailRun
  PmpEquiv HartStateEquiv
  Sv39EquivPmpScan
  ScalarAccessFpLoadExecution SailRunDeterminism
  ScalarAccessBoardExactPmaSplitLoadRangeFaultReflect
  ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaLoadFragmentDenial
  ScalarAccessBoardExactPmaFpAlignedLoadFaultFragment
  ScalarAccessBoardExactPmaAlignedLoadFragmentFaultSource
  ScalarAccessOrdinaryTrapHandler.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

(** The physical arm of the aligned FP load classifier, retained in a form
    consumable by the observed-trap schedule. *)
Definition scalar_exact_board_fp_load_physical_read_error
    (handle : effect_handler_on (ST.regstate * SailPhysicalMemory))
    (entry : ST.regstate) (mem : SailPhysicalMemory) (va : ST.xlenbits)
    (width : Z) ai (error : sail_riscv_types.ExecutionResult)
    (final : ST.regstate * SailPhysicalMemory) : Prop :=
  exists fragment_error pa pbmt translated t_translate fault_pa exception
      read_state t_read fault_va addressed t_addr t_trap,
    error = Sail.with_excinst_offset fragment_error (ST.Virtaddr va) /\
    sail_run handle
      (Sail.translate_and_read_value (ST.Virtaddr va) width (ST.Load ST.Data)
        ai false false false)
      (entry, mem) (Values.Err fragment_error) final
      (t_translate ++ t_read ++ t_addr ++ t_trap) /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data)
      (ST.AccessInfo_eff_privilege ai)) (entry, mem)
      (Values.Ok (pa, pbmt, tt)) translated t_translate /\
    sail_run handle (Sail.mem_read (ST.Load ST.Data) pbmt
      (ST.AccessInfo_eff_privilege ai) pa width false false false)
      translated (Values.Err (fault_pa, exception)) read_state t_read /\
    sail_run handle (Sail.exception_vaddr ai (ST.Virtaddr va) pa fault_pa)
      read_state fault_va addressed t_addr /\
    sail_run handle (Sail.memory_exception exception fault_va ai)
      addressed fragment_error final t_trap.

(** A physical PMA/PMP fault route served by the aligned FP access is the
    corresponding scalar LoadFault.  The route is supplied explicitly so
    this adapter does not classify device-specific read failures as source
    PMA/PMP faults. *)
Theorem scalar_exact_board_fp_aligned_load_physical_fault_source
    h tlb s ram fmt va txns exc target data_tlb walk :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let w := scalar_fp_access_width fmt in
  let len := width_bytes w in
  is_aligned va w = true ->
  scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccLoad)) va w =
    [(va, len)] ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  scalar_exact_board_load_fragment_route cs priv tlb va len txns exc target data_tlb walk ->
  scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, len)] txns
    (LoadFault exc target data_tlb) ->
  bus_txns_step bus txns ram ram ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb va w txns
    (LoadFault exc target data_tlb).
Proof.
  intros cs priv w len Haligned Hranges Htable Hroute Hsource Hbus.
  eapply scalar_exact_board_aligned_load_fragment_fault_is_scalar;
    eassumption.
Qed.

(** Reflect the classifier's actual one-fragment run when the served
    physical access is denied by the exact board PMA/PMP configuration.
    The independently constructed fault run fixes the canonical access-fault
    context; determinism identifies it with the observed Sail fragment. *)
Theorem scalar_exact_board_fp_aligned_load_actual_pma_fault
    h tlb s rom ram fmt va pa ai tlb' translated walk ttrans tfaultpage
    observed final trace :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let w := scalar_fp_access_width fmt in
  let len := width_bytes w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg translated,
    scalar_address_exception_context (ST.E_Load_Access_Fault tt) va,
    sail_pc translated) in
  is_aligned va w = true ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)] ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = None ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data)
    (pmp_sail_priv eff)) (s, mem)
    (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tfaultpage ->
  sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr va) (width_bytes_Z w)
      (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Err observed) final trace ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb va w walk
    (LoadFault ExcLoadAccessFault va tlb') /\
  observed = outcome /\
  final = (translated, mem).
Proof.
  intros cs priv eff w len mem handle outcome Haligned Hranges Htable
    Htable_translated Hai Hgva Hpmp Hlegal Hpma Htranslation Hbus Htranslate
    Hfaultpage Hactual.
  destruct (scalar_exact_board_load_fragment_pma_denied 0x80000000 cs priv
    tlb tlb' s translated rom ram va pa len [] ai walk ttrans
    tfaultpage ltac:(lia) ltac:(unfold len; destruct w; cbv [width_bytes]; lia)
    Htable_translated Hai Hgva Hpmp Hlegal Hpma Htranslation Htranslate Hfaultpage)
    as (canonical_trace & Hsource & _ & Hcanonical).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hcanonical)
    as (Hresult & Hfinal & _).
  injection Hresult as Hobserved. subst observed.
  assert (Hroute : scalar_exact_board_load_fragment_route cs priv tlb
      va len walk ExcLoadAccessFault va tlb' walk).
  { right. exists pa. split; [reflexivity|]. split; [exact Htranslation|].
    left. repeat split; assumption. }
  assert (Hload : load_scalar_using translate_addr_direct cfg cs priv []
      tlb va w walk (LoadFault ExcLoadAccessFault va tlb')).
  { eapply scalar_exact_board_fp_aligned_load_physical_fault_source;
      [exact Haligned|exact Hranges|exact Htable|exact Hroute|exact Hsource|exact Hbus]. }
  split; [exact Hload|]. split; [reflexivity|exact Hfinal].
Qed.

(** Turn the classifier's retained physical read chain into its source load
    fault when the same translated PA is explicitly denied by PMA. *)
Theorem scalar_exact_board_fp_aligned_load_physical_witness_to_source
    h tlb entry rom ram fmt va pa tlb' translated walk ttrans tfaultpage
    error executed ai :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let w := scalar_fp_access_width fmt in
  let len := width_bytes w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  is_aligned va w = true ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)] ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) entry =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = None ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data)
    (pmp_sail_priv eff)) (entry, mem)
    (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tfaultpage ->
  scalar_exact_board_fp_load_physical_read_error handle entry mem va
    (width_bytes_Z w) ai error executed ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb va w walk
    (LoadFault ExcLoadAccessFault va tlb') /\
  error = Sail.with_excinst_offset
    (ST.Trap (ST.register_lookup sail_priv_reg translated,
      scalar_address_exception_context (ST.E_Load_Access_Fault tt) va,
      sail_pc translated)) (ST.Virtaddr va) /\
  executed = (translated, mem).
Proof.
  intros cs priv eff w len mem handle Haligned Hranges Htable Htable_translated
    Hai Hgva Hpmp Hlegal Hpma Htranslation Hbus Htranslate Hfaultpage Hphysical.
  destruct Hphysical as
    (fragment_error & observed_pa & pbmt & observed_translated & t_translate & fault_pa
     & exception & read_state & t_read & fault_va & addressed & t_addr & t_trap
     & Herror & Hactual & Htranslate_observed & _ & _ & _).
  assert (Htranslate_observed' : sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (entry, mem) (Values.Ok (observed_pa, pbmt, tt)) observed_translated t_translate).
  { rewrite <- Hai. exact Htranslate_observed. }
  assert (Hpa : observed_pa = ST.Physaddr pa).
  { destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Htranslate_observed' Htranslate)
      as (Hresult & _ & _). now inversion Hresult. }
  assert (Hpbmt : pbmt = ST.PBMT_PMA).
  { destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Htranslate_observed' Htranslate)
      as (Hresult & _ & _). now inversion Hresult. }
  subst observed_pa.
  destruct (scalar_exact_board_fp_aligned_load_actual_pma_fault h tlb entry rom ram fmt va pa ai
    tlb' translated walk ttrans tfaultpage fragment_error executed
    (t_translate ++ t_read ++ t_addr ++ t_trap)
    Haligned Hranges Htable Htable_translated Hai Hgva Hpmp Hlegal Hpma Htranslation Hbus
    Htranslate Hfaultpage Hactual) as (Hload & Hcanonical & Hfinal).
  split; [exact Hload|]. split; [now rewrite Herror, Hcanonical|].
  exact Hfinal.
Qed.

