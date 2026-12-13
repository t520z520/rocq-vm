(** * Generated Bare mtime setup and virtual read from related board state *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude
  SailScalarPhysicalBus SailPhysicalBus HartStateEquiv PmpEquiv IrqEquivTimerProfile Sv39EquivPmpScan
  ClintEquiv_Profile ScalarMstatusModePreservation ScalarAccessPaging
  ScalarAccessPointerMask ScalarAccessBootPma ScalarAccessBareTranslation
  ScalarAccessBoardClintCheckedRead ScalarAccessBoardBareMtimeGeneratedRead
  ScalarAccessBoardBareMtimeReadable ScalarAccessBoardBareMtimeSetup.

Import ListNotations.
Open Scope Z_scope.

Local Definition mtime_address : paddr := Z_to_bv 64 0x0200BFF8.

(** The same state supplies address setup and the complete generated
    virtual read, from architectural and board policy facts. *)
Theorem scalar_sail_board_bare_mtime_virtual_read_from_profile `{FloatOps}
    bcfg sys h s rs (imm : mword 12) :
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
               ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let handle := sail_scalar_physical_effects bcfg in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  bv_add (read_xreg h rs) (sext64 imm) = mtime_address ->
  eff = PrivM ->
  R_hart h s ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_paging_registers cs eff s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys) s ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff mtime_address W8 AccLoad = true ->
  exists info_trace address_trace read_trace,
    sail_run handle (Sail.default_access_info (ST.Load ST.Data))
      (s, mem) ai (s, mem) info_trace /\
    sail_run handle
      (Sail.get_transformed_data_addr (ST.Regidx rs) (Sail.sign_extend' 64 imm)
        (ST.Load ST.Data) ai 8)
      (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr mtime_address))
      (s, mem) address_trace /\
    sail_run handle (Sail.vmem_read_addr (ST.Virtaddr mtime_address) 8
      (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok (clint_mtime (sys_clint sys))) (s, mem) read_trace.
Proof.
  intros cs eff ai handle mem Hva Hmachine Hhart Hstatus Hpaging HS Hpmm Hhartid Hclint
    Htable Hlegal Hallow.
  destruct (scalar_sail_board_bare_mtime_access_setup bcfg h s mem rs imm
    Hva Hmachine Hhart Hstatus Hpaging HS Hpmm)
    as (ti & ta & tactive & Hinfo & Haddress & Hactive & _ & Hmisalign & Hsplit & Hsingle).
  assert (Hinact : translation_active cs eff = false) by (rewrite Hmachine; reflexivity).
  destruct (sail_scalar_translate_bare bcfg cs eff mtime_address (ST.Load ST.Data) s mem
    Hpaging Hinact eq_refl) as (ttranslation & Htranslate).
  destruct (scalar_sail_mtime_pmp_allow_from_source bcfg cs s (sys_rom sys) (sys_ram sys) eff
    (R_hart_pmp _ _ Hhart) Hlegal Hallow) as (tpmp & Hpmp).
  destruct (scalar_sail_board_bare_mtime_within_mmio_readable bcfg s mem Hhartid)
    as (tmmio & Hwidth).
  destruct (scalar_sail_board_bare_mtime_translate_and_read_value bcfg (sys_clint sys)
    s mem (pmp_sail_priv eff) ttranslation tpmp tmmio Hhartid Hclint Htable Htranslate Hpmp Hwidth)
    as (tread & Hread).
  set (priv_reg := ST.R_Privilege ST.cur_privilege).
  set (priv := ST.register_lookup priv_reg s).
  assert (Hpriv : exists trace, sail_run handle (ST.Defs.read_reg priv_reg)
    (s, mem) priv (s, mem) trace).
  { unfold priv. eexists. eapply SailRunNext; [reflexivity | constructor]. }
  destruct Hpriv as (tpriv & Hpriv).
  assert (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [sr m]. reflexivity. }
  destruct (sail_board_clint_mtime_vmem_read_addr handle Hnoextra (sys_clint sys)
    (ST.Virtaddr mtime_address) ai (s, mem) priv priv false tpriv tactive
    (ttranslation ++ tread) tpriv Hpriv
    ltac:(unfold Sail.match_memory_trigger_before; rewrite sail_sdtrig_disabled; reflexivity)
    Hmisalign Hsplit Hsingle Hactive Hread Hpriv
    ltac:(unfold Sail.match_memory_trigger_after; rewrite sail_sdtrig_disabled; reflexivity))
    as (trace & Hread_final).
  exists ti, ta, trace. repeat split; assumption.
Qed.
