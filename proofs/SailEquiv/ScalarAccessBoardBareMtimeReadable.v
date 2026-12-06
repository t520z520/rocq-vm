(** * Concrete generated MMIO readability for CLINT mtime *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import CSR PMP Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailScalarPhysicalBus SailPhysicalBus
  PmpEquiv HartStateEquiv Sv39EquivPmpScan ScalarAccessPmpScan SailScalarPhysicalBusEmbed ScalarAccessPmaRangeComposition ScalarAccessBootPma
  ClintEquiv_Profile ScalarAccessBoardBareMtimeGeneratedRead.

Import ListNotations.
Open Scope Z_scope.

Local Definition board_mtime_pa : paddr := Z_to_bv 64 0x0200BFF8.

Local Lemma scalar_bare_mtime_within_clint s :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.within_clint (ST.Physaddr board_mtime_pa) 8) s true s tr.
Proof.
  intro Hhart. eexists. unfold Sail.within_clint, board_mtime_pa.
  eapply SailRunNext; [reflexivity |].
  cbn beta zeta. rewrite Hhart. vm_compute. constructor.
Qed.

(** At hart zero the generated CLINT aperture contains the complete aligned
    W8 mtime interval. The Sail check itself therefore returns true; neither
    the memory image nor any separate device permission premise is needed. *)
Theorem scalar_sail_board_bare_mtime_within_mmio_readable `{FloatOps}
    bcfg s mem :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tr, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.within_mmio_readable (ST.Physaddr board_mtime_pa) 8)
    (s, mem) true (s, mem) tr.
Proof.
  intro Hhart.
  destruct (scalar_bare_mtime_within_clint s Hhart) as [tc Hclint].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    bcfg mem _ _ _ _ _ _ Hclint) as Hclint'.
  exists (tc ++ []).
  unfold Sail.within_mmio_readable. cbn [Sail.get_config_rvfi].
  unfold ST.Defs.or_boolM at 1.
  eapply sail_run_bind; [exact Hclint' |].
  cbn beta iota zeta. constructor.
Qed.


Lemma scalar_sail_mtime_pmp_allow_from_source bcfg cs s rom ram priv :
  let mem := mkSailPhysicalMemory rom ram in
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv board_mtime_pa W8 AccLoad = true ->
  exists tr, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.pmpCheck (ST.Physaddr board_mtime_pa) 8 (ST.Load ST.Data) (pmp_sail_priv priv))
    (s, mem) None (s, mem) tr.
Proof.
  intros mem Hrel Hlegal Hallow.
  destruct (sail_scalar_pmp_scan_from_table_on_board bcfg rom cs s ram board_mtime_pa
    8 priv AccLoad Hrel Hlegal ltac:(change (0 <= 8 < 18446744073709551616); lia))
    as (tr & Hrun).
  change (sail_run (sail_scalar_physical_effects bcfg)
    (Sail.pmpCheck (ST.Physaddr board_mtime_pa) 8 (ST.Load ST.Data) (pmp_sail_priv priv))
    (s, mem) (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) priv board_mtime_pa W8 AccLoad))
    (s, mem) tr) in Hrun.
  rewrite Hallow in Hrun. now exists tr.
Qed.

Theorem scalar_sail_board_mtime_checked_read_from_related_state `{FloatOps}
    bcfg st cs s rom ram priv :
  let mem := mkSailPhysicalMemory rom ram in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv board_mtime_pa W8 AccLoad = true ->
  exists tr, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.checked_mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv priv)
      (ST.Physaddr board_mtime_pa) 8 false false false false)
    (s, mem) (Values.Ok (clint_mtime st, tt)) (s, mem) tr.
Proof.
  intros mem Hhart Hclint Htable Hpmp Hlegal Hallow.
  destruct (scalar_sail_mtime_pmp_allow_from_source bcfg cs s rom ram priv Hpmp Hlegal Hallow)
    as (tpmp & Hpmp_run).
  destruct (scalar_sail_board_bare_mtime_within_mmio_readable bcfg s mem Hhart)
    as (tmmio & Hwidth).
  exact (scalar_sail_board_bare_mtime_checked_read_from_table bcfg st s mem
    (pmp_sail_priv priv) tpmp tmmio Hhart Hclint Htable Hpmp_run Hwidth).
Qed.
