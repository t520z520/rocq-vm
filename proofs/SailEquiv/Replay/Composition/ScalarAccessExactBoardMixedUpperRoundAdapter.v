(** Adapter from the focused aligned Bare U-type round to the mixed integer
    schedule's upper-provider interface. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions decidable.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  BareFetch DecodeEquiv_Upper ExecEquiv_Upper ScalarAccessExactBoardMixedIntegerRamSchedule
  ScalarAccessExactBoardBareUpperAlignedRound
  ScalarAccessExactBoardResetRegisterSuccessorFetch
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessSourceBoardMacro
  ScalarAccessSourceAlignedUpperRetireFields.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_mixed_upper_round_provider `{FloatOps}
    initial_ram disk sectors : mixed_upper_round_provider initial_ram disk sectors.
Proof.
  intros sys h s step_no kind uimm rd Hinv Hready Halign Hword Hrange Hpmp.
  destruct Hready as (Hwait & Hpriv & Hmie & Hlegal).
  assert (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs (sail_rva20s64_board_config 0x80000000) sys 0)
      (clint_mtime (sys_clint sys)) = None).
  { rewrite Hpriv. apply scalar_source_select_pending_none_mie_zero. exact Hmie. }
  assert (Hbare : translation_active (hart_csr h) (hart_priv h) = false).
  { rewrite Hpriv. reflexivity. }
  assert (Hdecode : decode32 (ram_word32 (sys_ram sys) (hart_pc h)) =
      Some (vm_upper (mixed_upper_opcode kind) rd (upper_imm uimm))).
  { rewrite Hword. apply vm_decode_upper. }
  pose proof (scalar_exact_board_bare_aligned_upper_round
    initial_ram disk sectors sys h s step_no (mixed_upper_opcode kind) uimm rd
    Hinv Hwait Hnone Hpriv Hbare Hlegal Halign Hrange
    ltac:(rewrite Hpriv; exact Hpmp) Hword Hdecode) as Hround.
  cbv zeta in Hround.
  destruct Hround as (final & trace & Hlabel & Hmacro & Hobserved & Hclocked
    & Hinv' & Hboundary' & Hram' & Hcontrols).
  set (ram := sys_ram sys).
  set (ic := icache_insert_half
      (icache_insert_half (hart_icache h) (hart_pc h) (ram_half ram (hart_pc h)))
      (bv_add_Z (hart_pc h) 2) (ram_half ram (bv_add_Z (hart_pc h) 2))).
  set (h' := set_sbuf
      (retire_to (write_xreg (set_icache (set_tlb h (hart_tlb h)) ic)
        rd (upper_result h uimm (mixed_upper_opcode kind)))
        (bv_add_Z (hart_pc h) 4)) []).
  assert (Hfields :
      hart_pc h' = bv_add_Z (hart_pc h) 4 /\
      hart_wait h' = hart_wait h /\
      hart_priv h' = hart_priv h /\
      csr_pmp (hart_csr h') = csr_pmp (hart_csr h) /\
      csr_mie (hart_csr h') = csr_mie (hart_csr h)).
  { exact (scalar_source_aligned_upper_retire_fields h ic rd
      (upper_result h uimm (mixed_upper_opcode kind))). }
  destruct Hfields as (Hpc' & Hwait' & Hpriv' & Hpmp' & Hmie').
  assert (Hready' : mixed_integer_source_ready h').
  { unfold mixed_integer_source_ready. repeat split.
    - rewrite Hwait'. exact Hwait.
    - rewrite Hpriv'. exact Hpriv.
    - rewrite Hmie'. exact Hmie.
    - rewrite Hpmp'. exact Hlegal. }
  assert (Hsysram : sys_ram
      (scalar_source_board_tick (scalar_source_board h' sys ram)) = sys_ram sys).
  { reflexivity. }
  assert (Hmem : mkSailPhysicalMemory
      (sys_rom (scalar_source_board_tick (scalar_source_board h' sys ram)))
      (sys_ram (scalar_source_board_tick (scalar_source_board h' sys ram))) =
      mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)).
  { reflexivity. }
  exists h', (scalar_source_board_tick (scalar_source_board h' sys ram)), final, trace.
  exact (conj Hpc' (conj Hpmp' (conj Hready' (conj Hinv'
    (conj Hsysram (conj Hmem (conj Hlabel (conj Hmacro
      (conj Hobserved (conj Hclocked Hcontrols)))))))))).
Qed.
