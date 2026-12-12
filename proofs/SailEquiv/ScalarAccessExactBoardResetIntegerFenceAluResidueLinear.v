(** Residue-aware exact-board linear certificate for RVC, upper immediates,
    BaseALU, and FENCE.I.  Upper remains word-aligned; BaseALU and FENCE.I
    admit either halfword residue.  The FENCE.I round itself is a provider
    premise so its aligned and split fetch implementations can evolve
    independently. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import RvcAddiComposition.
From RocqVMProofs.SailEquiv Require Import RvcEquiv_AluMacro.
From RocqVMProofs.SailEquiv Require Import DecodeEquiv_Upper.
From RocqVMProofs.SailEquiv Require Import DecodedBaseALU.
From RocqVMProofs.SailEquiv Require Import RvcBaseHalfwordFamilies.
From RocqVMProofs.SailEquiv Require Import BareFetch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardMixedIntegerRamSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardMixedLinearProviders.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareBaseAluLinearRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareBaseAluResidueTwoLinearRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardLinearRamSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareRvcRamSchedule.

Import ListNotations.
Open Scope Z_scope.

Local Definition residue_family_board := sail_rva20s64_board_config 0x80000000.
Local Definition residue_family_memory (sys : SysState) :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition residue_family_input (sys : SysState) (n : Z) : macro_input :=
  {| input_irqs := derive_irqs residue_family_board sys 0;
     input_mtime := clint_mtime (sys_clint sys); input_step_no := n;
     input_exit_wait := false; input_tick := fun _ => true |}.

Inductive reset_integer_fence_alu_residue_step :=
| ResidueRvc (insn : sail_riscv_types.instruction) (body : RvcIntegerBody) (rd : reg_id)
| ResidueUpper (kind : mixed_upper_kind) (uimm : bv 20) (rd : reg_id)
| ResidueBaseAlu (op : BaseALU) (rd : reg_id)
| ResidueFenceI (raw : word32).

Definition reset_integer_fence_alu_residue_advance
    (x : reset_integer_fence_alu_residue_step) : Z :=
  match x with ResidueRvc _ _ _ => 2 | _ => 4 end.
Definition reset_integer_fence_alu_residue_ready := mixed_integer_source_ready.

Definition reset_integer_fence_alu_residue_head
    (ram : RamState) (pmp : PmpState) (pc : paddr)
    (x : reset_integer_fence_alu_residue_step) : Prop :=
  match x with
  | ResidueRvc insn body rd =>
      rvc_alu_encoding (ram_half ram pc) insn body rd /\
      scalar_bare_rvc_ram_fetch_ok pmp pc
  | ResidueUpper kind uimm rd =>
      Z.rem (bv_unsigned pc) 4 = 0 /\
      ram_word32 ram pc = encode_upper (mixed_upper_opcode kind) uimm rd /\
      range_contains (vb_ram_base residue_family_board)
        (vb_ram_size residue_family_board) pc W4 = true /\
      pmp_check pmp PrivM pc W4 AccFetch = true
  | ResidueBaseAlu op rd =>
      ram_word32 ram pc = encode_base_alu op rd /\
      ((Z.rem (bv_unsigned pc) 4 = 0 /\
        range_contains (vb_ram_base residue_family_board)
          (vb_ram_size residue_family_board) pc W4 = true /\
        pmp_check pmp PrivM pc W4 AccFetch = true) \/
       (Z.rem (bv_unsigned pc) 4 = 2 /\
        range_contains (vb_ram_base residue_family_board)
          (vb_ram_size residue_family_board) pc W2 = true /\
        range_contains (vb_ram_base residue_family_board)
          (vb_ram_size residue_family_board) (bv_add_Z pc 2) W2 = true /\
        pmp_check pmp PrivM pc W2 AccFetch = true /\
        pmp_check pmp PrivM (bv_add_Z pc 2) W2 AccFetch = true))
  | ResidueFenceI raw =>
      decode32 raw = Some I_FenceI /\
      ram_word32 ram pc = raw /\
      ((Z.rem (bv_unsigned pc) 4 = 0 /\
        range_contains (vb_ram_base residue_family_board)
          (vb_ram_size residue_family_board) pc W4 = true /\
        pmp_check pmp PrivM pc W4 AccFetch = true) \/
       (Z.rem (bv_unsigned pc) 4 = 2 /\
        range_contains (vb_ram_base residue_family_board)
          (vb_ram_size residue_family_board) pc W2 = true /\
        range_contains (vb_ram_base residue_family_board)
          (vb_ram_size residue_family_board) (bv_add_Z pc 2) W2 = true /\
        pmp_check pmp PrivM pc W2 AccFetch = true /\
        pmp_check pmp PrivM (bv_add_Z pc 2) W2 AccFetch = true))
  end.

Section ResidueDispatcher.
Context `{FO : FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition residue_fence_round_provider : Prop :=
  forall sys h s n raw,
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
    reset_integer_fence_alu_residue_ready h ->
    reset_integer_fence_alu_residue_head (sys_ram sys)
      (csr_pmp (hart_csr h)) (hart_pc h) (ResidueFenceI raw) ->
    exists h' sys' final trace observation,
      hart_pc h' = bv_add_Z (hart_pc h) 4 /\
      csr_pmp (hart_csr h') = csr_pmp (hart_csr h) /\
      reset_integer_fence_alu_residue_ready h' /\ sys_ram sys' = sys_ram sys /\
      residue_family_memory sys' = residue_family_memory sys /\
      scalar_exact_board_ram_outcome_round initial_ram disk sectors
        (residue_family_input sys n) sys h s false sys' h' final trace observation /\
      sail_macro_step (sail_scalar_physical_effects residue_family_board)
        n false (fun _ => true) s (residue_family_memory sys)
        false final (residue_family_memory sys') trace.

Theorem scalar_exact_board_reset_integer_fence_alu_residue_linear_provider
    (Hrvc : scalar_exact_board_mixed_rvc_linear_provider initial_ram disk sectors)
    (Hupper : mixed_upper_round_provider initial_ram disk sectors)
    (Hbase0 : @linear_round_provider FO initial_ram disk sectors
      ScalarAccessExactBoardBareBaseAluLinearRound.exact_base_alu_step
      ScalarAccessExactBoardBareBaseAluLinearRound.exact_base_alu_advance
      ScalarAccessExactBoardBareBaseAluLinearRound.exact_base_alu_ready
      ScalarAccessExactBoardBareBaseAluLinearRound.exact_base_alu_head
      ScalarAccessExactBoardBareBaseAluLinearRound.base_linear_input)
    (Hbase2 : @linear_round_provider FO initial_ram disk sectors
      ScalarAccessExactBoardBareBaseAluLinearRound.exact_base_alu_step
      ScalarAccessExactBoardBareBaseAluLinearRound.exact_base_alu_advance
      ScalarAccessExactBoardBareBaseAluLinearRound.exact_base_alu_ready
      ScalarAccessExactBoardBareBaseAluResidueTwoLinearRound.residue_base_alu_head
      ScalarAccessExactBoardBareBaseAluResidueTwoLinearRound.residue_base_linear_input)
    (Hfence : residue_fence_round_provider) :
  @linear_round_provider FO initial_ram disk sectors
    reset_integer_fence_alu_residue_step reset_integer_fence_alu_residue_advance
    reset_integer_fence_alu_residue_ready reset_integer_fence_alu_residue_head
    residue_family_input.
Proof.
  pose proof (scalar_exact_board_mixed_linear_round_dispatch
      initial_ram disk sectors Hrvc Hupper) as Hmixed.
  unfold linear_round_provider.
  intros sys h s n x Hinv Hready Hhead.
  destruct x as [insn body rd|kind uimm rd|op rd|raw].
  - simpl in Hhead.
    exact (Hmixed sys h s n (MixedRvcStep insn body rd) Hinv Hready Hhead).
  - simpl in Hhead.
    exact (Hmixed sys h s n (MixedUpperStep kind uimm rd) Hinv Hready Hhead).
  - simpl in Hhead. destruct Hhead as (Hword & [Haligned|Hsplit]).
    + destruct Haligned as (Hrem & Hrange & Hpmp).
      exact (Hbase0 sys h s n
        {| ScalarAccessExactBoardBareBaseAluLinearRound.exact_base_alu_op := op;
           ScalarAccessExactBoardBareBaseAluLinearRound.exact_base_alu_rd := rd |}
        Hinv Hready (conj Hrem (conj Hword (conj Hrange Hpmp)))).
    + destruct Hsplit as (Hrem & Hlo & Hhi & Hplo & Hphi).
      exact (Hbase2 sys h s n
        {| ScalarAccessExactBoardBareBaseAluLinearRound.exact_base_alu_op := op;
           ScalarAccessExactBoardBareBaseAluLinearRound.exact_base_alu_rd := rd |}
        Hinv Hready (conj Hrem (conj Hword (conj Hlo (conj Hhi (conj Hplo Hphi)))))).
  - simpl in Hhead. exact (Hfence sys h s n raw Hinv Hready Hhead).
Qed.

End ResidueDispatcher.
