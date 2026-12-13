(** Four-family exact-board linear round dispatcher: compressed ALU, upper
    immediate, aligned BaseALU, and an external FENCE.I provider premise. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailMacro SailScalarPhysicalBus MacroSchedule SailPhysicalBus BoundaryOutcomeAgreement SailIrqUpdate Sv39EquivPmpScan RvcAddiComposition RvcEquiv_AluMacro DecodeEquiv_Upper DecodedBaseALU RvcBaseHalfwordFamilies BareFetch RamChunks.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardMixedIntegerRamSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardMixedLinearProviders.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareBaseAluLinearRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareBaseAluForwardRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardLinearRamSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareRvcRamProgram.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareRvcRamSchedule.

Open Scope Z_scope.

Local Definition family_board := sail_rva20s64_board_config 0x80000000.
Local Definition family_memory (sys : SysState) :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition family_input (sys : SysState) (n : Z) : macro_input :=
  {| input_irqs := derive_irqs family_board sys 0;
     input_mtime := clint_mtime (sys_clint sys); input_step_no := n;
     input_exit_wait := false; input_tick := fun _ => true |}.

Inductive reset_integer_fence_alu_step :=
| FamilyRvc (insn : sail_riscv_types.instruction) (body : RvcIntegerBody) (rd : reg_id)
| FamilyUpper (kind : mixed_upper_kind) (uimm : bv 20) (rd : reg_id)
| FamilyBaseAlu (op : BaseALU) (rd : reg_id)
| FamilyFenceI (raw : word32).

Definition reset_integer_fence_alu_advance (x : reset_integer_fence_alu_step) : Z :=
  match x with FamilyRvc _ _ _ => 2 | _ => 4 end.
Definition reset_integer_fence_alu_ready := mixed_integer_source_ready.

Section FamilyDispatcher.
Context `{FO : FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).
Variable fence_head : RamState -> PmpState -> paddr -> word32 -> Prop.

Definition reset_integer_fence_alu_head (ram : RamState) (pmp : PmpState)
    (pc : paddr) (x : reset_integer_fence_alu_step) : Prop :=
  match x with
  | FamilyRvc insn body rd =>
      rvc_alu_encoding (ram_half ram pc) insn body rd /\
      scalar_bare_rvc_ram_fetch_ok pmp pc
  | FamilyUpper kind uimm rd =>
      Z.rem (bv_unsigned pc) 4 = 0 /\
      ram_word32 ram pc = encode_upper (mixed_upper_opcode kind) uimm rd /\
      range_contains (vb_ram_base family_board) (vb_ram_size family_board) pc W4 = true /\
      pmp_check pmp PrivM pc W4 AccFetch = true
  | FamilyBaseAlu op rd =>
      Z.rem (bv_unsigned pc) 4 = 0 /\
      ram_word32 ram pc = encode_base_alu op rd /\
      range_contains (vb_ram_base family_board) (vb_ram_size family_board) pc W4 = true /\
      pmp_check pmp PrivM pc W4 AccFetch = true
  | FamilyFenceI raw => fence_head ram pmp pc raw
  end.

Definition reset_integer_fence_round_provider : Prop :=
  forall sys h s n raw,
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
    reset_integer_fence_alu_ready h ->
    fence_head (sys_ram sys) (csr_pmp (hart_csr h)) (hart_pc h) raw ->
    exists h' sys' final trace observation,
      hart_pc h' = bv_add_Z (hart_pc h) 4 /\
      csr_pmp (hart_csr h') = csr_pmp (hart_csr h) /\
      reset_integer_fence_alu_ready h' /\ sys_ram sys' = sys_ram sys /\
      family_memory sys' = family_memory sys /\
      scalar_exact_board_ram_outcome_round initial_ram disk sectors (family_input sys n)
        sys h s false sys' h' final trace observation /\
      sail_macro_step (sail_scalar_physical_effects family_board)
        n false (fun _ => true) s (family_memory sys)
        false final (family_memory sys') trace.

Theorem scalar_exact_board_reset_integer_fence_alu_linear_provider
    (Hrvc : scalar_exact_board_mixed_rvc_linear_provider
      initial_ram disk sectors)
    (Hupper : mixed_upper_round_provider initial_ram disk sectors)
    (Hbase : @linear_round_provider FO initial_ram disk sectors
      ScalarAccessExactBoardBareBaseAluLinearRound.exact_base_alu_step
      ScalarAccessExactBoardBareBaseAluLinearRound.exact_base_alu_advance
      ScalarAccessExactBoardBareBaseAluLinearRound.exact_base_alu_ready
      ScalarAccessExactBoardBareBaseAluLinearRound.exact_base_alu_head
      ScalarAccessExactBoardBareBaseAluLinearRound.base_linear_input)
    (Hfence : reset_integer_fence_round_provider) :
  @linear_round_provider FO initial_ram disk sectors
    reset_integer_fence_alu_step reset_integer_fence_alu_advance
    reset_integer_fence_alu_ready reset_integer_fence_alu_head family_input.
Proof.
  pose proof (scalar_exact_board_mixed_linear_round_dispatch
      initial_ram disk sectors Hrvc Hupper) as Hmixed.
  unfold linear_round_provider.
  intros sys h s n x Hinv Hready Hhead.
  destruct x as [insn body rd|kind uimm rd|op rd|raw].
  - simpl in Hhead.
    exact (Hmixed sys h s n (MixedRvcStep insn body rd)
      Hinv Hready Hhead).
  - simpl in Hhead.
    exact (Hmixed sys h s n (MixedUpperStep kind uimm rd)
      Hinv Hready Hhead).
  - exact (Hbase sys h s n (Build_exact_base_alu_step op rd) Hinv Hready Hhead).
  - simpl in Hhead. exact (Hfence sys h s n raw Hinv Hready Hhead).
Qed.
End FamilyDispatcher.
