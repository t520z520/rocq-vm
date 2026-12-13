(** * Relate floating-point execution and RAM bytes after a successful virtual read *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  RamChunks MachineRegisterEquiv SailPostlude FloatEquiv_Dirty ScalarAccessReadRam ScalarAccessFpLoadExecution
  ScalarAccessFpLoadValue ScalarAccessFpMoveState FloatEquiv_Freg SailScalarPhysicalBus
  ScalarAccessPmaRangeComposition IrqEquivTimerProfile.

Open Scope Z_scope.

Lemma scalar_fp_ram_payload32 ram pa :
  scalar_ram_read_payload ram pa 4 =
  bv_extract 0 32 (le_bytes_to_word64 (mem_read_bytes ram pa 4)).
Proof.
  unfold scalar_ram_read_payload, le_bytes_to_word64.
  pose proof (little_endian_to_bv_bound 8 (mem_read_bytes ram pa 4)) as Hbound.
  rewrite length_mem_read_bytes in Hbound.
  apply bv_eq. rewrite bv_extract_unsigned, Z.shiftr_0_r.
  set (raw := little_endian_to_bv 8 (mem_read_bytes ram pa 4)) in *.
  change (0 <= raw < 4294967296) in Hbound.
  assert (H32 : 0 <= raw < bv_modulus 32) by exact Hbound.
  assert (H64 : 0 <= raw < bv_modulus 64).
  { change (0 <= raw < 18446744073709551616). lia. }
  change (bv_unsigned (Z_to_bv 32 raw) = bv_wrap 32 (bv_unsigned (Z_to_bv 64 raw))).
  rewrite (Z_to_bv_small 32 raw H32), (Z_to_bv_small 64 raw H64).
  symmetry. apply bv_wrap_small. exact H32.
Qed.

Lemma scalar_sail_fp_load_success_physical board mem s accessed fmt
    (imm : bv 12) (rs : reg_id) (rd : freg_id) data trace :
  let width := scalar_fp_mem_width fmt in
  let value := @Sail.nan_box (8 * width) 64 data in
  sail_run (sail_scalar_physical_effects board)
    (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) width
      (ST.Load ST.Data) false false false)
    (s, mem) (Ok data) (accessed, mem) trace ->
  Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg accessed) = false ->
  exists full_trace,
    sail_run (sail_scalar_physical_effects board) (Sail.execute (scalar_sail_fp_load fmt imm rs rd))
      (s, mem) Sail.RETIRE_SUCCESS (fp_dirty_fd (fp_write_freg accessed rd value), mem) full_trace.
Proof.
  intros width value Hread Hpriv.
  destruct (fp_wF_bits_runs reject_effects accessed rd value Hpriv) as (write_trace & Hwrite).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hwrite) as Hwrite_mem.
  destruct fmt; eexists.
  all: cbn [scalar_sail_fp_load Sail.execute Sail.execute_LOAD_FP].
  all: eapply sail_run_bind; [apply assert_true_run|].
  all: cbn beta.
  all: eapply sail_run_bind; [exact Hread|].
  all: cbn beta iota.
  all: eapply fp_sail_run_bind0; [exact Hwrite_mem|constructor].
Qed.

Theorem scalar_fp_ram_load_body_agrees board mem h s accessed fmt
    (imm : bv 12) (rs : reg_id) (rd : freg_id) ram pa read_trace :
  let w := scalar_fp_access_width fmt in
  let bytes := mem_read_bytes ram pa (width_bytes w) in
  let payload := scalar_ram_read_payload ram pa (width_bytes w) in
  let value := match fmt with
    | Fp32 => box_f32 (bv_extract 0 32 (le_bytes_to_word64 bytes))
    | Fp64 => le_bytes_to_word64 bytes
    end in
  R_hart h accessed ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
      (ST.Load ST.Data) false false false)
    (s, mem) (Ok payload) (accessed, mem) read_trace ->
  exists final trace,
    sail_run (sail_scalar_physical_effects board) (Sail.execute (scalar_sail_fp_load fmt imm rs rd))
      (s, mem) Sail.RETIRE_SUCCESS (final, mem) trace /\
    final = fp_dirty_fd (fp_write_freg accessed rd value) /\
    R_hart (write_freg h rd value) final.
Proof.
  intros w bytes payload value Hrelated Hread.
  assert (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg accessed) = false).
  { change (Sail.privLevel_is_virtual (ST.register_lookup SailPostlude.sail_priv_reg accessed) = false).
    pose proof (R_hart_privilege _ _ Hrelated) as Hp. unfold R_privilege in Hp.
    rewrite Hp. destruct (hart_priv h); reflexivity. }
  destruct fmt.
  - assert (Hpayload : payload = bv_extract 0 32 (le_bytes_to_word64 bytes)).
    { apply scalar_fp_ram_payload32. }
    rewrite Hpayload in Hread.
    destruct (scalar_sail_fp_load_success_physical board mem s accessed Fp32 imm rs rd _ _
      Hread Hvirt) as (trace & Hexecute).
    eexists _, trace. split; [exact Hexecute|].
    split; [reflexivity|].
    exact (scalar_fp_load32_writeback_agrees h accessed rd bytes Hrelated).
  - destruct (scalar_sail_fp_load_success_physical board mem s accessed Fp64 imm rs rd _ _
      Hread Hvirt) as (trace & Hexecute).
    eexists _, trace. split; [exact Hexecute|].
    split; [apply f_equal, f_equal; apply ScalarAccessFpMoveState.scalar_sail_nan_box64|].
    exact (scalar_fp_load64_writeback_agrees h accessed rd bytes Hrelated).
Qed.
