From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Exec Require Import FastMem Runner.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun InitHartEquiv.

Import ListNotations.
Open Scope Z_scope.

Local Definition mip := ST.R_bitvector_64 ST.mip.
Local Definition menvcfg := ST.R_bitvector_64 ST.menvcfg.
Local Definition addr_menvcfg := Z_to_bv 12 0x30a.
Local Definition addr_stimecmp := Z_to_bv 12 0x14d.
Local Definition zero := Z_to_bv 64 0.
Local Definition one := Z_to_bv 64 1.
Local Definition stce_on := Z_to_bv 64 0x8000000000000000.

Local Definition s0 :=
  ST.register_set (ST.R_bitvector_64 ST.mtimecmp) (Z_to_bv 64 2)
  (ST.register_set (ST.R_bitvector_64 ST.mtime) one
  (ST.register_set (ST.R_bitvector_64 ST.stimecmp) zero
  (ST.register_set menvcfg stce_on
  (sail_boot_state [] (Z_to_bv 64 0x80000000) zero 0)))).

Local Definition stce_transition :=
  ST.Defs.bind (Sail.update_mip tt) (fun _ =>
  ST.Defs.bind (Sail.write_CSR addr_menvcfg zero) (fun wrote =>
  ST.Defs.bind (Sail.update_mip tt) (fun _ =>
  ST.Defs.bind (Sail.read_mip ST.ExcludePlatformInterrupts) (fun pending =>
  ST.returnM (wrote, pending))))).

Local Definition stce_run :=
  run_sail 256 (with_registers reject_effects) stce_transition s0.
Local Definition stce_final :=
  match stce_run with inl (_, s, _) => s | inr _ => s0 end.
Local Definition stce_trace :=
  match stce_run with inl (_, _, tr) => tr | inr _ => [] end.

Local Definition stce_output :=
  match stce_run with inl (out, _, _) => out | inr _ => (Values.Ok zero, zero) end.

Theorem sail_stip_stays_pending_after_stce_disable :
  sail_run (with_registers reject_effects) stce_transition s0
    stce_output stce_final stce_trace /\
  (match fst stce_output with Values.Ok v => Some (bv_unsigned v) | _ => None end) = Some 0 /\
  bv_unsigned (snd stce_output) = 0x20 /\
  bv_unsigned (ST.register_lookup menvcfg stce_final) = 0.
Proof.
  split.
  - apply (run_sail_sound 256). change (stce_run =
      inl (stce_output, stce_final, stce_trace)).
    vm_compute. reflexivity.
  - vm_compute. repeat split.
Qed.

Local Definition unlatched_csr_transition :=
  match csr_write init_csr_state PrivM addr_menvcfg stce_on with
  | Some enabled =>
      match csr_write enabled PrivM addr_stimecmp zero with
      | Some ready =>
          match csr_write ready PrivM addr_menvcfg zero with
          | Some disabled =>
              Some (bv_bit (get_mip ready empty_irq_lines one) 5,
                    bv_bit (get_mip disabled empty_irq_lines one) 5)
          | None => None
          end
      | None => None
      end
  | None => None
  end.

Theorem unlatched_stip_clears_after_stce_disable :
  unlatched_csr_transition = Some (true, false).
Proof. vm_compute. reflexivity. Qed.

Local Definition runner_stce_transition :=
  let entry := Z_to_bv 64 0x80000000 in
  let board := sail_rva20s64_board_config 0x1000 in
  let ram := fmem_write_bytes (fmem_create 0x80000000 0x1000)
    0x80000000 (map (Z_to_bv 8) [0x73; 0x10; 0xa0; 0x30]) in
  let sys := init_exec_sys_state board entry (fmem_create 0x1000 0x1000)
    ram (fmem_create 0 0) 0 in
  let h := init_hart_state entry zero 0 in
  match csr_write (hart_csr h) PrivM addr_menvcfg stce_on with
  | None => None
  | Some enabled =>
      match csr_write enabled PrivM addr_stimecmp zero with
      | None => None
      | Some ready =>
          let h := set_csr h ready in
          let clock := mkClintState empty (<[0%nat := Z_to_bv 64 2]> empty) one in
          let sys := BuildExecSysState (<[0%nat := h]> (esys_harts sys))
            (esys_rom sys) (esys_ram sys) clock (esys_plic sys)
            (esys_uart sys) (esys_blk sys) (esys_disk sys) (esys_sig sys) in
          let after := exec_hart_step board 0%nat sys in
          option_map (fun next =>
            let cs := hart_csr next in
            (bv_unsigned (hart_pc next), sstc_enabled cs,
             bv_bit (get_mip cs (exec_derive_irqs board after 0%nat) one) 5))
            (esys_harts after !! 0%nat)
      end
  end.

Example runner_latches_the_timer_sample_when_disabling_stce :
  runner_stce_transition = Some (0x80000004, false, true).
Proof. vm_compute. reflexivity. Qed.
