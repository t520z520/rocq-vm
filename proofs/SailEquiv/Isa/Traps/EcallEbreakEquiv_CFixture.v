From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import FastMem Runner.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  PCBridge XRegBridge RamReadAdapter InitHartEquiv.

Import ListNotations.
Open Scope Z_scope.

Local Definition ram_base := 0x80000000.
Local Definition ram_size := 0x1000.
Local Definition c_break_bytes := map (Z_to_bv 8) [0x02; 0x90; 0; 0].
Local Definition board := sail_clint_virt_config ram_size.

Local Definition runner_result (start : Z) :=
  let ram := fmem_write_bytes (fmem_create ram_base ram_size) start c_break_bytes in
  let sys := init_exec_sys_state board (Z_to_bv 64 start) (fmem_create 0x1000 0x1000)
    ram (fmem_create 0 0) 0 in
  let after := exec_hart_step board 0%nat sys in
  option_map (fun h => let c := hart_csr h in
    (bv_unsigned (hart_pc h), bv_unsigned (csr_mcause c),
      bv_unsigned (csr_mepc c), bv_unsigned (csr_mtval c),
      bv_unsigned (csr_mcycle c), bv_unsigned (csr_minstret c)))
    (esys_harts after !! 0%nat).

Local Definition ram_region : ST.PMA_Region :=
  ST.Build_PMA_Region (Z_to_bv 64 ram_base) (Z_to_bv 64 ram_size)
    (ST.Build_PMA ST.MainMemory true true true true true true true
      (ST.Build_PMAMisalignedExceptions None None ST.AccessFault ST.AccessFault)
      ST.AMOCASQ ST.RsrvEventual true true true 0 0) true.

Local Definition sail_result (start : Z) :=
  let pc := Z_to_bv 64 start in
  let ram := load_bytes_at pc c_break_bytes empty_ram in
  let s := sail_boot_state [ram_region] pc (Z_to_bv 64 0) 0 in
  let handler := with_registers_and_bus (with_plain_ram_reads ram_base ram_size reject_effects) in
  match run_sail 1024 handler (sail_macro_program 0 false (fun _ => true)) (s,ram) with
  | inl (_, (s', _), _) =>
      Some (bv_unsigned (sail_pc s'),
        bv_unsigned (ST.register_lookup (ST.R_bitvector_64 ST.mcause) s'),
        bv_unsigned (ST.register_lookup (ST.R_bitvector_64 ST.mepc) s'),
        bv_unsigned (ST.register_lookup (ST.R_bitvector_64 ST.mtval) s'),
        bv_unsigned (ST.register_lookup (ST.R_bitvector_64 ST.mcycle) s'),
        bv_unsigned (ST.register_lookup (ST.R_bitvector_64 ST.minstret) s'))
  | inr _ => None
  end.

Example c_ebreak_word_aligned_machine_macro :
  sail_result 0x80000000 = Some (0, 3, 0x80000000, 0x80000000, 1, 0) /\
  runner_result 0x80000000 = Some (0, 3, 0x80000000, 0x80000000, 1, 0).
Proof. vm_compute. split; reflexivity. Qed.

Example c_ebreak_halfword_aligned_machine_macro :
  sail_result 0x80000002 = Some (0, 3, 0x80000002, 0x80000002, 1, 0) /\
  runner_result 0x80000002 = Some (0, 3, 0x80000002, 0x80000002, 1, 0).
Proof. vm_compute. split; reflexivity. Qed.
