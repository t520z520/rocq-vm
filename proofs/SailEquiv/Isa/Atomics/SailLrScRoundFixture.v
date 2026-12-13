From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import FastMem Runner.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  InitHartEquiv PCBridge XRegBridge LrScEquiv RamReadAdapter.

Import ListNotations.
Open Scope Z_scope.

Local Definition entry : paddr := Z_to_bv 64 0x80000000.
Local Definition cell : paddr := Z_to_bv 64 0x80000040.
Local Definition start_data := word_to_le_bytes W4 (Z_to_bv 64 0x80000080).
Local Definition store_data : word64 := Z_to_bv 64 0x01234567.
Local Definition x i := Z_to_bv 5 i.
Local Definition reg_pma :=
  ST.Build_PMA_Region entry (Z_to_bv 64 0x1000)
    (ST.Build_PMA ST.MainMemory true true true true true true true
      (ST.Build_PMAMisalignedExceptions None None ST.AccessFault ST.AccessFault)
      ST.AMOCASQ ST.RsrvEventual true true true 0 0) true.

(* LR.W x3,(x1), SC.W x4,x2,(x1), SC.W x5,x2,(x1). *)
Local Definition code :=
  map (Z_to_bv 8) [0xaf; 0xa1; 0x00; 0x10; 0x2f; 0xa2; 0x20; 0x18;
    0xaf; 0xa2; 0x20; 0x18].

Local Definition fetch_ram : effect_handler_on LrScEffectState :=
  fun T effect '(s, (ram, envelope)) =>
    match with_plain_ram_reads 0x80000000 0x1000 reject_effects T effect (s, ram) with
    | Some (result, (s', ram')) => Some (result, (s', (ram', envelope)))
    | None => None
    end.

Local Definition sail_run_one step_no envelope s ram :=
  match run_sail 1024 (with_lrsc_envelope (with_registers_and_bus fetch_ram))
      (sail_macro_program step_no false (fun _ => true)) (s, (ram, Some envelope)) with
  | inl (false, (s', (ram', _)), _) => Some (s', ram')
  | _ => None
  end.

Local Definition no_reservation {A} (res : option A) : bool :=
  match res with None => true | Some _ => false end.

Local Definition observed_sail_round :=
  let ram := load_bytes_at cell start_data (load_bytes_at entry code empty_ram) in
  let s := sail_boot_state [reg_pma] entry (Z_to_bv 64 0) 0 in
  let s := sail_xwrite (sail_xwrite s (x 1) cell) (x 2) store_data in
  match sail_run_one 0 (lr_envelope cell W4 false false) s ram with
  | None => None
  | Some (s1, ram1) =>
      match sail_run_one 1 (sc_envelope cell W4 false false) s1 ram1 with
      | None => None
      | Some (s2, ram2) =>
          match sail_run_one 2 (sc_envelope cell W4 false false) s2 ram2 with
          | None => None
          | Some (s3, ram3) =>
              Some (bv_unsigned (sail_pc s3), bv_unsigned (sail_xread s3 (x 3)),
                bv_unsigned (sail_xread s3 (x 4)), bv_unsigned (sail_xread s3 (x 5)),
                bv_unsigned (le_bytes_to_word64 (mem_read_bytes ram3 cell 4)),
                no_reservation (ST.register_lookup sail_reservation_addr_reg s1),
                no_reservation (ST.register_lookup sail_reservation_addr_reg s3))
          end
      end
  end.

Local Definition observed_runner_round :=
  let board := sail_rva20s64_board_config 0x1000 in
  let ram := fmem_write_bytes
    (fmem_write_bytes (fmem_create 0x80000000 0x1000) 0x80000000 code)
    0x80000040 start_data in
  let sys := init_exec_sys_state board entry (fmem_create 0x1000 0x1000)
    ram (fmem_create 0 0) 0 in
  let h := init_hart_state entry (Z_to_bv 64 0) 0 in
  let h := write_xreg (write_xreg h (x 1) cell) (x 2) store_data in
  let sys := mkExecSysState (<[0%nat := h]> (esys_harts sys))
    (esys_rom sys) (esys_ram sys) (esys_clint sys) (esys_plic sys)
    (esys_uart sys) (esys_blk sys) (esys_disk sys) in
  let sys1 := exec_hart_step board 0%nat sys in
  let sys2 := exec_hart_step board 0%nat sys1 in
  let sys3 := exec_hart_step board 0%nat sys2 in
  match esys_harts sys1 !! 0%nat, esys_harts sys3 !! 0%nat with
  | Some h1, Some h3 =>
      Some (bv_unsigned (hart_pc h3), bv_unsigned (read_xreg h3 (x 3)),
        bv_unsigned (read_xreg h3 (x 4)), bv_unsigned (read_xreg h3 (x 5)),
        bv_unsigned (le_bytes_to_word64 (fmem_read_bytes (esys_ram sys3) 0x80000040 4)),
        no_reservation (hart_reservation h1), no_reservation (hart_reservation h3))
  | _, _ => None
  end.

Example sail_lr_sc_success_then_unreserved_sc :
  observed_sail_round = Some (0x8000000c, 0xffffffff80000080, 0, 1, 0x01234567, false, true).
Proof. vm_compute. reflexivity. Qed.

Example runner_lr_sc_success_then_unreserved_sc :
  observed_runner_round = observed_sail_round.
Proof. vm_compute. reflexivity. Qed.
