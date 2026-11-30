From Stdlib Require Import Extraction ExtrOcamlBasic.
From RocqVM.Bus Require Import RAM.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.

Set Extraction Output Directory "runner/extracted".

Extraction "rocq_vm.ml"
  qemu_virt_config
  empty_ram
  load_bytes_at
  init_sys_state
  exec_sys_step
  all_harts_halted
  hart0_pc
  Z_to_byte
  byte_to_Z
  Z_to_word64.
