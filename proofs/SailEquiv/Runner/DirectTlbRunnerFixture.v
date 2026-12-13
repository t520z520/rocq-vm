From Stdlib Require Import ZArith.
From stdpp Require Import gmap sets bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner FastMem.

Open Scope Z_scope.

Local Definition first_va := Z_to_bv 64 0x1000.
Local Definition second_va := Z_to_bv 64 0x41000.
Local Definition pte := Z_to_bv 64 0x200000cf.
Local Definition first := BuildTlbEntry (Z_to_bv 16 0) (va_vpn first_va) Lvl4K pte false.
Local Definition second := BuildTlbEntry (Z_to_bv 16 0) (va_vpn second_va) Lvl4K pte false.
Local Definition first_slots : TlbState := tlb_direct_fill empty first.
Local Definition replaced_slots : TlbState := tlb_direct_fill first_slots second.

Local Definition translated_cs :=
  match csr_write init_csr_state PrivM (Z_to_bv 12 0x180) (Z_to_bv 64 0x8000000000080000) with
  | Some cs => cs
  | None => init_csr_state
  end.

Local Definition runner_pa (bcfg : VirtBoardConfig) tlb va :=
  let ram := fmem_create 0x80000000 0x1000 in
  let sys := init_exec_sys_state bcfg (Z_to_bv 64 0x80000000)
    (fmem_create 0x1000 0x1000) ram (fmem_create 0 0) 0 in
  let '(res, _) := exec_translate bcfg (board_to_platform_cfg bcfg 0)
    (MasterHart 0) translated_cs tlb PrivS AccLoad va sys in
  match res with TransOk pa _ => Some (bv_unsigned pa) | TransFault _ => None end.

Example sail_runner_uses_direct_slot_and_evicts_its_collision :
  let cfg := sail_rva20s64_board_config 0x1000 in
  runner_pa cfg first_slots first_va = Some 0x80000000 /\
  runner_pa cfg replaced_slots first_va = None /\
  runner_pa cfg replaced_slots second_va = Some 0x80000000.
Proof. vm_compute. repeat split. Qed.

Example qemu_runner_still_walks_with_cached_entries :
  runner_pa (qemu_virt_config 1 0x1000) first_slots first_va = None.
Proof. vm_compute. reflexivity. Qed.

Local Definition runner_walk_collision :=
  let board := sail_rva20s64_board_config 0x3000 in
  let root_pte := Z_to_bv 64 (0x80001 * 1024 + 1) in
  let middle_pte := Z_to_bv 64 (0x80002 * 1024 + 1) in
  let ram := fmem_write_bytes
    (fmem_write_bytes
      (fmem_write_bytes (fmem_create 0x80000000 0x3000) 0x80000000
        (word_to_le_bytes W8 root_pte))
      0x80001000 (word_to_le_bytes W8 middle_pte))
    0x80002208 (word_to_le_bytes W8 pte) in
  let sys := init_exec_sys_state board (Z_to_bv 64 0x80000000)
    (fmem_create 0x1000 0x1000) ram (fmem_create 0 0) 0 in
  let write_cfg cs addr value :=
    match csr_write cs PrivM (Z_to_bv 12 addr) (Z_to_bv 64 value) with
    | Some cs' => cs'
    | None => cs
    end in
  let cs := write_cfg (write_cfg translated_cs 0x3b0 0x20000c00) 0x3a0 0x0f in
  let '(res, _) := exec_translate board (board_to_platform_cfg board 0)
    (MasterHart 0) cs first_slots PrivS AccLoad second_va sys in
  match res with
  | TransOk pa tlb => Some (bv_unsigned pa,
      match tlb_direct_lookup tlb (Z_to_bv 16 0) first_va with None => true | Some _ => false end,
      match tlb_direct_lookup tlb (Z_to_bv 16 0) second_va with None => false | Some _ => true end)
  | TransFault _ => None
  end.

Example sail_runner_page_walk_replaces_colliding_slot :
  runner_walk_collision = Some (0x80000000, true, true).
Proof. vm_compute. reflexivity. Qed.
