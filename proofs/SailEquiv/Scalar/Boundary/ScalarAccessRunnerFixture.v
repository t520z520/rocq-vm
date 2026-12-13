(** * Direct Sail-board execution of misaligned scalar RAM accesses *)
From Stdlib Require Import List ZArith.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import FastMem Runner.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  XRegBridge PCBridge RamWriteAdapter InitHartEquiv SailPhysicalBus SailScalarPhysicalBus.

Import ListNotations.
Open Scope Z_scope.

Local Definition entry : paddr := Z_to_bv 64 0x80000000.
Local Definition cell : Z := 0x80000040.
Local Definition x (i : Z) : reg_id := Z_to_bv 5 i.
(* LW x3,0(x1); SW x2,0(x1). *)
Local Definition code : list byte :=
  map (Z_to_bv 8) [0x83; 0xa1; 0x00; 0x00; 0x23; 0xa0; 0x20; 0x00].
Local Definition initial_data : list byte :=
  map (Z_to_bv 8) [0x11; 0x22; 0x33; 0x44; 0x55; 0x66; 0x77; 0x88].
Local Definition store_value : word64 := Z_to_bv 64 0xaabbccdd.
Local Definition board := sail_rva20s64_board_config 0x1000.
Local Definition ram :=
  fmem_write_bytes
    (fmem_write_bytes (fmem_create 0x80000000 0x1000) 0x80000000 code)
    cell initial_data.
Local Definition sys0 :=
  init_exec_sys_state board entry (fmem_create 0x1000 0x1000) ram
    (fmem_create 0 0) 0.
Local Definition h0 :=
  let h := init_hart_state entry (Z_to_bv 64 0) 0 in
  write_xreg (write_xreg h (x 1) (Z_to_bv 64 (cell + 1))) (x 2) store_value.
Local Definition sys :=
  mkExecSysState (<[0%nat := h0]> (esys_harts sys0))
    (esys_rom sys0) (esys_ram sys0) (esys_clint sys0) (esys_plic sys0)
    (esys_uart sys0) (esys_blk sys0) (esys_disk sys0).
Local Definition after_load := exec_hart_step board 0%nat sys.
Local Definition after_store := exec_hart_step board 0%nat after_load.
Local Definition after_store_drain := Nat.iter 4 (exec_hart_step board 0%nat) after_store.

Local Definition observation :=
  match esys_harts after_load !! 0%nat, esys_harts after_store !! 0%nat with
  | Some hl, Some hs =>
      Some (bv_unsigned (read_xreg hl (x 3)),
        bv_unsigned (le_bytes_to_word64 (fmem_read_bytes (esys_ram after_store_drain) cell 8)),
        bv_unsigned (csr_mcause (hart_csr hs)),
        bv_unsigned (hart_pc hs))
  | _, _ => None
  end.

(* Q42b: the Bare board executes an unaligned word load and store across
   byte boundaries, with the loaded value, final bytes, and retirement visible. *)
Example bare_board_misaligned_word_load_then_store :
  observation = Some (0x55443322, 0x887766aabbccdd11, 0, 0x80000008).
Proof. vm_compute. reflexivity. Qed.

(* The virtual store starts four bytes before a page boundary. Its first
   translated range is naturally aligned and maps to physical 0x80300ffc;
   the next page has an invalid leaf PTE. *)
Local Definition paged_board := sail_rva20s64_board_config 0x400000.
Local Definition root_pte : word64 := Z_to_bv 64 (0x80001 * 1024 + 1).
Local Definition middle_pte : word64 := Z_to_bv 64 (0x80002 * 1024 + 1).
Local Definition leaf_table : Z := 0x80002000.
Local Definition mapped_leaf : word64 := Z_to_bv 64 (0x80300 * 1024 + 0xcf).
Local Definition paged_ram :=
  fmem_write_bytes
    (fmem_write_bytes
      (fmem_write_bytes
        (fmem_write_bytes (fmem_create 0x80000000 0x400000) 0x80000000
          (word_to_le_bytes W8 root_pte))
        0x80001000 (word_to_le_bytes W8 middle_pte))
      (leaf_table + 8) (word_to_le_bytes W8 mapped_leaf))
    0x80300ffc (map (Z_to_bv 8) [0x11; 0x22; 0x33; 0x44; 0x55; 0x66; 0x77; 0x88]).
Local Definition paged_code : list byte := map (Z_to_bv 8) [0x23; 0xb0; 0x20; 0x00].
Local Definition paged_sys0 :=
  init_exec_sys_state paged_board (Z_to_bv 64 0x1000)
    (fmem_create 0x1000 0x1000)
    (fmem_write_bytes paged_ram 0x80300000 paged_code)
    (fmem_create 0 0) 0.
Local Definition paged_cs :=
  let write_cfg cs addr value :=
    match csr_write cs PrivM (Z_to_bv 12 addr) (Z_to_bv 64 value) with
    | Some cs' => cs' | None => cs end in
  let cs := write_cfg init_csr_state 0x180 0x8000000000080000 in
  write_cfg (write_cfg cs 0x3b0 0x20100000) 0x3a0 0x0f.
Local Definition paged_h0 :=
  let h := init_hart_state (Z_to_bv 64 0x1000) (Z_to_bv 64 0) 0 in
  let h := mkHartState PrivS (hart_pc h) (hart_xregs h) (hart_fregs h)
      paged_cs None false [] ∅ ∅ in
  write_xreg (write_xreg h (x 1) (Z_to_bv 64 0x1ffc))
    (x 2) (Z_to_bv 64 0xaabbccdd11223344).
Local Definition paged_sys :=
  mkExecSysState (<[0%nat := paged_h0]> (esys_harts paged_sys0))
    (esys_rom paged_sys0) (esys_ram paged_sys0) (esys_clint paged_sys0)
    (esys_plic paged_sys0) (esys_uart paged_sys0) (esys_blk paged_sys0)
    (esys_disk paged_sys0).
Local Definition paged_after := exec_hart_step paged_board 0%nat paged_sys.
Local Definition paged_observation :=
  match esys_harts paged_after !! 0%nat with
  | Some h => Some (bv_unsigned (csr_mcause (hart_csr h)),
      bv_unsigned (csr_mtval (hart_csr h)),
      bv_unsigned (le_bytes_to_word64
        (fmem_read_bytes (esys_ram paged_after) 0x80300ffc 8)))
  | None => None
  end.

(* Q42b: the first naturally aligned four-byte chunk has completed before
   the second page's invalid translation raises a store page fault. *)
Example paged_cross_page_store_fault_preserves_first_chunk :
  paged_observation = Some (15, 0x2000, 0x8877665511223344).
Proof. vm_compute. reflexivity. Qed.


Local Definition sail_ram_region : ST.PMA_Region :=
  ST.Build_PMA_Region entry (Z_to_bv 64 0x1000)
    (ST.Build_PMA ST.MainMemory true true true true true true true
      (ST.Build_PMAMisalignedExceptions None None ST.AccessFault ST.AccessFault)
      ST.AMOCASQ ST.RsrvEventual true true true 0 0) true.

Local Definition load_data_widths (events : list SailEvent) : list N :=
  fold_right (fun ev acc =>
    match ev with
    | SI.IEvent (SI.MemRead req) _ =>
        match SI.MemReq.access_kind req with
        | ST.AK_Read (_, ST.Load ST.Data) => SI.MemReq.size req :: acc
        | _ => acc
        end
    | _ => acc
    end) [] events.

Local Definition store_data_widths (events : list SailEvent) : list N :=
  fold_right (fun ev acc =>
    match ev with
    | SI.IEvent (SI.MemWrite req _ _) _ =>
        match SI.MemReq.access_kind req with
        | ST.AK_Write (_, ST.Store ST.Data) => SI.MemReq.size req :: acc
        | _ => acc
        end
    | _ => acc
    end) [] events.

Local Definition sail_bare_observation :=
  let ram := load_bytes_at (Z_to_bv 64 cell) initial_data
    (load_bytes_at entry code empty_ram) in
  let s := sail_boot_state [sail_ram_region] entry (Z_to_bv 64 0) 0 in
  let s := sail_xwrite (sail_xwrite s (x 1) (Z_to_bv 64 (cell + 1))) (x 2) store_value in
  let run step := run_sail 1024 (sail_scalar_physical_effects board)
    (sail_macro_program step false (fun _ => true)) in
  match run 0 (s, mkSailPhysicalMemory empty_rom ram) with
  | inr _ => None
  | inl (_, (s1, mem1), load_events) =>
      match run 1 (s1, mem1) with
      | inr _ => None
      | inl (_, (s2, mem2), store_events) =>
          Some ((bv_unsigned (sail_xread s2 (x 3)),
            bv_unsigned (le_bytes_to_word64
              (mem_read_bytes (sail_main_ram mem2) (Z_to_bv 64 cell) 8)),
            bv_unsigned (ST.register_lookup (ST.R_bitvector_64 ST.mcause) s2),
            bv_unsigned (ST.register_lookup sail_pc_reg s2)),
            load_data_widths load_events, store_data_widths store_events)
      end
  end.

Example sail_and_runner_agree_on_misaligned_word_load_then_store :
  sail_bare_observation = option_map
    (fun obs => (obs, [1%N; 1%N; 1%N; 1%N], [1%N; 1%N; 1%N; 1%N])) observation.
Proof. vm_compute. reflexivity. Qed.

(** Locked TOR entries allow the first two-byte physical chunk and deny
    the next one. The range must fault before buffering or writing any byte. *)
Local Definition pmp_fault_va := Z_to_bv 64 (cell + 2).
Local Definition pmp_cutoff := (cell + 4) / 4.
Local Definition pmp_top := 0x80001000 / 4.
Local Definition pmp_store_code : list byte := map (Z_to_bv 8) [0x23; 0xb0; 0x20; 0].

Local Definition runner_pmp_hart :=
  let write_cfg cs addr value :=
    match csr_write cs PrivM (Z_to_bv 12 addr) (Z_to_bv 64 value) with
    | Some cs' => cs' | None => cs end in
  let cs := write_cfg (write_cfg init_csr_state 0x3b0 pmp_cutoff) 0x3b1 pmp_top in
  let cs := write_cfg cs 0x3a0 0x888f in
  let h := mkHartState PrivM entry (hart_xregs h0) (hart_fregs h0) cs None false [] ∅ ∅ in
  write_xreg h (x 1) pmp_fault_va.

Local Definition runner_pmp_observation :=
  let init := mkExecSysState (<[0%nat := runner_pmp_hart]> (esys_harts sys0))
    (esys_rom sys0) (fmem_write_bytes ram (bv_unsigned entry) pmp_store_code)
    (esys_clint sys0) (esys_plic sys0) (esys_uart sys0) (esys_blk sys0) (esys_disk sys0) in
  let after := exec_hart_step board 0%nat init in
  match esys_harts after !! 0%nat with
  | Some h => Some (bv_unsigned (csr_mcause (hart_csr h)), bv_unsigned (csr_mtval (hart_csr h)),
      bv_unsigned (le_bytes_to_word64 (fmem_read_bytes (esys_ram after) cell 8)),
      length (hart_sbuf h))
  | None => None
  end.

Local Definition sail_pmp_observation :=
  let r_addr := ST.R_vector_64_bitvector_64 ST.pmpaddr_n in
  let r_cfg := ST.R_vector_64_bitvector_8 ST.pmpcfg_n in
  let ram := load_bytes_at (Z_to_bv 64 cell) initial_data
    (load_bytes_at entry pmp_store_code empty_ram) in
  let s := sail_boot_state [sail_ram_region] entry (Z_to_bv 64 0) 0 in
  let addr := ST.register_lookup r_addr s in
  let pmp := ST.register_lookup r_cfg s in
  let addr := Values.vec_update_dec (Values.vec_update_dec addr 0 (Z_to_bv 64 pmp_cutoff))
    1 (Z_to_bv 64 pmp_top) in
  let pmp := Values.vec_update_dec (Values.vec_update_dec pmp 0 (Z_to_bv 8 0x8f)) 1 (Z_to_bv 8 0x88) in
  let s := ST.register_set r_cfg pmp (ST.register_set r_addr addr s) in
  let s := sail_xwrite (sail_xwrite s (x 1) pmp_fault_va) (x 2) store_value in
  match run_sail 1024 (sail_scalar_physical_effects board)
    (sail_macro_program 0 false (fun _ => true)) (s, mkSailPhysicalMemory empty_rom ram) with
  | inl (_, (s', mem), events) => Some
      (bv_unsigned (ST.register_lookup (ST.R_bitvector_64 ST.mcause) s'),
       bv_unsigned (ST.register_lookup (ST.R_bitvector_64 ST.mtval) s'),
       bv_unsigned (le_bytes_to_word64
         (mem_read_bytes (sail_main_ram mem) (Z_to_bv 64 cell) 8)),
       length (store_data_widths events))
  | inr _ => None
  end.

Example sail_and_runner_preflight_all_store_pmp_chunks :
  runner_pmp_observation = Some (7, 0x80000044, 0x8877665544332211, 0%nat) /\
  sail_pmp_observation = runner_pmp_observation.
Proof. vm_compute. split; reflexivity. Qed.

(** The first page aliases the leaf table. Its last four bytes are the
    upper half of the next virtual page's PTE. A stale walk would accept
    the old PTE and write the second fragment. *)
Local Definition alias_pc := Z_to_bv 64 0x1fe000.
Local Definition alias_va := Z_to_bv 64 0x1feffc.
Local Definition alias_leaf : word64 := Z_to_bv 64 (0x80002 * 1024 + 0xcf).
Local Definition bad_high_word := Z_to_bv 64 0x10000000.
Local Definition alias_pte := leaf_table + 511 * 8.

Local Definition alias_runner_observation :=
  let ram := fmem_write_bytes paged_ram leaf_table paged_code in
  let ram := fmem_write_bytes ram (leaf_table + 510 * 8) (word_to_le_bytes W8 alias_leaf) in
  let ram := fmem_write_bytes ram alias_pte (word_to_le_bytes W8 mapped_leaf) in
  let h := mkHartState PrivS alias_pc (hart_xregs paged_h0) (hart_fregs paged_h0)
    paged_cs None false [] ∅ ∅ in
  let h := write_xreg (write_xreg h (x 1) alias_va) (x 2) bad_high_word in
  let sys := mkExecSysState (<[0%nat := h]> (esys_harts paged_sys0))
    (esys_rom paged_sys0) ram (esys_clint paged_sys0) (esys_plic paged_sys0)
    (esys_uart paged_sys0) (esys_blk paged_sys0) (esys_disk paged_sys0) in
  let after := exec_hart_step paged_board 0%nat sys in
  match esys_harts after !! 0%nat with
  | Some h => Some (bv_unsigned (csr_mcause (hart_csr h)), bv_unsigned (csr_mtval (hart_csr h)),
      bv_unsigned (le_bytes_to_word64 (fmem_read_bytes (esys_ram after) alias_pte 8)))
  | None => None
  end.

Local Definition alias_sail_observation :=
  let ram_region := ST.Build_PMA_Region entry (Z_to_bv 64 0x400000)
    sail_ram_region.(ST.PMA_Region_attributes) true in
  let r_addr := ST.R_vector_64_bitvector_64 ST.pmpaddr_n in
  let r_cfg := ST.R_vector_64_bitvector_8 ST.pmpcfg_n in
  let ram := load_bytes_at (Z_to_bv 64 leaf_table) paged_code empty_ram in
  let put_pte ram a value := load_bytes_at (Z_to_bv 64 a) (word_to_le_bytes W8 value) ram in
  let ram := put_pte (put_pte ram 0x80000000 root_pte) 0x80001000 middle_pte in
  let ram := put_pte (put_pte ram (leaf_table + 510 * 8) alias_leaf) alias_pte mapped_leaf in
  let s := sail_boot_state [ram_region] alias_pc (Z_to_bv 64 0) 0 in
  let s := ST.register_set (ST.R_Privilege ST.cur_privilege) ST.Supervisor s in
  let s := ST.register_set (ST.R_bitvector_64 ST.satp) (Z_to_bv 64 0x8000000000080000) s in
  let s := ST.register_set r_addr
    (Values.vec_update_dec (ST.register_lookup r_addr s) 0 (Z_to_bv 64 0x20100000)) s in
  let s := ST.register_set r_cfg
    (Values.vec_update_dec (ST.register_lookup r_cfg s) 0 (Z_to_bv 8 0x0f)) s in
  let s := sail_xwrite (sail_xwrite s (x 1) alias_va) (x 2) bad_high_word in
  match run_sail 4096 (sail_scalar_physical_effects paged_board)
    (sail_macro_program 0 false (fun _ => true)) (s, mkSailPhysicalMemory empty_rom ram) with
  | inl (_, (s', mem), _) => Some
      (bv_unsigned (ST.register_lookup (ST.R_bitvector_64 ST.mcause) s'),
       bv_unsigned (ST.register_lookup (ST.R_bitvector_64 ST.mtval) s'),
       bv_unsigned (le_bytes_to_word64
         (mem_read_bytes (sail_main_ram mem) (Z_to_bv 64 alias_pte) 8)))
  | inr _ => None
  end.

Example sail_and_runner_walk_through_the_pte_changed_by_the_first_store_fragment :
  alias_runner_observation = Some (15, 0x1ff000, 0x10000000200c00cf) /\
  alias_sail_observation = alias_runner_observation.
Proof. vm_compute. split; reflexivity. Qed.

(** This physical start address is divisible by three. The generated
    checked path issues a single three-byte request for each operation. *)
Local Definition sail_three_byte_round :=
  let pa := Z_to_bv 64 cell in
  let addr := ST.Physaddr pa in
  let ram := load_bytes_at pa initial_data empty_ram in
  let s := sail_boot_state [sail_ram_region] entry (Z_to_bv 64 0) 0 in
  let read := Sail.checked_mem_read (ST.Load ST.Data) ST.PBMT_PMA ST.Machine
    addr 3 false false false false in
  let write := ST.Defs.bind
    (Sail.mem_write_ea addr 3 ST.Machine (ST.Store ST.Data) ST.PBMT_PMA false false false)
    (fun result =>
      match result with
      | Values.Ok _ =>
          Sail.checked_mem_write addr 3 (Z_to_bv 24 0xaabbcc) (ST.Store ST.Data)
            ST.PBMT_PMA ST.Machine tt false false false
      | Values.Err err => ST.returnM (Values.Err err)
      end) in
  let handle := sail_scalar_physical_effects board in
  match run_sail 1024 handle read (s, mkSailPhysicalMemory empty_rom ram) with
  | inl (Values.Ok (value, _), state, reads) =>
      match run_sail 1024 handle write state with
      | inl (Values.Ok true, (_, mem), writes) =>
          Some (bv_unsigned value, load_data_widths reads, store_data_widths writes,
            bv_unsigned (le_bytes_to_word64 (mem_read_bytes (sail_main_ram mem) pa 8)))
      | _ => None
      end
  | _ => None
  end.

Example generated_three_byte_read_and_write_use_the_typed_adapter :
  sail_three_byte_round = Some (0x332211, [3%N], [3%N], 0x8877665544aabbcc).
Proof. vm_compute. reflexivity. Qed.
