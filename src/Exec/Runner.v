From Stdlib Require Import ZArith List Bool.
From stdpp Require Import base numbers bitvector.definitions gmap sets.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT PLIC UART VirtioBlk SailInterruptGenerator.
From RocqVM.ISA Require Import Ast Decode IntArith FloatOps FloatFlocq PMP CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import FastMem.

Import ListNotations.
Open Scope Z_scope.

(** * Fast Executable Deterministic Runner Shell for [rocq-vm]

    Reuses all formal ISA and device definitions ([Decode], [IntArith],
    [FlocqFloatOps], [PMP], [CSR], [Sv39], [CLINT], [PLIC], [UART],
    [VirtioBlk], [Virt]) while backing RAM, Boot ROM, and the [virtio-blk]
    disk image with [fast_mem] (extracted to OCaml [Bytes.t] + [Int64.t]). *)

Record ExecSysState : Type := BuildExecSysState {
  esys_harts : gmap nat HartState;
  esys_rom   : fast_mem;
  esys_ram   : fast_mem;
  esys_clint : ClintState;
  esys_plic  : PlicState;
  esys_uart  : UartState;
  esys_blk   : VirtioBlkState;
  esys_disk  : fast_mem;
  esys_sig   : SailSigState;
}.

Definition mkExecSysState harts rom ram clint plic uart blk disk :=
  BuildExecSysState harts rom ram clint plic uart blk disk init_sail_sig_state.

Definition init_exec_sys_state
    (bcfg : VirtBoardConfig) (entry_pc : word64)
    (rom_mem ram_mem disk_mem : fast_mem) (disk_sectors : Z) : ExecSysState :=
  mkExecSysState
    (init_harts_map (vb_num_harts bcfg) entry_pc (Z_to_bv 64 (vb_dtb_addr bcfg)))
    rom_mem ram_mem init_clint_state init_plic_state init_uart_state
    (init_virtio_blk ∅ disk_sectors) disk_mem.

(** ** Combinational Interrupt Wiring on [ExecSysState] *)

Definition exec_device_irq_mask (bcfg : VirtBoardConfig) (sys : ExecSysState) : word32 :=
  let m0 := Z_to_bv 32 0 in
  let m1 := bv_set_bit m0 (N.of_nat (vb_uart_irq bcfg)) (uart_irq_out (esys_uart sys)) in
  bv_set_bit m1 (N.of_nat (vb_blk_irq bcfg)) (blk_irq_out (esys_blk sys)).

Definition exec_effective_plic (bcfg : VirtBoardConfig) (sys : ExecSysState) : PlicState :=
  plic_latch_sources (esys_plic sys) (exec_device_irq_mask bcfg sys).

Definition exec_derive_irqs (bcfg : VirtBoardConfig) (sys : ExecSysState) (hid : nat) : IrqLines :=
  if vb_sail_profile bcfg then sail_sig_irq_input (esys_clint sys) (esys_sig sys)
  else
  let plic := exec_effective_plic bcfg sys in
  mkIrqLines
    (clint_get_msip (esys_clint sys) hid)
    (clint_get_mtip (esys_clint sys) hid)
    (plic_irq_out plic (2 * hid)%nat)
    (plic_irq_out plic (2 * hid + 1)%nat).

(** ** Fast Executable Bus Router *)

Definition exec_rom_step (base size : Z) (req : BusReq) (rom : fast_mem) : BusResp * fast_mem :=
  match req with
  | BusLoad a w _ =>
      if range_contains base size a w then
        (BusOk (le_bytes_to_word64 (fmem_read_bytes rom (bv_unsigned a) (width_bytes w))), rom)
      else (BusFault, rom)
  | _ => (BusFault, rom)
  end.

Definition exec_ram_step (base size : Z) (req : BusReq) (ram : fast_mem) : BusResp * fast_mem :=
  match req with
  | BusLoad a w _ =>
      if range_contains base size a w then
        (BusOk (le_bytes_to_word64 (fmem_read_bytes ram (bv_unsigned a) (width_bytes w))), ram)
      else (BusFault, ram)
  | BusStore a w d =>
      if range_contains base size a w then
        (BusOk (Z_to_bv 64 0), fmem_write_bytes ram (bv_unsigned a) (word_to_le_bytes w d))
      else (BusFault, ram)
  | BusAMO a w op d =>
      if range_contains base size a w then
        match w with
        | W4 =>
            let old_v := le_bytes_to_word64 (fmem_read_bytes ram (bv_unsigned a) 4%nat) in
            let new_v := eval_amo AW4 op old_v d in
            (BusOk old_v, fmem_write_bytes ram (bv_unsigned a) (word_to_le_bytes W4 new_v))
        | W8 =>
            let old_v := le_bytes_to_word64 (fmem_read_bytes ram (bv_unsigned a) 8%nat) in
            let new_v := eval_amo AW8 op old_v d in
            (BusOk old_v, fmem_write_bytes ram (bv_unsigned a) (word_to_le_bytes W8 new_v))
        | _ => (BusFault, ram)
        end
      else (BusFault, ram)
  end.

Definition exec_clint_step (base size : Z) (num_harts : nat) (req : BusReq) (st : ClintState)
  : BusResp * ClintState :=
  match req with
  | BusLoad a w _ =>
      let off := bv_unsigned a - base in
      if bool_decide (0 <= off /\ off + width_bytes_Z w <= size) then
        match clint_read_reg num_harts st off w with
        | Some v => (BusOk v, st)
        | None => (BusFault, st)
        end
      else (BusFault, st)
  | BusStore a w d =>
      let off := bv_unsigned a - base in
      if bool_decide (0 <= off /\ off + width_bytes_Z w <= size) then
        (BusOk (Z_to_bv 64 0), clint_write_reg num_harts st off w d)
      else (BusFault, st)
  | BusAMO _ _ _ _ => (BusFault, st)
  end.

Definition exec_plic_step (base size : Z) (req : BusReq) (st : PlicState) : BusResp * PlicState :=
  match req with
  | BusLoad a W4 _ =>
      let off := bv_unsigned a - base in
      if bool_decide (0 <= off /\ off + 4 <= size /\ off `mod` 4 = 0) then
        let '(v, st') := plic_read_reg st off in (BusOk v, st')
      else (BusFault, st)
  | BusStore a W4 d =>
      let off := bv_unsigned a - base in
      if bool_decide (0 <= off /\ off + 4 <= size /\ off `mod` 4 = 0) then
        (BusOk (Z_to_bv 64 0), plic_write_reg st off d)
      else (BusFault, st)
  | _ => (BusFault, st)
  end.

Definition exec_uart_step (base size : Z) (req : BusReq) (st : UartState) : BusResp * UartState :=
  match req with
  | BusLoad a W1 _ =>
      let off := bv_unsigned a - base in
      if bool_decide (0 <= off /\ off < size) then
        let '(b, st') := uart_read_reg st off in (BusOk (zext64 b), st')
      else (BusFault, st)
  | BusStore a W1 d =>
      let off := bv_unsigned a - base in
      if bool_decide (0 <= off /\ off < size) then
        (BusOk (Z_to_bv 64 0), uart_write_reg st off (bv_extract 0 8 d))
      else (BusFault, st)
  | _ => (BusFault, st)
  end.

Definition exec_blk_step (base size : Z) (req : BusReq) (st : VirtioBlkState) : BusResp * VirtioBlkState :=
  match req with
  | BusLoad a W4 _ =>
      let off := bv_unsigned a - base in
      if bool_decide (0 <= off /\ off + 4 <= size /\ off `mod` 4 = 0) then
        (BusOk (blk_read_reg st off), st)
      else (BusFault, st)
  | BusStore a W4 d =>
      let off := bv_unsigned a - base in
      if bool_decide (0 <= off /\ off + 4 <= size /\ off `mod` 4 = 0) then
        (BusOk (Z_to_bv 64 0), blk_write_reg st off d)
      else (BusFault, st)
  | _ => (BusFault, st)
  end.

Definition exec_bus_route
    (bcfg : VirtBoardConfig) (master : BusMaster) (req : BusReq) (sys : ExecSysState)
  : BusResp * ExecSysState :=
  if req_in_range (vb_rom_base bcfg) (vb_rom_size bcfg) req then
    let '(resp, rom') := exec_rom_step (vb_rom_base bcfg) (vb_rom_size bcfg) req (esys_rom sys) in
    (resp, BuildExecSysState (esys_harts sys) rom' (esys_ram sys) (esys_clint sys)
             (esys_plic sys) (esys_uart sys) (esys_blk sys) (esys_disk sys) (esys_sig sys))
  else if req_in_range (vb_clint_base bcfg) (vb_clint_size bcfg) req then
    let outcome :=
      match vb_clint_profile bcfg with
      | ClintQemuVirt =>
          exec_clint_step (vb_clint_base bcfg) (vb_clint_size bcfg) (vb_num_harts bcfg)
            req (esys_clint sys)
      | ClintSailHartZero =>
          sail_clint_transaction (vb_clint_base bcfg) (vb_clint_size bcfg) req (esys_clint sys)
      end in
    let '(resp, cl') := outcome in
    (resp, BuildExecSysState (esys_harts sys) (esys_rom sys) (esys_ram sys) cl'
             (esys_plic sys) (esys_uart sys) (esys_blk sys) (esys_disk sys) (esys_sig sys))
  else if req_in_sail_sig_range bcfg req then
    let '(resp, sig') := sail_sig_transaction req (esys_sig sys) in
    (resp, BuildExecSysState (esys_harts sys) (esys_rom sys) (esys_ram sys) (esys_clint sys)
             (esys_plic sys) (esys_uart sys) (esys_blk sys) (esys_disk sys) sig')
  else if req_in_range (vb_plic_base bcfg) (vb_plic_size bcfg) req then
    let '(resp, pl') := exec_plic_step (vb_plic_base bcfg) (vb_plic_size bcfg) req (exec_effective_plic bcfg sys) in
    (resp, BuildExecSysState (esys_harts sys) (esys_rom sys) (esys_ram sys) (esys_clint sys)
             pl' (esys_uart sys) (esys_blk sys) (esys_disk sys) (esys_sig sys))
  else if req_in_range (vb_uart_base bcfg) (vb_uart_size bcfg) req then
    let '(resp, ua') := exec_uart_step (vb_uart_base bcfg) (vb_uart_size bcfg) req (esys_uart sys) in
    (resp, BuildExecSysState (esys_harts sys) (esys_rom sys) (esys_ram sys) (esys_clint sys)
             (esys_plic sys) ua' (esys_blk sys) (esys_disk sys) (esys_sig sys))
  else if req_in_range (vb_blk_base bcfg) (vb_blk_size bcfg) req then
    let '(resp, bl') := exec_blk_step (vb_blk_base bcfg) (vb_blk_size bcfg) req (esys_blk sys) in
    (resp, BuildExecSysState (esys_harts sys) (esys_rom sys) (esys_ram sys) (esys_clint sys)
             (esys_plic sys) (esys_uart sys) bl' (esys_disk sys) (esys_sig sys))
  else if req_in_range (vb_ram_base bcfg) (vb_ram_size bcfg) req then
    let '(resp, rm') := exec_ram_step (vb_ram_base bcfg) (vb_ram_size bcfg) req (esys_ram sys) in
    let harts' :=
      match resp with
      | BusOk _ => snoop_all_harts bcfg master req (esys_harts sys)
      | BusFault => esys_harts sys
      end
    in
    (resp, BuildExecSysState harts' (esys_rom sys) rm' (esys_clint sys)
             (esys_plic sys) (esys_uart sys) (esys_blk sys) (esys_disk sys) (esys_sig sys))
  else (BusFault, sys).

(** ** Executable Symmetric DMA Master Step ([virtio-blk]) *)

Definition exec_blk_dma_step (bcfg : VirtBoardConfig) (sys : ExecSysState) : ExecSysState :=
  let st := esys_blk sys in
  let put_blk (st' : VirtioBlkState) (disk' : fast_mem) (s : ExecSysState) : ExecSysState :=
    BuildExecSysState (esys_harts s) (esys_rom s) (esys_ram s) (esys_clint s)
      (esys_plic s) (esys_uart s) st' disk' (esys_sig s)
  in
  match blk_dma st with
  | DmaIdle =>
      if blk_queue_ready st && blk_notified st then
        let avail_idx_pa := bv_add_Z (blk_avail_addr st) 2 in
        let '(resp, sys1) := exec_bus_route bcfg MasterVirtioBlk (BusLoad avail_idx_pa W2 RData) sys in
        match resp with
        | BusOk rdata =>
            let avail_idx := bv_unsigned (bv_extract 0 16 rdata) in
            let st' :=
              if Z.eqb avail_idx (blk_last_avail st `mod` 65536) then
                mkVirtioBlkState (blk_disk st) (blk_capacity st)
                  (blk_dev_feat_sel st) (blk_drv_feat_sel st) (blk_drv_feat_lo st) (blk_drv_feat_hi st)
                  (blk_queue_sel st) (blk_queue_num st) (blk_queue_ready st)
                  (blk_desc_addr st) (blk_avail_addr st) (blk_used_addr st)
                  (blk_last_avail st) (blk_used_idx st) (blk_irq_status st) (blk_status st)
                  false DmaIdle
              else blk_with_dma st (DmaReadAvailEntry avail_idx)
            in
            put_blk st' (esys_disk sys1) sys1
        | BusFault => sys1
        end
      else sys
  | DmaReadAvailIdx => sys
  | DmaReadAvailEntry avail_idx =>
      let slot := blk_last_avail st `mod` blk_qsize st in
      let entry_pa := bv_add_Z (blk_avail_addr st) (4 + 2 * slot) in
      let '(resp, sys1) := exec_bus_route bcfg MasterVirtioBlk (BusLoad entry_pa W2 RData) sys in
      match resp with
      | BusOk rdata =>
          put_blk (blk_with_dma st (DmaReadDesc0Addr (bv_unsigned (bv_extract 0 16 rdata)))) (esys_disk sys1) sys1
      | BusFault => sys1
      end
  | DmaReadDesc0Addr head =>
      let desc_pa := bv_add_Z (blk_desc_addr st) (16 * head) in
      let '(resp, sys1) := exec_bus_route bcfg MasterVirtioBlk (BusLoad desc_pa W8 RData) sys in
      match resp with
      | BusOk rdata => put_blk (blk_with_dma st (DmaReadDesc0Next head rdata)) (esys_disk sys1) sys1
      | BusFault => sys1
      end
  | DmaReadDesc0Next head hdr_pa =>
      let next_pa := bv_add_Z (blk_desc_addr st) (16 * head + 14) in
      let '(resp, sys1) := exec_bus_route bcfg MasterVirtioBlk (BusLoad next_pa W2 RData) sys in
      match resp with
      | BusOk rdata =>
          put_blk (blk_with_dma st (DmaReadHdrType head hdr_pa (bv_unsigned (bv_extract 0 16 rdata)))) (esys_disk sys1) sys1
      | BusFault => sys1
      end
  | DmaReadHdrType head hdr_pa desc1 =>
      let '(resp, sys1) := exec_bus_route bcfg MasterVirtioBlk (BusLoad hdr_pa W4 RData) sys in
      match resp with
      | BusOk rdata =>
          put_blk (blk_with_dma st (DmaReadHdrSector head hdr_pa desc1 (bv_unsigned (bv_extract 0 32 rdata)))) (esys_disk sys1) sys1
      | BusFault => sys1
      end
  | DmaReadHdrSector head hdr_pa desc1 req_type =>
      let sec_pa := bv_add_Z hdr_pa 8 in
      let '(resp, sys1) := exec_bus_route bcfg MasterVirtioBlk (BusLoad sec_pa W8 RData) sys in
      match resp with
      | BusOk rdata =>
          put_blk (blk_with_dma st (DmaReadDesc1Addr head desc1 req_type (bv_unsigned rdata))) (esys_disk sys1) sys1
      | BusFault => sys1
      end
  | DmaReadDesc1Addr head desc1 req_type sector =>
      let d1_pa := bv_add_Z (blk_desc_addr st) (16 * desc1) in
      let '(resp, sys1) := exec_bus_route bcfg MasterVirtioBlk (BusLoad d1_pa W8 RData) sys in
      match resp with
      | BusOk rdata =>
          put_blk (blk_with_dma st (DmaReadDesc1Len head desc1 req_type sector rdata)) (esys_disk sys1) sys1
      | BusFault => sys1
      end
  | DmaReadDesc1Len head desc1 req_type sector buf_pa =>
      let len_pa := bv_add_Z (blk_desc_addr st) (16 * desc1 + 8) in
      let '(resp, sys1) := exec_bus_route bcfg MasterVirtioBlk (BusLoad len_pa W4 RData) sys in
      match resp with
      | BusOk rdata =>
          put_blk (blk_with_dma st (DmaReadDesc1Next head desc1 req_type sector buf_pa (bv_unsigned (bv_extract 0 32 rdata)))) (esys_disk sys1) sys1
      | BusFault => sys1
      end
  | DmaReadDesc1Next head desc1 req_type sector buf_pa buf_len =>
      let next_pa := bv_add_Z (blk_desc_addr st) (16 * desc1 + 14) in
      let '(resp, sys1) := exec_bus_route bcfg MasterVirtioBlk (BusLoad next_pa W2 RData) sys in
      match resp with
      | BusOk rdata =>
          put_blk (blk_with_dma st (DmaReadDesc2Addr head (bv_unsigned (bv_extract 0 16 rdata)) req_type sector buf_pa buf_len)) (esys_disk sys1) sys1
      | BusFault => sys1
      end
  | DmaReadDesc2Addr head desc2 req_type sector buf_pa buf_len =>
      let d2_pa := bv_add_Z (blk_desc_addr st) (16 * desc2) in
      let '(resp, sys1) := exec_bus_route bcfg MasterVirtioBlk (BusLoad d2_pa W8 RData) sys in
      match resp with
      | BusOk status_pa =>
          let disk_off := sector * 512 in
          let in_bounds := bool_decide (disk_off + buf_len <= blk_capacity st * 512) in
          let next_phase :=
            if negb (bool_decide (req_type = blk_req_type_in \/ req_type = blk_req_type_out)) then
              DmaWriteStatus head 1 status_pa blk_status_unsup
            else if negb in_bounds then
              DmaWriteStatus head 1 status_pa blk_status_ioerr
            else if Z.eqb buf_len 0 then
              DmaWriteStatus head 1 status_pa blk_status_ok
            else
              DmaTransfer head req_type disk_off buf_pa buf_len buf_len status_pa
          in
          put_blk (blk_with_dma st next_phase) (esys_disk sys1) sys1
      | BusFault => sys1
      end
  | DmaTransfer head req_type disk_off buf_pa rem total status_pa =>
      if Z.eqb req_type blk_req_type_in then
        let b := fmem_read_byte (esys_disk sys) disk_off in
        let '(resp, sys1) := exec_bus_route bcfg MasterVirtioBlk (BusStore buf_pa W1 (zext64 b)) sys in
        match resp with
        | BusOk _ =>
            let next_phase :=
              if Z.eqb (rem - 1) 0 then DmaWriteStatus head (total + 1) status_pa blk_status_ok
              else DmaTransfer head blk_req_type_in (disk_off + 1) (bv_add_Z buf_pa 1) (rem - 1) total status_pa
            in
            put_blk (blk_with_dma st next_phase) (esys_disk sys1) sys1
        | BusFault => sys1
        end
      else
        let '(resp, sys1) := exec_bus_route bcfg MasterVirtioBlk (BusLoad buf_pa W1 RData) sys in
        match resp with
        | BusOk rdata =>
            let disk' := fmem_write_byte (esys_disk sys1) disk_off (bv_extract 0 8 rdata) in
            let next_phase :=
              if Z.eqb (rem - 1) 0 then DmaWriteStatus head 1 status_pa blk_status_ok
              else DmaTransfer head blk_req_type_out (disk_off + 1) (bv_add_Z buf_pa 1) (rem - 1) total status_pa
            in
            put_blk (blk_with_dma st next_phase) disk' sys1
        | BusFault => sys1
        end
  | DmaWriteStatus head written status_pa status =>
      let '(_, sys1) := exec_bus_route bcfg MasterVirtioBlk (BusStore status_pa W1 (zext64 status)) sys in
      put_blk (blk_with_dma st (DmaWriteUsedId head written)) (esys_disk sys1) sys1
  | DmaWriteUsedId head written =>
      let slot := blk_used_idx st `mod` blk_qsize st in
      let id_pa := bv_add_Z (blk_used_addr st) (4 + 8 * slot) in
      let '(_, sys1) := exec_bus_route bcfg MasterVirtioBlk (BusStore id_pa W4 (Z_to_bv 64 head)) sys in
      put_blk (blk_with_dma st (DmaWriteUsedLen head written)) (esys_disk sys1) sys1
  | DmaWriteUsedLen head written =>
      let slot := blk_used_idx st `mod` blk_qsize st in
      let len_pa := bv_add_Z (blk_used_addr st) (4 + 8 * slot + 4) in
      let '(_, sys1) := exec_bus_route bcfg MasterVirtioBlk (BusStore len_pa W4 (Z_to_bv 64 written)) sys in
      put_blk (blk_with_dma st DmaWriteUsedIdx) (esys_disk sys1) sys1
  | DmaWriteUsedIdx =>
      let idx_pa := bv_add_Z (blk_used_addr st) 2 in
      let used' := (blk_used_idx st + 1) `mod` 65536 in
      let avail' := (blk_last_avail st + 1) `mod` 65536 in
      let irq' := bv_or (blk_irq_status st) (Z_to_bv 32 1) in
      let '(_, sys1) := exec_bus_route bcfg MasterVirtioBlk (BusStore idx_pa W2 (Z_to_bv 64 used')) sys in
      let st' :=
        mkVirtioBlkState (blk_disk st) (blk_capacity st)
          (blk_dev_feat_sel st) (blk_drv_feat_sel st) (blk_drv_feat_lo st) (blk_drv_feat_hi st)
          (blk_queue_sel st) (blk_queue_num st) (blk_queue_ready st)
          (blk_desc_addr st) (blk_avail_addr st) (blk_used_addr st)
          avail' used' irq' (blk_status st) (blk_notified st) DmaIdle
      in
      put_blk st' (esys_disk sys1) sys1
  end.

(** ** Executable Sv39 Address Translation *)

Fixpoint exec_sv39_ptw
    (bcfg : VirtBoardConfig) (cfg : PlatformConfig) (master : BusMaster)
    (cs : CsrState) (eff_priv : PrivilegeMode) (acc : AccessType) (va : vaddr)
    (lvl : nat) (table_ppn : Z) (sys : ExecSysState)
  : (option (Sv39Level * word64 * bool) * option Exception) * ExecSysState :=
  let pte_pa := Z_to_bv 64 (Z.shiftl table_ppn 12 + 8 * va_vpn_idx va lvl) in
  if negb (pmp_check (csr_pmp cs) PrivS pte_pa W8 AccLoad) then
    ((None, Some (access_fault_exc acc)), sys)
  else
    match pma_check_access cfg pte_pa W8 AccLoad false true with
    | None => ((None, Some (access_fault_exc acc)), sys)
    | Some _ =>
        let '(resp, sys1) := exec_bus_route bcfg master (BusLoad pte_pa W8 RPTW) sys in
        match resp with
        | BusFault => ((None, Some (access_fault_exc acc)), sys1)
        | BusOk pte =>
            if negb (pte_is_valid_shape pte) then
              ((None, Some (page_fault_exc acc)), sys1)
            else if pte_is_leaf pte then
              let svlvl := level_of_nat lvl in
              if pte_superpage_aligned svlvl pte && pte_check_perm cs eff_priv acc pte then
                ((Some (svlvl, pte, pte_G pte), None), sys1)
              else
                ((None, Some (page_fault_exc acc)), sys1)
            else
              match lvl with
              | O => ((None, Some (page_fault_exc acc)), sys1)
              | S lvl' =>
                  if pte_D pte || pte_A pte || pte_U pte then
                    ((None, Some (page_fault_exc acc)), sys1)
                  else
                    let '((leaf, err), sys2) :=
                      exec_sv39_ptw bcfg cfg master cs eff_priv acc va lvl' (pte_ppn pte) sys1 in
                    let leaf' := option_map (fun '(level, raw, global) =>
                      (level, raw, pte_G pte || global)) leaf in
                    ((leaf', err), sys2)
              end
        end
    end.

(** The Sail board looks up and replaces one direct-mapped slot. The
    ordinary Runner walks on every translated access and retains its fills. *)
Definition exec_translate
    (bcfg : VirtBoardConfig) (cfg : PlatformConfig) (master : BusMaster)
    (cs : CsrState) (tlb : TlbState) (priv : PrivilegeMode)
    (acc : AccessType) (va : vaddr) (sys : ExecSysState)
  : TransResult * ExecSysState :=
  let eff := effective_priv cs priv acc in
  if negb (translation_active cs eff) then (TransOk va tlb, sys)
  else if negb (sv39_va_canonical va) then (TransFault (page_fault_exc acc), sys)
  else
    let direct := vb_sail_profile bcfg in
    let cached := if direct then tlb_direct_lookup tlb (satp_asid (csr_satp cs)) va else None in
    match cached with
    | Some e =>
        if pte_check_perm cs eff acc (tlb_pte e) then
          (TransOk (pte_compose_paddr (tlb_level e) (tlb_pte e) va) tlb, sys)
        else (TransFault (page_fault_exc acc), sys)
    | None =>
        let '((ok_opt, err_opt), sys1) :=
          exec_sv39_ptw bcfg cfg master cs eff acc va 2%nat
            (satp_ppn (csr_satp cs)) sys in
        match ok_opt, err_opt with
        | Some (lvl, pte, global), _ =>
            let entry := BuildTlbEntry (satp_asid (csr_satp cs)) (va_vpn va)
              lvl pte global in
            let tlb' := if direct then tlb_direct_fill tlb entry else {[entry]} ∪ tlb in
            (TransOk (pte_compose_paddr lvl pte va) tlb', sys1)
        | None, Some exc => (TransFault exc, sys1)
        | None, None => (TransFault (page_fault_exc acc), sys1)
        end
    end.

(** ** Executable Fetch, Load, and Store *)

Definition exec_fetch_half
    (bcfg : VirtBoardConfig) (cfg : PlatformConfig) (master : BusMaster)
    (cs : CsrState) (tlb : TlbState) (ic : ICacheState) (priv : PrivilegeMode)
    (va : vaddr) (sys : ExecSysState) : HalfFetchRes * ExecSysState :=
  let '(tres, sys1) := exec_translate bcfg cfg master cs tlb priv AccFetch va sys in
  match tres with
  | TransFault exc => (HalfFault exc va tlb, sys1)
  | TransOk pa tlb' =>
      if negb (pmp_check (csr_pmp cs) priv pa W2 AccFetch) then
        (HalfFault ExcInstrAccessFault va tlb', sys1)
      else
        match pma_check_access cfg pa W2 AccFetch false false with
        | None => (HalfFault ExcInstrAccessFault va tlb', sys1)
        | Some _ =>
            let '(resp, sys2) := exec_bus_route bcfg master (BusLoad pa W2 RFetch) sys1 in
            match resp with
            | BusFault => (HalfFault ExcInstrAccessFault va tlb', sys2)
            | BusOk rdata =>
                let h16 := bv_extract 0 16 rdata in
                (HalfOk h16 tlb' ic, sys2)
            end
        end
  end.

Definition exec_fetch_instr
    (bcfg : VirtBoardConfig) (cfg : PlatformConfig) (master : BusMaster)
    (h : HartState) (sys : ExecSysState) : FetchResult * ExecSysState :=
  if bv_bit (hart_pc h) 0 then (FetchFault ExcInstrAddrMisaligned (hart_pc h) (hart_tlb h), sys)
  else
    let '(r1, sys1) :=
      exec_fetch_half bcfg cfg master (hart_csr h) (hart_tlb h) (hart_icache h)
        (hart_priv h) (hart_pc h) sys
    in
    match r1 with
    | HalfFault exc fva tlb2 => (FetchFault exc fva tlb2, sys1)
    | HalfOk lo tlb1 ic1 =>
        if is_compressed lo then
          (FetchOk 2 (zext32 lo) (decode16 lo) tlb1 ic1, sys1)
        else
          let '(r2, sys2) :=
            exec_fetch_half bcfg cfg master (hart_csr h) tlb1 ic1
              (hart_priv h) (bv_add_Z (hart_pc h) 2) sys1
          in
          match r2 with
          | HalfFault exc fva tlb2 => (FetchFault exc fva tlb2, sys2)
          | HalfOk hi tlb2 ic2 =>
              let w32 := bv_concat 32 hi lo in
              (FetchOk 4 w32 (decode32 w32) tlb2 ic2, sys2)
          end
    end.

Fixpoint exec_drain_sbuf
    (bcfg : VirtBoardConfig) (master : BusMaster)
    (sbuf : list StoreBufEntry) (sys : ExecSysState) : ExecSysState :=
  match sbuf with
  | [] => sys
  | e :: rest =>
      let '(_, sys1) :=
        exec_bus_route bcfg master (BusStore (sb_addr e) W1 (zext64 (sb_byte e))) sys
      in
      exec_drain_sbuf bcfg master rest sys1
  end.

Fixpoint exec_load_chunks
    (bcfg : VirtBoardConfig) (cfg : PlatformConfig) (master : BusMaster)
    (cs : CsrState) (priv : PrivilegeMode) (sbuf : list StoreBufEntry)
    (tlb : TlbState) (chunks : list (vaddr * AccessWidth)) (sys : ExecSysState)
  : MemLoadRes * list StoreBufEntry * ExecSysState :=
  match chunks with
  | [] => (LoadOk [] tlb, sbuf, sys)
  | (va, w) :: rest =>
      let '(tres, sys1) := exec_translate bcfg cfg master cs tlb priv AccLoad va sys in
      match tres with
      | TransFault exc => (LoadFault exc va tlb, sbuf, sys1)
      | TransOk pa tlb1 =>
          let eff := effective_priv cs priv AccLoad in
          if negb (pmp_check (csr_pmp cs) eff pa w AccLoad) then
            (LoadFault ExcLoadAccessFault va tlb1, sbuf, sys1)
          else
            match pma_check_access cfg pa w AccLoad false false with
            | None => (LoadFault ExcLoadAccessFault va tlb1, sbuf, sys1)
            | Some attrs =>
                let '(sbuf1, sys2) :=
                  match pma_mem_type attrs with
                  | MainMemory => (sbuf, sys1)
                  | IOMemory => ([], exec_drain_sbuf bcfg master sbuf sys1)
                  end
                in
                let '(resp, sys3) := exec_bus_route bcfg master (BusLoad pa w RData) sys2 in
                match resp with
                | BusFault => (LoadFault ExcLoadAccessFault va tlb1, sbuf1, sys3)
                | BusOk rdata =>
                    let bs1 :=
                      match pma_mem_type attrs with
                      | MainMemory => sbuf_overlay_bytes sbuf1 pa (word_to_le_bytes w rdata)
                      | IOMemory => word_to_le_bytes w rdata
                      end
                    in
                    let '(res2, sbuf2, sys4) :=
                      exec_load_chunks bcfg cfg master cs priv sbuf1 tlb1 rest sys3
                    in
                    match res2 with
                    | LoadOk bs2 tlb2 => (LoadOk (bs1 ++ bs2) tlb2, sbuf2, sys4)
                    | LoadFault exc fva tlb2 => (LoadFault exc fva tlb2, sbuf2, sys4)
                    end
                end
            end
      end
  end.

Fixpoint exec_store_chunks
    (bcfg : VirtBoardConfig) (cfg : PlatformConfig) (master : BusMaster)
    (cs : CsrState) (priv : PrivilegeMode) (sbuf : list StoreBufEntry)
    (tlb : TlbState) (chunks : list (vaddr * AccessWidth)) (bs : list byte) (sys : ExecSysState)
  : MemStoreRes * ExecSysState :=
  match chunks with
  | [] => (StoreOk sbuf tlb, sys)
  | (va, w) :: rest =>
      let n := width_bytes w in
      let chunk_bs := firstn n bs in
      let '(tres, sys1) := exec_translate bcfg cfg master cs tlb priv AccStore va sys in
      match tres with
      | TransFault exc => (StoreFault exc va sbuf tlb, sys1)
      | TransOk pa tlb1 =>
          let eff := effective_priv cs priv AccStore in
          if negb (pmp_check (csr_pmp cs) eff pa w AccStore) then
            (StoreFault ExcStoreAccessFault va sbuf tlb1, sys1)
          else
            match pma_check_access cfg pa w AccStore false false with
            | None => (StoreFault ExcStoreAccessFault va sbuf tlb1, sys1)
            | Some attrs =>
                match pma_mem_type attrs with
                | MainMemory =>
                    let sbuf1 := sbuf_enqueue_bytes sbuf pa chunk_bs in
                    exec_store_chunks bcfg cfg master cs priv sbuf1 tlb1 rest (skipn n bs) sys1
                | IOMemory =>
                    let sys2 := exec_drain_sbuf bcfg master sbuf sys1 in
                    let '(resp, sys3) :=
                      exec_bus_route bcfg master (BusStore pa w (le_bytes_to_word64 chunk_bs)) sys2
                    in
                    match resp with
                    | BusFault => (StoreFault ExcStoreAccessFault va [] tlb1, sys3)
                    | BusOk _ =>
                        exec_store_chunks bcfg cfg master cs priv [] tlb1 rest (skipn n bs) sys3
                    end
                end
            end
      end
  end.

Fixpoint exec_scalar_read_chunks
    (bcfg : VirtBoardConfig) (master : BusMaster) (sbuf : list StoreBufEntry)
    (chunks : list (paddr * AccessWidth * bool)) (sys : ExecSysState)
  : (list byte + paddr) * ExecSysState :=
  match chunks with
  | [] => (inl [], sys)
  | (pa, w, allowed) :: rest =>
      if allowed then
        let '(resp, sys1) := exec_bus_route bcfg master (BusLoad pa w RData) sys in
        match resp with
        | BusFault => (inr pa, sys1)
        | BusOk data =>
            let '(result, sys2) := exec_scalar_read_chunks bcfg master sbuf rest sys1 in
            match result with
            | inr fault => (inr fault, sys2)
            | inl bytes =>
                (inl (sbuf_overlay_bytes sbuf pa (word_to_le_bytes w data) ++ bytes), sys2)
            end
        end
      else (inr pa, sys)
  end.

Fixpoint exec_scalar_read_ranges
    (bcfg : VirtBoardConfig) (cfg : PlatformConfig) (master : BusMaster)
    (cs : CsrState) (priv : PrivilegeMode) (sbuf : list StoreBufEntry)
    (tlb : TlbState) (ranges : list (vaddr * nat)) (sys : ExecSysState)
  : MemLoadRes * list StoreBufEntry * ExecSysState :=
  match ranges with
  | [] => (LoadOk [] tlb, sbuf, sys)
  | (va, len) :: rest =>
      let '(tres, sys1) := exec_translate bcfg cfg master cs tlb priv AccLoad va sys in
      match tres with
      | TransFault exc => (LoadFault exc va tlb, sbuf, sys1)
      | TransOk pa tlb1 =>
          match pma_check_range cfg pa (Z.of_nat len) AccLoad false false with
          | None => (LoadFault ExcLoadAccessFault va tlb1, sbuf, sys1)
          | Some attrs =>
              let chunks := scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa len attrs in
              let '(sbuf1, sys2) :=
                match pma_mem_type attrs with
                | MainMemory => (sbuf, sys1)
                | IOMemory => ([], exec_drain_sbuf bcfg master sbuf sys1)
                end in
              let '(read, sys3) := exec_scalar_read_chunks bcfg master sbuf1 chunks sys2 in
              match read with
              | inr fault => (LoadFault ExcLoadAccessFault (scalar_fault_address va pa fault) tlb1, sbuf1, sys3)
              | inl bytes =>
                  let '(result, sbuf2, sys4) :=
                    exec_scalar_read_ranges bcfg cfg master cs priv sbuf1 tlb1 rest sys3 in
                  match result with
                  | LoadOk later tlb2 => (LoadOk (bytes ++ later) tlb2, sbuf2, sys4)
                  | LoadFault exc fault tlb2 => (LoadFault exc fault tlb2, sbuf2, sys4)
                  end
              end
          end
      end
  end.

Fixpoint exec_scalar_write_io_chunks (bcfg : VirtBoardConfig) (master : BusMaster)
    (chunks : list (paddr * AccessWidth * bool)) (bytes : list byte) (sys : ExecSysState)
  : option paddr * ExecSysState :=
  match chunks with
  | [] => (None, sys)
  | (pa, w, _) :: rest =>
      let n := width_bytes w in
      let '(resp, sys1) :=
        exec_bus_route bcfg master (BusStore pa w (le_bytes_to_word64 (firstn n bytes))) sys in
      match resp with
      | BusFault => (Some pa, sys1)
      | BusOk _ => exec_scalar_write_io_chunks bcfg master rest (skipn n bytes) sys1
      end
  end.

Fixpoint exec_scalar_write_ranges
    (bcfg : VirtBoardConfig) (cfg : PlatformConfig) (master : BusMaster)
    (cs : CsrState) (priv : PrivilegeMode) (sbuf : list StoreBufEntry)
    (tlb : TlbState) (ranges : list (vaddr * nat)) (bytes : list byte) (sys : ExecSysState)
  : MemStoreRes * ExecSysState :=
  match ranges with
  | [] => (StoreOk sbuf tlb, sys)
  | (va, len) :: rest =>
      let '(tres, sys1) := exec_translate bcfg cfg master cs tlb priv AccStore va sys in
      match tres with
      | TransFault exc => (StoreFault exc va sbuf tlb, sys1)
      | TransOk pa tlb1 =>
          match pma_check_range cfg pa (Z.of_nat len) AccStore false false with
          | None => (StoreFault ExcStoreAccessFault va sbuf tlb1, sys1)
          | Some attrs =>
              let chunks := scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa len attrs in
              match scalar_first_denied chunks with
              | Some fault => (StoreFault ExcStoreAccessFault (scalar_fault_address va pa fault) sbuf tlb1, sys1)
              | None =>
                  let range_bytes := firstn len bytes in
                  let '(fault, sbuf1, sys2) :=
                    match pma_mem_type attrs with
                    | MainMemory => (None, sbuf_enqueue_bytes sbuf pa range_bytes, sys1)
                    | IOMemory =>
                        let sys2 := exec_drain_sbuf bcfg master sbuf sys1 in
                        let '(fault, sys3) := exec_scalar_write_io_chunks bcfg master chunks range_bytes sys2 in
                        (fault, [], sys3)
                    end in
                  match fault with
                  | Some p => (StoreFault ExcStoreAccessFault (scalar_fault_address va pa p) sbuf1 tlb1, sys2)
                  | None =>
                      match rest with
                      | [] => (StoreOk sbuf1 tlb1, sys2)
                      | _ :: _ =>
                          let sys3 := exec_drain_sbuf bcfg master sbuf1 sys2 in
                          exec_scalar_write_ranges bcfg cfg master cs priv [] tlb1 rest (skipn len bytes) sys3
                      end
                  end
              end
          end
      end
  end.

Definition exec_load_scalar bcfg cfg master cs priv sbuf tlb va w sys :=
  if cfg_sail_scalar_access cfg && negb (is_aligned va w) then
    let paged := translation_active cs (effective_priv cs priv AccLoad) in
    exec_scalar_read_ranges bcfg cfg master cs priv sbuf tlb (scalar_virtual_ranges paged va w) sys
  else exec_load_chunks bcfg cfg master cs priv sbuf tlb (split_access_chunks va w) sys.

Definition exec_store_scalar bcfg cfg master cs priv sbuf tlb va w bytes sys :=
  if cfg_sail_scalar_access cfg && negb (is_aligned va w) then
    let paged := translation_active cs (effective_priv cs priv AccStore) in
    exec_scalar_write_ranges bcfg cfg master cs priv sbuf tlb (scalar_virtual_ranges paged va w) bytes sys
  else exec_store_chunks bcfg cfg master cs priv sbuf tlb (split_access_chunks va w) bytes sys.

(** ** Executable Single-Hart Step (Using [FlocqFloatOps]) *)

Definition exec_hart_step_with_wfi_exit (bcfg : VirtBoardConfig) (hid : nat)
    (exit_wait : bool) (sys : ExecSysState) : ExecSysState :=
  match esys_harts sys !! hid with
  | None => sys
  | Some h =>
      let cfg := board_to_platform_cfg bcfg hid in
      let irqs := with_wfi_exit (exec_derive_irqs bcfg sys hid) exit_wait in
      let mtime := clint_mtime (esys_clint sys) in
      let master := MasterHart hid in
      let commit_h (h' : HartState) (sys' : ExecSysState) : ExecSysState :=
        BuildExecSysState (<[hid := h']> (esys_harts sys'))
          (esys_rom sys') (esys_ram sys') (esys_clint sys')
          (esys_plic sys') (esys_uart sys') (esys_blk sys') (esys_disk sys') (esys_sig sys')
      in
      match hart_sbuf h with
      | e :: rest =>
          let '(_, sys1) :=
            exec_bus_route bcfg master (BusStore (sb_addr e) W1 (zext64 (sb_byte e))) sys
          in
          commit_h (set_sbuf h rest) sys1
      | [] =>
          if hart_wait h then commit_h (step_waiting_wfi irqs mtime h) sys
          else
            match select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime with
            | Some irq =>
                commit_h (apply_trap h true (interrupt_code irq) (Z_to_bv 64 0)) sys
            | None =>
                let '(fres, sys1) := exec_fetch_instr bcfg cfg master h sys in
                match fres with
                | FetchFault exc fva tlb2 =>
                    commit_h (apply_trap (set_tlb h tlb2) false (exception_code exc) fva) sys1
                | FetchOk len raw None tlb1 ic1 =>
                    let h1 := set_icache (set_tlb h tlb1) ic1 in
                    commit_h (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw)) sys1
                | FetchOk len raw (Some ins) tlb1 ic1 =>
                    let h1 := set_icache (set_tlb h tlb1) ic1 in
                    let next_pc := bv_add_Z (hart_pc h) len in
                    match ins with
                    | I_LUI rd imm =>
                        commit_h (retire_to (write_xreg h1 rd imm) next_pc) sys1
                    | I_AUIPC rd imm =>
                        commit_h (retire_to (write_xreg h1 rd (bv_add (hart_pc h) imm)) next_pc) sys1
                    | I_JAL rd imm =>
                        commit_h (retire_to (write_xreg h1 rd next_pc) (bv_add (hart_pc h) imm)) sys1
                    | I_JALR rd rs1 imm =>
                        let target := bv_and (bv_add (read_xreg h rs1) imm) (bv_not (Z_to_bv 64 1)) in
                        commit_h (retire_to (write_xreg h1 rd next_pc) target) sys1
                    | I_Branch op rs1 rs2 imm =>
                        let taken := eval_branch op (read_xreg h rs1) (read_xreg h rs2) in
                        let tgt := if taken then bv_add (hart_pc h) imm else next_pc in
                        commit_h (retire_to h1 tgt) sys1
                    | I_OpImm op rd rs1 imm =>
                        commit_h (retire_to (write_xreg h1 rd (eval_alu64 op (read_xreg h rs1) imm)) next_pc) sys1
                    | I_Op op rd rs1 rs2 =>
                        commit_h (retire_to (write_xreg h1 rd (eval_alu64 op (read_xreg h rs1) (read_xreg h rs2))) next_pc) sys1
                    | I_OpImm32 op rd rs1 imm =>
                        commit_h (retire_to (write_xreg h1 rd (eval_alu32 op (read_xreg h rs1) imm)) next_pc) sys1
                    | I_Op32 op rd rs1 rs2 =>
                        commit_h (retire_to (write_xreg h1 rd (eval_alu32 op (read_xreg h rs1) (read_xreg h rs2))) next_pc) sys1
                    | I_MulDiv op rd rs1 rs2 =>
                        commit_h (retire_to (write_xreg h1 rd (eval_muldiv64 op (read_xreg h rs1) (read_xreg h rs2))) next_pc) sys1
                    | I_MulDiv32 op rd rs1 rs2 =>
                        commit_h (retire_to (write_xreg h1 rd (eval_muldiv32 op (read_xreg h rs1) (read_xreg h rs2))) next_pc) sys1
                    | I_Bitmanip op rd rs1 rs2 =>
                        commit_h (retire_to (write_xreg h1 rd (eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2))) next_pc) sys1
                    | I_BitmanipImm op rd rs1 imm =>
                        commit_h (retire_to (write_xreg h1 rd (eval_bitmanip_bin op (read_xreg h rs1) imm)) next_pc) sys1
                    | I_BitmanipUn op rd rs1 =>
                        commit_h (retire_to (write_xreg h1 rd (eval_bitmanip_un op (read_xreg h rs1))) next_pc) sys1
                    | I_Load w signed rd rs1 imm =>
                        let va := bv_add (read_xreg h rs1) imm in
                        let '(lres, sbuf2, sys2) :=
                          exec_load_scalar bcfg cfg master (hart_csr h) (hart_priv h) [] tlb1 va w sys1
                        in
                        match lres with
                        | LoadOk bs tlb2 =>
                            let val := if signed then le_bytes_to_sext64 w bs else le_bytes_to_word64 bs in
                            commit_h (retire_to (write_xreg (set_sbuf (set_tlb h1 tlb2) sbuf2) rd val) next_pc) sys2
                        | LoadFault exc fva tlb2 =>
                            commit_h (apply_trap (set_tlb (set_sbuf h1 sbuf2) tlb2) false (exception_code exc) fva) sys2
                        end
                    | I_Store w rs1 rs2 imm =>
                        let va := bv_add (read_xreg h rs1) imm in
                        let bs := word_to_le_bytes w (read_xreg h rs2) in
                        let '(sres, sys2) :=
                          exec_store_scalar bcfg cfg master (hart_csr h) (hart_priv h) [] tlb1 va w bs sys1
                        in
                        match sres with
                        | StoreOk sbuf2 tlb2 =>
                            commit_h (retire_to (set_sbuf (set_tlb h1 tlb2) sbuf2) next_pc) sys2
                        | StoreFault exc fva sbuf2 tlb2 =>
                            commit_h (apply_trap (set_tlb (set_sbuf h1 sbuf2) tlb2) false (exception_code exc) fva) sys2
                        end
                    | I_LR aw aq rl rd rs1 =>
                        let w := atomic_width_to_access aw in
                        let va := read_xreg h rs1 in
                        if negb (is_aligned va w) then
                          commit_h (apply_trap h1 false (exception_code ExcLoadAccessFault) va) sys1
                        else
                          let '(tres, sys2) := exec_translate bcfg cfg master (hart_csr h) tlb1 (hart_priv h) AccLoad va sys1 in
                          match tres with
                          | TransFault exc => commit_h (apply_trap h1 false (exception_code exc) va) sys2
                          | TransOk pa tlb2 =>
                              let eff := effective_priv (hart_csr h) (hart_priv h) AccLoad in
                              if negb (pmp_check (csr_pmp (hart_csr h)) eff pa w AccLoad) then
                                commit_h (apply_trap (set_tlb h1 tlb2) false (exception_code ExcLoadAccessFault) va) sys2
                              else
                                match pma_check_access cfg pa w AccLoad true false with
                                | None => commit_h (apply_trap (set_tlb h1 tlb2) false (exception_code ExcLoadAccessFault) va) sys2
                                | Some _ =>
                                    let '(resp, sys3) := exec_bus_route bcfg master (BusLoad pa w RData) sys2 in
                                    match resp with
                                    | BusFault => commit_h (apply_trap (set_tlb h1 tlb2) false (exception_code ExcLoadAccessFault) va) sys3
                                    | BusOk rdata =>
                                        let val := match aw with AW4 => sext64 (bv_extract 0 32 rdata) | AW8 => rdata end in
                                        let h2 := set_reservation (set_tlb h1 tlb2) (Some pa) in
                                        commit_h (retire_to (write_xreg h2 rd val) next_pc) sys3
                                    end
                                end
                          end
                    | I_SC aw aq rl rd rs1 rs2 =>
                        let w := atomic_width_to_access aw in
                        let va := read_xreg h rs1 in
                        if negb (is_aligned va w) then
                          commit_h (apply_trap h1 false (exception_code ExcStoreAccessFault) va) sys1
                        else
                          let '(tres, sys2) := exec_translate bcfg cfg master (hart_csr h) tlb1 (hart_priv h) AccStore va sys1 in
                          match tres with
                          | TransFault exc => commit_h (apply_trap h1 false (exception_code exc) va) sys2
                          | TransOk pa tlb2 =>
                              let eff := effective_priv (hart_csr h) (hart_priv h) AccStore in
                              if negb (pmp_check (csr_pmp (hart_csr h)) eff pa w AccStore) then
                                commit_h (apply_trap (set_tlb h1 tlb2) false (exception_code ExcStoreAccessFault) va) sys2
                              else
                                match pma_check_access cfg pa w AccStore true false with
                                | None => commit_h (apply_trap (set_tlb h1 tlb2) false (exception_code ExcStoreAccessFault) va) sys2
                                | Some _ =>
                                    let h2 := set_reservation (set_tlb h1 tlb2) None in
                                    if reservation_matches cfg (hart_reservation h) pa then
                                      let '(resp, sys3) := exec_bus_route bcfg master (BusStore pa w (read_xreg h rs2)) sys2 in
                                      match resp with
                                      | BusFault =>
                                          commit_h (apply_trap (set_tlb h1 tlb2) false
                                            (exception_code ExcStoreAccessFault) va) sys3
                                      | BusOk _ => commit_h (retire_to (write_xreg h2 rd (Z_to_bv 64 0)) next_pc) sys3
                                      end
                                    else
                                      commit_h (retire_to (write_xreg h2 rd (Z_to_bv 64 1)) next_pc) sys2
                                end
                          end
                    | I_AMO aw op aq rl rd rs1 rs2 =>
                        let w := atomic_width_to_access aw in
                        let va := read_xreg h rs1 in
                        if negb (is_aligned va w) then
                          commit_h (apply_trap h1 false (exception_code ExcStoreAccessFault) va) sys1
                        else
                          let '(tres, sys2) := exec_translate bcfg cfg master (hart_csr h) tlb1 (hart_priv h) AccAMO va sys1 in
                          match tres with
                          | TransFault exc => commit_h (apply_trap h1 false (exception_code exc) va) sys2
                          | TransOk pa tlb2 =>
                              let eff := effective_priv (hart_csr h) (hart_priv h) AccAMO in
                              if negb (pmp_check (csr_pmp (hart_csr h)) eff pa w AccAMO) then
                                commit_h (apply_trap (set_tlb h1 tlb2) false (exception_code ExcStoreAccessFault) va) sys2
                              else
                                match pma_check_access cfg pa w AccAMO false false with
                                | None => commit_h (apply_trap (set_tlb h1 tlb2) false (exception_code ExcStoreAccessFault) va) sys2
                                | Some _ =>
                                    let '(resp, sys3) := exec_bus_route bcfg master (BusAMO pa w op (read_xreg h rs2)) sys2 in
                                    match resp with
                                    | BusFault => commit_h (apply_trap (set_tlb h1 tlb2) false (exception_code ExcStoreAccessFault) va) sys3
                                    | BusOk old_v =>
                                        let ret_v := match aw with AW4 => sext64 (bv_extract 0 32 old_v) | AW8 => old_v end in
                                        commit_h (retire_to (write_xreg (set_tlb h1 tlb2) rd ret_v) next_pc) sys3
                                    end
                                end
                          end
                    | I_FLoad fw frd rs1 imm =>
                        if negb (fp_enabled (hart_csr h)) then
                          commit_h (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw)) sys1
                        else
                          let w := match fw with Fp32 => W4 | Fp64 => W8 end in
                          let va := bv_add (read_xreg h rs1) imm in
                          let '(lres, sbuf2, sys2) :=
                            exec_load_scalar bcfg cfg master (hart_csr h) (hart_priv h) [] tlb1 va w sys1
                          in
                          match lres with
                          | LoadOk bs tlb2 =>
                              let raw_v := le_bytes_to_word64 bs in
                              let val := match fw with Fp32 => box_f32 (bv_extract 0 32 raw_v) | Fp64 => raw_v end in
                              commit_h (retire_to (write_freg (set_sbuf (set_tlb h1 tlb2) sbuf2) frd val) next_pc) sys2
                          | LoadFault exc fva tlb2 =>
                              commit_h (apply_trap (set_tlb (set_sbuf h1 sbuf2) tlb2) false (exception_code exc) fva) sys2
                          end
                    | I_FStore fw rs1 frs2 imm =>
                        if negb (fp_enabled (hart_csr h)) then
                          commit_h (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw)) sys1
                        else
                          let w := match fw with Fp32 => W4 | Fp64 => W8 end in
                          let va := bv_add (read_xreg h rs1) imm in
                          let bs := word_to_le_bytes w (read_freg h frs2) in
                          let '(sres, sys2) :=
                            exec_store_scalar bcfg cfg master (hart_csr h) (hart_priv h) [] tlb1 va w bs sys1
                          in
                          match sres with
                          | StoreOk sbuf2 tlb2 =>
                              commit_h (retire_to (set_sbuf (set_tlb h1 tlb2) sbuf2) next_pc) sys2
                          | StoreFault exc fva sbuf2 tlb2 =>
                              commit_h (apply_trap (set_tlb (set_sbuf h1 sbuf2) tlb2) false (exception_code exc) fva) sys2
                          end
                    | I_CSRReg op rd rs1 csr =>
                        let src_v := read_xreg h rs1 in
                        let do_write := match op with CsrRW => true | _ => negb (bool_decide (bv_unsigned rs1 = 0)) end in
                        let do_read := match op with CsrRW => negb (bool_decide (bv_unsigned rd = 0)) | _ => true end in
                        let old_opt := if do_read then csr_read cfg (hart_csr h) (hart_priv h) irqs mtime csr else Some (Z_to_bv 64 0) in
                        match old_opt with
                        | None => commit_h (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw)) sys1
                        | Some old_v =>
                            let new_v := match op with CsrRW => src_v | CsrRS => bv_or old_v src_v | CsrRC => bv_and old_v (bv_not src_v) end in
                            let cs_opt := if do_write then csr_write (hart_csr h) (hart_priv h) csr new_v else Some (hart_csr h) in
                            match cs_opt with
                            | None => commit_h (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw)) sys1
                            | Some cs' =>
                                let after := if do_write then
                                  csr_latch_stip_on_stce_disable csr mtime (hart_csr h) cs' else cs' in
                                commit_h (retire_csr_to (hart_csr h) csr do_write
                                  (write_xreg (set_csr h1 after) rd old_v) next_pc) sys1
                            end
                        end
                    | I_CSRImm op rd uimm csr =>
                        let src_v := zext64 uimm in
                        let do_write := match op with CsrRW => true | _ => negb (bool_decide (bv_unsigned uimm = 0)) end in
                        let do_read := match op with CsrRW => negb (bool_decide (bv_unsigned rd = 0)) | _ => true end in
                        let old_opt := if do_read then csr_read cfg (hart_csr h) (hart_priv h) irqs mtime csr else Some (Z_to_bv 64 0) in
                        match old_opt with
                        | None => commit_h (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw)) sys1
                        | Some old_v =>
                            let new_v := match op with CsrRW => src_v | CsrRS => bv_or old_v src_v | CsrRC => bv_and old_v (bv_not src_v) end in
                            let cs_opt := if do_write then csr_write (hart_csr h) (hart_priv h) csr new_v else Some (hart_csr h) in
                            match cs_opt with
                            | None => commit_h (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw)) sys1
                            | Some cs' =>
                                let after := if do_write then
                                  csr_latch_stip_on_stce_disable csr mtime (hart_csr h) cs' else cs' in
                                commit_h (retire_csr_to (hart_csr h) csr do_write
                                  (write_xreg (set_csr h1 after) rd old_v) next_pc) sys1
                            end
                        end
                    | I_ECall =>
                        let exc := match hart_priv h with PrivU => ExcECallU | PrivS => ExcECallS | PrivM => ExcECallM end in
                        commit_h (apply_trap h1 false (exception_code exc) (Z_to_bv 64 0)) sys1
                    | I_EBreak =>
                        commit_h (apply_trap h1 false (exception_code ExcBreakpoint) (hart_pc h)) sys1
                    | I_MRet =>
                        match hart_priv h with
                        | PrivM =>
                            let '(priv', pc', cs') := exec_mret (hart_csr h) in
                            commit_h (mkHartState priv' pc' (hart_xregs h) (hart_fregs h) (bump_counters true cs')
                                        (hart_reservation h) false [] tlb1 ic1) sys1
                        | _ => commit_h (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw)) sys1
                        end
                    | I_SRet =>
                        let allowed :=
                          match hart_priv h with
                          | PrivM => true
                          | PrivS => negb (bv_bit (csr_mstatus (hart_csr h)) mstatus_TSR_bit)
                          | PrivU => false
                          end
                        in
                        if allowed then
                          let '(priv', pc', cs') := exec_sret (hart_csr h) in
                          commit_h (mkHartState priv' pc' (hart_xregs h) (hart_fregs h) (bump_counters true cs')
                                      (hart_reservation h) false [] tlb1 ic1) sys1
                        else commit_h (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw)) sys1
                    | I_WFI =>
                        match hart_priv h with
                        | PrivM | PrivS => commit_h (enter_wfi cfg h1 len) sys1
                        | PrivU => commit_h (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw)) sys1
                        end
                    | I_Fence _ _ _ =>
                        commit_h (retire_to h1 next_pc) sys1
                    | I_FenceI =>
                        commit_h (retire_to (set_icache h1 ∅) next_pc) sys1
                    | I_SFenceVMA rs1 rs2 =>
                        let allowed :=
                          match hart_priv h with
                          | PrivM => true
                          | PrivS => negb (bv_bit (csr_mstatus (hart_csr h)) mstatus_TVM_bit)
                          | PrivU => false
                          end
                        in
                        if allowed then
                          let va_opt := if bool_decide (bv_unsigned rs1 = 0) then None else Some (read_xreg h rs1) in
                          let asid_opt := if bool_decide (bv_unsigned rs2 = 0) then None else Some (bv_extract 0 16 (read_xreg h rs2)) in
                          commit_h (retire_to (set_tlb h1 (sfence_vma_filter va_opt asid_opt tlb1)) next_pc) sys1
                        else commit_h (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw)) sys1
                    | _ =>
                        if negb (fp_enabled (hart_csr h)) then
                          commit_h (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw)) sys1
                        else
                          match fp_dst_freg ins, fp_dst_xreg ins with
                          | Some frd, _ =>
                              let res_opt :=
                                match eval_fp_arith_instr h ins with
                                | Some x => Some x
                                | None => eval_fp_from_int_instr h ins
                                end
                              in
                              match res_opt with
                              | Some (fl, res) =>
                                  let h2 := write_freg h1 frd res in
                                  let h3 := set_csr h2 (accrue_fflags (hart_csr h2) fl) in
                                  commit_h (retire_to h3 next_pc) sys1
                              | None => commit_h (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw)) sys1
                              end
                          | _, Some rd =>
                              match eval_fp_to_int_instr h ins with
                              | Some (fl, res) =>
                                  let h2 := set_csr (write_xreg h1 rd res) (accrue_fflags (hart_csr h1) fl) in
                                  commit_h (retire_to h2 next_pc) sys1
                              | None => commit_h (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw)) sys1
                              end
                          | None, None =>
                              commit_h (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw)) sys1
                          end
                    end
                end
            end
      end
  end.

Definition exec_hart_step (bcfg : VirtBoardConfig) (hid : nat) (sys : ExecSysState) : ExecSysState :=
  exec_hart_step_with_wfi_exit bcfg hid false sys.

(** ** Top-Level Deterministic Whole-Machine Step (Harts + DMA + UART + CLINT) *)

Definition exec_sys_step (bcfg : VirtBoardConfig) (sys : ExecSysState)
  : option SysEvent * ExecSysState :=
  match (if vb_sail_profile bcfg then [] else uart_tx_fifo (esys_uart sys)) with
  | b :: rest =>
      let u := esys_uart sys in
      let u' := mkUartState (uart_rx_fifo u) rest (uart_ier u) (uart_lcr u)
                  (uart_mcr u) (uart_scr u) (uart_dll u) (uart_dlm u) in
      (Some (EvUartTx b),
       BuildExecSysState (esys_harts sys) (esys_rom sys) (esys_ram sys) (esys_clint sys)
         (esys_plic sys) u' (esys_blk sys) (esys_disk sys) (esys_sig sys))
  | [] =>
      let sys1 :=
        fold_left (fun s hid => exec_hart_step bcfg hid s)
          (seq 0 (vb_num_harts bcfg)) sys
      in
      let sys2 := if vb_sail_profile bcfg then sys1 else exec_blk_dma_step bcfg sys1 in
      let sys3 :=
        BuildExecSysState (esys_harts sys2) (esys_rom sys2) (esys_ram sys2)
          (clint_tick (esys_clint sys2)) (esys_plic sys2) (esys_uart sys2)
          (esys_blk sys2) (esys_disk sys2) (esys_sig sys2)
      in
      (None, sys3)
  end.

Definition exec_all_harts_halted (bcfg : VirtBoardConfig) (sys : ExecSysState) : bool :=
  forallb (fun hid =>
    match esys_harts sys !! hid with
    | None => true
    | Some h =>
        hart_wait h &&
        bool_decide (pending_interrupts (hart_csr h) (exec_derive_irqs bcfg sys hid) (clint_mtime (esys_clint sys)) = Z_to_bv 64 0)
    end
  ) (seq 0 (vb_num_harts bcfg)).

Definition exec_hart0_pc (sys : ExecSysState) : Z :=
  match esys_harts sys !! 0%nat with
  | Some h => bv_unsigned (hart_pc h)
  | None => 0
  end.

Definition Z_to_byte (z : Z) : byte := Z_to_bv 8 z.
Definition byte_to_Z (b : byte) : Z := bv_unsigned b.
Definition Z_to_word64 (z : Z) : word64 := Z_to_bv 64 z.
