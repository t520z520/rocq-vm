From Stdlib Require Import ZArith List Bool.
From stdpp Require Import base numbers bitvector.definitions gmap.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface.

Import ListNotations.
Open Scope Z_scope.

(** * VirtIO-MMIO v2 Block Device ([virtio-blk]) — Dual Slave & Symmetric DMA Master

    Acts symmetrically on the bus:
    - **MMIO Slave**: Standard VirtIO-MMIO v2 register interface (MagicValue
      [0x74726976], Version [2], DeviceID [2], QueueDesc/Driver/Device,
      QueueReady, QueueNotify, InterruptStatus/ACK, Status, Capacity config).
    - **DMA Bus Master**: When notified via [QueueNotify], autonomously issues
      [BusLoad] and [BusStore] transactions to RAM to read the Virtqueue Avail
      Ring & 3-descriptor chain, transfer 512-byte disk sectors, write the
      status byte & Used Ring entry, and assert its IRQ output line. *)

Definition virtio_magic     : word32 := Z_to_bv 32 0x74726976. (* "virt" *)
Definition virtio_version   : word32 := Z_to_bv 32 2.
Definition virtio_dev_blk   : word32 := Z_to_bv 32 2.
Definition virtio_vendor_id : word32 := Z_to_bv 32 0x554D4551. (* "QEMU" *)
Definition virtio_qnum_max  : word32 := Z_to_bv 32 1024.

Definition blk_req_type_in  : Z := 0. (* Read from disk -> DMA store to RAM *)
Definition blk_req_type_out : Z := 1. (* Write to disk  <- DMA load from RAM *)
Definition blk_status_ok    : byte := Z_to_bv 8 0.
Definition blk_status_ioerr : byte := Z_to_bv 8 1.
Definition blk_status_unsup : byte := Z_to_bv 8 2.

(** DMA master state machine for processing one 3-descriptor virtio-blk request:
    desc0 (16B header: type, reserved, sector) -> desc1 (data buf) -> desc2 (1B status). *)
Inductive BlkDmaPhase : Type :=
| DmaIdle
| DmaReadAvailIdx
| DmaReadAvailEntry (avail_idx : Z)
| DmaReadDesc0Addr  (head : Z)
| DmaReadDesc0Next  (head : Z) (hdr_pa : paddr)
| DmaReadHdrType    (head : Z) (hdr_pa : paddr) (desc1 : Z)
| DmaReadHdrSector  (head : Z) (hdr_pa : paddr) (desc1 : Z) (req_type : Z)
| DmaReadDesc1Addr  (head : Z) (desc1 : Z) (req_type : Z) (sector : Z)
| DmaReadDesc1Len   (head : Z) (desc1 : Z) (req_type : Z) (sector : Z) (buf_pa : paddr)
| DmaReadDesc1Next  (head : Z) (desc1 : Z) (req_type : Z) (sector : Z) (buf_pa : paddr) (buf_len : Z)
| DmaReadDesc2Addr  (head : Z) (desc2 : Z) (req_type : Z) (sector : Z) (buf_pa : paddr) (buf_len : Z)
| DmaTransfer       (head : Z) (req_type : Z) (disk_off : Z) (buf_pa : paddr) (rem : Z) (total : Z) (status_pa : paddr)
| DmaWriteStatus    (head : Z) (written : Z) (status_pa : paddr) (status : byte)
| DmaWriteUsedId    (head : Z) (written : Z)
| DmaWriteUsedLen   (head : Z) (written : Z)
| DmaWriteUsedIdx.

Record VirtioBlkState : Type := mkVirtioBlkState {
  blk_disk          : gmap Z byte;  (* Byte-addressed backing disk image *)
  blk_capacity      : Z;            (* Capacity in 512-byte sectors *)
  blk_dev_feat_sel  : word32;
  blk_drv_feat_sel  : word32;
  blk_drv_feat_lo   : word32;
  blk_drv_feat_hi   : word32;
  blk_queue_sel     : word32;
  blk_queue_num     : word32;
  blk_queue_ready   : bool;
  blk_desc_addr     : word64;       (* Physical address of Descriptor Table *)
  blk_avail_addr    : word64;       (* Physical address of Available Ring *)
  blk_used_addr     : word64;       (* Physical address of Used Ring *)
  blk_last_avail    : Z;            (* Next avail ring index to consume *)
  blk_used_idx      : Z;            (* Current used ring index *)
  blk_irq_status    : word32;       (* Bit 0: Used Buffer Notification *)
  blk_status        : word32;       (* VirtIO device status *)
  blk_notified      : bool;         (* Pending kick from QueueNotify *)
  blk_dma           : BlkDmaPhase;
}.

Definition init_virtio_blk (disk : gmap Z byte) (capacity_sectors : Z) : VirtioBlkState :=
  mkVirtioBlkState
    disk capacity_sectors
    (Z_to_bv 32 0) (Z_to_bv 32 0) (Z_to_bv 32 0) (Z_to_bv 32 0)
    (Z_to_bv 32 0) (Z_to_bv 32 0) false
    (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
    0 0 (Z_to_bv 32 0) (Z_to_bv 32 0) false DmaIdle.

Definition blk_irq_out (st : VirtioBlkState) : bool :=
  negb (bool_decide (bv_unsigned (blk_irq_status st) = 0)).

Definition blk_with_dma (st : VirtioBlkState) (dma' : BlkDmaPhase) : VirtioBlkState :=
  mkVirtioBlkState
    (blk_disk st) (blk_capacity st)
    (blk_dev_feat_sel st) (blk_drv_feat_sel st) (blk_drv_feat_lo st) (blk_drv_feat_hi st)
    (blk_queue_sel st) (blk_queue_num st) (blk_queue_ready st)
    (blk_desc_addr st) (blk_avail_addr st) (blk_used_addr st)
    (blk_last_avail st) (blk_used_idx st) (blk_irq_status st) (blk_status st)
    (blk_notified st) dma'.

(** ** MMIO Slave Registers (VirtIO-MMIO v2) *)

Definition blk_read_reg (st : VirtioBlkState) (off : Z) : word64 :=
  match off with
  | 0x000 => zext64 virtio_magic
  | 0x004 => zext64 virtio_version
  | 0x008 => zext64 virtio_dev_blk
  | 0x00C => zext64 virtio_vendor_id
  | 0x010 =>
      (* Feature word 1 has VIRTIO_F_VERSION_1 (bit 32 -> bit 0 of word 1) *)
      if bool_decide (bv_unsigned (blk_dev_feat_sel st) = 1) then Z_to_bv 64 1
      else Z_to_bv 64 0
  | 0x034 =>
      if bool_decide (bv_unsigned (blk_queue_sel st) = 0) then zext64 virtio_qnum_max
      else Z_to_bv 64 0
  | 0x044 =>
      if bool_decide (bv_unsigned (blk_queue_sel st) = 0) then bool_to_bv 64 (blk_queue_ready st)
      else Z_to_bv 64 0
  | 0x060 => zext64 (blk_irq_status st)
  | 0x070 => zext64 (blk_status st)
  | 0x0FC => Z_to_bv 64 0 (* ConfigGeneration *)
  | 0x100 => zext64 (bv_extract 0 32 (Z_to_bv 64 (blk_capacity st)))
  | 0x104 => zext64 (bv_extract 32 32 (Z_to_bv 64 (blk_capacity st)))
  | _     => Z_to_bv 64 0
  end.

Definition blk_write_reg (st : VirtioBlkState) (off : Z) (d : word64) : VirtioBlkState :=
  let v32 := bv_extract 0 32 d in
  match off with
  | 0x014 =>
      mkVirtioBlkState (blk_disk st) (blk_capacity st) v32 (blk_drv_feat_sel st)
        (blk_drv_feat_lo st) (blk_drv_feat_hi st) (blk_queue_sel st) (blk_queue_num st)
        (blk_queue_ready st) (blk_desc_addr st) (blk_avail_addr st) (blk_used_addr st)
        (blk_last_avail st) (blk_used_idx st) (blk_irq_status st) (blk_status st)
        (blk_notified st) (blk_dma st)
  | 0x020 =>
      if bool_decide (bv_unsigned (blk_drv_feat_sel st) = 0) then
        mkVirtioBlkState (blk_disk st) (blk_capacity st) (blk_dev_feat_sel st) (blk_drv_feat_sel st)
          v32 (blk_drv_feat_hi st) (blk_queue_sel st) (blk_queue_num st)
          (blk_queue_ready st) (blk_desc_addr st) (blk_avail_addr st) (blk_used_addr st)
          (blk_last_avail st) (blk_used_idx st) (blk_irq_status st) (blk_status st)
          (blk_notified st) (blk_dma st)
      else
        mkVirtioBlkState (blk_disk st) (blk_capacity st) (blk_dev_feat_sel st) (blk_drv_feat_sel st)
          (blk_drv_feat_lo st) v32 (blk_queue_sel st) (blk_queue_num st)
          (blk_queue_ready st) (blk_desc_addr st) (blk_avail_addr st) (blk_used_addr st)
          (blk_last_avail st) (blk_used_idx st) (blk_irq_status st) (blk_status st)
          (blk_notified st) (blk_dma st)
  | 0x024 =>
      mkVirtioBlkState (blk_disk st) (blk_capacity st) (blk_dev_feat_sel st) v32
        (blk_drv_feat_lo st) (blk_drv_feat_hi st) (blk_queue_sel st) (blk_queue_num st)
        (blk_queue_ready st) (blk_desc_addr st) (blk_avail_addr st) (blk_used_addr st)
        (blk_last_avail st) (blk_used_idx st) (blk_irq_status st) (blk_status st)
        (blk_notified st) (blk_dma st)
  | 0x030 =>
      mkVirtioBlkState (blk_disk st) (blk_capacity st) (blk_dev_feat_sel st) (blk_drv_feat_sel st)
        (blk_drv_feat_lo st) (blk_drv_feat_hi st) v32 (blk_queue_num st)
        (blk_queue_ready st) (blk_desc_addr st) (blk_avail_addr st) (blk_used_addr st)
        (blk_last_avail st) (blk_used_idx st) (blk_irq_status st) (blk_status st)
        (blk_notified st) (blk_dma st)
  | 0x038 =>
      if bool_decide (bv_unsigned (blk_queue_sel st) = 0) then
        mkVirtioBlkState (blk_disk st) (blk_capacity st) (blk_dev_feat_sel st) (blk_drv_feat_sel st)
          (blk_drv_feat_lo st) (blk_drv_feat_hi st) (blk_queue_sel st) v32
          (blk_queue_ready st) (blk_desc_addr st) (blk_avail_addr st) (blk_used_addr st)
          (blk_last_avail st) (blk_used_idx st) (blk_irq_status st) (blk_status st)
          (blk_notified st) (blk_dma st)
      else st
  | 0x044 =>
      if bool_decide (bv_unsigned (blk_queue_sel st) = 0) then
        mkVirtioBlkState (blk_disk st) (blk_capacity st) (blk_dev_feat_sel st) (blk_drv_feat_sel st)
          (blk_drv_feat_lo st) (blk_drv_feat_hi st) (blk_queue_sel st) (blk_queue_num st)
          (bv_bit v32 0) (blk_desc_addr st) (blk_avail_addr st) (blk_used_addr st)
          (blk_last_avail st) (blk_used_idx st) (blk_irq_status st) (blk_status st)
          (blk_notified st) (blk_dma st)
      else st
  | 0x050 =>
      (* QueueNotify: kick DMA when queue 0 is ready *)
      if bool_decide (bv_unsigned v32 = 0) && blk_queue_ready st then
        mkVirtioBlkState (blk_disk st) (blk_capacity st) (blk_dev_feat_sel st) (blk_drv_feat_sel st)
          (blk_drv_feat_lo st) (blk_drv_feat_hi st) (blk_queue_sel st) (blk_queue_num st)
          (blk_queue_ready st) (blk_desc_addr st) (blk_avail_addr st) (blk_used_addr st)
          (blk_last_avail st) (blk_used_idx st) (blk_irq_status st) (blk_status st)
          true (blk_dma st)
      else st
  | 0x064 =>
      (* InterruptACK: clear acknowledged bits *)
      let irq' := bv_and (blk_irq_status st) (bv_not v32) in
      mkVirtioBlkState (blk_disk st) (blk_capacity st) (blk_dev_feat_sel st) (blk_drv_feat_sel st)
        (blk_drv_feat_lo st) (blk_drv_feat_hi st) (blk_queue_sel st) (blk_queue_num st)
        (blk_queue_ready st) (blk_desc_addr st) (blk_avail_addr st) (blk_used_addr st)
        (blk_last_avail st) (blk_used_idx st) irq' (blk_status st)
        (blk_notified st) (blk_dma st)
  | 0x070 =>
      (* Status: writing 0 resets device registers (preserving disk image) *)
      if bool_decide (bv_unsigned v32 = 0) then
        init_virtio_blk (blk_disk st) (blk_capacity st)
      else
        mkVirtioBlkState (blk_disk st) (blk_capacity st) (blk_dev_feat_sel st) (blk_drv_feat_sel st)
          (blk_drv_feat_lo st) (blk_drv_feat_hi st) (blk_queue_sel st) (blk_queue_num st)
          (blk_queue_ready st) (blk_desc_addr st) (blk_avail_addr st) (blk_used_addr st)
          (blk_last_avail st) (blk_used_idx st) (blk_irq_status st) v32
          (blk_notified st) (blk_dma st)
  | 0x080 =>
      let desc' := bv_set_field (blk_desc_addr st) 0 v32 in
      mkVirtioBlkState (blk_disk st) (blk_capacity st) (blk_dev_feat_sel st) (blk_drv_feat_sel st)
        (blk_drv_feat_lo st) (blk_drv_feat_hi st) (blk_queue_sel st) (blk_queue_num st)
        (blk_queue_ready st) desc' (blk_avail_addr st) (blk_used_addr st)
        (blk_last_avail st) (blk_used_idx st) (blk_irq_status st) (blk_status st)
        (blk_notified st) (blk_dma st)
  | 0x084 =>
      let desc' := bv_set_field (blk_desc_addr st) 32 v32 in
      mkVirtioBlkState (blk_disk st) (blk_capacity st) (blk_dev_feat_sel st) (blk_drv_feat_sel st)
        (blk_drv_feat_lo st) (blk_drv_feat_hi st) (blk_queue_sel st) (blk_queue_num st)
        (blk_queue_ready st) desc' (blk_avail_addr st) (blk_used_addr st)
        (blk_last_avail st) (blk_used_idx st) (blk_irq_status st) (blk_status st)
        (blk_notified st) (blk_dma st)
  | 0x090 =>
      let avail' := bv_set_field (blk_avail_addr st) 0 v32 in
      mkVirtioBlkState (blk_disk st) (blk_capacity st) (blk_dev_feat_sel st) (blk_drv_feat_sel st)
        (blk_drv_feat_lo st) (blk_drv_feat_hi st) (blk_queue_sel st) (blk_queue_num st)
        (blk_queue_ready st) (blk_desc_addr st) avail' (blk_used_addr st)
        (blk_last_avail st) (blk_used_idx st) (blk_irq_status st) (blk_status st)
        (blk_notified st) (blk_dma st)
  | 0x094 =>
      let avail' := bv_set_field (blk_avail_addr st) 32 v32 in
      mkVirtioBlkState (blk_disk st) (blk_capacity st) (blk_dev_feat_sel st) (blk_drv_feat_sel st)
        (blk_drv_feat_lo st) (blk_drv_feat_hi st) (blk_queue_sel st) (blk_queue_num st)
        (blk_queue_ready st) (blk_desc_addr st) avail' (blk_used_addr st)
        (blk_last_avail st) (blk_used_idx st) (blk_irq_status st) (blk_status st)
        (blk_notified st) (blk_dma st)
  | 0x0A0 =>
      let used' := bv_set_field (blk_used_addr st) 0 v32 in
      mkVirtioBlkState (blk_disk st) (blk_capacity st) (blk_dev_feat_sel st) (blk_drv_feat_sel st)
        (blk_drv_feat_lo st) (blk_drv_feat_hi st) (blk_queue_sel st) (blk_queue_num st)
        (blk_queue_ready st) (blk_desc_addr st) (blk_avail_addr st) used'
        (blk_last_avail st) (blk_used_idx st) (blk_irq_status st) (blk_status st)
        (blk_notified st) (blk_dma st)
  | 0x0A4 =>
      let used' := bv_set_field (blk_used_addr st) 32 v32 in
      mkVirtioBlkState (blk_disk st) (blk_capacity st) (blk_dev_feat_sel st) (blk_drv_feat_sel st)
        (blk_drv_feat_lo st) (blk_drv_feat_hi st) (blk_queue_sel st) (blk_queue_num st)
        (blk_queue_ready st) (blk_desc_addr st) (blk_avail_addr st) used'
        (blk_last_avail st) (blk_used_idx st) (blk_irq_status st) (blk_status st)
        (blk_notified st) (blk_dma st)
  | _ => st
  end.

Inductive blk_bus_step (base size : Z) : BusSlaveRel VirtioBlkState :=
| Blk_Load a k st :
    let off := bv_unsigned a - base in
    bool_decide (0 <= off /\ off + 4 <= size /\ off `mod` 4 = 0) = true ->
    blk_bus_step base size (BusLoad a W4 k) st (BusOk (blk_read_reg st off)) st

| Blk_Store a d st :
    let off := bv_unsigned a - base in
    bool_decide (0 <= off /\ off + 4 <= size /\ off `mod` 4 = 0) = true ->
    blk_bus_step base size (BusStore a W4 d) st (BusOk (Z_to_bv 64 0))
      (blk_write_reg st off d)

| Blk_Fault req st :
    (match req with
     | BusLoad a w _ =>
         let off := bv_unsigned a - base in
         w <> W4 \/ bool_decide (0 <= off /\ off + 4 <= size /\ off `mod` 4 = 0) = false
     | BusStore a w _ =>
         let off := bv_unsigned a - base in
         w <> W4 \/ bool_decide (0 <= off /\ off + 4 <= size /\ off `mod` 4 = 0) = false
     | BusAMO _ _ _ _ => True
     end) ->
    blk_bus_step base size req st BusFault st.

(** ** Symmetric DMA Bus Master Relation ([blk_dma_step])

    Issues one [BusReq] per step to the bus synthesizer, symmetrically with harts. *)

Definition blk_qsize (st : VirtioBlkState) : Z :=
  let n := bv_unsigned (blk_queue_num st) in
  if Z.ltb 0 n then n else 1.

Inductive blk_dma_step : VirtioBlkState -> BusTxn -> VirtioBlkState -> Prop :=
| BlkDma_Start st rdata :
    blk_dma st = DmaIdle ->
    blk_queue_ready st = true ->
    blk_notified st = true ->
    let avail_idx_pa := bv_add_Z (blk_avail_addr st) 2 in
    let avail_idx := bv_unsigned (bv_extract 0 16 rdata) in
    let st' :=
      if Z.eqb avail_idx (blk_last_avail st `mod` 65536) then
        (* Ring drained; clear notified flag *)
        mkVirtioBlkState (blk_disk st) (blk_capacity st)
          (blk_dev_feat_sel st) (blk_drv_feat_sel st) (blk_drv_feat_lo st) (blk_drv_feat_hi st)
          (blk_queue_sel st) (blk_queue_num st) (blk_queue_ready st)
          (blk_desc_addr st) (blk_avail_addr st) (blk_used_addr st)
          (blk_last_avail st) (blk_used_idx st) (blk_irq_status st) (blk_status st)
          false DmaIdle
      else
        blk_with_dma st (DmaReadAvailEntry avail_idx)
    in
    blk_dma_step st (BusLoad avail_idx_pa W2 RData, BusOk rdata) st'

| BlkDma_ReadAvailEntry st avail_idx rdata :
    blk_dma st = DmaReadAvailEntry avail_idx ->
    let slot := blk_last_avail st `mod` blk_qsize st in
    let entry_pa := bv_add_Z (blk_avail_addr st) (4 + 2 * slot) in
    let head := bv_unsigned (bv_extract 0 16 rdata) in
    blk_dma_step st (BusLoad entry_pa W2 RData, BusOk rdata)
      (blk_with_dma st (DmaReadDesc0Addr head))

| BlkDma_ReadDesc0Addr st head rdata :
    blk_dma st = DmaReadDesc0Addr head ->
    let desc_pa := bv_add_Z (blk_desc_addr st) (16 * head) in
    blk_dma_step st (BusLoad desc_pa W8 RData, BusOk rdata)
      (blk_with_dma st (DmaReadDesc0Next head rdata))

| BlkDma_ReadDesc0Next st head hdr_pa rdata :
    blk_dma st = DmaReadDesc0Next head hdr_pa ->
    let next_pa := bv_add_Z (blk_desc_addr st) (16 * head + 14) in
    let desc1 := bv_unsigned (bv_extract 0 16 rdata) in
    blk_dma_step st (BusLoad next_pa W2 RData, BusOk rdata)
      (blk_with_dma st (DmaReadHdrType head hdr_pa desc1))

| BlkDma_ReadHdrType st head hdr_pa desc1 rdata :
    blk_dma st = DmaReadHdrType head hdr_pa desc1 ->
    let req_type := bv_unsigned (bv_extract 0 32 rdata) in
    blk_dma_step st (BusLoad hdr_pa W4 RData, BusOk rdata)
      (blk_with_dma st (DmaReadHdrSector head hdr_pa desc1 req_type))

| BlkDma_ReadHdrSector st head hdr_pa desc1 req_type rdata :
    blk_dma st = DmaReadHdrSector head hdr_pa desc1 req_type ->
    let sec_pa := bv_add_Z hdr_pa 8 in
    let sector := bv_unsigned rdata in
    blk_dma_step st (BusLoad sec_pa W8 RData, BusOk rdata)
      (blk_with_dma st (DmaReadDesc1Addr head desc1 req_type sector))

| BlkDma_ReadDesc1Addr st head desc1 req_type sector rdata :
    blk_dma st = DmaReadDesc1Addr head desc1 req_type sector ->
    let d1_pa := bv_add_Z (blk_desc_addr st) (16 * desc1) in
    blk_dma_step st (BusLoad d1_pa W8 RData, BusOk rdata)
      (blk_with_dma st (DmaReadDesc1Len head desc1 req_type sector rdata))

| BlkDma_ReadDesc1Len st head desc1 req_type sector buf_pa rdata :
    blk_dma st = DmaReadDesc1Len head desc1 req_type sector buf_pa ->
    let len_pa := bv_add_Z (blk_desc_addr st) (16 * desc1 + 8) in
    let buf_len := bv_unsigned (bv_extract 0 32 rdata) in
    blk_dma_step st (BusLoad len_pa W4 RData, BusOk rdata)
      (blk_with_dma st (DmaReadDesc1Next head desc1 req_type sector buf_pa buf_len))

| BlkDma_ReadDesc1Next st head desc1 req_type sector buf_pa buf_len rdata :
    blk_dma st = DmaReadDesc1Next head desc1 req_type sector buf_pa buf_len ->
    let next_pa := bv_add_Z (blk_desc_addr st) (16 * desc1 + 14) in
    let desc2 := bv_unsigned (bv_extract 0 16 rdata) in
    blk_dma_step st (BusLoad next_pa W2 RData, BusOk rdata)
      (blk_with_dma st (DmaReadDesc2Addr head desc2 req_type sector buf_pa buf_len))

| BlkDma_ReadDesc2Addr st head desc2 req_type sector buf_pa buf_len rdata :
    blk_dma st = DmaReadDesc2Addr head desc2 req_type sector buf_pa buf_len ->
    let d2_pa := bv_add_Z (blk_desc_addr st) (16 * desc2) in
    let disk_off := sector * 512 in
    let in_bounds := bool_decide (disk_off + buf_len <= blk_capacity st * 512) in
    let next_phase :=
      if negb (bool_decide (req_type = blk_req_type_in \/ req_type = blk_req_type_out)) then
        DmaWriteStatus head 1 rdata blk_status_unsup
      else if negb in_bounds then
        DmaWriteStatus head 1 rdata blk_status_ioerr
      else if Z.eqb buf_len 0 then
        DmaWriteStatus head 1 rdata blk_status_ok
      else
        DmaTransfer head req_type disk_off buf_pa buf_len buf_len rdata
    in
    blk_dma_step st (BusLoad d2_pa W8 RData, BusOk rdata)
      (blk_with_dma st next_phase)

| BlkDma_TransferReadByte st head disk_off buf_pa rem total status_pa rdummy :
    blk_dma st = DmaTransfer head blk_req_type_in disk_off buf_pa rem total status_pa ->
    rem > 0 ->
    let b := default (Z_to_bv 8 0) (blk_disk st !! disk_off) in
    let next_phase :=
      if Z.eqb (rem - 1) 0 then DmaWriteStatus head (total + 1) status_pa blk_status_ok
      else DmaTransfer head blk_req_type_in (disk_off + 1) (bv_add_Z buf_pa 1) (rem - 1) total status_pa
    in
    blk_dma_step st (BusStore buf_pa W1 (zext64 b), BusOk rdummy)
      (blk_with_dma st next_phase)

| BlkDma_TransferWriteByte st head disk_off buf_pa rem total status_pa rdata :
    blk_dma st = DmaTransfer head blk_req_type_out disk_off buf_pa rem total status_pa ->
    rem > 0 ->
    let b := bv_extract 0 8 rdata in
    let disk' := <[disk_off := b]> (blk_disk st) in
    let next_phase :=
      if Z.eqb (rem - 1) 0 then DmaWriteStatus head 1 status_pa blk_status_ok
      else DmaTransfer head blk_req_type_out (disk_off + 1) (bv_add_Z buf_pa 1) (rem - 1) total status_pa
    in
    let st' :=
      mkVirtioBlkState disk' (blk_capacity st)
        (blk_dev_feat_sel st) (blk_drv_feat_sel st) (blk_drv_feat_lo st) (blk_drv_feat_hi st)
        (blk_queue_sel st) (blk_queue_num st) (blk_queue_ready st)
        (blk_desc_addr st) (blk_avail_addr st) (blk_used_addr st)
        (blk_last_avail st) (blk_used_idx st) (blk_irq_status st) (blk_status st)
        (blk_notified st) next_phase
    in
    blk_dma_step st (BusLoad buf_pa W1 RData, BusOk rdata) st'

| BlkDma_WriteStatus st head written status_pa status rdummy :
    blk_dma st = DmaWriteStatus head written status_pa status ->
    blk_dma_step st (BusStore status_pa W1 (zext64 status), BusOk rdummy)
      (blk_with_dma st (DmaWriteUsedId head written))

| BlkDma_WriteUsedId st head written rdummy :
    blk_dma st = DmaWriteUsedId head written ->
    let slot := blk_used_idx st `mod` blk_qsize st in
    let id_pa := bv_add_Z (blk_used_addr st) (4 + 8 * slot) in
    blk_dma_step st (BusStore id_pa W4 (Z_to_bv 64 head), BusOk rdummy)
      (blk_with_dma st (DmaWriteUsedLen head written))

| BlkDma_WriteUsedLen st head written rdummy :
    blk_dma st = DmaWriteUsedLen head written ->
    let slot := blk_used_idx st `mod` blk_qsize st in
    let len_pa := bv_add_Z (blk_used_addr st) (4 + 8 * slot + 4) in
    blk_dma_step st (BusStore len_pa W4 (Z_to_bv 64 written), BusOk rdummy)
      (blk_with_dma st DmaWriteUsedIdx)

| BlkDma_WriteUsedIdx st rdummy :
    blk_dma st = DmaWriteUsedIdx ->
    let idx_pa := bv_add_Z (blk_used_addr st) 2 in
    let used' := (blk_used_idx st + 1) `mod` 65536 in
    let avail' := (blk_last_avail st + 1) `mod` 65536 in
    let irq' := bv_or (blk_irq_status st) (Z_to_bv 32 1) in
    let st' :=
      mkVirtioBlkState (blk_disk st) (blk_capacity st)
        (blk_dev_feat_sel st) (blk_drv_feat_sel st) (blk_drv_feat_lo st) (blk_drv_feat_hi st)
        (blk_queue_sel st) (blk_queue_num st) (blk_queue_ready st)
        (blk_desc_addr st) (blk_avail_addr st) (blk_used_addr st)
        avail' used' irq' (blk_status st) (blk_notified st) DmaIdle
    in
    blk_dma_step st (BusStore idx_pa W2 (Z_to_bv 64 used'), BusOk rdummy) st'.
