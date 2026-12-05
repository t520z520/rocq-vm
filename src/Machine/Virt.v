From Stdlib Require Import ZArith List Bool.
From stdpp Require Import base numbers bitvector.definitions gmap sets.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT PLIC UART VirtioBlk SailInterruptGenerator.
From RocqVM.ISA Require Import FloatOps PMP CSR Sv39 Hart.

Import ListNotations.
Open Scope Z_scope.

(** * QEMU [virt]-Style Whole-Machine Bus Synthesizer

    - **Single-Source Board Configuration ([VirtBoardConfig])**: Derives both
      the bus router's address map and every hart's [PlatformConfig] (PMA table)
      from one configuration record so they can never drift out of sync.
    - **Per-Instance DTB**: Each machine instance loads its own Device Tree Blob
      into Boot ROM ([rom_base]) and passes [a0 = hartid], [a1 = dtb_addr].
    - **Strict Cartesian-Product [SysState]**: Orthogonal component states.
    - **Symmetric Bus Masters**: Harts and [virtio-blk] DMA share the same bus.
    - **Combinational Interrupt Wiring & [LR/SC] Bus Write Snooping**. *)

(** ** Board Configuration (Single Source of Truth) *)

Record VirtBoardConfig : Type := BuildVirtBoardConfig {
  vb_num_harts  : nat;
  vb_rom_base   : Z;
  vb_rom_size   : Z;
  vb_dtb_addr   : Z;      (* Typically vb_rom_base *)
  vb_clint_base : Z;
  vb_clint_size : Z;
  vb_clint_profile : ClintProfile;
  vb_plic_base  : Z;
  vb_plic_size  : Z;
  vb_uart_base  : Z;
  vb_uart_size  : Z;
  vb_uart_irq   : nat;    (* PLIC source ID for UART0: 10 on QEMU virt *)
  vb_blk_base   : Z;
  vb_blk_size   : Z;
  vb_blk_irq    : nat;    (* PLIC source ID for virtio-blk: 1 on QEMU virt *)
  vb_ram_base   : Z;
  vb_ram_size   : Z;
  vb_rsrv_exp   : N;      (* 3 => 8-byte reservation granule *)
  vb_sail_profile : bool;
}.

Definition mkVirtBoardConfig num_harts rom_base rom_size dtb_addr
    clint_base clint_size clint_profile plic_base plic_size
    uart_base uart_size uart_irq blk_base blk_size blk_irq ram_base ram_size rsrv_exp :=
  BuildVirtBoardConfig num_harts rom_base rom_size dtb_addr
    clint_base clint_size clint_profile plic_base plic_size
    uart_base uart_size uart_irq blk_base blk_size blk_irq ram_base ram_size rsrv_exp false.

Local Definition virt_config_with_clint
    (num_harts : nat) (ram_size clint_size : Z) (profile : ClintProfile) : VirtBoardConfig :=
  mkVirtBoardConfig
    num_harts
    0x00001000 0x0000F000 0x00001000 (* Boot ROM / DTB: 60 KiB at 0x1000 *)
    0x02000000 clint_size profile
    0x0C000000 0x04000000            (* PLIC: 64 MiB *)
    0x10000000 0x00000100 10%nat     (* UART0: 256 B, PLIC IRQ 10 *)
    0x10001000 0x00001000 1%nat      (* virtio-blk: 4 KiB, PLIC IRQ 1 *)
    0x80000000 ram_size              (* Main RAM *)
    3%N.

(** Concrete QEMU [virt] instance configuration.
    Keep the peripheral ranges and UART interrupt source in sync with [tests/virt.dts]. *)
Definition qemu_virt_config (num_harts : nat) (ram_size : Z) : VirtBoardConfig :=
  virt_config_with_clint num_harts ram_size 0x10000 ClintQemuVirt.

(** One-hart Virt configuration with the Sail CLINT aperture and access rules. *)
Definition sail_clint_virt_config (ram_size : Z) : VirtBoardConfig :=
  virt_config_with_clint 1 ram_size 0xC0000 ClintSailHartZero.

(** Single-hart Sail board with the configured SIG instead of a PLIC.
    The UART and virtio MMIO regions are disabled in this profile. *)
Definition sail_rva20s64_board_config (ram_size : Z) : VirtBoardConfig :=
  BuildVirtBoardConfig
    1 0x1000 0x1000 0x1000
    0x02000000 0xC0000 ClintSailHartZero
    0 0 0 0 0%nat 0 0 0%nat
    0x80000000 ram_size 3%N true.

Definition sail_sig_irq_input (clint : ClintState) (sig : SailSigState) : IrqLines :=
  mkIrqLinesWithSSIP
    (clint_get_msip clint 0%nat || sail_sig_msip sig)
    (clint_get_mtip clint 0%nat)
    (sail_sig_meip sig) (sail_sig_seip sig) (sail_sig_ssip sig).

(** Derive each hart's [PlatformConfig] (PMA regions) directly from [VirtBoardConfig]. *)
Definition board_to_platform_cfg (bcfg : VirtBoardConfig) (hid : nat) : PlatformConfig :=
  BuildPlatformConfig
    ((if vb_sail_profile bcfg then
        [mkPMARegion (Z_to_bv 64 sail_sig_base) sail_sig_size pma_mmio_attrs]
      else []) ++
    [ mkPMARegion (Z_to_bv 64 (vb_rom_base bcfg))   (vb_rom_size bcfg)   pma_rom_attrs
    ; mkPMARegion (Z_to_bv 64 (vb_clint_base bcfg)) (vb_clint_size bcfg) pma_mmio_attrs
    ; mkPMARegion (Z_to_bv 64 (vb_plic_base bcfg))  (vb_plic_size bcfg)  pma_mmio_attrs
    ; mkPMARegion (Z_to_bv 64 (vb_uart_base bcfg))  (vb_uart_size bcfg)  pma_mmio_attrs
    ; mkPMARegion (Z_to_bv 64 (vb_blk_base bcfg))   (vb_blk_size bcfg)   pma_mmio_attrs
    ; mkPMARegion (Z_to_bv 64 (vb_ram_base bcfg))   (vb_ram_size bcfg)   pma_ram_attrs
    ])
    (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 (Z.of_nat hid))
    (vb_rsrv_exp bcfg) false (negb (vb_sail_profile bcfg)) (vb_sail_profile bcfg).

(** ** Whole-Machine Cartesian-Product State *)

Record SysState : Type := BuildSysState {
  sys_harts : gmap nat HartState;
  sys_rom   : RomState;
  sys_ram   : RamState;
  sys_clint : ClintState;
  sys_plic  : PlicState;
  sys_uart  : UartState;
  sys_blk   : VirtioBlkState;
  sys_sig   : SailSigState;
}.

Definition mkSysState harts rom ram clint plic uart blk :=
  BuildSysState harts rom ram clint plic uart blk init_sail_sig_state.

(** ** Initial State Construction (with Per-Instance DTB) *)

(** Standard RV64IMAFDCBSU MISA value: MXL=2 (64-bit) + I,M,A,F,D,C,B,S,U. *)
Definition rva20s64_misa : word64 :=
  Z_to_bv 64 0x800000000014112F.

Definition init_csr_state : CsrState :=
  mkCsrState
    rva20s64_misa
    (mstatus_sync_sd mstatus_hardwired_uxl_sxl)
    (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
    (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
    (Z_to_bv 32 0) (Z_to_bv 32 0) (Z_to_bv 64 0)
    (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
    (Z_to_bv 64 0) (Z_to_bv 32 0) (Z_to_bv 64 0) (Z_to_bv 64 (-1)) (Z_to_bv 32 0)
    (Z_to_bv 64 0) (Z_to_bv 64 0)
    init_pmp_state.

(** Initialize hart [hid] at [entry_pc] with RISC-V boot convention:
    [x10 (a0) = hartid], [x11 (a1) = dtb_addr], [priv = PrivM]. *)
Definition init_hart_state (entry_pc dtb_addr : word64) (hid : nat) : HartState :=
  let xregs (r : reg_id) : word64 :=
    if bool_decide (bv_unsigned r = 10) then Z_to_bv 64 (Z.of_nat hid)
    else if bool_decide (bv_unsigned r = 11) then dtb_addr
    else Z_to_bv 64 0
  in
  mkHartState
    PrivM entry_pc xregs (fun _ => Z_to_bv 64 0) init_csr_state
    None false [] ∅ ∅.

Fixpoint init_harts_map (n : nat) (entry_pc dtb_addr : word64) : gmap nat HartState :=
  match n with
  | O => ∅
  | S n' => <[n' := init_hart_state entry_pc dtb_addr n']> (init_harts_map n' entry_pc dtb_addr)
  end.

Definition init_sys_state
    (bcfg : VirtBoardConfig) (entry_pc : word64)
    (dtb_bytes : list byte) (ram_init : RamState)
    (disk_init : gmap Z byte) (disk_sectors : Z) : SysState :=
  let rom := load_bytes_at (Z_to_bv 64 (vb_dtb_addr bcfg)) dtb_bytes empty_rom in
  mkSysState
    (init_harts_map (vb_num_harts bcfg) entry_pc (Z_to_bv 64 (vb_dtb_addr bcfg)))
    rom ram_init init_clint_state init_plic_state init_uart_state
    (init_virtio_blk disk_init disk_sectors).

(** ** Combinational Interrupt Wiring *)

Definition device_irq_mask (bcfg : VirtBoardConfig) (sys : SysState) : word32 :=
  let m0 := Z_to_bv 32 0 in
  let m1 := bv_set_bit m0 (N.of_nat (vb_uart_irq bcfg)) (uart_irq_out (sys_uart sys)) in
  bv_set_bit m1 (N.of_nat (vb_blk_irq bcfg)) (blk_irq_out (sys_blk sys)).

Definition effective_plic (bcfg : VirtBoardConfig) (sys : SysState) : PlicState :=
  plic_latch_sources (sys_plic sys) (device_irq_mask bcfg sys).

Definition derive_irqs (bcfg : VirtBoardConfig) (sys : SysState) (hid : nat) : IrqLines :=
  if vb_sail_profile bcfg then sail_sig_irq_input (sys_clint sys) (sys_sig sys)
  else
  let plic := effective_plic bcfg sys in
  mkIrqLines
    (clint_get_msip (sys_clint sys) hid)
    (clint_get_mtip (sys_clint sys) hid)
    (plic_irq_out plic (2 * hid)%nat)
    (plic_irq_out plic (2 * hid + 1)%nat).

(** ** Bus Write Snooping for [LR/SC] Reservation Invalidation *)

Definition rsrv_overlaps (rsrv_exp : N) (rsrv_pa write_pa : paddr) (write_len : Z) : bool :=
  let gran := 2 ^ (Z.of_N rsrv_exp) in
  let r_lo := Z.land (bv_unsigned rsrv_pa) (Z.lnot (gran - 1)) in
  let r_hi := r_lo + gran in
  let w_lo := bv_unsigned write_pa in
  let w_hi := w_lo + write_len in
  bool_decide (w_lo < r_hi /\ r_lo < w_hi).

Inductive BusMaster : Type :=
| MasterHart (hid : nat)
| MasterVirtioBlk.

Definition snoop_hart_reservation
    (bcfg : VirtBoardConfig) (master : BusMaster) (req : BusReq)
    (hid : nat) (h : HartState) : HartState :=
  match bus_req_write_range req with
  | None => h
  | Some (wpa, wlen) =>
      (* Per config/rocq-hart.json: invalidate_on_same_hart_store = false for normal stores *)
      let skip_same_hart :=
        match master, req with
        | MasterHart mhid, BusStore _ _ _ => Nat.eqb mhid hid
        | _, _ => false
        end
      in
      if skip_same_hart then h
      else
        match hart_reservation h with
        | None => h
        | Some rpa =>
            if rsrv_overlaps (vb_rsrv_exp bcfg) rpa wpa wlen then
              set_reservation h None
            else h
        end
  end.

Definition snoop_all_harts
    (bcfg : VirtBoardConfig) (master : BusMaster) (req : BusReq)
    (harts : gmap nat HartState) : gmap nat HartState :=
  map_imap (fun hid h => Some (snoop_hart_reservation bcfg master req hid h)) harts.

(** ** Unified Address Router *)

Definition req_in_range (base size : Z) (req : BusReq) : bool :=
  match req with
  | BusLoad a w _  => range_contains base size a w
  | BusStore a w _ => range_contains base size a w
  | BusAMO a w _ _ => range_contains base size a w
  end.

(** Route a single bus request to the addressed slave (and snoop reservations on RAM writes). *)
Definition req_in_sail_sig_range (bcfg : VirtBoardConfig) (req : BusReq) : bool :=
  vb_sail_profile bcfg && req_in_range sail_sig_base sail_sig_size req.

Inductive bus_route_step (bcfg : VirtBoardConfig) (master : BusMaster)
  : BusReq -> SysState -> BusResp -> SysState -> Prop :=
| Route_ROM req sys resp rom' :
    req_in_range (vb_rom_base bcfg) (vb_rom_size bcfg) req = true ->
    rom_bus_step (vb_rom_base bcfg) (vb_rom_size bcfg) req (sys_rom sys) resp rom' ->
    bus_route_step bcfg master req sys resp
      (BuildSysState (sys_harts sys) rom' (sys_ram sys) (sys_clint sys)
         (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys))

| Route_CLINT req sys resp clint' :
    req_in_range (vb_clint_base bcfg) (vb_clint_size bcfg) req = true ->
    clint_profile_step (vb_clint_profile bcfg) (vb_clint_base bcfg) (vb_clint_size bcfg)
      (vb_num_harts bcfg) req (sys_clint sys) resp clint' ->
    bus_route_step bcfg master req sys resp
      (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) clint'
         (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys))

| Route_PLIC req sys resp plic' :
    req_in_range (vb_plic_base bcfg) (vb_plic_size bcfg) req = true ->
    plic_bus_step (vb_plic_base bcfg) (vb_plic_size bcfg)
      req (effective_plic bcfg sys) resp plic' ->
    bus_route_step bcfg master req sys resp
      (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys)
         plic' (sys_uart sys) (sys_blk sys) (sys_sig sys))

| Route_UART req sys resp uart' :
    req_in_range (vb_uart_base bcfg) (vb_uart_size bcfg) req = true ->
    uart_bus_step (vb_uart_base bcfg) (vb_uart_size bcfg) req (sys_uart sys) resp uart' ->
    bus_route_step bcfg master req sys resp
      (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys)
         (sys_plic sys) uart' (sys_blk sys) (sys_sig sys))

| Route_VirtioBlk req sys resp blk' :
    req_in_range (vb_blk_base bcfg) (vb_blk_size bcfg) req = true ->
    blk_bus_step (vb_blk_base bcfg) (vb_blk_size bcfg) req (sys_blk sys) resp blk' ->
    bus_route_step bcfg master req sys resp
      (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys)
         (sys_plic sys) (sys_uart sys) blk' (sys_sig sys))

| Route_RAM req sys resp ram' :
    req_in_range (vb_ram_base bcfg) (vb_ram_size bcfg) req = true ->
    ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg) req (sys_ram sys) resp ram' ->
    let harts' :=
      match resp with
      | BusOk _  => snoop_all_harts bcfg master req (sys_harts sys)
      | BusFault => sys_harts sys
      end
    in
    bus_route_step bcfg master req sys resp
      (BuildSysState harts' (sys_rom sys) ram' (sys_clint sys)
         (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys))

| Route_SailSig req sys resp sig' :
    req_in_sail_sig_range bcfg req = true ->
    sail_sig_bus_step req (sys_sig sys) resp sig' ->
    bus_route_step bcfg master req sys resp
      (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys)
         (sys_plic sys) (sys_uart sys) (sys_blk sys) sig')

| Route_Unmapped req sys :
    req_in_sail_sig_range bcfg req = false ->
    req_in_range (vb_rom_base bcfg) (vb_rom_size bcfg) req = false ->
    req_in_range (vb_clint_base bcfg) (vb_clint_size bcfg) req = false ->
    req_in_range (vb_plic_base bcfg) (vb_plic_size bcfg) req = false ->
    req_in_range (vb_uart_base bcfg) (vb_uart_size bcfg) req = false ->
    req_in_range (vb_blk_base bcfg) (vb_blk_size bcfg) req = false ->
    req_in_range (vb_ram_base bcfg) (vb_ram_size bcfg) req = false ->
    bus_route_step bcfg master req sys BusFault sys.

(** ** Top-Level Whole-Machine Small-Step Relation ([sys_step]) *)

Inductive SysEvent : Type :=
| EvSilent
| EvUartTx (b : byte)
| EvUartRx (b : byte).

Section VirtMachine.
  Context `{FloatOps}.

  Definition board_hart_step (bcfg : VirtBoardConfig) (hid : nat)
      (sys : SysState) :=
    let cfg := board_to_platform_cfg bcfg hid in
    let lines := derive_irqs bcfg sys hid in
    let time := clint_mtime (sys_clint sys) in
    if vb_sail_profile bcfg then hart_step_direct cfg lines time
    else hart_step cfg lines time.

  Inductive sys_step (bcfg : VirtBoardConfig) : SysState -> SysEvent -> SysState -> Prop :=
  | Sys_HartInternal sys hid h h' :
      sys_harts sys !! hid = Some h ->
      board_hart_step bcfg hid sys h HInternal h' ->
      sys_step bcfg sys EvSilent
        (BuildSysState (<[hid := h']> (sys_harts sys))
           (sys_rom sys) (sys_ram sys) (sys_clint sys)
           (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys))

  | Sys_HartBus sys hid h h' txns sys1 :
      sys_harts sys !! hid = Some h ->
      board_hart_step bcfg hid sys h (HBus txns) h' ->
      bus_txns_step (bus_route_step bcfg (MasterHart hid)) txns sys sys1 ->
      (* Preserve any reservation snooping performed on other harts in [sys1],
         while updating hart [hid] to [h']. *)
      sys_step bcfg sys EvSilent
        (BuildSysState (<[hid := h']> (sys_harts sys1))
           (sys_rom sys1) (sys_ram sys1) (sys_clint sys1)
           (sys_plic sys1) (sys_uart sys1) (sys_blk sys1) (sys_sig sys1))

  | Sys_DmaBus sys req resp blk' sys1 :
      vb_sail_profile bcfg = false ->
      (* virtio-blk acts as a symmetric bus master issuing DMA transactions *)
      blk_dma_step (sys_blk sys) (req, resp) blk' ->
      bus_route_step bcfg MasterVirtioBlk req sys resp sys1 ->
      sys_step bcfg sys EvSilent
        (BuildSysState (sys_harts sys1) (sys_rom sys1) (sys_ram sys1)
           (sys_clint sys1) (sys_plic sys1) (sys_uart sys1) blk' (sys_sig sys1))

  | Sys_UartTx sys b uart' :
      vb_sail_profile bcfg = false ->
      uart_env_tx (sys_uart sys) b uart' ->
      sys_step bcfg sys (EvUartTx b)
        (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
           (sys_clint sys) (sys_plic sys) uart' (sys_blk sys) (sys_sig sys))

  | Sys_UartRx sys b uart' :
      vb_sail_profile bcfg = false ->
      uart_env_rx (sys_uart sys) b uart' ->
      sys_step bcfg sys (EvUartRx b)
        (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
           (sys_clint sys) (sys_plic sys) uart' (sys_blk sys) (sys_sig sys))

  | Sys_ClintTick sys :
      sys_step bcfg sys EvSilent
        (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
           (clint_tick (sys_clint sys)) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)).

End VirtMachine.
