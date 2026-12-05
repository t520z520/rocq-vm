From Stdlib Require Import ZArith List Bool.
From stdpp Require Import base numbers bitvector.definitions fin.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import PMP.

Import ListNotations.
Open Scope Z_scope.

(** * M/S/U Control and Status Registers (CSRs), Views, and Trap Transitions

    Aligned with [config/rocq-hart.json] (Privileged ISA 1.12, RVA20S64):
    - Single Source of Truth: [sstatus], [sie], [sip], [frm], [fflags] are
      derived by masking [mstatus], [mie], [mip], and [fcsr].
    - External interrupt lines ([IrqLines]) are merged dynamically into [mip]/[sip]. *)

Record CsrState : Type := mkCsrState {
  csr_misa          : word64;
  csr_mstatus       : word64;
  csr_medeleg       : word64;
  csr_mideleg       : word64;
  csr_mie           : word64;
  csr_mip_sw        : word64;  (* Software-writable pending bits: SSIP, STIP, SEIP_sw *)
  csr_mtvec         : word64;
  csr_mscratch      : word64;
  csr_mepc          : word64;
  csr_mcause        : word64;
  csr_mtval         : word64;
  csr_mcounteren    : word32;
  csr_mcountinhibit : word32;
  csr_menvcfg       : word64;
  csr_stvec         : word64;
  csr_sscratch      : word64;
  csr_sepc          : word64;
  csr_scause        : word64;
  csr_stval         : word64;
  csr_satp          : word64;
  csr_scounteren    : word32;
  csr_senvcfg       : word64;
  csr_stimecmp      : word64;  (* Sstc: Supervisor timer compare *)
  csr_fcsr          : word32;
  csr_mcycle        : word64;
  csr_minstret      : word64;
  csr_pmp           : PmpState;
}.

(** ** MSTATUS / SSTATUS Bit Positions & Masks *)

Definition mstatus_SIE_bit  : N := 1%N.
Definition mstatus_MIE_bit  : N := 3%N.
Definition mstatus_SPIE_bit : N := 5%N.
Definition mstatus_MPIE_bit : N := 7%N.
Definition mstatus_SPP_bit  : N := 8%N.
Definition mstatus_MPP_lo   : N := 11%N.
Definition mstatus_FS_lo    : N := 13%N.
Definition mstatus_MPRV_bit : N := 17%N.
Definition mstatus_SUM_bit  : N := 18%N.
Definition mstatus_MXR_bit  : N := 19%N.
Definition mstatus_TVM_bit  : N := 20%N.
Definition mstatus_TW_bit   : N := 21%N.
Definition mstatus_TSR_bit  : N := 22%N.
Definition mstatus_SD_bit   : N := 63%N.

(** Recompute mstatus.SD = (FS == Dirty [11]) (VS/XS are always Off in RVA20S64). *)
Definition mstatus_sync_sd (ms : word64) : word64 :=
  let fs := bv_unsigned (bv_extract 13 2 ms) in
  bv_set_bit ms mstatus_SD_bit (bool_decide (fs = 3)).

(** Writable mask for mstatus in RV64 (UXL=2, SXL=2 hardwired at bits [35:32]). *)
Definition mstatus_writable_mask : word64 :=
  Z_to_bv 64 0x00000000007E79AA. (* SIE, MIE, SPIE, MPIE, SPP, MPP, FS, MPRV, SUM, MXR, TVM, TW, TSR *)

Definition mstatus_hardwired_uxl_sxl : word64 :=
  Z_to_bv 64 0x0000000A00000000. (* UXL=2 (bits 33:32), SXL=2 (bits 35:34) *)

Definition legalize_mstatus (old_v new_v : word64) : word64 :=
  let merged := bv_masked_write old_v new_v mstatus_writable_mask in
  (* Legalize MPP: 0b10 is reserved -> keep old MPP or lowest priv (IllegalPriv_Lowest) *)
  let mpp_raw := bv_unsigned (bv_extract 11 2 merged) in
  let fixed_mpp :=
    if bool_decide (mpp_raw = 2) then bv_set_field merged 11 (Z_to_bv 2 0)
    else merged
  in
  let with_xl := bv_or (bv_and fixed_mpp (bv_not (Z_to_bv 64 0x0000000F00000000)))
                       mstatus_hardwired_uxl_sxl in
  mstatus_sync_sd with_xl.

Definition sstatus_read_mask : word64 :=
  Z_to_bv 64 0x80000003000DE122. (* SD, UXL, MXR, SUM, XS, FS, SPP, SPIE, SIE *)

Definition sstatus_write_mask : word64 :=
  Z_to_bv 64 0x00000000000C6122. (* MXR, SUM, FS, SPP, SPIE, SIE *)

Definition get_sstatus (cs : CsrState) : word64 :=
  bv_and (mstatus_sync_sd (csr_mstatus cs)) sstatus_read_mask.

Definition mstatus_fs (cs : CsrState) : Z :=
  bv_unsigned (bv_extract 13 2 (csr_mstatus cs)).

Definition fp_enabled (cs : CsrState) : bool :=
  negb (bool_decide (mstatus_fs cs = 0)).

Definition dirty_fs (cs : CsrState) : CsrState :=
  let ms' := mstatus_sync_sd (bv_set_field (csr_mstatus cs) 13 (Z_to_bv 2 3)) in
  mkCsrState
    (csr_misa cs) ms' (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
    (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
    (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
    (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
    (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs)
    (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs).

(** Update fflags with [Fflags_Dirty_Precise]: only dirty mstatus.FS if fflags
    actually changes value (or when an FPR is written, handled by caller). *)
Definition accrue_fflags (cs : CsrState) (fl : bv 5) : CsrState :=
  let old_fcsr := csr_fcsr cs in
  let old_fl := bv_extract 0 5 old_fcsr in
  let new_fl := bv_or old_fl fl in
  let new_fcsr := bv_set_field old_fcsr 0 new_fl in
  let cs1 :=
    mkCsrState
      (csr_misa cs) (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
      (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
      (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
      (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
      (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) new_fcsr
      (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs)
  in
  if bool_decide (new_fl <> old_fl) then dirty_fs cs1 else cs1.

(** ** Effective MIP / SIP / SIE Views *)

Definition medeleg_mask : word64 := Z_to_bv 64 0x000000000000B3FF.
Definition mideleg_mask : word64 := Z_to_bv 64 0x0000000000002222.
Definition mie_mask     : word64 := Z_to_bv 64 0x0000000000000AAA. (* MEIE, SEIE, MTIE, STIE, MSIE, SSIE *)
Definition mip_sw_mask  : word64 := Z_to_bv 64 0x0000000000000222. (* SEIP_sw, STIP, SSIP *)
Definition sip_sw_mask  : word64 := Z_to_bv 64 0x0000000000000002. (* Only SSIP writable via sip *)

Definition sstc_enabled (cs : CsrState) : bool :=
  bv_bit (csr_menvcfg cs) 63. (* menvcfg.STCE *)

Definition stimecmp_accessible (cs : CsrState) (priv : PrivilegeMode) : bool :=
  match priv with
  | PrivM => true
  | PrivS => sstc_enabled cs && bv_bit (csr_mcounteren cs) 1 (* mcounteren.TM *)
  | PrivU => false
  end.

Definition get_mip (cs : CsrState) (irqs : IrqLines) (mtime : word64) : word64 :=
  let m0 := bv_and (csr_mip_sw cs) mip_sw_mask in
  let m1 := bv_set_bit m0 3 (irq_msip irqs) in
  let m2 := bv_set_bit m1 7 (irq_mtip irqs) in
  let m3 := bv_set_bit m2 11 (irq_meip irqs) in
  let seip := bv_bit m0 9 || irq_seip irqs in
  let m4 := bv_set_bit m3 9 seip in
  let m5 := if irq_ssip irqs then bv_set_bit m4 1 true else m4 in
  if sstc_enabled cs then
    let stip := bool_decide (bv_unsigned (csr_stimecmp cs) <= bv_unsigned mtime) in
    bv_set_bit m5 5 stip
  else m5.

Definition get_sie (cs : CsrState) : word64 :=
  bv_and (csr_mie cs) (csr_mideleg cs).

Definition get_sip (cs : CsrState) (irqs : IrqLines) (mtime : word64) : word64 :=
  bv_and (get_mip cs irqs mtime) (csr_mideleg cs).

(** ** WARL Legalizers (Aligned with [config/rocq-hart.json]) *)

Definition legalize_xtvec (old_v new_v : word64) : word64 :=
  let mode := bv_unsigned (bv_extract 0 2 new_v) in
  let aligned_base := bv_and new_v (bv_not (Z_to_bv 64 3)) in
  if bool_decide (mode = 0 \/ mode = 1) then
    bv_or aligned_base (Z_to_bv 64 mode)
  else
    (* Xtvec_Ignore: keep old mode *)
    bv_or aligned_base (bv_and old_v (Z_to_bv 64 3)).

Definition legalize_satp (old_v new_v : word64) : word64 :=
  let mode := bv_unsigned (bv_extract 60 4 new_v) in
  if bool_decide (mode = 0 \/ mode = 8) then new_v else old_v.

(** Cause legalization for the configured RV64 S64 machine. Sail accepts
    every S exception/interrupt cause whose code is <= 31 before applying the
    common checks. For other causes this platform supports the standard
    exceptions 0 to 9, 11 to 13, and 15, and interrupts 1, 3, 5, 7, 9, 11. The
    generated Sail profile disables H, Sscofpmf, Ssdbltrp, Zicfilp, and
    Zicfiss and uses Privileged ISA 1.12. Reserved and unsupported causes,
    including hardware error (19), are therefore ignored. *)
Definition legalize_cause_rva20s64 (old_v new_v : word64) (is_scause : bool) : word64 :=
  let cause := bv_unsigned (bv_extract 0 63 new_v) in
  let code := bv_unsigned (bv_extract 0 6 new_v) in
  let high := bv_unsigned (bv_extract 6 57 new_v) in
  let supported :=
    if bv_bit new_v 63 then
      bool_decide (code = 1 \/ code = 3 \/ code = 5 \/ code = 7 \/ code = 9 \/ code = 11)
    else
      bool_decide ((0 <= code <= 9) \/ code = 11 \/ (12 <= code <= 13) \/
        code = 15)
  in
  if is_scause && (cause <=? 31) then new_v
  else if (high =? 0) && supported then new_v else old_v.

Definition legalize_epc (v : word64) : word64 :=
  (* IALIGN = 16 (RVC enabled): bit 0 is hardwired 0 *)
  bv_and v (bv_not (Z_to_bv 64 1)).

(** ** PMP CSR Packing (RV64: pmpcfg0 covers entries 0..7, pmpcfg2 covers 8..15) *)

Definition pack_pmpcfg_8 (pmp : PmpState) (base : nat) : word64 :=
  let get_b (k : nat) : Z :=
    match lt_dec (base + k) 16 with
    | left Hlt => bv_unsigned (pmp_cfg pmp (Fin.of_nat_lt Hlt))
    | right _ => 0
    end
  in
  Z_to_bv 64
    (Z.lor (get_b 0%nat)
    (Z.lor (Z.shiftl (get_b 1%nat) 8)
    (Z.lor (Z.shiftl (get_b 2%nat) 16)
    (Z.lor (Z.shiftl (get_b 3%nat) 24)
    (Z.lor (Z.shiftl (get_b 4%nat) 32)
    (Z.lor (Z.shiftl (get_b 5%nat) 40)
    (Z.lor (Z.shiftl (get_b 6%nat) 48)
           (Z.shiftl (get_b 7%nat) 56)))))))).

Definition write_pmpcfg_8 (pmp : PmpState) (base : nat) (v : word64) : PmpState :=
  let new_cfg (idx : Fin.t 16) : bv 8 :=
    let n := proj1_sig (Fin.to_nat idx) in
    if (Nat.leb base n && Nat.ltb n (base + 8))%bool then
      let k := (n - base)%nat in
      let byte_v := bv_extract (N.of_nat (k * 8)) 8 v in
      legalize_pmpcfg_byte (pmp_cfg pmp idx) byte_v
    else pmp_cfg pmp idx
  in
  mkPmpState new_cfg (pmp_addr pmp).

Definition write_pmpaddr_idx (pmp : PmpState) (n : nat) (v : word64) : PmpState :=
  match lt_dec n 16 with
  | left Hlt =>
      let target := Fin.of_nat_lt Hlt in
      if pmpaddr_locked pmp target then pmp
      else
        let v' := legalize_pmpaddr v in
        mkPmpState (pmp_cfg pmp)
          (fun idx => if bool_decide (idx = target) then v' else pmp_addr pmp idx)
  | right _ => pmp
  end.

(** ** CSR Privilege & Access Legality *)

Definition csr_min_priv (addr : csr_addr) : PrivilegeMode :=
  match bv_unsigned (bv_extract 8 2 addr) with
  | 0 => PrivU
  | 1 => PrivS
  | _ => PrivM
  end.

Definition csr_is_readonly (addr : csr_addr) : bool :=
  bool_decide (bv_unsigned (bv_extract 10 2 addr) = 3).

Definition counter_accessible (cs : CsrState) (priv : PrivilegeMode) (bit : N) : bool :=
  match priv with
  | PrivM => true
  | PrivS => bv_bit (csr_mcounteren cs) bit
  | PrivU => bv_bit (csr_mcounteren cs) bit && bv_bit (csr_scounteren cs) bit
  end.

(** Read a CSR (returns [None] on illegal CSR or insufficient privilege). *)
Definition csr_read
    (cfg : PlatformConfig) (cs : CsrState) (priv : PrivilegeMode)
    (irqs : IrqLines) (mtime : word64) (addr : csr_addr) : option word64 :=
  if negb (priv_le (csr_min_priv addr) priv) then None
  else
    match bv_unsigned addr with
    (* User-level FP CSRs *)
    | 0x001 => if fp_enabled cs then Some (zext64 (bv_extract 0 5 (csr_fcsr cs))) else None
    | 0x002 => if fp_enabled cs then Some (zext64 (bv_extract 5 3 (csr_fcsr cs))) else None
    | 0x003 => if fp_enabled cs then Some (zext64 (bv_extract 0 8 (csr_fcsr cs))) else None
    (* Zicntr unprivileged counters *)
    | 0xC00 => if counter_accessible cs priv 0 then Some (csr_mcycle cs) else None
    | 0xC01 => if counter_accessible cs priv 1 then Some mtime else None
    | 0xC02 => if counter_accessible cs priv 2 then Some (csr_minstret cs) else None
    (* Supervisor CSRs *)
    | 0x100 => Some (get_sstatus cs)
    | 0x104 => Some (get_sie cs)
    | 0x105 => Some (csr_stvec cs)
    | 0x106 => Some (zext64 (csr_scounteren cs))
    | 0x10A => Some (csr_senvcfg cs)
    | 0x140 => Some (csr_sscratch cs)
    | 0x141 => Some (csr_sepc cs)
    | 0x142 => Some (csr_scause cs)
    | 0x143 => Some (csr_stval cs)
    | 0x144 => Some (get_sip cs irqs mtime)
    | 0x14D => if stimecmp_accessible cs priv then Some (csr_stimecmp cs) else None
    | 0x180 =>
        if bool_decide (priv = PrivS) && bv_bit (csr_mstatus cs) mstatus_TVM_bit then None
        else Some (csr_satp cs)
    (* Machine Info CSRs (RO) *)
    | 0xF11 => Some (cfg_mvendorid cfg)
    | 0xF12 => Some (cfg_marchid cfg)
    | 0xF13 => Some (cfg_mimpid cfg)
    | 0xF14 => Some (cfg_mhartid cfg)
    | 0xF15 => Some (Z_to_bv 64 0) (* mconfigptr (Priv 1.12, RO 0) *)
    (* Machine Trap Setup & Handling *)
    | 0x300 => Some (mstatus_sync_sd (csr_mstatus cs))
    | 0x301 => Some (csr_misa cs)
    | 0x302 => Some (csr_medeleg cs)
    | 0x303 => Some (csr_mideleg cs)
    | 0x304 => Some (csr_mie cs)
    | 0x305 => Some (csr_mtvec cs)
    | 0x306 => Some (zext64 (csr_mcounteren cs))
    | 0x30A => Some (csr_menvcfg cs)
    | 0x320 => Some (zext64 (csr_mcountinhibit cs))
    | 0x340 => Some (csr_mscratch cs)
    | 0x341 => Some (csr_mepc cs)
    | 0x342 => Some (csr_mcause cs)
    | 0x343 => Some (csr_mtval cs)
    | 0x344 => Some (get_mip cs irqs mtime)
    (* Machine Counters *)
    | 0xB00 => Some (csr_mcycle cs)
    | 0xB02 => Some (csr_minstret cs)
    (* PMP CSRs *)
    | 0x3A0 => Some (pack_pmpcfg_8 (csr_pmp cs) 0)
    | 0x3A2 => Some (pack_pmpcfg_8 (csr_pmp cs) 8)
    | a =>
        if bool_decide (0x3B0 <= a < 0x3C0) then
          let idx_n := Z.to_nat (a - 0x3B0) in
          match lt_dec idx_n 16 with
          | left Hlt => Some (pmp_addr (csr_pmp cs) (Fin.of_nat_lt Hlt))
          | right _ => None
          end
        else if bool_decide (0x323 <= a < 0x340) || bool_decide (0xB03 <= a < 0xB20) then
          (* mhpmevent3..31 and mhpmcounter3..31: read-only zero when Zihpm=false *)
          Some (Z_to_bv 64 0)
        else None
    end.

Definition menvcfg_writable_mask : word64 :=
  Z_to_bv 64 0x8000000000000001. (* STCE (bit 63, Sstc) | FIOM (bit 0) *)

Definition senvcfg_writable_mask : word64 :=
  Z_to_bv 64 0x0000000000000001. (* FIOM (bit 0) *)

(** Write a CSR (returns [None] if read-only, illegal, or trapped by TVM/FS). *)
Definition csr_write
    (cs : CsrState) (priv : PrivilegeMode) (addr : csr_addr) (v : word64) : option CsrState :=
  if csr_is_readonly addr || negb (priv_le (csr_min_priv addr) priv) then None
  else
    let upd
      (mstatus' medeleg' mideleg' mie' mip_sw' mtvec' mscratch' mepc' mcause' mtval' : word64)
      (mcounteren' mcountinhibit' : word32)
      (menvcfg' : word64)
      (stvec' sscratch' sepc' scause' stval' satp' : word64)
      (scounteren' : word32)
      (senvcfg' stimecmp' : word64)
      (fcsr' : word32)
      (mcycle' minstret' : word64)
      (pmp' : PmpState) :=
      mkCsrState
        (csr_misa cs) mstatus' medeleg' mideleg' mie' mip_sw'
        mtvec' mscratch' mepc' mcause' mtval' mcounteren' mcountinhibit' menvcfg'
        stvec' sscratch' sepc' scause' stval' satp' scounteren' senvcfg' stimecmp' fcsr'
        mcycle' minstret' pmp'
    in
    match bv_unsigned addr with
    (* FP CSRs *)
    | 0x001 =>
        if fp_enabled cs then
          let fcsr' := bv_set_field (csr_fcsr cs) 0 (bv_extract 0 5 v) in
          Some (dirty_fs (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                              (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                              (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                              (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                              (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) fcsr' (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs)))
        else None
    | 0x002 =>
        if fp_enabled cs then
          let fcsr' := bv_set_field (csr_fcsr cs) 5 (bv_extract 0 3 v) in
          Some (dirty_fs (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                              (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                              (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                              (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                              (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) fcsr' (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs)))
        else None
    | 0x003 =>
        if fp_enabled cs then
          let fcsr' := bv_zero_extend 32 (bv_extract 0 8 v) in
          Some (dirty_fs (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                              (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                              (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                              (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                              (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) fcsr' (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs)))
        else None
    (* Supervisor CSRs *)
    | 0x100 =>
        let ms' := mstatus_sync_sd (bv_masked_write (csr_mstatus cs) v sstatus_write_mask) in
        Some (upd ms' (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0x104 =>
        let mask := bv_and mie_mask (csr_mideleg cs) in
        let mie' := bv_masked_write (csr_mie cs) v mask in
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) mie' (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0x105 =>
        let stvec' := legalize_xtvec (csr_stvec cs) v in
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  stvec' (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0x106 =>
        let sc' := bv_and (bv_extract 0 32 v) (Z_to_bv 32 0x7) in
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) sc' (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0x10A =>
        let se' := bv_and v senvcfg_writable_mask in
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) se' (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0x140 =>
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) v (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0x141 =>
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (legalize_epc v) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0x142 =>
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs)
                  (legalize_cause_rva20s64 (csr_scause cs) v true) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0x143 =>
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) v
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0x144 =>
        let mask := bv_and sip_sw_mask (csr_mideleg cs) in
        let mip' := bv_masked_write (csr_mip_sw cs) v mask in
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) mip'
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0x14D =>
        if stimecmp_accessible cs priv then
          Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                    (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                    (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                    (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                    (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) v (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
        else None
    | 0x180 =>
        if bool_decide (priv = PrivS) && bv_bit (csr_mstatus cs) mstatus_TVM_bit then None
        else
          let satp' := legalize_satp (csr_satp cs) v in
          Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                    (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                    (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                    (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                    satp' (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    (* Machine CSRs *)
    | 0x300 =>
        let ms' := legalize_mstatus (csr_mstatus cs) v in
        Some (upd ms' (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0x301 =>
        (* mutable_misa = false in rocq-hart.json *)
        Some cs
    | 0x302 =>
        let med' := bv_and v medeleg_mask in
        Some (upd (csr_mstatus cs) med' (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0x303 =>
        let mid' := bv_and v mideleg_mask in
        Some (upd (csr_mstatus cs) (csr_medeleg cs) mid' (csr_mie cs) (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0x304 =>
        let mie' := bv_and v mie_mask in
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) mie' (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0x305 =>
        let mtvec' := legalize_xtvec (csr_mtvec cs) v in
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                  mtvec' (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0x306 =>
        let mc' := bv_and (bv_extract 0 32 v) (Z_to_bv 32 0x7) in
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  mc' (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0x30A =>
        let me' := bv_and v menvcfg_writable_mask in
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) me'
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0x320 =>
        let mci' := bv_and (bv_extract 0 32 v) (Z_to_bv 32 0xFFFFFFFD) in
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) mci' (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0x340 =>
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                  (csr_mtvec cs) v (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0x341 =>
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (legalize_epc v) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0x342 =>
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs)
                  (legalize_cause_rva20s64 (csr_mcause cs) v false) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0x343 =>
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) v
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0x344 =>
        let mask := if sstc_enabled cs then bv_set_bit mip_sw_mask 5 false else mip_sw_mask in
        let mip' := bv_masked_write (csr_mip_sw cs) v mask in
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) mip'
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs))
    | 0xB00 =>
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) v (csr_minstret cs) (csr_pmp cs))
    | 0xB02 =>
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) v (csr_pmp cs))
    | 0x3A0 =>
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs)
                  (write_pmpcfg_8 (csr_pmp cs) 0 v))
    | 0x3A2 =>
        Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                  (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                  (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                  (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                  (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs)
                  (write_pmpcfg_8 (csr_pmp cs) 8 v))
    | a =>
        if bool_decide (0x3B0 <= a < 0x3C0) then
          let idx_n := Z.to_nat (a - 0x3B0) in
          Some (upd (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
                    (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
                    (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
                    (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
                    (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs) (csr_mcycle cs) (csr_minstret cs)
                    (write_pmpaddr_idx (csr_pmp cs) idx_n v))
        else if bool_decide (0x323 <= a < 0x340) || bool_decide (0xB03 <= a < 0xB20) then
          (* mhpmevent3..31 and mhpmcounter3..31: writes ignored when Zihpm=false *)
          Some cs
        else None
    end.

(** While STCE is set, the pre-instruction timer sample is the stored
    STIP value in Sail. A write that disables STCE exposes that last sample
    as the software-writable STIP bit at the next boundary. *)
Definition csr_latch_stip_on_stce_disable (addr : csr_addr) (mtime : word64)
    (before after : CsrState) : CsrState :=
  if Z.eqb (bv_unsigned addr) 0x30A && sstc_enabled before &&
     negb (sstc_enabled after) then
    let stip := bool_decide (bv_unsigned (csr_stimecmp before) <= bv_unsigned mtime) in
    let pending := bv_set_bit (csr_mip_sw after) 5 stip in
    mkCsrState
      (csr_misa after) (csr_mstatus after) (csr_medeleg after) (csr_mideleg after)
      (csr_mie after) pending (csr_mtvec after) (csr_mscratch after) (csr_mepc after)
      (csr_mcause after) (csr_mtval after) (csr_mcounteren after)
      (csr_mcountinhibit after) (csr_menvcfg after) (csr_stvec after)
      (csr_sscratch after) (csr_sepc after) (csr_scause after) (csr_stval after)
      (csr_satp after) (csr_scounteren after) (csr_senvcfg after) (csr_stimecmp after)
      (csr_fcsr after) (csr_mcycle after) (csr_minstret after) (csr_pmp after)
  else after.

(** ** Asynchronous Interrupt Arbitration (RISC-V Standard Priority Order)

    Priority: MEI (11) > MSI (3) > MTI (7) > SEI (9) > SSI (1) > STI (5). *)

Definition pending_interrupts (cs : CsrState) (irqs : IrqLines) (mtime : word64) : word64 :=
  bv_and (get_mip cs irqs mtime) (csr_mie cs).

Definition pick_highest_irq (mask : word64) : option Interrupt :=
  if bv_bit mask 11 then Some IrqMExternal
  else if bv_bit mask 3 then Some IrqMSoftware
  else if bv_bit mask 7 then Some IrqMTimer
  else if bv_bit mask 9 then Some IrqSExternal
  else if bv_bit mask 1 then Some IrqSSoftware
  else if bv_bit mask 5 then Some IrqSTimer
  else None.

Definition select_pending_interrupt
    (cs : CsrState) (priv : PrivilegeMode) (irqs : IrqLines) (mtime : word64) : option Interrupt :=
  let pend := pending_interrupts cs irqs mtime in
  let deleg := csr_mideleg cs in
  let m_enabled :=
    match priv with
    | PrivM => bv_bit (csr_mstatus cs) mstatus_MIE_bit
    | PrivS | PrivU => true
    end
  in
  let s_enabled :=
    match priv with
    | PrivM => false
    | PrivS => bv_bit (csr_mstatus cs) mstatus_SIE_bit
    | PrivU => true
    end
  in
  let m_irqs := if m_enabled then bv_and pend (bv_not deleg) else Z_to_bv 64 0 in
  let s_irqs := if s_enabled then bv_and pend deleg else Z_to_bv 64 0 in
  match pick_highest_irq m_irqs with
  | Some i => Some i
  | None => pick_highest_irq s_irqs
  end.

(** ** Trap Entry & MRET / SRET Transitions *)

Definition trap_vector_pc (tvec : word64) (is_irq : bool) (code : Z) : word64 :=
  let mode := bv_unsigned (bv_extract 0 2 tvec) in
  let base := bv_and tvec (bv_not (Z_to_bv 64 3)) in
  if is_irq && bool_decide (mode = 1) then bv_add_Z base (4 * code)
  else base.

Definition take_trap
    (cs : CsrState) (priv : PrivilegeMode) (pc : word64)
    (is_irq : bool) (code : Z) (tval : word64)
  : PrivilegeMode * word64 * CsrState :=
  let delegated :=
    negb (bool_decide (priv = PrivM)) &&
    bv_bit (if is_irq then csr_mideleg cs else csr_medeleg cs) (Z.to_N code)
  in
  let cause :=
    if is_irq then bv_or (Z_to_bv 64 (Z.shiftl 1 63)) (Z_to_bv 64 code)
    else Z_to_bv 64 code
  in
  if delegated then
    let old_sie := bv_bit (csr_mstatus cs) mstatus_SIE_bit in
    let ms1 := bv_set_bit (csr_mstatus cs) mstatus_SPIE_bit old_sie in
    let ms2 := bv_set_bit ms1 mstatus_SIE_bit false in
    let ms3 := bv_set_bit ms2 mstatus_SPP_bit (bool_decide (priv = PrivS)) in
    let new_pc := trap_vector_pc (csr_stvec cs) is_irq code in
    let cs' :=
      mkCsrState
        (csr_misa cs) (mstatus_sync_sd ms3) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
        (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
        (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
        (csr_stvec cs) (csr_sscratch cs) (legalize_epc pc) cause tval
        (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs)
        (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs)
    in
    (PrivS, new_pc, cs')
  else
    let old_mie := bv_bit (csr_mstatus cs) mstatus_MIE_bit in
    let ms1 := bv_set_bit (csr_mstatus cs) mstatus_MPIE_bit old_mie in
    let ms2 := bv_set_bit ms1 mstatus_MIE_bit false in
    let ms3 := bv_set_field ms2 mstatus_MPP_lo (priv_to_bv priv) in
    let new_pc := trap_vector_pc (csr_mtvec cs) is_irq code in
    let cs' :=
      mkCsrState
        (csr_misa cs) (mstatus_sync_sd ms3) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
        (csr_mtvec cs) (csr_mscratch cs) (legalize_epc pc) cause tval
        (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
        (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
        (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs)
        (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs)
    in
    (PrivM, new_pc, cs').

Definition exec_mret (cs : CsrState) : PrivilegeMode * word64 * CsrState :=
  let mpp :=
    match priv_of_bv (bv_extract 11 2 (csr_mstatus cs)) with
    | Some p => p
    | None => PrivU
    end
  in
  let mpie := bv_bit (csr_mstatus cs) mstatus_MPIE_bit in
  let ms1 := bv_set_bit (csr_mstatus cs) mstatus_MIE_bit mpie in
  let ms2 := bv_set_bit ms1 mstatus_MPIE_bit true in
  let ms3 := bv_set_field ms2 mstatus_MPP_lo (priv_to_bv PrivU) in
  let ms4 := if negb (bool_decide (mpp = PrivM)) then bv_set_bit ms3 mstatus_MPRV_bit false else ms3 in
  let cs' :=
    mkCsrState
      (csr_misa cs) (mstatus_sync_sd ms4) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
      (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
      (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
      (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
      (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs)
      (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs)
  in
  (mpp, csr_mepc cs, cs').

Definition exec_sret (cs : CsrState) : PrivilegeMode * word64 * CsrState :=
  let spp := if bv_bit (csr_mstatus cs) mstatus_SPP_bit then PrivS else PrivU in
  let spie := bv_bit (csr_mstatus cs) mstatus_SPIE_bit in
  let ms1 := bv_set_bit (csr_mstatus cs) mstatus_SIE_bit spie in
  let ms2 := bv_set_bit ms1 mstatus_SPIE_bit true in
  let ms3 := bv_set_bit ms2 mstatus_SPP_bit false in
  let ms4 := bv_set_bit ms3 mstatus_MPRV_bit false in
  let cs' :=
    mkCsrState
      (csr_misa cs) (mstatus_sync_sd ms4) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
      (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
      (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
      (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
      (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs)
      (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs)
  in
  (spp, csr_sepc cs, cs').
