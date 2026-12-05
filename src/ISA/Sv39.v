From Stdlib Require Import ZArith List Bool.
From stdpp Require Import base numbers bitvector.definitions countable gmap sets.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import PMP CSR.

Import ListNotations.
Open Scope Z_scope.

(** * Sv39 Virtual Memory & Non-Deterministic Abstract TLB

    Aligned with [config/rocq-hart.json]:
    - Supports [Bare] (MODE=0) and [Sv39] (MODE=8)
    - [Svade] enabled (A=0 or store/AMO with D=0 raises Page Fault; hardware
      never auto-updates A/D bits)
    - Full 3-level PTW (1G / 2M / 4K pages), PMP/PMA checks on every PTE read
    - Non-deterministic abstract TLB with exact 4-mode [SFENCE.VMA] filtering *)

Inductive Sv39Level : Type :=
| Lvl1G  (* level 2: 1 GiB gigapage *)
| Lvl2M  (* level 1: 2 MiB megapage *)
| Lvl4K. (* level 0: 4 KiB page *)

Global Instance Sv39Level_eq_dec : EqDecision Sv39Level.
Proof. solve_decision. Defined.

Global Instance Sv39Level_countable : Countable Sv39Level.
Proof.
  refine (inj_countable'
    (fun l => match l with Lvl1G => 2%nat | Lvl2M => 1%nat | Lvl4K => 0%nat end)
    (fun n => match n with 2%nat => Lvl1G | 1%nat => Lvl2M | _ => Lvl4K end)
    _).
  intros []; reflexivity.
Defined.

Record TlbEntry : Type := BuildTlbEntry {
  tlb_asid  : asid_t;
  tlb_vpn   : bv 27;     (* VPN[2:0] of the translated address *)
  tlb_level : Sv39Level;
  tlb_pte   : word64;
  tlb_global : bool;    (* G in the leaf or one of its nonleaf ancestors *)
}.

Global Instance TlbEntry_eq_dec : EqDecision TlbEntry.
Proof. solve_decision. Defined.

Global Instance TlbEntry_countable : Countable TlbEntry.
Proof.
  refine (inj_countable'
    (fun e => (tlb_asid e, tlb_vpn e, tlb_level e, tlb_pte e, tlb_global e))
    (fun '(a, v, l, p, g) => BuildTlbEntry a v l p g)
    _).
  intros []; reflexivity.
Defined.

Definition TlbState := gset TlbEntry.

(** ** Sv39 Address & PTE Bit-Field Helpers *)

Definition satp_mode (satp : word64) : Z := bv_unsigned (bv_extract 60 4 satp).
Definition satp_asid (satp : word64) : asid_t := bv_extract 44 16 satp.
Definition satp_ppn  (satp : word64) : Z := bv_unsigned (bv_extract 0 44 satp).

(** Canonical Sv39 virtual address check: bits [63:39] must equal bit 38. *)
Definition sv39_va_canonical (va : vaddr) : bool :=
  let b38 := bv_bit va 38 in
  let top := bv_unsigned (bv_extract 39 25 va) in
  if b38 then bool_decide (top = 0x1FFFFFF) else bool_decide (top = 0).

Definition va_vpn (va : vaddr) : bv 27 := bv_extract 12 27 va.
Definition va_vpn_idx (va : vaddr) (lvl : nat) : Z :=
  match lvl with
  | 2%nat => bv_unsigned (bv_extract 30 9 va)
  | 1%nat => bv_unsigned (bv_extract 21 9 va)
  | _     => bv_unsigned (bv_extract 12 9 va)
  end.

Definition pte_V (pte : word64) : bool := bv_bit pte 0.
Definition pte_R (pte : word64) : bool := bv_bit pte 1.
Definition pte_W (pte : word64) : bool := bv_bit pte 2.
Definition pte_X (pte : word64) : bool := bv_bit pte 3.
Definition pte_U (pte : word64) : bool := bv_bit pte 4.
Definition pte_G (pte : word64) : bool := bv_bit pte 5.
(** Cache a leaf without additional inherited global information. A page
    walk supplies the effective G bit with [BuildTlbEntry]. *)
Definition mkTlbEntry (asid : asid_t) (vpn : bv 27) (level : Sv39Level)
    (pte : word64) : TlbEntry :=
  BuildTlbEntry asid vpn level pte (pte_G pte).

Definition pte_A (pte : word64) : bool := bv_bit pte 6.
Definition pte_D (pte : word64) : bool := bv_bit pte 7.
Definition pte_ppn (pte : word64) : Z := bv_unsigned (bv_extract 10 44 pte).
Definition pte_reserved_zero (pte : word64) : bool :=
  bool_decide (bv_unsigned (bv_extract 54 10 pte) = 0).

Definition pte_is_valid_shape (pte : word64) : bool :=
  pte_V pte && pte_reserved_zero pte && negb (negb (pte_R pte) && pte_W pte).

Definition pte_is_leaf (pte : word64) : bool :=
  pte_R pte || pte_X pte.

Definition pte_superpage_aligned (lvl : Sv39Level) (pte : word64) : bool :=
  match lvl with
  | Lvl1G => bool_decide (bv_unsigned (bv_extract 10 18 pte) = 0)
  | Lvl2M => bool_decide (bv_unsigned (bv_extract 10 9 pte) = 0)
  | Lvl4K => true
  end.

Definition pte_compose_paddr (lvl : Sv39Level) (pte : word64) (va : vaddr) : paddr :=
  let off := bv_unsigned (bv_extract 0 12 va) in
  let ppn := pte_ppn pte in
  match lvl with
  | Lvl4K => Z_to_bv 64 (Z.shiftl ppn 12 + off)
  | Lvl2M =>
      let ppn21 := bv_unsigned (bv_extract 19 35 pte) in
      let vpn0  := bv_unsigned (bv_extract 12 9 va) in
      Z_to_bv 64 (Z.shiftl ppn21 21 + Z.shiftl vpn0 12 + off)
  | Lvl1G =>
      let ppn2  := bv_unsigned (bv_extract 28 26 pte) in
      let vpn10 := bv_unsigned (bv_extract 12 18 va) in
      Z_to_bv 64 (Z.shiftl ppn2 30 + Z.shiftl vpn10 12 + off)
  end.

(** Check leaf PTE permissions & Svade A/D bits. *)
Definition pte_check_perm
    (cs : CsrState) (eff_priv : PrivilegeMode) (acc : AccessType) (pte : word64) : bool :=
  let sum := bv_bit (csr_mstatus cs) mstatus_SUM_bit in
  let mxr := bv_bit (csr_mstatus cs) mstatus_MXR_bit in
  let u_ok :=
    match eff_priv with
    | PrivU => pte_U pte
    | PrivS =>
        if pte_U pte then
          match acc with
          | AccFetch => false
          | _ => sum
          end
        else true
    | PrivM => false
    end
  in
  let rwx_ok :=
    match acc with
    | AccFetch => pte_X pte
    | AccLoad  => pte_R pte || (mxr && pte_X pte)
    | AccStore | AccAMO => pte_W pte
    end
  in
  let ad_ok :=
    pte_A pte &&
    match acc with
    | AccStore | AccAMO => pte_D pte
    | _ => true
    end
  in
  u_ok && rwx_ok && ad_ok.

(** Effective privilege for data accesses (respecting mstatus.MPRV and MPP). *)
Definition effective_priv (cs : CsrState) (priv : PrivilegeMode) (acc : AccessType) : PrivilegeMode :=
  match acc with
  | AccFetch => priv
  | _ =>
      if bv_bit (csr_mstatus cs) mstatus_MPRV_bit then
        match priv_of_bv (bv_extract 11 2 (csr_mstatus cs)) with
        | Some p => p
        | None => priv
        end
      else priv
  end.

Definition translation_active (cs : CsrState) (eff_priv : PrivilegeMode) : bool :=
  negb (bool_decide (eff_priv = PrivM)) &&
  bool_decide (satp_mode (csr_satp cs) = 8).

(** ** TLB Lookup & [SFENCE.VMA] 4-Mode Invalidation *)

Definition tlb_entry_matches_va (e : TlbEntry) (asid : asid_t) (va : vaddr) : bool :=
  let asid_ok := tlb_global e || bool_decide (tlb_asid e = asid) in
  let vpn := va_vpn va in
  let vpn_ok :=
    match tlb_level e with
    | Lvl4K => bool_decide (tlb_vpn e = vpn)
    | Lvl2M => bool_decide (bv_extract 9 18 (tlb_vpn e) = bv_extract 9 18 vpn)
    | Lvl1G => bool_decide (bv_extract 18 9 (tlb_vpn e) = bv_extract 18 9 vpn)
    end
  in
  asid_ok && vpn_ok.

Definition sfence_vma_filter
    (va_opt : option vaddr) (asid_opt : option asid_t) (tlb : TlbState) : TlbState :=
  filter (fun e =>
    let match_asid :=
      match asid_opt with
      | None => true
      | Some a => negb (tlb_global e) && bool_decide (tlb_asid e = a)
      end
    in
    let match_va :=
      match va_opt with
      | None => true
      | Some va =>
          let vpn := va_vpn va in
          match tlb_level e with
          | Lvl4K => bool_decide (tlb_vpn e = vpn)
          | Lvl2M => bool_decide (bv_extract 9 18 (tlb_vpn e) = bv_extract 9 18 vpn)
          | Lvl1G => bool_decide (bv_extract 18 9 (tlb_vpn e) = bv_extract 18 9 vpn)
          end
      end
    in
    negb (match_asid && match_va)
  ) tlb.

(** ** Translation Result & Relational Sv39 Page-Table Walk *)

Inductive TransResult : Type :=
| TransOk (pa : paddr) (new_tlb : TlbState)
| TransFault (exc : Exception).

Definition page_fault_exc (acc : AccessType) : Exception :=
  match acc with
  | AccFetch => ExcInstrPageFault
  | AccLoad  => ExcLoadPageFault
  | AccStore | AccAMO => ExcStorePageFault
  end.

Definition access_fault_exc (acc : AccessType) : Exception :=
  match acc with
  | AccFetch => ExcInstrAccessFault
  | AccLoad  => ExcLoadAccessFault
  | AccStore | AccAMO => ExcStoreAccessFault
  end.

Definition level_of_nat (lvl : nat) : Sv39Level :=
  match lvl with
  | 2%nat => Lvl1G
  | 1%nat => Lvl2M
  | _     => Lvl4K
  end.

(** Relational 3-level Sv39 page-table walk emitting bus reads for PTEs. *)
Inductive sv39_ptw
    (cfg : PlatformConfig) (cs : CsrState) (eff_priv : PrivilegeMode)
    (acc : AccessType) (va : vaddr)
  : nat -> Z -> list BusTxn -> option (Sv39Level * word64) -> option Exception -> Prop :=
| PTW_PmpPmaFault lvl table_ppn :
    let pte_pa := Z_to_bv 64 (Z.shiftl table_ppn 12 + 8 * va_vpn_idx va lvl) in
    (pmp_check (csr_pmp cs) PrivS pte_pa W8 AccLoad = false \/
     pma_check_access cfg pte_pa W8 AccLoad false true = None) ->
    sv39_ptw cfg cs eff_priv acc va lvl table_ppn [] None (Some (access_fault_exc acc))

| PTW_BusFault lvl table_ppn :
    let pte_pa := Z_to_bv 64 (Z.shiftl table_ppn 12 + 8 * va_vpn_idx va lvl) in
    pmp_check (csr_pmp cs) PrivS pte_pa W8 AccLoad = true ->
    pma_check_access cfg pte_pa W8 AccLoad false true <> None ->
    sv39_ptw cfg cs eff_priv acc va lvl table_ppn
      [(BusLoad pte_pa W8 RPTW, BusFault)] None (Some (access_fault_exc acc))

| PTW_InvalidPte lvl table_ppn pte :
    let pte_pa := Z_to_bv 64 (Z.shiftl table_ppn 12 + 8 * va_vpn_idx va lvl) in
    pmp_check (csr_pmp cs) PrivS pte_pa W8 AccLoad = true ->
    pma_check_access cfg pte_pa W8 AccLoad false true <> None ->
    pte_is_valid_shape pte = false ->
    sv39_ptw cfg cs eff_priv acc va lvl table_ppn
      [(BusLoad pte_pa W8 RPTW, BusOk pte)] None (Some (page_fault_exc acc))

| PTW_LeafOk lvl table_ppn pte :
    let pte_pa := Z_to_bv 64 (Z.shiftl table_ppn 12 + 8 * va_vpn_idx va lvl) in
    let svlvl := level_of_nat lvl in
    pmp_check (csr_pmp cs) PrivS pte_pa W8 AccLoad = true ->
    pma_check_access cfg pte_pa W8 AccLoad false true <> None ->
    pte_is_valid_shape pte = true ->
    pte_is_leaf pte = true ->
    pte_superpage_aligned svlvl pte = true ->
    pte_check_perm cs eff_priv acc pte = true ->
    sv39_ptw cfg cs eff_priv acc va lvl table_ppn
      [(BusLoad pte_pa W8 RPTW, BusOk pte)] (Some (svlvl, pte)) None

| PTW_LeafFault lvl table_ppn pte :
    let pte_pa := Z_to_bv 64 (Z.shiftl table_ppn 12 + 8 * va_vpn_idx va lvl) in
    let svlvl := level_of_nat lvl in
    pmp_check (csr_pmp cs) PrivS pte_pa W8 AccLoad = true ->
    pma_check_access cfg pte_pa W8 AccLoad false true <> None ->
    pte_is_valid_shape pte = true ->
    pte_is_leaf pte = true ->
    (pte_superpage_aligned svlvl pte = false \/ pte_check_perm cs eff_priv acc pte = false) ->
    sv39_ptw cfg cs eff_priv acc va lvl table_ppn
      [(BusLoad pte_pa W8 RPTW, BusOk pte)] None (Some (page_fault_exc acc))

| PTW_NonLeafAt0 table_ppn pte :
    let pte_pa := Z_to_bv 64 (Z.shiftl table_ppn 12 + 8 * va_vpn_idx va 0%nat) in
    pmp_check (csr_pmp cs) PrivS pte_pa W8 AccLoad = true ->
    pma_check_access cfg pte_pa W8 AccLoad false true <> None ->
    pte_is_valid_shape pte = true ->
    pte_is_leaf pte = false ->
    sv39_ptw cfg cs eff_priv acc va 0%nat table_ppn
      [(BusLoad pte_pa W8 RPTW, BusOk pte)] None (Some (page_fault_exc acc))

| PTW_NonLeafStep lvl' table_ppn pte rest res err :
    let lvl := S lvl' in
    let pte_pa := Z_to_bv 64 (Z.shiftl table_ppn 12 + 8 * va_vpn_idx va lvl) in
    pmp_check (csr_pmp cs) PrivS pte_pa W8 AccLoad = true ->
    pma_check_access cfg pte_pa W8 AccLoad false true <> None ->
    pte_is_valid_shape pte = true ->
    pte_is_leaf pte = false ->
    (* Non-leaf PTEs must have D=A=U=0 in Priv 1.12 *)
    pte_D pte = false ->
    pte_A pte = false ->
    pte_U pte = false ->
    sv39_ptw cfg cs eff_priv acc va lvl' (pte_ppn pte) rest res err ->
    sv39_ptw cfg cs eff_priv acc va lvl table_ppn
      ((BusLoad pte_pa W8 RPTW, BusOk pte) :: rest) res err

| PTW_NonLeafReservedBits lvl' table_ppn pte :
    let lvl := S lvl' in
    let pte_pa := Z_to_bv 64 (Z.shiftl table_ppn 12 + 8 * va_vpn_idx va lvl) in
    pmp_check (csr_pmp cs) PrivS pte_pa W8 AccLoad = true ->
    pma_check_access cfg pte_pa W8 AccLoad false true <> None ->
    pte_is_valid_shape pte = true ->
    pte_is_leaf pte = false ->
    (pte_D pte = true \/ pte_A pte = true \/ pte_U pte = true) ->
    sv39_ptw cfg cs eff_priv acc va lvl table_ppn
      [(BusLoad pte_pa W8 RPTW, BusOk pte)] None (Some (page_fault_exc acc)).

(** Only successful PTE reads from the walk contribute G. The cached leaf
    retains its original bits for permission checking and PA construction. *)
Definition ptw_trace_global (txns : list BusTxn) : bool :=
  existsb (fun '(req, resp) =>
    match req, resp with
    | BusLoad _ W8 RPTW, BusOk pte => pte_G pte
    | _, _ => false
    end) txns.

(** Top-level virtual-to-physical translation relation (Bare, TLB hit, or PTW). *)
Inductive translate_addr
    (cfg : PlatformConfig) (cs : CsrState) (tlb : TlbState)
    (priv : PrivilegeMode) (acc : AccessType) (va : vaddr)
  : list BusTxn -> TransResult -> Prop :=
| Trans_Bare :
    let eff := effective_priv cs priv acc in
    translation_active cs eff = false ->
    translate_addr cfg cs tlb priv acc va [] (TransOk va tlb)

| Trans_NonCanonical :
    let eff := effective_priv cs priv acc in
    translation_active cs eff = true ->
    sv39_va_canonical va = false ->
    translate_addr cfg cs tlb priv acc va [] (TransFault (page_fault_exc acc))

| Trans_TlbHitOk e :
    let eff := effective_priv cs priv acc in
    translation_active cs eff = true ->
    sv39_va_canonical va = true ->
    e ∈ tlb ->
    tlb_entry_matches_va e (satp_asid (csr_satp cs)) va = true ->
    pte_check_perm cs eff acc (tlb_pte e) = true ->
    translate_addr cfg cs tlb priv acc va []
      (TransOk (pte_compose_paddr (tlb_level e) (tlb_pte e) va) tlb)

| Trans_TlbHitFault e :
    let eff := effective_priv cs priv acc in
    translation_active cs eff = true ->
    sv39_va_canonical va = true ->
    e ∈ tlb ->
    tlb_entry_matches_va e (satp_asid (csr_satp cs)) va = true ->
    pte_check_perm cs eff acc (tlb_pte e) = false ->
    translate_addr cfg cs tlb priv acc va [] (TransFault (page_fault_exc acc))

| Trans_PtwOk txns lvl pte :
    let eff := effective_priv cs priv acc in
    translation_active cs eff = true ->
    sv39_va_canonical va = true ->
    sv39_ptw cfg cs eff acc va 2%nat (satp_ppn (csr_satp cs)) txns (Some (lvl, pte)) None ->
    let entry := BuildTlbEntry (satp_asid (csr_satp cs)) (va_vpn va) lvl pte
      (ptw_trace_global txns) in
    translate_addr cfg cs tlb priv acc va txns
      (TransOk (pte_compose_paddr lvl pte va) ({[entry]} ∪ tlb))

| Trans_PtwFault txns exc :
    let eff := effective_priv cs priv acc in
    translation_active cs eff = true ->
    sv39_va_canonical va = true ->
    sv39_ptw cfg cs eff acc va 2%nat (satp_ppn (csr_satp cs)) txns None (Some exc) ->
    translate_addr cfg cs tlb priv acc va txns (TransFault exc).


Definition tlb_slot_index (vpn : bv 27) : Z :=
  bv_unsigned (bv_extract 0 6 vpn).

Definition tlb_entry_slot (e : TlbEntry) : Z := tlb_slot_index (tlb_vpn e).

Definition tlb_va_slot (va : vaddr) : Z := tlb_slot_index (va_vpn va).

(** [TlbState] stays a set for compatibility with the rest of the machine.
    The selected entry is the canonical first entry at this slot; reachable
    direct-mapped states have at most one entry per slot. *)
Definition tlb_direct_slot_entry (tlb : TlbState) (slot : Z) : option TlbEntry :=
  find (fun e => Z.eqb (tlb_entry_slot e) slot) (elements tlb).

Definition tlb_direct_lookup (tlb : TlbState) (asid : asid_t) (va : vaddr)
    : option TlbEntry :=
  match tlb_direct_slot_entry tlb (tlb_va_slot va) with
  | Some e => if tlb_entry_matches_va e asid va then Some e else None
  | None => None
  end.

Definition tlb_direct_fill (tlb : TlbState) (e : TlbEntry) : TlbState :=
  let slot := tlb_entry_slot e in
  {[e]} ∪ filter (fun old => negb (Z.eqb (tlb_entry_slot old) slot)) tlb.

(** Exact relation for the direct-mapped configuration. A lookup consults
    only the selected low-six-bit slot; a page walk evicts that slot before
    inserting the new entry. Faulting walks leave the TLB unchanged. *)
Inductive translate_addr_direct
    (cfg : PlatformConfig) (cs : CsrState) (tlb : TlbState)
    (priv : PrivilegeMode) (acc : AccessType) (va : vaddr)
  : list BusTxn -> TransResult -> Prop :=
| TransDirect_Bare :
    let eff := effective_priv cs priv acc in
    translation_active cs eff = false ->
    translate_addr_direct cfg cs tlb priv acc va [] (TransOk va tlb)

| TransDirect_NonCanonical :
    let eff := effective_priv cs priv acc in
    translation_active cs eff = true ->
    sv39_va_canonical va = false ->
    translate_addr_direct cfg cs tlb priv acc va [] (TransFault (page_fault_exc acc))

| TransDirect_TlbHitOk e :
    let eff := effective_priv cs priv acc in
    translation_active cs eff = true ->
    sv39_va_canonical va = true ->
    tlb_direct_lookup tlb (satp_asid (csr_satp cs)) va = Some e ->
    pte_check_perm cs eff acc (tlb_pte e) = true ->
    translate_addr_direct cfg cs tlb priv acc va []
      (TransOk (pte_compose_paddr (tlb_level e) (tlb_pte e) va) tlb)

| TransDirect_TlbHitFault e :
    let eff := effective_priv cs priv acc in
    translation_active cs eff = true ->
    sv39_va_canonical va = true ->
    tlb_direct_lookup tlb (satp_asid (csr_satp cs)) va = Some e ->
    pte_check_perm cs eff acc (tlb_pte e) = false ->
    translate_addr_direct cfg cs tlb priv acc va [] (TransFault (page_fault_exc acc))

| TransDirect_PtwOk txns lvl pte :
    let eff := effective_priv cs priv acc in
    translation_active cs eff = true ->
    sv39_va_canonical va = true ->
    tlb_direct_lookup tlb (satp_asid (csr_satp cs)) va = None ->
    sv39_ptw cfg cs eff acc va 2%nat (satp_ppn (csr_satp cs)) txns
      (Some (lvl, pte)) None ->
    let entry := BuildTlbEntry (satp_asid (csr_satp cs)) (va_vpn va) lvl pte
      (ptw_trace_global txns) in
    translate_addr_direct cfg cs tlb priv acc va txns
      (TransOk (pte_compose_paddr lvl pte va) (tlb_direct_fill tlb entry))

| TransDirect_PtwFault txns exc :
    let eff := effective_priv cs priv acc in
    translation_active cs eff = true ->
    sv39_va_canonical va = true ->
    tlb_direct_lookup tlb (satp_asid (csr_satp cs)) va = None ->
    sv39_ptw cfg cs eff acc va 2%nat (satp_ppn (csr_satp cs)) txns
      None (Some exc) ->
    translate_addr_direct cfg cs tlb priv acc va txns (TransFault exc).
