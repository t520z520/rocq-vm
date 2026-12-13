(** * Translation-side facts for the configured boot state *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import InitHartEquiv HartStateEquiv ActiveOpImm
  StepEquiv Sv39EquivTlbInvariant TlbBoundaryPolicy ICacheBoundary WfiBoundary ClintEquiv_Profile
  LrScEquiv.

Open Scope Z_scope.

Local Definition sail_boot_tlb_reg : SailBridge.ST.register :=
  SailBridge.ST.R_vector_64_option_TLB_Entry SailBridge.ST.tlb.

(** The generated hart initializer has an empty TLB. The boot configuration
    only writes registers outside the TLB register bank. *)
Lemma sail_boot_tlb_slots regions entry_pc dtb_addr hid slot :
  vec_access_dec
    (SailBridge.ST.register_lookup sail_boot_tlb_reg
      (sail_boot_state regions entry_pc dtb_addr hid)) slot = None.
Proof.
  unfold sail_boot_state.
  change (vec_access_dec
    (SailBridge.ST.register_lookup sail_boot_tlb_reg SailBridge.ST.init_regstate)
    slot = None).
  unfold vec_access_dec.
  change (access_list_dec (List.repeat (@None SailBridge.ST.TLB_Entry) 64%nat)
    slot = None).
  unfold access_list_dec, access_list_inc, length_list.
  destruct (_ <? 0); [reflexivity | apply nth_repeat].
Qed.

Theorem sail_boot_tlb_well_formed regions entry_pc dtb_addr hid :
  R_sv39_tlb_well_formed (∅ : TlbState)
    (sail_boot_state regions entry_pc dtb_addr hid).
Proof.
  split.
  - intros slot sent Hslot Hread Hstage.
    rewrite sail_boot_tlb_slots in Hread. discriminate.
  - intros slot sent Hslot Hread Hstage.
    rewrite sail_boot_tlb_slots in Hread. discriminate.
Qed.

Theorem sail_boot_state_and_tlb_agree regions entry_pc dtb_addr hid :
  R_hart (init_hart_state entry_pc dtb_addr hid)
    (sail_boot_state regions entry_pc dtb_addr hid) /\
  R_sv39_tlb_well_formed (∅ : TlbState)
    (sail_boot_state regions entry_pc dtb_addr hid).
Proof.
  split; [apply sail_boot_state_agrees | apply sail_boot_tlb_well_formed].
Qed.

(** Reusable fetch-profile construction for a configured boot state.  The
    hypotheses expose the environmental facts that depend on the caller's
    memory map and chosen entry address; no claim is made that arbitrary PMA
    regions are executable or avoid the device windows. *)
Theorem sail_boot_fetch_profile regions entry_pc dtb_addr hid pc r :
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned pc + 4 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned pc + 4 ->
  Sail.matching_pma_region
    (SailBridge.ST.register_lookup (SailBridge.ST.R_list_PMA_Region SailBridge.ST.pma_regions)
      (sail_boot_state regions entry_pc dtb_addr hid))
    (SailBridge.ST.Physaddr pc) 4 = Some r ->
  SailBridge.ST.PMA_executable (SailBridge.ST.PMA_Region_attributes r) = true ->
  sail_bare_fetch_profile (sail_boot_state regions entry_pc dtb_addr hid) pc r.
Proof.
  intros Hclint Hsig Hmatch Hexec.
  eapply R_bare_boundary_fetch_profile.
  - apply sail_boot_bare_boundary.
  - exact Hclint.
  - exact Hsig.
  - exact Hmatch.
  - exact Hexec.
Qed.

Theorem sail_boot_exact_cache_boundary regions entry_pc dtb_addr hid (ram : RamState) :
  let h := init_hart_state entry_pc dtb_addr hid in
  let s := sail_boot_state regions entry_pc dtb_addr hid in
  R_hart h s /\
  R_wfi_boundary h s /\
  sv39_exact_slots_related (fun _ => None) s /\
  sv39_slot_set_refines (fun _ => None) (hart_tlb h) /\
  icache_byte_matches_ram ram (hart_icache h).
Proof.
  intros h s. split; [apply sail_boot_state_agrees |].
  split; [apply R_wfi_boundary_active; reflexivity |].
  split.
  - intros i Hi. unfold sv39_tlb_register.
    change (match vec_access_dec (SailBridge.ST.register_lookup sail_boot_tlb_reg s) i with
      | Some _ => False | None => True end).
    unfold s. rewrite sail_boot_tlb_slots. exact I.
  - split.
    + intros i e Hi Hslot. discriminate Hslot.
    + apply icache_byte_matches_ram_empty.
Qed.

Lemma sail_hart_zero_boot_clint regions entry_pc dtb_addr :
  R_clint_hart_zero init_clint_state (sail_boot_state regions entry_pc dtb_addr 0).
Proof. constructor; apply bv_eq; vm_compute; reflexivity. Qed.

Lemma sail_boot_reservation_agrees regions entry_pc dtb_addr hid :
  R_sail_reservation (hart_reservation (init_hart_state entry_pc dtb_addr hid))
    (sail_boot_state regions entry_pc dtb_addr hid).
Proof. reflexivity. Qed.
