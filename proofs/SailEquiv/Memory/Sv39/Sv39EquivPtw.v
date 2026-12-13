From Stdlib Require Import ZArith Lia Bool List.
From stdpp Require Import numbers bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Sv39.
From RocqVMProofs.SailEquiv Require Import
  Sv39Equiv Sv39EquivValidity SailRun Sv39EquivValidityRun Sv39EquivSuperpage.

(** * Sv39 equivalence: full [pte_is_invalid] run and PTW step classification

    [Sv39Equiv] proved the pure PTE field accessors, [Sv39EquivValidity]
    combined them into the profile validity decision, and
    [Sv39EquivValidityRun] related the decision to a transcribed boolean
    [run_invalid] conditional on the generated computation already reaching
    that body.  [Sv39EquivSuperpage] and [Sv39EquivAddress] established the
    generated superpage-alignment and physical-address assembly.

    This file adds two things.

    1. [pte_is_invalid_run] removes the explicit-run premise from
       [Sv39EquivValidityRun]: it symbolically executes the *actual*
       generated [Sail.pte_is_invalid] under
       [with_registers reject_effects] at [S_Stage] for the rocq-vm Sv39
       profile.  The two monadic environment reads ([menvcfg.SSE] and
       [menvcfg.PBMTE]) are handled by the register effect handler; the
       hypotheses [Hsse] and [Hpbmt] say those fields are zero, exactly as in
       [Sv39EquivValidityRun].  The resulting value is [run_invalid]; the
       corollary [pte_is_invalid_run_core] rewrites it to
       [sail_invalid_profile_core].

    2. [sail_ptw_step_classification] compares the generated [pt_walk] step
       decisions (invalid PTE, non-leaf continue/fault, leaf misaligned, leaf
       permission check) with the guards of the RocqVM relational walker
       [Sv39.sv39_ptw].  The generated walker is [Sail.pt_walk] (the source
       model has no symbol called [sv39_ptw]); RocqVM's walker is the
       inductive relation [sv39_ptw] in [src/ISA/Sv39.v].  The classification
       is stated for the Sv39 levels [Lvl1G]/[Lvl2M]/[Lvl4K].

    No existing source file is modified, and every proof is closed with
    [Qed]. *)

Module Sv39EquivPtw.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.
Import Sv39Equiv Sv39EquivValidity Sv39EquivValidityRun Sv39EquivSuperpage.

Open Scope Z_scope.

(** ** 1. Full run of the generated [pte_is_invalid] *)

Lemma pte_V_false_eq (pte : bv 64) :
  @eq_vec 1 (Sail._get_PTE_Flags_V (flags_of pte)) ('b"0") = negb (pte_V pte).
Proof.
  unfold flags_of, Sv39Equiv.pte_flags_of_word64, Sail.Mk_PTE_Flags,
    Sail._get_PTE_Flags_V, Sv39Equiv.to_sail_word.
  rewrite Sv39Equiv.slice_pte_flags, Sv39Equiv.slice_bit0_8, Sv39Equiv.sail_zero_test_bit.
  rewrite Sv39Equiv.bv_bit_extract_low by lia. reflexivity.
Qed.

Lemma pte_W_true_eq (pte : bv 64) :
  @eq_vec 1 (Sail._get_PTE_Flags_W (flags_of pte)) ('b"1") = pte_W pte.
Proof.
  unfold flags_of, Sv39Equiv.pte_flags_of_word64, Sail.Mk_PTE_Flags,
    Sail._get_PTE_Flags_W, Sv39Equiv.to_sail_word.
  rewrite Sv39Equiv.slice_pte_flags, Sv39Equiv.slice_bit2_8, Sv39Equiv.sail_one_test_bit.
  rewrite Sv39Equiv.bv_bit_extract_low by lia. reflexivity.
Qed.

Lemma pte_X_true_eq (pte : bv 64) :
  @eq_vec 1 (Sail._get_PTE_Flags_X (flags_of pte)) ('b"1") = pte_X pte.
Proof.
  unfold flags_of, Sv39Equiv.pte_flags_of_word64, Sail.Mk_PTE_Flags,
    Sail._get_PTE_Flags_X, Sv39Equiv.to_sail_word.
  rewrite Sv39Equiv.slice_pte_flags, Sv39Equiv.slice_bit3_8, Sv39Equiv.sail_one_test_bit.
  rewrite Sv39Equiv.bv_bit_extract_low by lia. reflexivity.
Qed.

Lemma pte_A_true_eq (pte : bv 64) :
  @eq_vec 1 (Sail._get_PTE_Flags_A (flags_of pte)) ('b"1") = pte_A pte.
Proof.
  unfold flags_of, Sv39Equiv.pte_flags_of_word64, Sail.Mk_PTE_Flags,
    Sail._get_PTE_Flags_A, Sv39Equiv.to_sail_word.
  rewrite Sv39Equiv.slice_pte_flags, Sv39Equiv.slice_bit6_8, Sv39Equiv.sail_one_test_bit.
  rewrite Sv39Equiv.bv_bit_extract_low by lia. reflexivity.
Qed.

Lemma pte_D_true_eq (pte : bv 64) :
  @eq_vec 1 (Sail._get_PTE_Flags_D (flags_of pte)) ('b"1") = pte_D pte.
Proof.
  unfold flags_of, Sv39Equiv.pte_flags_of_word64, Sail.Mk_PTE_Flags,
    Sail._get_PTE_Flags_D, Sv39Equiv.to_sail_word.
  rewrite Sv39Equiv.slice_pte_flags, Sv39Equiv.slice_bit7_8, Sv39Equiv.sail_one_test_bit.
  rewrite Sv39Equiv.bv_bit_extract_low by lia. reflexivity.
Qed.

Lemma pte_U_true_eq (pte : bv 64) :
  @eq_vec 1 (Sail._get_PTE_Flags_U (flags_of pte)) ('b"1") = pte_U pte.
Proof.
  unfold flags_of, Sv39Equiv.pte_flags_of_word64, Sail.Mk_PTE_Flags,
    Sail._get_PTE_Flags_U, Sv39Equiv.to_sail_word.
  rewrite Sv39Equiv.slice_pte_flags, Sv39Equiv.slice_bit4_8, Sv39Equiv.sail_one_test_bit.
  rewrite Sv39Equiv.bv_bit_extract_low by lia. reflexivity.
Qed.

Lemma pte_R_false_eq' (pte : bv 64) :
  @eq_vec 1 (Sail._get_PTE_Flags_R (flags_of pte)) ('b"0") = negb (pte_R pte).
Proof.
  unfold flags_of, Sv39Equiv.pte_flags_of_word64, Sail.Mk_PTE_Flags,
    Sail._get_PTE_Flags_R, Sv39Equiv.to_sail_word.
  rewrite Sv39Equiv.slice_pte_flags, Sv39Equiv.slice_bit1_8, Sv39Equiv.sail_zero_test_bit.
  rewrite Sv39Equiv.bv_bit_extract_low by lia. reflexivity.
Qed.

Lemma pte_X_false_eq' (pte : bv 64) :
  @eq_vec 1 (Sail._get_PTE_Flags_X (flags_of pte)) ('b"0") = negb (pte_X pte).
Proof.
  unfold flags_of, Sv39Equiv.pte_flags_of_word64, Sail.Mk_PTE_Flags,
    Sail._get_PTE_Flags_X, Sv39Equiv.to_sail_word.
  rewrite Sv39Equiv.slice_pte_flags, Sv39Equiv.slice_bit3_8, Sv39Equiv.sail_zero_test_bit.
  rewrite Sv39Equiv.bv_bit_extract_low by lia. reflexivity.
Qed.

Lemma update_ext_shape (pte : bv 64) :
  Sail._update_PTE_Ext_RSW_60t59b (ext_of pte) (Sail.zeros' 2) =
  MachineWord.update_slice (ext_of pte) 5 (MachineWord.zeros 2).
Proof.
  unfold Sail._update_PTE_Ext_RSW_60t59b, Sail.zeros'.
  cbn. reflexivity.
Qed.

Lemma orb_chain_assoc (a b c d : bool) :
  a || b || c || d = a || (b || (c || d)).
Proof. repeat rewrite orb_assoc. reflexivity. Qed.

Lemma zeros'_10 : Sail.zeros' 10 = MachineWord.zeros 10.
Proof. reflexivity. Qed.

Lemma if_same {A : Type} (b : bool) (x : A) : (if b then x else x) = x.
Proof. destruct b; reflexivity. Qed.

Lemma eq_vec_N0_Z0 :
  @eq_vec 1 (MachineWord.N_to_word 1 (0 + 0)) (MachineWord.Z_idx 1 'b"0") = true.
Proof. vm_compute. reflexivity. Qed.

Lemma get_extN_ext (pte : bv 64) :
  Sail._get_PTE_Ext_N (ext_of pte) = extN pte.
Proof. reflexivity. Qed.
Lemma get_extPBMT_ext (pte : bv 64) :
  Sail._get_PTE_Ext_PBMT (ext_of pte) = extPBMT pte.
Proof. reflexivity. Qed.
Lemma get_extRSW_ext (pte : bv 64) :
  Sail._get_PTE_Ext_RSW_60t59b (ext_of pte) = extRSW pte.
Proof. reflexivity. Qed.
Lemma get_extRes_ext (pte : bv 64) :
  Sail._get_PTE_Ext_reserved (ext_of pte) = extRes pte.
Proof. reflexivity. Qed.


Lemma not_false : (not false) = true.
Proof. reflexivity. Qed.

Lemma if_false_returns (b : bool) :
  (if b then Sv39Equiv.ST.returnM false else ST.Defs.returnm false)
  = ST.returnM false.
Proof. destruct b; reflexivity. Qed.

Lemma returnm_fold {A : Type} (a : A) :
  ST.Defs.returnm (E:=ST.exception) a = ST.returnM a.
Proof. reflexivity. Qed.

Lemma or_chain_returnM (a b : bool) :
  ST.Interface.iMon_bind
    (if a then ST.returnM true else ST.returnM false)
    (fun l => if l then ST.returnM true else ST.returnM b)
  = ST.returnM (a || b).
Proof. destruct a; reflexivity. Qed.

Theorem pte_is_invalid_run (pte : bv 64) (s : ST.regstate)
    (Hsse : Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s)
              = MachineWord.N_to_word 1 (0 + 0))
    (Hpbmt : Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s)
              = MachineWord.N_to_word 1 (0 + 0)) :
  exists tr,
    run_sail 80 (with_registers reject_effects)
      (Sail.pte_is_invalid (flags_of pte) (ext_of pte) ST.S_Stage) s
    = inl (run_invalid pte, s, tr).
Proof.
  (* Eliminate the profile-disabled extension gates first. *)
  unfold Sail.pte_is_invalid.
  rewrite svpbmt_disabled, svnapot_disabled, svrsw60t59b_disabled,
    pte_reserved_bits_policy.
  rewrite pte_V_false_eq, pte_R_false_eq', pte_W_true_eq,
    pte_X_true_eq, pte_X_false_eq',
    pte_A_true_eq, pte_D_true_eq, pte_U_true_eq.
  rewrite sail_non_leaf_eq.
  rewrite update_ext_shape, zeros'_10.
  rewrite get_extN_ext, get_extPBMT_ext, get_extRSW_ext, get_extRes_ext.
  (* Collapse the pure boolean monad chain; only the SSE and PBMTE reads
     remain as [Next] effects. *)
  cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.and_boolM ST.Defs.or_boolM
       ST.Defs.returnm ST.returnM ST.Defs.read_reg ST.not not
       Sail.pte_is_non_leaf].
  rewrite if_false_returns.
  cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.and_boolM ST.Defs.or_boolM
       ST.Defs.returnm ST.returnM ST.Defs.read_reg ST.not not].
  rewrite not_false.
  cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.and_boolM ST.Defs.or_boolM
       ST.Defs.returnm ST.returnM ST.Defs.read_reg ST.not not].
  repeat rewrite returnm_fold.
  rewrite or_chain_returnM.
  unfold run_invalid.
  rewrite sail_non_leaf_eq.
  (* The remaining control flow depends only on the V/R/W/X flags, the
     non-leaf A/D/U/extension disjunction, and the three extension fields.
     Split on exactly those guards, then let boolean reassociation line up
     the transcribed [run_invalid] formula. *)
  destruct (pte_V pte) eqn:HV;
  destruct (pte_R pte) eqn:HR;
  destruct (pte_W pte) eqn:HW;
  destruct (pte_X pte) eqn:HX;
  destruct (pte_A pte || (pte_D pte || (pte_U pte ||
            neq_vec (MachineWord.update_slice (ext_of pte) 5 (MachineWord.zeros 2))
              (MachineWord.zeros 10)))) eqn:HNL;
  destruct (neq_vec (extN pte) (zeros' 1)) eqn:EN;
  destruct (neq_vec (extPBMT pte) (zeros' 2)) eqn:EP;
  destruct (neq_vec (extRSW pte) (zeros' 2)) eqn:ER;
  destruct (neq_vec (extRes pte) (zeros' 5)) eqn:ES;
  (* Build one witness trace per branch. *)
  eexists;
  try rewrite HV; try rewrite HR; try rewrite HW; try rewrite HX;
  try rewrite EN; try rewrite EP; try rewrite ER; try rewrite ES;
  try rewrite orb_chain_assoc; try rewrite HNL;
  try (rewrite <- orb_assoc in HNL);
  try repeat rewrite <- orb_assoc;
  try rewrite HNL;
  try rewrite Hsse; try rewrite Hpbmt;
  try rewrite eq_vec_N0_Z0;
  try repeat rewrite if_same;
  try cbn [run_sail with_registers ST.Defs.bind ST.Interface.iMon_bind
       ST.Defs.and_boolM ST.Defs.or_boolM ST.Defs.returnm ST.returnM
       ST.Defs.read_reg ST.Defs.write_reg
       ST.not negb andb orb
       Sail.pte_is_non_leaf Sail.page_based_mem_type_forwards_matches
       Sail._get_MEnvcfg_SSE Sail._get_MEnvcfg_PBMTE];
  try repeat rewrite if_same;
  try rewrite eq_vec_N0_Z0;
  try cbn [run_sail with_registers ST.Defs.bind ST.Interface.iMon_bind
       ST.Defs.and_boolM ST.Defs.or_boolM ST.Defs.returnm ST.returnM
       ST.Defs.read_reg ST.Defs.write_reg
       ST.not negb andb orb
       Sail.pte_is_non_leaf Sail.page_based_mem_type_forwards_matches
       Sail._get_MEnvcfg_SSE Sail._get_MEnvcfg_PBMTE];
  try rewrite Hsse; try rewrite Hpbmt; try rewrite eq_vec_N0_Z0;
  try repeat rewrite if_same;
  try cbn [run_sail with_registers ST.Defs.bind ST.Interface.iMon_bind
       ST.Defs.and_boolM ST.Defs.or_boolM ST.Defs.returnm ST.returnM
       ST.Defs.read_reg ST.Defs.write_reg
       ST.not negb andb orb
       Sail.pte_is_non_leaf Sail.page_based_mem_type_forwards_matches
       Sail._get_MEnvcfg_SSE Sail._get_MEnvcfg_PBMTE];
  try reflexivity.
Qed.

(** The run value rewritten to the profile validity decision used by
    [Sv39EquivValidity]. *)
Corollary pte_is_invalid_run_core
    (pte : bv 64) (s : ST.regstate)
    (Hsse : Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s)
              = MachineWord.N_to_word 1 (0 + 0))
    (Hpbmt : Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s)
              = MachineWord.N_to_word 1 (0 + 0)) :
  exists tr,
    run_sail 80 (with_registers reject_effects)
      (Sail.pte_is_invalid (flags_of pte) (ext_of pte) ST.S_Stage) s
    = inl (sail_invalid_profile_core pte, s, tr).
Proof.
  destruct (pte_is_invalid_run pte s Hsse Hpbmt) as [tr Hrun].
  exists tr. rewrite Hrun, run_invalid_eq_raw, raw_eq_core. reflexivity.
Qed.

(** The same fact as a [sail_run] derivation. *)
Corollary pte_is_invalid_sail_run
    (pte : bv 64) (s : ST.regstate)
    (Hsse : Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s)
              = MachineWord.N_to_word 1 (0 + 0))
    (Hpbmt : Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s)
              = MachineWord.N_to_word 1 (0 + 0)) :
  exists tr,
    sail_run (with_registers reject_effects)
      (Sail.pte_is_invalid (flags_of pte) (ext_of pte) ST.S_Stage) s
      (sail_invalid_profile_core pte) s tr.
Proof.
  destruct (pte_is_invalid_run_core pte s Hsse Hpbmt) as [tr Hrun].
  exists tr. eapply run_sail_sound with (fuel := 80%nat). exact Hrun.
Qed.

(** ** 2. PTW step / constructor classification

    The generated walker reads a PTE, applies [pte_is_invalid] (plus the
    profile's NAPOT clause), and then branches on [pte_is_non_leaf]:
    - invalid PTE                         -> [PTW_Invalid_PTE]
    - non-leaf with level > 0             -> recurse on [PPN_of_PTE]
    - non-leaf with level = 0             -> [PTW_Invalid_PTE]
    - leaf with a misaligned superpage    -> [PTW_Misaligned]
    - aligned leaf                        -> [check_PTE_permission], then
                                             success or a permission fault.

    [sail_ptw_class] is the corresponding pure classifier.  The theorems
    below identify each class with the premises of the matching constructor
    of the RocqVM relation [Sv39.sv39_ptw] ([PTW_InvalidPte],
    [PTW_NonLeafStep], [PTW_NonLeafAt0], [PTW_LeafFault]'s alignment
    disjunct, and the common [PTW_LeafOk]/[PTW_LeafFault] permission-check
    entry).  The permission predicate itself is the subject of the PTE
    permission equivalence; this file stops at the generated branch point. *)

Inductive SailPtwClass : Type :=
| SailPtwInvalid
| SailPtwNonLeafStep
| SailPtwNonLeafFault
| SailPtwLeafMisaligned
| SailPtwLeafCheck.

Definition sv39_level_nat (lvl : Sv39Level) : nat :=
  match lvl with
  | Lvl1G => 2%nat
  | Lvl2M => 1%nat
  | Lvl4K => 0%nat
  end.

(** The generated walker carries the level as a [Z].  For the three Sv39
    levels this is exactly RocqVM's [level_of_nat]. *)
Lemma sv39_level_of_nat (lvl : Sv39Level) :
  level_of_nat (sv39_level_nat lvl) = lvl.
Proof. destruct lvl; reflexivity. Qed.

Lemma sv39_level_index_nat (lvl : Sv39Level) :
  sv39_level_index lvl = Z.of_nat (sv39_level_nat lvl).
Proof. destruct lvl; reflexivity. Qed.

Definition sail_ptw_class (lvl : Sv39Level) (pte : bv 64) : SailPtwClass :=
  if sail_invalid_profile_core pte then SailPtwInvalid
  else if Sail.pte_is_non_leaf (pte_flags_of_word64 pte) then
    if Z.eqb (sv39_level_index lvl) 0 then SailPtwNonLeafFault
    else SailPtwNonLeafStep
  else if generated_ptw_misaligned lvl pte then SailPtwLeafMisaligned
  else SailPtwLeafCheck.

Lemma sail_invalid_false_valid (pte : bv 64) :
  sail_invalid_profile_core pte = false <-> vm_pte_valid pte = true.
Proof.
  rewrite sail_invalid_profile_core_eq.
  split; intro H.
  - apply Bool.negb_false_iff in H. exact H.
  - apply Bool.negb_false_iff. exact H.
Qed.

Lemma sail_invalid_true_invalid (pte : bv 64) :
  sail_invalid_profile_core pte = true <-> vm_pte_valid pte = false.
Proof.
  rewrite sail_invalid_profile_core_eq.
  split; intro H.
  - apply Bool.negb_true_iff in H. exact H.
  - apply Bool.negb_true_iff. exact H.
Qed.


(** The invalid class is exactly the union of the two RocqVM fault guards:
    malformed/invalid PTE ([PTW_InvalidPte]) or a non-leaf whose A/D/U bits
    are set ([PTW_NonLeafReservedBits]). *)
Lemma vm_pte_valid_false_iff (pte : bv 64) :
  vm_pte_valid pte = false <->
  pte_is_valid_shape pte = false \/
  (pte_is_valid_shape pte = true /\ pte_is_leaf pte = false /\
   (pte_A pte || pte_D pte || pte_U pte)).
Proof.
  unfold vm_pte_valid.
  destruct (pte_is_valid_shape pte) eqn:Hs,
    (pte_is_leaf pte) eqn:Hl,
    (pte_A pte) eqn:HA, (pte_D pte) eqn:HD, (pte_U pte) eqn:HU;
    cbn; intuition discriminate.
Qed.

Lemma sail_nonleaf_invalid_iff_reserved (pte : bv 64)
    (Hshape : pte_is_valid_shape pte = true)
    (Hnonleaf : pte_is_leaf pte = false) :
  sail_invalid_profile_core pte = (pte_A pte || pte_D pte || pte_U pte).
Proof.
  unfold sail_invalid_profile_core, pte_is_valid_shape, pte_is_leaf in *.
  rewrite sail_non_leaf_eq.
  destruct (pte_V pte), (pte_R pte), (pte_W pte), (pte_X pte),
    (pte_A pte), (pte_D pte), (pte_U pte), (pte_reserved_zero pte);
    cbn in *; try discriminate; reflexivity.
Qed.

Lemma sail_nonleaf_clean_of_not_invalid (pte : bv 64)
    (Hshape : pte_is_valid_shape pte = true)
    (Hnonleaf : pte_is_leaf pte = false)
    (Hc : sail_invalid_profile_core pte = false) :
  pte_A pte = false /\ pte_D pte = false /\ pte_U pte = false.
Proof.
  pose proof (sail_nonleaf_invalid_iff_reserved pte Hshape Hnonleaf) as H.
  rewrite H in Hc.
  apply orb_false_iff in Hc. destruct Hc as [HAD HU].
  apply orb_false_iff in HAD. destruct HAD as [HA HD].
  repeat split; auto.
Qed.

Lemma sail_leaf_not_invalid (pte : bv 64)
    (Hshape : pte_is_valid_shape pte = true)
    (Hleaf : pte_is_leaf pte = true) :
  sail_invalid_profile_core pte = false.
Proof.
  apply (proj2 (sail_invalid_false_valid pte)).
  unfold vm_pte_valid.
  rewrite Hshape, Hleaf. reflexivity.
Qed.

Lemma sail_class_invalid_implies_core (lvl : Sv39Level) (pte : bv 64) :
  sail_ptw_class lvl pte = SailPtwInvalid ->
  sail_invalid_profile_core pte = true.
Proof.
  unfold sail_ptw_class.
  destruct (sail_invalid_profile_core pte) eqn:Hc; [auto|].
  destruct (Sail.pte_is_non_leaf (pte_flags_of_word64 pte)) eqn:Hnl.
  - destruct (Z.eqb (sv39_level_index lvl) 0); discriminate.
  - destruct (generated_ptw_misaligned lvl pte); discriminate.
Qed.

Lemma sail_class_invalid_iff (lvl : Sv39Level) (pte : bv 64) :
  sail_ptw_class lvl pte = SailPtwInvalid <-> vm_pte_valid pte = false.
Proof.
  split.
  - intro Hclass.
    apply sail_invalid_true_invalid.
    apply (sail_class_invalid_implies_core lvl pte Hclass).
  - intro Hvalid.
    assert (Hc : sail_invalid_profile_core pte = true).
    { apply (proj2 (sail_invalid_true_invalid pte)). exact Hvalid. }
    unfold sail_ptw_class. rewrite Hc. reflexivity.
Qed.

Corollary sail_invalid_class_fault_premises (lvl : Sv39Level) (pte : bv 64) :
  sail_ptw_class lvl pte = SailPtwInvalid <->
  (pte_is_valid_shape pte = false \/
   (pte_is_valid_shape pte = true /\ pte_is_leaf pte = false /\
    (pte_A pte || pte_D pte || pte_U pte))).
Proof.
  split; intro H.
  - apply vm_pte_valid_false_iff.
    exact (proj1 (sail_class_invalid_iff lvl pte) H).
  - apply (proj2 (sail_class_invalid_iff lvl pte)).
    apply vm_pte_valid_false_iff. exact H.
Qed.

Lemma sail_class_nonleaf_step_premises (lvl : Sv39Level) (pte : bv 64)
    (Hclass : sail_ptw_class lvl pte = SailPtwNonLeafStep) :
  pte_is_valid_shape pte = true /\
  pte_is_leaf pte = false /\
  pte_A pte = false /\ pte_D pte = false /\ pte_U pte = false.
Proof.
  unfold sail_ptw_class in Hclass.
  destruct (sail_invalid_profile_core pte) eqn:Hc; [discriminate|].
  destruct (Sail.pte_is_non_leaf (pte_flags_of_word64 pte)) eqn:Hnl.
  2: { destruct (generated_ptw_misaligned lvl pte); discriminate. }
  destruct (Z.eqb (sv39_level_index lvl) 0) eqn:Hz; [discriminate|].
  assert (Hvalid : vm_pte_valid pte = true).
  { apply (proj1 (sail_invalid_false_valid pte)). exact Hc. }
  assert (Hshape : pte_is_valid_shape pte = true).
  { apply vm_pte_valid_shape with (pte := pte). exact Hvalid. }
  assert (Hleaf : pte_is_leaf pte = false).
  { rewrite pte_leaf_eq by exact Hshape.
    rewrite Hnl. reflexivity. }
  pose proof (sail_nonleaf_clean_of_not_invalid pte Hshape Hleaf Hc) as [HA [HD HU]].
  repeat split; auto.
Qed.

Lemma sail_class_nonleaf_fault_premises (lvl : Sv39Level) (pte : bv 64)
    (Hclass : sail_ptw_class lvl pte = SailPtwNonLeafFault) :
  pte_is_valid_shape pte = true /\
  pte_is_leaf pte = false /\
  pte_A pte = false /\ pte_D pte = false /\ pte_U pte = false /\
  sv39_level_index lvl = 0.
Proof.
  unfold sail_ptw_class in Hclass.
  destruct (sail_invalid_profile_core pte) eqn:Hc; [discriminate|].
  destruct (Sail.pte_is_non_leaf (pte_flags_of_word64 pte)) eqn:Hnl.
  2: { destruct (generated_ptw_misaligned lvl pte); discriminate. }
  destruct (Z.eqb (sv39_level_index lvl) 0) eqn:Hz; [|discriminate].
  assert (Hvalid : vm_pte_valid pte = true).
  { apply (proj1 (sail_invalid_false_valid pte)). exact Hc. }
  assert (Hshape : pte_is_valid_shape pte = true).
  { apply vm_pte_valid_shape with (pte := pte). exact Hvalid. }
  assert (Hleaf : pte_is_leaf pte = false).
  { rewrite pte_leaf_eq by exact Hshape.
    rewrite Hnl. reflexivity. }
  pose proof (sail_nonleaf_clean_of_not_invalid pte Hshape Hleaf Hc) as [HA [HD HU]].
  assert (Hz0 : sv39_level_index lvl = 0).
  { apply Z.eqb_eq. exact Hz. }
  repeat split; auto.
Qed.

Lemma sail_class_leaf_misaligned_premises (lvl : Sv39Level) (pte : bv 64)
    (Hclass : sail_ptw_class lvl pte = SailPtwLeafMisaligned) :
  pte_is_valid_shape pte = true /\
  pte_is_leaf pte = true /\
  pte_superpage_aligned lvl pte = false.
Proof.
  unfold sail_ptw_class in Hclass.
  destruct (sail_invalid_profile_core pte) eqn:Hc; [discriminate|].
  destruct (Sail.pte_is_non_leaf (pte_flags_of_word64 pte)) eqn:Hnl.
  { destruct (Z.eqb (sv39_level_index lvl) 0); discriminate. }
  destruct (generated_ptw_misaligned lvl pte) eqn:Hm; [|discriminate].
  assert (Hvalid : vm_pte_valid pte = true).
  { apply (proj1 (sail_invalid_false_valid pte)). exact Hc. }
  assert (Hshape : pte_is_valid_shape pte = true).
  { apply vm_pte_valid_shape with (pte := pte). exact Hvalid. }
  assert (Hleaf : pte_is_leaf pte = true).
  { rewrite pte_leaf_eq by exact Hshape.
    rewrite Hnl. reflexivity. }
  assert (Halign : pte_superpage_aligned lvl pte = false).
  { apply Bool.negb_true_iff.
    rewrite <- generated_ptw_misaligned_eq. exact Hm. }
  repeat split; auto.
Qed.

Lemma sail_class_leaf_check_premises (lvl : Sv39Level) (pte : bv 64)
    (Hclass : sail_ptw_class lvl pte = SailPtwLeafCheck) :
  pte_is_valid_shape pte = true /\
  pte_is_leaf pte = true /\
  pte_superpage_aligned lvl pte = true.
Proof.
  unfold sail_ptw_class in Hclass.
  destruct (sail_invalid_profile_core pte) eqn:Hc; [discriminate|].
  destruct (Sail.pte_is_non_leaf (pte_flags_of_word64 pte)) eqn:Hnl.
  { destruct (Z.eqb (sv39_level_index lvl) 0); discriminate. }
  destruct (generated_ptw_misaligned lvl pte) eqn:Hm; [discriminate|].
  assert (Hvalid : vm_pte_valid pte = true).
  { apply (proj1 (sail_invalid_false_valid pte)). exact Hc. }
  assert (Hshape : pte_is_valid_shape pte = true).
  { apply vm_pte_valid_shape with (pte := pte). exact Hvalid. }
  assert (Hleaf : pte_is_leaf pte = true).
  { rewrite pte_leaf_eq by exact Hshape.
    rewrite Hnl. reflexivity. }
  assert (Halign : pte_superpage_aligned lvl pte = true).
  { rewrite <- generated_superpage_accepts_eq.
    unfold generated_superpage_accepts.
    rewrite Hm. reflexivity. }
  repeat split; auto.
Qed.

Lemma sail_ptw_next_table_ppn (pte : bv 64) :
  bv_unsigned (Sail.PPN_of_PTE (@to_sail_word 64 pte)) = pte_ppn pte.
Proof.
  rewrite sail_PPN_eq.
  unfold pte_ppn. reflexivity.
Qed.

Theorem sail_ptw_step_classification (lvl : Sv39Level) (pte : bv 64) :
  (sail_ptw_class lvl pte = SailPtwInvalid <-> vm_pte_valid pte = false) /\
  (sail_ptw_class lvl pte = SailPtwNonLeafStep ->
     pte_is_valid_shape pte = true /\ pte_is_leaf pte = false /\
     pte_A pte = false /\ pte_D pte = false /\ pte_U pte = false) /\
  (sail_ptw_class lvl pte = SailPtwNonLeafFault ->
     pte_is_valid_shape pte = true /\ pte_is_leaf pte = false /\
     pte_A pte = false /\ pte_D pte = false /\ pte_U pte = false /\
     sv39_level_index lvl = 0) /\
  (sail_ptw_class lvl pte = SailPtwLeafMisaligned ->
     pte_is_valid_shape pte = true /\ pte_is_leaf pte = true /\
     pte_superpage_aligned lvl pte = false) /\
  (sail_ptw_class lvl pte = SailPtwLeafCheck ->
     pte_is_valid_shape pte = true /\ pte_is_leaf pte = true /\
     pte_superpage_aligned lvl pte = true).
Proof.
  split.
  - apply sail_class_invalid_iff.
  - split.
    + intros Hclass. apply (sail_class_nonleaf_step_premises lvl pte). exact Hclass.
    + split.
      * intros Hclass. apply (sail_class_nonleaf_fault_premises lvl pte). exact Hclass.
      * split.
        -- intros Hclass. apply (sail_class_leaf_misaligned_premises lvl pte). exact Hclass.
        -- intros Hclass. apply (sail_class_leaf_check_premises lvl pte). exact Hclass.
Qed.


(** ** 3. Combined non-leaf step correspondence *)

(** The Sail recursion of [pt_walk] passes [autocast (T := mword) ppn] to the
    next level, where [ppn = PPN_of_PTE pte]; the RocqVM
    [PTW_NonLeafStep] rule recurses on [pte_ppn pte].  This lemma shows that
    the two next-table page numbers agree. *)

Theorem sail_ptw_nonleaf_step_correspondence
    (lvl : Sv39Level) (pte : bv 64)
    (Hclass : sail_ptw_class lvl pte = SailPtwNonLeafStep) :
  pte_is_valid_shape pte = true /\
  pte_is_leaf pte = false /\
  pte_A pte = false /\ pte_D pte = false /\ pte_U pte = false /\
  bv_unsigned (Sail.PPN_of_PTE (@to_sail_word 64 pte)) = pte_ppn pte.
Proof.
  destruct (sail_ptw_step_classification lvl pte) as
    [_ [Hstep _]].
  destruct (Hstep Hclass) as [Hshape [Hleaf [HA [HD HU]]]].
  repeat split; auto;
  try (apply sail_ptw_next_table_ppn).
Qed.

End Sv39EquivPtw.
