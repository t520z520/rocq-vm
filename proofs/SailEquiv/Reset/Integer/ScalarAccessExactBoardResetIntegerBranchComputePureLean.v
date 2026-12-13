(** Encoding-only certificate for mixed Bare compute/branch programs.

    Unlike a linear byte-count certificate, this follows the exact pure
    successor HartState of each instruction.  A local fetch-domain premise is
    recorded at every node, so taken and fallthrough successors are handled
    without assuming sequential PCs. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast Hart CSR Decode PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessExactBoardControlFlowCertificateLean
  ScalarAccessBoardInitialBare
  ScalarAccessExactBoardReset32BitFetchDomain
  ScalarAccessExactBoardResetRvcFetchDomain
  RvcBaseHalfwordFamilies RvcAddiComposition RvcEquiv_AluMacro DecodedBaseALU
  SailBridge SailIrqUpdate Sv39EquivPmpScan ScalarAccessBoardBranch
  RamChunks BareFetch DecodeEquiv_Upper ExecEquiv_Upper UpperBranchComposition DecodeEquiv_Branch.
Import ListNotations.
Open Scope Z_scope.

Inductive reset_compute_upper_kind := ResetComputeLui | ResetComputeAuipc.

Definition reset_compute_upper_opcode (kind : reset_compute_upper_kind) : ST.uop :=
  match kind with
  | ResetComputeLui => ST.LUI
  | ResetComputeAuipc => ST.AUIPC
  end.

Inductive reset_branch_compute_step :=
| ResetComputeRvc (insn : sail_riscv_types.instruction)
    (body : RvcIntegerBody) (rd : reg_id)
| ResetComputeUpper (kind : reset_compute_upper_kind) (uimm : bv 20) (rd : reg_id)
| ResetComputeBaseAlu (op : BaseALU) (rd : reg_id)
| ResetComputeBranch (op : ST.bop) (imm12 : bv 12) (rs1 rs2 : reg_id).

Local Definition reset_branch_compute_board :=
  sail_rva20s64_board_config 0x80000000.

Local Definition reset_branch_compute_rvc_next ram h body rd :=
  set_sbuf (retire_rvc_body h body rd (hart_tlb h)
    (icache_insert_half (hart_icache h) (hart_pc h)
      (ram_half ram (hart_pc h)))) [].

Local Definition reset_branch_compute_rvc_fetch_ok pmp pc : Prop :=
  (Z.rem (bv_unsigned pc) 4 = 0 /\
    range_contains (vb_ram_base reset_branch_compute_board)
      (vb_ram_size reset_branch_compute_board) pc W4 = true /\
    pmp_check pmp PrivM pc W4 AccFetch = true) \/
  (Z.rem (bv_unsigned pc) 4 = 2 /\
    range_contains (vb_ram_base reset_branch_compute_board)
      (vb_ram_size reset_branch_compute_board) pc W2 = true /\
    pmp_check pmp PrivM pc W2 AccFetch = true).

Local Definition reset_branch_compute_branch_next (h : HartState) (ram : RamState)
    (op : ST.bop) (imm12 : bv 12) (rs1 rs2 : reg_id) :=
  set_sbuf (retire_to
    (set_icache (set_tlb h (hart_tlb h))
      (icache_insert_half
        (icache_insert_half (hart_icache h) (hart_pc h)
          (ram_half ram (hart_pc h)))
        (bv_add_Z (hart_pc h) 2)
        (ram_half ram (bv_add_Z (hart_pc h) 2))))
    (if branch_taken h op rs1 rs2
      then branch_target h (bv_concat 13 imm12 (Z_to_bv 1 0))
      else bv_add_Z (hart_pc h) 4)) [].

(** Exact source endpoints of the supported rounds.  These definitions are
    intentionally pure; the checked control-flow provider proves that each
    one is the actual retired endpoint. *)
Definition reset_branch_compute_next_hart (ram : RamState) (h : HartState)
    (x : reset_branch_compute_step) : HartState :=
  match x with
  | ResetComputeRvc _ body rd => reset_branch_compute_rvc_next ram h body rd
  | ResetComputeUpper kind uimm rd =>
      let ic1 := icache_insert_half (hart_icache h) (hart_pc h)
          (ram_half ram (hart_pc h)) in
      let ic := icache_insert_half ic1 (bv_add_Z (hart_pc h) 2)
          (ram_half ram (bv_add_Z (hart_pc h) 2)) in
      let hread := set_icache (set_tlb h (hart_tlb h)) ic in
      set_sbuf
        (retire_to
          (write_xreg hread rd (upper_result h uimm (reset_compute_upper_opcode kind)))
          (bv_add_Z (hart_pc h) 4)) []
  | ResetComputeBaseAlu op rd =>
      let ic1 := icache_insert_half (hart_icache h) (hart_pc h)
          (ram_half ram (hart_pc h)) in
      let ic := icache_insert_half ic1 (bv_add_Z (hart_pc h) 2)
          (ram_half ram (bv_add_Z (hart_pc h) 2)) in
      set_sbuf
        (retire_base_alu h op rd (hart_tlb h) ic 4) []
  | ResetComputeBranch op imm12 rs1 rs2 =>
      reset_branch_compute_branch_next h ram op imm12 rs1 rs2
  end.

Definition reset_branch_compute_next_pc (ram : RamState) (h : HartState)
    (x : reset_branch_compute_step) : paddr :=
  hart_pc (reset_branch_compute_next_hart ram h x).

Definition reset_branch_compute_ready (h : HartState) : Prop :=
  hart_wait h = false /\ hart_priv h = PrivM /\
  csr_mie (hart_csr h) = sail_zero64 /\
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)).

Definition reset_branch_compute_word_fetch_ok pmp pc : Prop :=
  (Z.rem (bv_unsigned pc) 4 = 0 /\
        range_contains (vb_ram_base reset_branch_compute_board)
          (vb_ram_size reset_branch_compute_board) pc W4 = true /\
        pmp_check pmp PrivM pc W4 AccFetch = true) \/
       (Z.rem (bv_unsigned pc) 4 = 2 /\
        range_contains (vb_ram_base reset_branch_compute_board)
          (vb_ram_size reset_branch_compute_board) pc W2 = true /\
        range_contains (vb_ram_base reset_branch_compute_board)
          (vb_ram_size reset_branch_compute_board) (bv_add_Z pc 2) W2 = true /\
        pmp_check pmp PrivM pc W2 AccFetch = true /\
        pmp_check pmp PrivM (bv_add_Z pc 2) W2 AccFetch = true).

(** Head predicate consumed by the control-flow scheduler. *)
Definition reset_branch_compute_head (ram : RamState) (pmp : PmpState)
    (h : HartState) (x : reset_branch_compute_step) : Prop :=
  let pc := hart_pc h in
  match x with
  | ResetComputeRvc insn body rd =>
      rvc_alu_encoding (ram_half ram pc) insn body rd /\
      reset_branch_compute_rvc_fetch_ok pmp pc
  | ResetComputeUpper kind uimm rd =>
      ram_word32 ram pc = encode_upper (reset_compute_upper_opcode kind) uimm rd /\
      reset_branch_compute_word_fetch_ok pmp pc
  | ResetComputeBaseAlu op rd =>
      ram_word32 ram pc = encode_base_alu op rd /\
      reset_branch_compute_word_fetch_ok pmp pc
  | ResetComputeBranch op imm12 rs1 rs2 =>
      ram_word32 ram pc = encode_branch op imm12 rs1 rs2 /\
      reset_branch_compute_word_fetch_ok pmp pc
  end.

Definition reset_branch_compute_word_domain (pc : paddr) : Prop :=
  (Z.rem (bv_unsigned pc) 4 = 0 \/ Z.rem (bv_unsigned pc) 4 = 2) /\
  0x80000000 <= bv_unsigned pc /\ bv_unsigned pc + 4 <= 0x100000000.

Lemma reset_branch_compute_word_domain_fetch_ok pmp pc :
  pmp = csr_pmp (hart_csr scalar_board_reset_hart) ->
  reset_branch_compute_word_domain pc ->
  reset_branch_compute_word_fetch_ok pmp pc.
Proof.
  intros -> (Hrem & Hbase & Hbound).
  destruct (scalar_exact_board_reset_32bit_fetch_domain pc Hbase Hbound)
    as (Hrange4 & Hrange2 & Hrange2hi & Hpmp4 & Hpmp2 & Hpmp2hi).
  destruct Hrem as [Hrem|Hrem].
  - left. exact (conj Hrem (conj Hrange4 Hpmp4)).
  - right. exact (conj Hrem
      (conj Hrange2 (conj Hrange2hi (conj Hpmp2 Hpmp2hi)))).
Qed.

(** The source certificate has only raw encodings, PC residue and a local
    RAM-domain bound.  Its tail is indexed by the exact retired hart above,
    so a later branch condition sees prior register writes. *)
Fixpoint reset_branch_compute_encoding_certificate (ram : RamState)
    (h : HartState) (steps : list reset_branch_compute_step) : Prop :=
  match steps with
  | [] => True
  | x :: xs =>
      (match x with
       | ResetComputeRvc insn body rd =>
           rvc_alu_encoding (ram_half ram (hart_pc h)) insn body rd /\
           (Z.rem (bv_unsigned (hart_pc h)) 4 = 0 \/
            Z.rem (bv_unsigned (hart_pc h)) 4 = 2) /\
           0x80000000 <= bv_unsigned (hart_pc h) < 0x100000000
       | ResetComputeUpper kind uimm rd =>
           ram_word32 ram (hart_pc h) =
             encode_upper (reset_compute_upper_opcode kind) uimm rd /\
           reset_branch_compute_word_domain (hart_pc h)
       | ResetComputeBaseAlu op rd =>
           ram_word32 ram (hart_pc h) = encode_base_alu op rd /\
           reset_branch_compute_word_domain (hart_pc h)
       | ResetComputeBranch op imm12 rs1 rs2 =>
           ram_word32 ram (hart_pc h) = encode_branch op imm12 rs1 rs2 /\
           reset_branch_compute_word_domain (hart_pc h)
       end) /\
      reset_branch_compute_encoding_certificate ram
        (reset_branch_compute_next_hart ram h x) xs
  end.

Theorem reset_branch_compute_encoding_to_control_flow_certificate
    (ram : RamState) (pmp : PmpState) (h : HartState)
    (steps : list reset_branch_compute_step) :
  pmp = csr_pmp (hart_csr scalar_board_reset_hart) ->
  reset_branch_compute_encoding_certificate ram h steps ->
  @ScalarAccessExactBoardControlFlowCertificateLean.control_flow_certificate
    RamState HartState PmpState reset_branch_compute_step paddr
    hart_pc reset_branch_compute_next_pc reset_branch_compute_next_hart
    reset_branch_compute_head ram pmp h steps.
Proof.
  intro Hpmp. revert h.
  induction steps as [|x xs IH]; intros h Hcert; [exact I|].
  cbn [reset_branch_compute_encoding_certificate] in Hcert.
  destruct Hcert as (Hhead & Htail).
  cbn [ScalarAccessExactBoardControlFlowCertificateLean.control_flow_certificate].
  split.
  - destruct x as [insn body rd|kind uimm rd|op rd|op imm12 rs1 rs2];
      cbn in Hhead |- *.
    + destruct Hhead as (Hencoding & Hrem & Hbounds).
      split; [exact Hencoding|].
      pose proof (scalar_exact_board_reset_rvc_fetch_domain
        (hart_pc h) Hbounds) as Hdomain.
      unfold reset_branch_compute_rvc_fetch_ok.
      destruct Hrem as [Hrem|Hrem].
      * left. destruct Hdomain as (Haligned & _).
        destruct (Haligned Hrem) as (Hrange & Hpmp4).
        split; [exact Hrem|]. split; [exact Hrange|].
        rewrite Hpmp. exact Hpmp4.
      * right. destruct Hdomain as (_ & Htwo).
        destruct (Htwo Hrem) as (Hrange & Hpmp2).
        split; [exact Hrem|]. split; [exact Hrange|].
        rewrite Hpmp. exact Hpmp2.
    + destruct Hhead as (Hraw & Hdomain).
      exact (conj Hraw (reset_branch_compute_word_domain_fetch_ok pmp (hart_pc h) Hpmp Hdomain)).
    + destruct Hhead as (Hraw & Hdomain).
      exact (conj Hraw (reset_branch_compute_word_domain_fetch_ok pmp (hart_pc h) Hpmp Hdomain)).
    + destruct Hhead as (Hraw & Hdomain).
      exact (conj Hraw (reset_branch_compute_word_domain_fetch_ok pmp (hart_pc h) Hpmp Hdomain)).
  - split; [reflexivity|].
    apply IH. exact Htail.
Qed.
