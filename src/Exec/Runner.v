From Stdlib Require Import ZArith List Bool.
From stdpp Require Import base numbers bitvector.definitions gmap sets.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT PLIC UART VirtioBlk.
From RocqVM.ISA Require Import Ast Decode IntArith FloatOps FloatFlocq PMP CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.

Import ListNotations.
Open Scope Z_scope.

(** * Executable Deterministic Runner Shell for [rocq-vm]

    Implements a concrete deterministic schedule of the relational [hart_step]
    and [sys_step] semantics, reusing all pure ISA and device definitions
    ([Decode], [IntArith], [FlocqFloatOps], [PMP], [CSR], [Sv39], [RAM],
    [CLINT], [PLIC], [UART], [VirtioBlk], [Virt]).

    Designed for OCaml extraction ([src/Exec/Extract.v]) to run real compiled
    RISC-V binaries (e.g., [riscv-tests] over NS16550A UART). *)

(** ** Executable Bus Router *)

Definition exec_rom_step (base size : Z) (req : BusReq) (rom : RomState) : BusResp * RomState :=
  match req with
  | BusLoad a w _ =>
      if range_contains base size a w then
        (BusOk (le_bytes_to_word64 (mem_read_bytes rom a (width_bytes w))), rom)
      else (BusFault, rom)
  | _ => (BusFault, rom)
  end.

Definition exec_ram_step (base size : Z) (req : BusReq) (ram : RamState) : BusResp * RamState :=
  match req with
  | BusLoad a w _ =>
      if range_contains base size a w then
        (BusOk (le_bytes_to_word64 (mem_read_bytes ram a (width_bytes w))), ram)
      else (BusFault, ram)
  | BusStore a w d =>
      if range_contains base size a w then
        (BusOk (Z_to_bv 64 0), mem_write_bytes ram a (word_to_le_bytes w d))
      else (BusFault, ram)
  | BusAMO a w op d =>
      if range_contains base size a w then
        match w with
        | W4 =>
            let old_v := le_bytes_to_word64 (mem_read_bytes ram a 4%nat) in
            let new_v := eval_amo AW4 op old_v d in
            (BusOk old_v, mem_write_bytes ram a (word_to_le_bytes W4 new_v))
        | W8 =>
            let old_v := le_bytes_to_word64 (mem_read_bytes ram a 8%nat) in
            let new_v := eval_amo AW8 op old_v d in
            (BusOk old_v, mem_write_bytes ram a (word_to_le_bytes W8 new_v))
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
    (bcfg : VirtBoardConfig) (master : BusMaster) (req : BusReq) (sys : SysState)
  : BusResp * SysState :=
  if req_in_range (vb_rom_base bcfg) (vb_rom_size bcfg) req then
    let '(resp, rom') := exec_rom_step (vb_rom_base bcfg) (vb_rom_size bcfg) req (sys_rom sys) in
    (resp, mkSysState (sys_harts sys) rom' (sys_ram sys) (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys))
  else if req_in_range (vb_clint_base bcfg) (vb_clint_size bcfg) req then
    let '(resp, cl') := exec_clint_step (vb_clint_base bcfg) (vb_clint_size bcfg) (vb_num_harts bcfg) req (sys_clint sys) in
    (resp, mkSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) cl' (sys_plic sys) (sys_uart sys) (sys_blk sys))
  else if req_in_range (vb_plic_base bcfg) (vb_plic_size bcfg) req then
    let '(resp, pl') := exec_plic_step (vb_plic_base bcfg) (vb_plic_size bcfg) req (effective_plic bcfg sys) in
    (resp, mkSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys) pl' (sys_uart sys) (sys_blk sys))
  else if req_in_range (vb_uart_base bcfg) (vb_uart_size bcfg) req then
    let '(resp, ua') := exec_uart_step (vb_uart_base bcfg) (vb_uart_size bcfg) req (sys_uart sys) in
    (resp, mkSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys) (sys_plic sys) ua' (sys_blk sys))
  else if req_in_range (vb_blk_base bcfg) (vb_blk_size bcfg) req then
    let '(resp, bl') := exec_blk_step (vb_blk_base bcfg) (vb_blk_size bcfg) req (sys_blk sys) in
    (resp, mkSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys) (sys_plic sys) (sys_uart sys) bl')
  else if req_in_range (vb_ram_base bcfg) (vb_ram_size bcfg) req then
    let '(resp, rm') := exec_ram_step (vb_ram_base bcfg) (vb_ram_size bcfg) req (sys_ram sys) in
    let harts' :=
      match resp with
      | BusOk _ => snoop_all_harts bcfg master req (sys_harts sys)
      | BusFault => sys_harts sys
      end
    in
    (resp, mkSysState harts' (sys_rom sys) rm' (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys))
  else (BusFault, sys).

(** ** Executable Sv39 Address Translation *)

Fixpoint exec_sv39_ptw
    (bcfg : VirtBoardConfig) (cfg : PlatformConfig) (master : BusMaster)
    (cs : CsrState) (eff_priv : PrivilegeMode) (acc : AccessType) (va : vaddr)
    (lvl : nat) (table_ppn : Z) (sys : SysState)
  : (option (Sv39Level * word64) * option Exception) * SysState :=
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
                ((Some (svlvl, pte), None), sys1)
              else
                ((None, Some (page_fault_exc acc)), sys1)
            else
              match lvl with
              | O => ((None, Some (page_fault_exc acc)), sys1)
              | S lvl' =>
                  if pte_D pte || pte_A pte || pte_U pte then
                    ((None, Some (page_fault_exc acc)), sys1)
                  else
                    exec_sv39_ptw bcfg cfg master cs eff_priv acc va lvl' (pte_ppn pte) sys1
              end
        end
    end.

Definition exec_translate
    (bcfg : VirtBoardConfig) (cfg : PlatformConfig) (master : BusMaster)
    (cs : CsrState) (tlb : TlbState) (priv : PrivilegeMode)
    (acc : AccessType) (va : vaddr) (sys : SysState)
  : TransResult * SysState :=
  let eff := effective_priv cs priv acc in
  if negb (translation_active cs eff) then (TransOk va tlb, sys)
  else if negb (sv39_va_canonical va) then (TransFault (page_fault_exc acc), sys)
  else
    (* Deterministic schedule: perform fresh PTW (always valid in relational translate_addr) *)
    let '((ok_opt, err_opt), sys1) :=
      exec_sv39_ptw bcfg cfg master cs eff acc va 2%nat (satp_ppn (csr_satp cs)) sys
    in
    match ok_opt, err_opt with
    | Some (lvl, pte), _ =>
        let entry := mkTlbEntry (satp_asid (csr_satp cs)) (va_vpn va) lvl pte in
        (TransOk (pte_compose_paddr lvl pte va) ({[entry]} ∪ tlb), sys1)
    | None, Some exc => (TransFault exc, sys1)
    | None, None => (TransFault (page_fault_exc acc), sys1)
    end.

(** ** Executable Fetch, Load, and Store *)

Definition exec_fetch_half
    (bcfg : VirtBoardConfig) (cfg : PlatformConfig) (master : BusMaster)
    (cs : CsrState) (tlb : TlbState) (ic : ICacheState) (priv : PrivilegeMode)
    (va : vaddr) (sys : SysState) : HalfFetchRes * SysState :=
  let '(tres, sys1) := exec_translate bcfg cfg master cs tlb priv AccFetch va sys in
  match tres with
  | TransFault exc => (HalfFault exc va, sys1)
  | TransOk pa tlb' =>
      if negb (pmp_check (csr_pmp cs) priv pa W2 AccFetch) then
        (HalfFault ExcInstrAccessFault va, sys1)
      else
        match pma_check_access cfg pa W2 AccFetch false false with
        | None => (HalfFault ExcInstrAccessFault va, sys1)
        | Some _ =>
            let '(resp, sys2) := exec_bus_route bcfg master (BusLoad pa W2 RFetch) sys1 in
            match resp with
            | BusFault => (HalfFault ExcInstrAccessFault va, sys2)
            | BusOk rdata =>
                let h16 := bv_extract 0 16 rdata in
                (HalfOk h16 tlb' (icache_insert_half ic pa h16), sys2)
            end
        end
  end.

Definition exec_fetch_instr
    (bcfg : VirtBoardConfig) (cfg : PlatformConfig) (master : BusMaster)
    (h : HartState) (sys : SysState) : FetchResult * SysState :=
  if bv_bit (hart_pc h) 0 then (FetchFault ExcInstrAddrMisaligned (hart_pc h), sys)
  else
    let '(r1, sys1) :=
      exec_fetch_half bcfg cfg master (hart_csr h) (hart_tlb h) (hart_icache h)
        (hart_priv h) (hart_pc h) sys
    in
    match r1 with
    | HalfFault exc fva => (FetchFault exc fva, sys1)
    | HalfOk lo tlb1 ic1 =>
        if is_compressed lo then
          (FetchOk 2 (zext32 lo) (decode16 lo) tlb1 ic1, sys1)
        else
          let '(r2, sys2) :=
            exec_fetch_half bcfg cfg master (hart_csr h) tlb1 ic1
              (hart_priv h) (bv_add_Z (hart_pc h) 2) sys1
          in
          match r2 with
          | HalfFault exc fva => (FetchFault exc fva, sys2)
          | HalfOk hi tlb2 ic2 =>
              let w32 := bv_concat 32 hi lo in
              (FetchOk 4 w32 (decode32 w32) tlb2 ic2, sys2)
          end
    end.

Fixpoint exec_drain_sbuf
    (bcfg : VirtBoardConfig) (master : BusMaster)
    (sbuf : list StoreBufEntry) (sys : SysState) : SysState :=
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
    (tlb : TlbState) (chunks : list (vaddr * AccessWidth)) (sys : SysState)
  : MemLoadRes * list StoreBufEntry * SysState :=
  match chunks with
  | [] => (LoadOk [] tlb, sbuf, sys)
  | (va, w) :: rest =>
      let '(tres, sys1) := exec_translate bcfg cfg master cs tlb priv AccLoad va sys in
      match tres with
      | TransFault exc => (LoadFault exc va, sbuf, sys1)
      | TransOk pa tlb1 =>
          let eff := effective_priv cs priv AccLoad in
          if negb (pmp_check (csr_pmp cs) eff pa w AccLoad) then
            (LoadFault ExcLoadAccessFault va, sbuf, sys1)
          else
            match pma_check_access cfg pa w AccLoad false false with
            | None => (LoadFault ExcLoadAccessFault va, sbuf, sys1)
            | Some attrs =>
                let '(sbuf1, sys2) :=
                  match pma_mem_type attrs with
                  | MainMemory => (sbuf, sys1)
                  | IOMemory => ([], exec_drain_sbuf bcfg master sbuf sys1)
                  end
                in
                let '(resp, sys3) := exec_bus_route bcfg master (BusLoad pa w RData) sys2 in
                match resp with
                | BusFault => (LoadFault ExcLoadAccessFault va, sbuf1, sys3)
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
                    | LoadFault exc fva => (LoadFault exc fva, sbuf2, sys4)
                    end
                end
            end
      end
  end.

Fixpoint exec_store_chunks
    (bcfg : VirtBoardConfig) (cfg : PlatformConfig) (master : BusMaster)
    (cs : CsrState) (priv : PrivilegeMode) (sbuf : list StoreBufEntry)
    (tlb : TlbState) (chunks : list (vaddr * AccessWidth)) (bs : list byte) (sys : SysState)
  : MemStoreRes * SysState :=
  match chunks with
  | [] => (StoreOk sbuf tlb, sys)
  | (va, w) :: rest =>
      let n := width_bytes w in
      let chunk_bs := firstn n bs in
      let '(tres, sys1) := exec_translate bcfg cfg master cs tlb priv AccStore va sys in
      match tres with
      | TransFault exc => (StoreFault exc va sbuf, sys1)
      | TransOk pa tlb1 =>
          let eff := effective_priv cs priv AccStore in
          if negb (pmp_check (csr_pmp cs) eff pa w AccStore) then
            (StoreFault ExcStoreAccessFault va sbuf, sys1)
          else
            match pma_check_access cfg pa w AccStore false false with
            | None => (StoreFault ExcStoreAccessFault va sbuf, sys1)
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
                    | BusFault => (StoreFault ExcStoreAccessFault va [], sys3)
                    | BusOk _ =>
                        exec_store_chunks bcfg cfg master cs priv [] tlb1 rest (skipn n bs) sys3
                    end
                end
            end
      end
  end.

(** ** Executable Single-Hart Step (Using [FlocqFloatOps]) *)

Definition exec_hart_step (bcfg : VirtBoardConfig) (hid : nat) (sys : SysState) : SysState :=
  match sys_harts sys !! hid with
  | None => sys
  | Some h =>
      let cfg := board_to_platform_cfg bcfg hid in
      let irqs := derive_irqs bcfg sys hid in
      let mtime := clint_mtime (sys_clint sys) in
      let master := MasterHart hid in
      let commit_h (h' : HartState) (sys' : SysState) : SysState :=
        mkSysState (<[hid := h']> (sys_harts sys'))
          (sys_rom sys') (sys_ram sys') (sys_clint sys')
          (sys_plic sys') (sys_uart sys') (sys_blk sys')
      in
      (* 1. Drain one Store Buffer byte if non-empty (Ztso progress) *)
      match hart_sbuf h with
      | e :: rest =>
          let '(_, sys1) :=
            exec_bus_route bcfg master (BusStore (sb_addr e) W1 (zext64 (sb_byte e))) sys
          in
          commit_h (set_sbuf h rest) sys1
      | [] =>
          (* 2. Check asynchronous interrupts *)
          match select_pending_interrupt (hart_csr h) (hart_priv h) irqs with
          | Some irq =>
              commit_h (apply_trap h true (interrupt_code irq) (Z_to_bv 64 0)) sys
          | None =>
              if hart_wait h then
                if bool_decide (pending_interrupts (hart_csr h) irqs <> Z_to_bv 64 0) then
                  commit_h (set_wait h false) sys
                else sys
              else
                (* 3. Fetch & Decode *)
                let '(fres, sys1) := exec_fetch_instr bcfg cfg master h sys in
                match fres with
                | FetchFault exc fva =>
                    commit_h (apply_trap h false (exception_code exc) fva) sys1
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
                    | I_Load w signed rd rs1 imm =>
                        let va := bv_add (read_xreg h rs1) imm in
                        let '(lres, sbuf2, sys2) :=
                          exec_load_chunks bcfg cfg master (hart_csr h) (hart_priv h) [] tlb1
                            (split_access_chunks va w) sys1
                        in
                        match lres with
                        | LoadOk bs tlb2 =>
                            let val := if signed then le_bytes_to_sext64 w bs else le_bytes_to_word64 bs in
                            commit_h (retire_to (write_xreg (set_sbuf (set_tlb h1 tlb2) sbuf2) rd val) next_pc) sys2
                        | LoadFault exc fva =>
                            commit_h (apply_trap (set_sbuf h1 sbuf2) false (exception_code exc) fva) sys2
                        end
                    | I_Store w rs1 rs2 imm =>
                        let va := bv_add (read_xreg h rs1) imm in
                        let bs := word_to_le_bytes w (read_xreg h rs2) in
                        let '(sres, sys2) :=
                          exec_store_chunks bcfg cfg master (hart_csr h) (hart_priv h) [] tlb1
                            (split_access_chunks va w) bs sys1
                        in
                        match sres with
                        | StoreOk sbuf2 tlb2 =>
                            commit_h (retire_to (set_sbuf (set_tlb h1 tlb2) sbuf2) next_pc) sys2
                        | StoreFault exc fva sbuf2 =>
                            commit_h (apply_trap (set_sbuf h1 sbuf2) false (exception_code exc) fva) sys2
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
                                commit_h (apply_trap h1 false (exception_code ExcLoadAccessFault) va) sys2
                              else
                                match pma_check_access cfg pa w AccLoad true false with
                                | None => commit_h (apply_trap h1 false (exception_code ExcLoadAccessFault) va) sys2
                                | Some _ =>
                                    let '(resp, sys3) := exec_bus_route bcfg master (BusLoad pa w RData) sys2 in
                                    match resp with
                                    | BusFault => commit_h (apply_trap h1 false (exception_code ExcLoadAccessFault) va) sys3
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
                                commit_h (apply_trap h1 false (exception_code ExcStoreAccessFault) va) sys2
                              else
                                match pma_check_access cfg pa w AccStore true false with
                                | None => commit_h (apply_trap h1 false (exception_code ExcStoreAccessFault) va) sys2
                                | Some _ =>
                                    let h2 := set_reservation (set_tlb h1 tlb2) None in
                                    if reservation_matches cfg (hart_reservation h) pa then
                                      let '(resp, sys3) := exec_bus_route bcfg master (BusStore pa w (read_xreg h rs2)) sys2 in
                                      match resp with
                                      | BusFault => commit_h (apply_trap h2 false (exception_code ExcStoreAccessFault) va) sys3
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
                                commit_h (apply_trap h1 false (exception_code ExcStoreAccessFault) va) sys2
                              else
                                match pma_check_access cfg pa w AccAMO false false with
                                | None => commit_h (apply_trap h1 false (exception_code ExcStoreAccessFault) va) sys2
                                | Some _ =>
                                    let '(resp, sys3) := exec_bus_route bcfg master (BusAMO pa w op (read_xreg h rs2)) sys2 in
                                    match resp with
                                    | BusFault => commit_h (apply_trap h1 false (exception_code ExcStoreAccessFault) va) sys3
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
                            exec_load_chunks bcfg cfg master (hart_csr h) (hart_priv h) [] tlb1
                              (split_access_chunks va w) sys1
                          in
                          match lres with
                          | LoadOk bs tlb2 =>
                              let raw_v := le_bytes_to_word64 bs in
                              let val := match fw with Fp32 => box_f32 (bv_extract 0 32 raw_v) | Fp64 => raw_v end in
                              commit_h (retire_to (write_freg (set_sbuf (set_tlb h1 tlb2) sbuf2) frd val) next_pc) sys2
                          | LoadFault exc fva =>
                              commit_h (apply_trap (set_sbuf h1 sbuf2) false (exception_code exc) fva) sys2
                          end
                    | I_FStore fw rs1 frs2 imm =>
                        if negb (fp_enabled (hart_csr h)) then
                          commit_h (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw)) sys1
                        else
                          let w := match fw with Fp32 => W4 | Fp64 => W8 end in
                          let va := bv_add (read_xreg h rs1) imm in
                          let bs := word_to_le_bytes w (read_freg h frs2) in
                          let '(sres, sys2) :=
                            exec_store_chunks bcfg cfg master (hart_csr h) (hart_priv h) [] tlb1
                              (split_access_chunks va w) bs sys1
                          in
                          match sres with
                          | StoreOk sbuf2 tlb2 =>
                              commit_h (retire_to (set_sbuf (set_tlb h1 tlb2) sbuf2) next_pc) sys2
                          | StoreFault exc fva sbuf2 =>
                              commit_h (apply_trap (set_sbuf h1 sbuf2) false (exception_code exc) fva) sys2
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
                            | Some cs' => commit_h (retire_to (write_xreg (set_csr h1 cs') rd old_v) next_pc) sys1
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
                            | Some cs' => commit_h (retire_to (write_xreg (set_csr h1 cs') rd old_v) next_pc) sys1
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
                        let allowed :=
                          match hart_priv h with
                          | PrivM => true
                          | PrivS => negb (bv_bit (csr_mstatus (hart_csr h)) mstatus_TW_bit)
                          | PrivU => false
                          end
                        in
                        if allowed then
                          let enter_wait := negb (cfg_wfi_is_nop cfg) &&
                                            bool_decide (pending_interrupts (hart_csr h) irqs = Z_to_bv 64 0) in
                          commit_h (set_wait (retire_to h1 next_pc) enter_wait) sys1
                        else commit_h (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw)) sys1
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
                        (* Remaining FP arithmetic / cmp / cvt / move / class *)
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

(** ** Top-Level Deterministic Whole-Machine Step (For OCaml Runner) *)

Definition exec_sys_step (bcfg : VirtBoardConfig) (sys : SysState)
  : option SysEvent * SysState :=
  (* Flush one UART TX byte if buffered so the host console streams immediately *)
  match uart_tx_fifo (sys_uart sys) with
  | b :: rest =>
      let u := sys_uart sys in
      let u' := mkUartState (uart_rx_fifo u) rest (uart_ier u) (uart_lcr u)
                  (uart_mcr u) (uart_scr u) (uart_dll u) (uart_dlm u) in
      (Some (EvUartTx b),
       mkSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys)
         (sys_plic sys) u' (sys_blk sys))
  | [] =>
      (* Step all harts round-robin and tick CLINT *)
      let sys1 :=
        fold_left (fun s hid => exec_hart_step bcfg hid s)
          (seq 0 (vb_num_harts bcfg)) sys
      in
      let sys2 :=
        mkSysState (sys_harts sys1) (sys_rom sys1) (sys_ram sys1)
          (clint_tick (sys_clint sys1)) (sys_plic sys1) (sys_uart sys1) (sys_blk sys1)
      in
      (None, sys2)
  end.

(** Helper: check whether all harts are sleeping in WFI with no pending interrupts. *)
Definition all_harts_halted (bcfg : VirtBoardConfig) (sys : SysState) : bool :=
  forallb (fun hid =>
    match sys_harts sys !! hid with
    | None => true
    | Some h =>
        hart_wait h &&
        bool_decide (pending_interrupts (hart_csr h) (derive_irqs bcfg sys hid) = Z_to_bv 64 0)
    end
  ) (seq 0 (vb_num_harts bcfg)).

(** Helper: read hart 0 PC for diagnostics. *)
Definition hart0_pc (sys : SysState) : Z :=
  match sys_harts sys !! 0%nat with
  | Some h => bv_unsigned (hart_pc h)
  | None => 0
  end.

(** Helper: construct a [byte] from a [Z] (for OCaml loader). *)
Definition Z_to_byte (z : Z) : byte := Z_to_bv 8 z.
Definition byte_to_Z (b : byte) : Z := bv_unsigned b.
Definition Z_to_word64 (z : Z) : word64 := Z_to_bv 64 z.
