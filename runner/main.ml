(* rocq-vm Native OCaml Runner Shell
   Executes compiled RISC-V binaries on the extracted Rocq RVA20S64 + Ztso
   QEMU virt semantics backed by OCaml Bytes.t + Int64.t FastMem. *)

open Rocq_vm

let rec nat_of_int n =
  if n <= 0 then O else S (nat_of_int (n - 1))

let rec pos_of_int64 n =
  if Int64.equal n 1L then XH
  else if Int64.equal (Int64.logand n 1L) 0L then
    XO (pos_of_int64 (Int64.shift_right_logical n 1))
  else
    XI (pos_of_int64 (Int64.shift_right_logical n 1))

let z_of_int64 n =
  if Int64.equal n 0L then Z0
  else if Int64.compare n 0L > 0 then Zpos (pos_of_int64 n)
  else Zneg (pos_of_int64 (Int64.neg n))

let rec int64_of_pos = function
  | XH -> 1L
  | XO p -> Int64.shift_left (int64_of_pos p) 1
  | XI p -> Int64.logor (Int64.shift_left (int64_of_pos p) 1) 1L

let int64_of_z = function
  | Z0 -> 0L
  | Zpos p -> int64_of_pos p
  | Zneg p -> Int64.neg (int64_of_pos p)

let file_size path =
  let ic = open_in_bin path in
  let len = in_channel_length ic in
  close_in ic;
  len

let starts_with ~prefix s =
  let lp = String.length prefix in
  String.length s >= lp && String.sub s 0 lp = prefix

let () =
  let bin_path = ref "" in
  let dtb_path = ref "" in
  let disk_path = ref "" in
  let num_harts = ref 1 in
  let ram_mb = ref 128 in
  let max_steps = ref 500000 in
  let entry_hex = ref "0x80000000" in
  let test_mode = ref false in
  let usage =
    "Usage: rocq-vm-run <binary.bin> [--dtb <file>] [--disk <fs.img>] [--harts N] [--ram-mb N] [--max-steps N] [--entry 0x80000000] [--test-mode]"
  in
  let specs = [
    ("--dtb", Arg.Set_string dtb_path, "Optional DTB file loaded into Boot ROM (0x1000)");
    ("--disk", Arg.Set_string disk_path, "Optional backing disk image for virtio-blk");
    ("--harts", Arg.Set_int num_harts, "Number of harts (default: 1)");
    ("--ram-mb", Arg.Set_int ram_mb, "RAM size in MiB (default: 128)");
    ("--max-steps", Arg.Set_int max_steps, "Maximum simulation steps (default: 500000)");
    ("--entry", Arg.Set_string entry_hex, "Entry PC / load address in hex (default: 0x80000000)");
    ("--test-mode", Arg.Set test_mode, "Exit 0 on UART 'PASS', exit 1 on UART 'FAIL'/timeout/halt");
  ] in
  Arg.parse specs (fun s -> bin_path := s) usage;
  if !bin_path = "" then (
    prerr_endline usage;
    exit 2
  );
  let entry_addr = Int64.of_string !entry_hex in
  let ram_bytes = Int64.mul (Int64.of_int !ram_mb) 1048576L in
  let bcfg = qemu_virt_config (nat_of_int !num_harts) (z_of_int64 ram_bytes) in

  (* O(1) native Bytes.t backing stores for Boot ROM, RAM, and virtio-blk disk *)
  let rom0 = Fast_mem.create 0x1000L 0xF000L in
  let rom1 = if !dtb_path <> "" then Fast_mem.load_file rom0 0x1000L !dtb_path else rom0 in

  let ram0 = Fast_mem.create 0x80000000L ram_bytes in
  let ram1 = Fast_mem.load_file ram0 entry_addr !bin_path in

  let (disk1, disk_sectors) =
    if !disk_path <> "" then (
      let sz = file_size !disk_path in
      let sectors = Int64.of_int ((sz + 511) / 512) in
      let d0 = Fast_mem.create 0L (Int64.mul sectors 512L) in
      (Fast_mem.load_file d0 0L !disk_path, sectors)
    ) else
      (Fast_mem.create 0L 0L, 0L)
  in

  let sys0 =
    init_exec_sys_state bcfg (z_to_word64 (z_of_int64 entry_addr))
      rom1 ram1 disk1 (z_of_int64 disk_sectors)
  in
  let line_buf = Buffer.create 64 in
  let rec loop step sys =
    if step >= !max_steps then (
      flush stdout;
      let pc = int64_of_z (exec_hart0_pc sys) in
      Printf.eprintf "[rocq-vm] max steps (%d) reached at PC=0x%016Lx\n%!" !max_steps pc;
      if !test_mode then exit 1 else exit 0
    ) else (
      let (ev, sys') = exec_sys_step bcfg sys in
      match ev with
      | Some (EvUartTx b) ->
          let code = Int64.to_int (int64_of_z (byte_to_Z b)) land 0xFF in
          let ch = Char.chr code in
          print_char ch;
          flush stdout;
          if ch = '\n' then (
            let line = String.trim (Buffer.contents line_buf) in
            Buffer.clear line_buf;
            if !test_mode then (
              if line = "PASS" then exit 0
              else if starts_with ~prefix:"FAIL" line then exit 1
            )
          ) else if ch <> '\r' then
            Buffer.add_char line_buf ch;
          loop (step + 1) sys'
      | _ ->
          if exec_all_harts_halted bcfg sys' then (
            flush stdout;
            if !test_mode then (
              let pc = int64_of_z (exec_hart0_pc sys') in
              Printf.eprintf "[rocq-vm] halted without PASS at PC=0x%016Lx\n%!" pc;
              exit 1
            ) else exit 0
          ) else
            loop (step + 1) sys'
    )
  in
  loop 0 sys0
