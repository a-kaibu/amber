# Amber PoC の対応命令

一覧は本 PoC が検査する符号化。オペランドの別レジスターや同じ命令の別符号化は、一覧で認めた範囲でのみ使える。命令のモデルは対象ごとのデコーダーと義務生成に共通する。

## x86-64 Linux

- 即値の `mov edi`、`mov esi`、`mov eax` はそれぞれ `bf`、`be`、`b8` にリトルエンディアンの imm32 が続く。32ビット書込みは上位32ビットをゼロにする。
- `jz`、`jnz` は `74`、`75` と符号付き rel8。SSE2 行処理には `jb` の `72` と `jmp` の `eb` が加わる。CRC32 と PNG Average/Paeth のエントリーでは `jz near` と `jnz near` の `0f 84/0f 85` rel32 だけを証明意味に使う。custom entry では unsigned carry 分岐 `jb near` / `jae near` の `0f 82/0f 83` rel32 も使え、rel8 の `72/73` は stage3 vocabulary では拒否する。Up ストリームの near 分岐は `0f 84`、`0f 85`、`0f 87`、`0f 82`、`e9` とリトルエンディアンの rel32。`call` は `e8 rel32`。`png2_span` ではSysV alignmentを保つpush/popと、既存のinc/mov/callだけで `sub_span`→`paeth_span` の順序・引数を構成する。すべての変位の基準は直後の命令。
- P2 ストリーム静的アーカイブ profile と P3 Sub 実行ファイル profile の正準 relocatable fragment では、役割間 `call` を未解決の `e8 00 00 00 00` で置く。`.rela.amber.up` の各 `R_X86_64_PC32` は opcode ではなく imm32 フィールドを指し、addend は -4 固定、合成式は `S + A - P`。object の `@` 注記はこのゼロ imm32 を含む5バイトに一致しなければならない。最終 monolithic 符号化では従来どおり解決済み変位に適用する。P2 fragment に `start` は含められない。P3 の `amber_role_start` はこの閉じた executable profile だけの内部役割シンボルであり、システム linker へ公開する入口規約ではない。
- `movzx` はバイトをゼロ拡張し、`al` のモデルは他のビットが既知の経路を要求する。PNG Average の狭い入口では、32ビットのゼロ拡張値に対して加算・論理右シフトを行い、バイトstoreで初めて下位8ビットへ切り詰める。比較・分岐には ZF と符号なし大小の条件を使う。フラグが未定義の経路は拒否する。
- `movdqu` の16バイト領域にはアラインメントを要求しない。`paddb` と `psubb` は各レーンを独立した mod 256 で計算する。スタック、入力、出力、状態の各領域は契約で分離する。

| 命令の表記 | バイト列 |
| --- | --- |
| `mov rax, rdi` | `48 89 f8` |
| `mov rdi, rax` | `48 89 c7` |
| `mov rdx, rdi` | `48 89 fa` |
| `mov rcx, rdx` | `48 89 d1` |
| `add rax, rsi` | `48 01 f0` |
| `sub rax, rsi` | `48 29 f0` |
| `test rdx, rdx` | `48 85 d2` |
| `test rcx, rcx` | `48 85 c9` |
| `inc rsi` | `48 ff c6` |
| `inc rdi` | `48 ff c7` |
| `inc rdx` | `48 ff c2` |
| `dec rdx` | `48 ff ca` |
| `dec rdi` | `48 ff cf` |
| `dec rcx` | `48 ff c9` |
| `movzx eax, byte [rsi]` | `0f b6 06` |
| `mov byte [rdi], al` | `88 07` |
| `add al, byte [rdx]` | `02 02` |
| `movzx eax, byte [rdx]` (PNG Average/Paeth entry) | `0f b6 02` |
| `movzx r8d, byte [rsi]` (`avg_span`/`avg4_span` のみ) | `44 0f b6 06` |
| `movzx r8d, byte [rdi]` (`avg_span`/`avg4_span` のみ) | `44 0f b6 07` |
| `shr eax, 1` (`avg_span`/`avg4_span` / `crc32_span`/`crc32_chunk_span`) | `d1 e8` |
| `add eax, r8d` (`avg_span`/`avg4_span` のみ) | `44 01 c0` |
| `mov byte [rdi+1], al` (`avg_span` / `paeth_span` / `crc32_span`/`crc32_chunk_span`) | `88 47 01` |
| `push rcx` | `51` |
| `push rdx` | `52` |
| `push rsi` | `56` |
| `push rdi` | `57` |
| `pop rcx` | `59` |
| `pop rdx` | `5a` |
| `pop rsi` | `5e` |
| `pop rdi` | `5f` |
| `ret` | `c3` |
| `syscall` | `0f 05` |
| `nop` | `90` |

### Up ストリームで追加した符号化

| 命令の表記 | バイト列 |
| --- | --- |
| `mov eax, esi` | `89 f0` |
| `dec eax` | `ff c8` |
| `cmp eax, 63` | `83 f8 3f` |
| `mov esi, esi` | `89 f6` |
| `mov rax, rdx` | `48 89 d0` |
| `mul rsi` | `48 f7 e6` |
| `mov qword [rdi], rax` | `48 89 07` |
| `mov qword [rdi + 16], rsi` | `48 89 77 10` |
| `xor eax, eax` | `31 c0` |
| `mov qword [rdi + 8], rax` | `48 89 47 08` |
| `mov qword [rdi + 24], rax` | `48 89 47 18` |
| `mov qword [rdi + 32], rax` | `48 89 47 20` |
| `mov qword [rdi + 40], rax` | `48 89 47 28` |
| `mov qword [rdi + 48], rax` | `48 89 47 30` |
| `mov qword [rdi + 56], rax` | `48 89 47 38` |
| `mov qword [rdi + 64], rax` | `48 89 47 40` |
| `mov qword [rdi + 72], rax` | `48 89 47 48` |
| `mov qword [rdi + 80], rax` | `48 89 47 50` |
| `movzx eax, byte [rdi + 16]` | `0f b6 47 10` |
| `mov qword [rdi + 16], rax` | `48 89 47 10` |
| `cmp byte [rdi + 18], 0` | `80 7f 12 00` |
| `cmp edx, 64` | `83 fa 40` |
| `cmp r8d, 64` | `41 83 f8 40` |
| `push rbx` | `53` |
| `push r12` | `41 54` |
| `push r13` | `41 55` |
| `push r14` | `41 56` |
| `push r15` | `41 57` |
| `sub rsp, 16` | `48 83 ec 10` |
| `mov r12, rdi` | `49 89 fc` |
| `mov r13, rsi` | `49 89 f5` |
| `mov r14, rcx` | `49 89 ce` |
| `mov r15d, edx` | `41 89 d7` |
| `mov dword [rsp], r8d` | `44 89 04 24` |
| `mov dword [rsp + 4], r9d` | `44 89 4c 24 04` |
| `xor ebx, ebx` | `31 db` |
| `cmp ebx, r15d` | `44 39 fb` |
| `mov rax, qword [r12 + 8]` | `49 8b 44 24 08` |
| `cmp rax, qword [r12]` | `49 3b 04 24` |
| `cmp ebx, dword [rsp]` | `3b 1c 24` |
| `lea rdi, [r14 + rbx]` | `49 8d 3c 1e` |
| `lea rsi, [r13 + rbx]` | `49 8d 74 1d 00` |
| `movzx edx, byte [r12 + 17]` | `41 0f b6 54 24 11` |
| `lea rdx, [r12 + rdx + 24]` | `49 8d 54 14 18` |
| `mov ecx, 1` | `b9 01 00 00 00` |
| `inc qword [r12 + 8]` | `49 ff 44 24 08` |
| `movzx eax, byte [r12 + 17]` | `41 0f b6 44 24 11` |
| `inc eax` | `ff c0` |
| `cmp al, byte [r12 + 16]` | `41 3a 44 24 10` |
| `mov byte [r12 + 17], al` | `41 88 44 24 11` |
| `inc ebx` | `ff c3` |
| `cmp dword [rsp + 4], 0` | `83 7c 24 04 00` |
| `cmp byte [r12 + 17], 0` | `41 80 7c 24 11 00` |
| `mov byte [r12 + 18], 1` | `41 c6 44 24 12 01` |
| `mov byte [r12 + 18], 2` | `41 c6 44 24 12 02` |
| `imul ebx, ebx, 65792` | `69 db 00 01 01 00` |
| `add eax, ebx` | `01 d8` |
| `add rsp, 16` | `48 83 c4 10` |
| `pop r15` | `41 5f` |
| `pop r14` | `41 5e` |
| `pop r13` | `41 5d` |
| `pop r12` | `41 5c` |
| `pop rbx` | `5b` |
| `mov byte [rdi + 18], 2` | `c6 47 12 02` |
| `mov eax, r15d` | `44 89 f8` |
| `sub eax, ebx` | `29 d8` |
| `cmp eax, 16` | `83 f8 10` |
| `mov eax, dword [rsp]` | `8b 04 24` |
| `movzx eax, byte [r12 + 16]` | `41 0f b6 44 24 10` |
| `sub eax, edx` | `29 d0` |
| `mov rax, qword [r12]` | `49 8b 04 24` |
| `sub rax, qword [r12 + 8]` | `49 2b 44 24 08` |
| `cmp rax, 16` | `48 83 f8 10` |
| `mov ecx, 16` | `b9 10 00 00 00` |
| `add qword [r12 + 8], 16` | `49 83 44 24 08 10` |
| `add eax, 16` | `83 c0 10` |
| `add ebx, 16` | `83 c3 10` |

### PNG Average bpp=1/bpp=4 の狭い32ビット符号化

`avg_span(output, input, previous, len)` は SysV の `rdi,rsi,rdx,rcx` に Up と同じ4引数を取る。r8 は引数を壊さない一時レジスタとしてだけ使い、`movzx eax, byte [rdx]` が前行バイト、`movzx r8d, byte [rdi]` が初期化済みの左出力バイト、`movzx r8d, byte [rsi]` が現在行入力バイトを32ビットへゼロ拡張する。`add eax, r8d` と `shr eax, 1` は `(left+previous)/2` を width-32 で計算し、入力加算後も `mov byte [rdi+1], al` だけが低8ビットへ切り詰める。ループ中の `rdi` は左出力バイトを指し、store displacement 1 が現在出力である。u8 で先に加算してからシフトする形、符号拡張 load、shift-left、非定数シフトは対象外である。bpp=4 では `len` を4の倍数に限定し、先頭4バイトを peel する。ループ不変量は `rsi=input[i]`、`rdx=previous[i-4]`、`rdi=output[i-4]` であり、上バイト `previous[i]` は `rdx` を一時的に4進めて load し、store も `rdi` を一時的に4進めて行う。core Wasm は memory immediate offset 4 と0を直接使う。Average/Paeth が使う非線形 bitvector DAG の部分は、ゼロ拡張、add32、1ビット論理右シフト、trunc8、定数と8ビット memory atom だけを持つ。証拠v19の完全なDAG alphabet にはこれらに加えて sub32、比較、select32、xor32、右辺定数マスク限定のand32 がある。proof/request 共有表の各 entry はトポロジー順・重複なし・到達可能な正準DAGで、等式stepとrequestは数値参照だけを持つ。構造一致は健全だが incomplete であり、結合律や carry 分解の同値変形は証明しない。

### Paeth bpp=1/bpp=4 のデータフロー符号化

`paeth_span(output, input, previous, len)` は Average と同じ SysV / core Wasm 4引数 ABI を使う。0 バイト目は `a=c=0` なので predictor が `b` に縮退し、実装は `input[0]+previous[0]` を剥がす。1 バイト目以降は分岐を取らず、ゼロ拡張バイトの 32 ビット減算、符号ビット test/cmovs による絶対差、unsigned `<=` の cmp/cmovae、最後の cmovnz/select だけで `pa<=pb && pa<=pc ? a : (pb<=pc ? b : c)` を構成する。x86-64 側は scratch として r8d-r11d を使い、`cmp x,y` の carry 不成立条件は unsigned `y<=x` を意味する。`mov`/`movzx`/cmov は flags を書かず、test/cmp/neg/add/sub の flags は機械モデルで必要な SF/ZF/CF だけを正確に更新または無効化する。長い Paeth ループをまたぐ length だけの分岐には `jz near`/`jnz near` を使う。bpp=4 でも同じ比較・select・絶対差の形を再利用し、lane だけを `i-4` に変える。x86-64 は trailing base を一時的に進める inc/dec を挟むが、inc/dec は CF を保存するため unsigned carry 条件の cmovae だけは有効のままである。SF/ZF cmov は inc/dec で無効化される。core Wasm 側は `i32.le_u` (`0x4d`) と型注釈なし `select` (`0x1b`) を Paeth entry に限定し、select のスタック順は then, else, condition である。

証拠 DAG は `Sub32`(7)、`Ult32`(8)、`Ule32`(9)、`Select32`(10) を追加する。比較は数値 0/1、select は nonzero condition で then を選ぶ width-32 演算であり、定数 folding、自己比較、zero/one が構造的に分かる条件の `select(c,1,0)` 正準化だけを行う。絶対差は小さい非負入力（バイトまたは2バイト和）に限定した `backward=0-forward; select(signbit(forward),backward,forward)` として表し、任意の wrapping u32 への一般化はしない。出力は input と predictor の width-32 加算を最後に trunc8 し、`i>=len` は元の output atom を保存する。

### zlib stored-block の分岐なし32ビット符号化

`zlib_stored_span(output,input,len)` は copy と同じ3引数 ABI を使うが、許可長は11〜27だけである。x86-64 では r8 に `len-11`、r9 に入力カーソル、r10/r11 と eax/ecx/edx を作業レジスタとして使い、入力のvalidation比較では `cmp` の unsigned above-equal 条件と `cmovae`、validity の畳込みでは `test` と `cmovnz` を使う。分岐は `len` 由来の concrete な回数だけで、入力バイトや checksum、validity の値による `jz/jnz` はない。`movzx` は入力バイトと初期化済み output scratch を32ビットへゼロ拡張し、`add` は Adler recurrence の width-32 加算、`shr eax, 8` は上位バイト抽出、store は最後に低8ビットを書く。output[0..3] は transient scratch として使われ、最終的に payload/zero で必ず上書きされる。core Wasm でも `i32.le_u` と `select` は Paeth に加えてこの entry に限定され、同じ dataflow 畳込みを行う。LEN/NLEN/checksum はデータでありループ制御ではない。`len` 以降の入力load、output byte 17以降のstore、input-dependent branch は artifact profile または region/machine-state 検査で拒否する。

`zlib2_span(output,input,len)` は同じ3引数ABIと符号化集合だけを使い、許可長を24〜32に限定する。r8には `len-24` を入れ、最初の8バイトを固定回数で処理した後、final block payload長だけ scalar loopを回す。loop counterを最初の8へ足した入力cursorは、block境界の後にfinal payload先頭 `input+20` を指すよう調整する。Adler recurrenceはこのcursor列に対して切れ目なく適用し、validationは先頭block header、final block header、checksumを同じ左から右のdataflow畳込みに追加する。出力byte0〜7はfirst payload、8〜15はfinal payloadまたは0、byte16はflagで、byte17以降は保存する。two-block側も `len` 以降の入力load、出力17以降のstore、validation/checksum依存のbranchは拒否する。

主な追加 x86-64 符号化は `mov r8,rcx` (`49 89 c8`)、`mov r9,rsi` (`49 89 f1`)、`mov r10,rdi` (`49 89 fa`)、`mov rcx,r8` (`4c 89 c1`)、`mov rdi,r10` (`4c 89 d7`)、`inc r9` (`49 ff c1`)、`mov` r32 imm32（eax/ecx/edx/r10d/r11d）、`movzx` byte `[rsi+0..7]`/`[r9+0..4]`/`[rdi+0..3]`、指定の 32ビット `mov/add/sub/cmp/test/cmov`（Sub復元の条件付き選択を含む）、および `mov byte [rdi+1/2/3/16/17], al` である。compact CRC profile を使う `png_zlib4_span`、`png_image_zlib_span`、`png_image_filter1_zlib_span`、`png_image_filter3_zlib_span`、`png_image_filter2_rows2_zlib_span`、`png_image_sub_up_rows2_zlib_span`、`png_image_sub_avg_rows2_zlib_span`、`png_image_up_paeth_rows2_zlib_span`、`png_image_sub_paeth_rows2_zlib_span`、`png_image_up_avg_rows2_zlib_span`、`png_image_avg_paeth_rows2_zlib_span`、`png_image_sub_sub_rows2_zlib_span`、`png_image_avg_avg_rows2_zlib_span` にだけ、固定8回のCRC bit loop用の `dec r10` (`49 ff ca`) と length-derived scalar を作る `mov r8d, imm32` (`41 b8 imm32`) を許可する。17バイト目の符号化を復号できるのは、範囲外writeを unsupported encoding ではなく region-access 反証として正確に報告するためであり、許可を意味しない。

### PNG IDAT envelope の分岐なし32ビット符号化

`png_idat_span(output,input,len)` は copy と同じ3引数 ABI を使い、長さ12〜28だけを許可する。r8/local3には `len-12` を入れ、type4バイトとpayloadを reflected CRC32 recurrence `(crc>>1) ^ (0xedb88320 & (0-(crc&1)))` で処理し、最後に `^0xffffffff` する。比較対象のCRCは length field を含まず、供給値はbig-endianなので、内部のlittle-endian抽出では byte3,2,1,0 の順で比較する。length/type/CRC等式は `Ule32` 両方向と `Select32`、x86では `cmp`/`cmovae`/`test`/`cmovnz`、Wasmでは `i32.le_u`/`select` で左から右へ畳む。`Xor32`(11)と変数・定数マスク限定の `And32`(12)だけを追加し、変数どうしのANDや一般PNG/inflateは対象外である。len以降の入力load、output byte17以降のstore、validation依存branchは拒否する。

### PNG IDAT + zlib stored 合成の分岐なし32ビット符号化

`png_zlib_span(output,input,len)` も同じ3引数 ABI と同じ nonlinear width-32 DAG alphabet を使い、長さ23〜39だけを許可する。最初に outer envelope を `png_idat_span` と同じ手順で検査し、その validity を独立な inner validator へ掛けるのではなく、そのまま zlib header `78 01`、final stored header、LEN/NLEN、Adler32 byte equality の左から右 fold へ通す。これは logical AND と同じ値を持つ canonical nested select である。zlib入力cursorは envelope処理後に8バイト進め、payload長は `len-23` として scalar loopを回す。loop counterは入力長だけに依存し、validationやchecksumには依存しない。Adler recurrence、payload copy、zero-fill、validity byte、保存領域の意味は zlib stored slice と同じで、len以降の入力load、output byte17以降のstore、validation依存branchは拒否する。

`png_zlib2_span(output,input,len)` も同じ ABI と DAG alphabetを使い、長さ36〜44だけを許可する。outer envelope の stream length は `len-12` で、その値から two-block zlib overhead 24を引いた `n=len-36` がfinal payload長である。zlib入力cursorは envelope処理後に8バイト進め、non-final stored header `00 08 00 f7 ff`、固定8バイトpayload、final stored header `01 n 00 ff-n ff`、final payload、Adler32をこの順に検査する。Adler recurrenceは最初の8バイトを固定回数で処理し、5バイトのfinal headerをまたいでからfinal payloadだけ scalar loopを回す。loop counterは入力長だけに依存し、validationやchecksumには依存しない。payload copyは最初の8バイトとfinal payloadを出力byte0以降へ連結し、残りを0埋めする。validityは outer envelope、両 block header、LEN/NLEN、Adler32 byte equalityを同じ左から右 fold へ通す canonical nested select で、len以降の入力load、output byte17以降のstore、validation依存branchは拒否する。

`png_zlib3_span(output,input,len)` も同じ ABI と DAG alphabetを使い、長さ47〜63だけを許可する。非圧縮payload長は `n=len-47` の0〜16で、1つの final stored-block zlib stream を exactly 3つの IDAT chunk に分ける。first chunk は固定7 stream bytes（zlib/stored header）、second chunk は `n` payload bytes、third chunk は4 Adler bytesを持つ。3つのchunkの length/type/CRC32をそれぞれ検査し、CRC recurrenceは first で固定11バイト、second で `4+n` バイト、third で固定8バイトである。payload loopは zero-tripを許し、loop counterは入力長だけに依存する。

`png_zlib4_span(output,input,len)` も同じ ABI と DAG alphabetを使い、長さ60〜64だけを許可する。payload長は `n=len-59` の1〜5で、1つの final stored-block zlib stream を exactly 4つの IDAT chunk に分ける。first chunk は固定7 stream bytes、second chunk は payload byte0だけ、third chunk は残り `n-1` payload bytes（n=1では空）、fourth chunk は4 Adler bytesを持つ。4つのchunkの length/type/CRC32をそれぞれ検査し、CRC recurrenceは first で固定11バイト、second で固定5バイト、third で `3+n` バイト、fourth で固定8バイトである。Adler/copyは input27 と input40以降の非連続なpayload fragmentをこの順に連結し、loop counterは入力長だけに依存する。len以降の入力load、output byte17以降のstore、validation依存branchは拒否する。

`png_image_zlib_span(output,input,len)` も同じ ABI と DAG alphabetを使い、長さ58〜64だけを許可する。scanline payload長は `n=len-56` の2〜8で、固定PNG signature、height1・width `n-1`・bitdepth8・color type0の IHDR、単一IDAT、final stored-block zlib stream、scanline filter byte0を検査する。IHDR CRC32は `type || data` の固定17バイト、IDAT CRC32は `type || zlib-stream` の `15+n` バイトである。implementationは prefix validation後に入力cursorを33バイト進め、以降は単一IDAT+zlib合成と同じ相対レイアウトで validation/copyを行う。scanline payloadの先頭はinput48で、filter byte0に続く `n-1` 個のgrayscale pixel byteを含む。loop counterは入力長だけに依存し、validationやchecksumには依存しない。len以降の入力load、output byte17以降のstore、validation依存branchは拒否する。

`png_image_filter1_zlib_span(output,input,len)` は同じ長さ58〜64と同じ PNG/IHDR/IDAT/zlib container を使うが、input48の filter byte は1でなければならない。input49以降の `n-1` バイトは PNG Sub filtered residual であり、valid なら output byte0以降に `recon[0]=filtered[0]`、`recon[i]=filtered[i]+recon[i-1] mod 256` を置く。implementationは復元値をレジスタまたは Wasm local に累積し、validity選択と zero-fill は input-dependent branch を使わない。invalid なら output byte0〜16は0、byte17〜63は保存である。

`png_image_filter3_zlib_span(output,input,len)` は同じ container で input48の filter byte が3（Average）の bounded row だけを扱う。height1かつbpp1なので prior row は0であり、valid なら `recon[0]=filtered[0]`、`recon[i]=(filtered[i]+floor(recon[i-1]/2)) mod 256` を置く。implementationは left predictor を width-32 dataflow で `shr`、residual加算、定数マスク255へ通し、復元の条件選択と zero-fill に input-dependent branch を使わない。invalid なら output byte0〜16は0、byte17〜63は保存である。

`png_image_filter2_rows2_zlib_span` は総長60〜64のheight2固定containerで、両行が PNG Up filter type 2 のbounded sliceである。幅 `floor((n-2)/2)` は scalar dataflow/control flow だけから求め、奇数scan payload長は exact two-row relation を満たさないため常に invalid にする。row0 residual を row1 reconstruction の above input として保持し、row-major pixel output、zero-fill、byte16 validity、byte17〜63保存を検査する。追加の狭い x86-64 符号化は `shr ecx,1`、`movzx edx, byte [rsi]`/`[r10]`、`inc r10`、`mov r10,rsi`、`sub ecx,edx` である。`png_image_sub_up_rows2_zlib_span` では加えて、row0 reconstruction accumulator を保持する狭い `mov r9d,eax` (`41 89 c1`) と `mov eax,r9d` (`44 89 c8`) を許可する。`png_image_sub_avg_rows2_zlib_span` ではさらに、memory-carried row1 byte recurrence のための `movzx eax, byte [rdi]` (`0f b6 07`)、row0 accumulator 更新の `add r9d,edx` (`41 01 d1`)、および modulo-256 reduction の `and r9d,255` (`41 81 e1 ff 00 00 00`) を許可する。`png_image_up_paeth_rows2_zlib_span` では、固定4096-byte entryに収めるため、flagsを必要としない箇所で使う同レジスタ限定の `xor eax,eax`/`xor ecx,ecx`、row0/row1 cursor の狭い mov/load/store displacement、Paeth subtraction/absolute-value/conditional-select forms、および最大2回の Paeth iteration を width 別 scalar exit へつなぐ unconditional near jump を許可する。`xor` zeroing は同じレジスタ同士の場合に限り machine 側で scalar zero immediate と同じ値として扱い、cmp/test の flags をまたぐ位置では使わない。`png_image_sub_paeth_rows2_zlib_span` ではさらに、reconstructed row0 を output scratch byte9〜11に保持するための `mov rsi,rdi`、`mov byte [rdi+9],al`、`movzx edx, byte [rdi+9]`、`movzx eax, byte [rdi+8]` を許可する。`png_image_up_avg_rows2_zlib_span` は既存の Average shift/mask と memory-carried row1 byte recurrence を再利用し、row0 Above input を residual atom から直接読む。`png_image_avg_paeth_rows2_zlib_span` は Sub-Paeth の output-scratch row0 保持と Paeth forms を再利用し、row0 loop のみ `shr eax,1` 付き Average recurrence へ変える。`png_image_sub_sub_rows2_zlib_span` は Sub-Up と同じ register-carried accumulator recurrenceを row1 にも使い、row0 の再導出を行わない。`png_image_avg_avg_rows2_zlib_span` は Sub-Average の register-carried forms を再利用し、row0 loop と row1 の row0 再導出の両方で accumulator を `shr eax,1` してから足す Average recurrence へ変え、row0 filter type 3 を要求する。

`png_image_sub_up_rows2_zlib_span` は総長60〜64のheight2固定containerで、row0 が PNG Sub filter type 1、row1 が PNG Up filter type 2 のbounded sliceである。row0 を `recon[0]=residual[0]`、`recon[i]=(residual[i]+recon[i-1]) mod 256` で復元し、その reconstructed row0 を row1 Up predictor の above input として使う。奇数scan payload長は invalid であり、row-major pixel output、zero-fill、byte16 validity、byte17〜63保存を検査する。

`png_image_sub_avg_rows2_zlib_span` は同じ height2 containerで、row0 が PNG Sub filter type 1、row1 が PNG Average filter type 3 のbounded sliceである。row1 は `recon[i]=(residual[i]+floor((left+row0[i])/2)) mod 256` で復元し、left は0または直前の reconstructed row1 byte である。implementation は次の row1 byte の left predictor として使うまで直前 byte を unconditional recurrence のまま output memory に保持し、その後で select(valid,pixel,0) へ上書きする。これにより追加の永続レジスタなしで unconditional byte recurrence を exact に読める。奇数scan payload長は invalid であり、row-major pixel output、zero-fill、byte16 validity、byte17〜63保存を検査する。

`png_image_up_paeth_rows2_zlib_span` は同じ height2 containerで、row0 が PNG Up filter type 2、row1 が PNG Paeth filter type 4 のbounded sliceである。row0 は implicit above row が0なので residual そのものであり、row1 は left/above/upper-left から PNG Paeth predictor を選び、`recon[i]=(residual[i]+predictor) mod 256` で復元する。implementation は Paeth loopを最大2回へ展開し、width1/2/3のscalar exitごとに zero-fill count 14/12/10を与える。validity byteは output byte16へ書き、row1 maskでは byte roundtrip の `zext32(trunc8(validity))` として読む。奇数scan payload長は invalid であり、row-major pixel output、zero-fill、byte16 validity、byte17〜63保存を検査する。

`png_image_sub_paeth_rows2_zlib_span` は同じ height2 containerで、row0 が PNG Sub filter type 1、row1 が PNG Paeth filter type 4 のbounded sliceである。row0 を Sub recurrence で復元し、その reconstructed byte を row1 Paeth の above/upper-left input として使う。implementation は row0 byteを output scratch byte9〜11へ unconditional に保持し、Paeth reconstructionが済んでから最終 output maskとzero-fillで消す。byte store/load roundtripは canonical recurrenceの `trunc8/zext32` shapeと一致させる。奇数scan payload長は invalid であり、row-major pixel output、zero-fill、byte16 validity、byte17〜63保存を検査する。

`png_image_up_avg_rows2_zlib_span` は同じ height2 containerで、row0 が PNG Up filter type 2、row1 が PNG Average filter type 3 のbounded sliceである。row0 は implicit above row が0なので residual そのものであり、row1 は `recon[i]=(residual[i]+floor((left+row0[i])/2)) mod 256` で復元する。implementation は Sub-Average と同じ memory-carried row1 byte recurrence を使うが、above input は reconstruct済み row0 ではなく input residual atom から直接読む。奇数scan payload長は invalid であり、row-major pixel output、zero-fill、byte16 validity、byte17〜63保存を検査する。

`png_image_avg_paeth_rows2_zlib_span` は同じ height2 containerで、row0 が PNG Average filter type 3、row1 が PNG Paeth filter type 4 のbounded sliceである。row0 は `recon[i]=(residual[i]+floor(recon[i-1]/2)) mod 256` の recurrence であり、その reconstructed byte を row1 Paeth の above/upper-left input として使う。implementation は Sub-Paeth と同じ output scratch byte9〜11への unconditional row0 保持と byte store/load roundtripを使い、row0 loopで left byteを `shr eax,1` してから residual に加える。奇数scan payload長は invalid であり、row-major pixel output、zero-fill、byte16 validity、byte17〜63保存を検査する。

`png_image_sub_sub_rows2_zlib_span` は同じ height2 containerで、両行とも PNG Sub filter type 1 のbounded sliceである。row1 は above inputを持たず、row0 と同じ独立した horizontal recurrence `recon[i]=(residual[i]+recon[i-1]) mod 256` で復元する。implementation は Sub-Up と同じ register-carried accumulator forms を使い、row0 loopと同じ body を row1 loopでも繰り返す。奇数scan payload長は invalid であり、row-major pixel output、zero-fill、byte16 validity、byte17〜63保存を検査する。
`png_image_avg_avg_rows2_zlib_span` は同じ height2 containerで、両行とも PNG Average filter type 3 のbounded sliceである。row0 は bpp=1/no-above の recurrence `recon[i]=(residual[i]+floor(recon[i-1]/2)) mod 256` で復元し、row1 は復元済み row0 を above input に使う `recon[i]=(residual[i]+floor((recon1[i-1]+row0[i])/2)) mod 256` で復元する。implementation は Sub-Average の register-carried forms を使い、row0 loop と row1 loop内の row0 再導出に half-shift を挿入する。奇数scan payload長は invalid であり、row-major pixel output、zero-fill、byte16 validity、byte17〜63保存を検査する。

`png_zlib_split_span(output,input,len)` も同じ ABI と DAG alphabetを使い、長さ36〜51だけを許可する。非圧縮payload長は `n=len-35` の1〜16で、1つの final stored-block zlib stream を exactly 2つの IDAT chunk に分ける。first chunk は固定長8で stream byte0〜7（headerとpayload byte0）を持ち、second chunk は長さ `3+n` で stream byte8以降（残りpayloadとAdler32）を持つ。両chunkについて length/type/CRC32 equality を左から右へ畳み、first envelope、second envelope、zlib header、Adler32の順に同じ validity へ通す。CRC recurrenceは first chunkでは固定12バイト、second chunkでは `7+n` バイトである。Adler recurrenceは input15の payload byte0を処理してから、chunk boundaryをまたいで input28以降の残り `n-1` バイトを scalar loopで処理する。loop counterは入力長だけに依存し、validationやchecksumには依存しない。payload copyも同じ境界をまたいで連結し、残りを0埋めする。len以降の入力load、output byte17以降のstore、validation依存branchは拒否する。

### CRC32 の狭い32ビット符号化

これらは `crc32_span` と `crc32_chunk_span` だけで検査する。`crc32_chunk_span` でも符号化集合は同じで、固定4バイトtypeを unroll し、各typeバイト後に総長を decrement してから残りのdata loopへ進む。32ビット書込みが上位32ビットをゼロにするx86-64の通常意味を使い、xor、定数マスク、論理シフト、ゼロ/1マスクのnegによる複製だけをGF(2)線形としてモデルする。変数依存どうしのANDや一般のnegは対応外である。

| 命令の表記 | バイト列 |
| --- | --- |
| `mov rcx, rax` | `48 89 c1` |
| `and ecx, 1` | `83 e1 01` |
| `and ecx, imm32` | `81 e1` + little-endian imm32 |

`83 /4 ib` の imm8 は x86-64 ではオペランド幅へ符号拡張される。したがって `83 e1 ff` は `and ecx, 255` ではなく `and ecx, 0xffffffff` であり、255 のような符号なしバイトマスクは imm32 形式（`81 /4 id`）でのみ表せる。モデルは `83` 形式を CPU と同じ符号拡張として復号し、符号器は 0〜127 に収まらない即値へ短い形式を選ばない。全許可符号化は独立デコーダー（iced-x86）との照合テストで CPU 意味と一致を検査する。
| `neg ecx` | `f7 d9` |
| `shr eax, 1` | `d1 e8` |
| `shr eax, imm8` (2〜31) | `c1 e8` + imm8 |
| `xor eax, ecx` | `31 c8` |
| `not eax` | `f7 d0` |
| `mov byte [rdi+1/2/3], al` | `88 47 01/02/03` |
| `jz near` / `jnz near` | `0f 84/0f 85` + rel32 |
| `jb near` / `jae near` (custom entry) | `0f 82/0f 83` + rel32 |

### SSE2 行処理の符号化

| 命令の表記 | バイト列 |
| --- | --- |
| `cmp rcx, 16` | `48 83 f9 10` |
| `movdqu xmm0, [rsi]` | `f3 0f 6f 06` |
| `movdqu xmm1, [rdx]` | `f3 0f 6f 0a` |
| `paddb xmm0, xmm1` | `66 0f fc c1` |
| `psubb xmm0, xmm1` | `66 0f f8 c1` |
| `movdqu [rdi], xmm0` | `f3 0f 7f 07` |
| `add rsi, 16` | `48 83 c6 10` |
| `add rdx, 16` | `48 83 c2 10` |
| `add rdi, 16` | `48 83 c7 10` |
| `sub rcx, 16` | `48 83 e9 10` |

## core Wasm

| 分類 | opcode と即値 |
| --- | --- |
| locals | `20` get、`21` set、`22` tee と u32 LEB |
| 定数 | `41` i32、`42` i64 と正規符号付き LEB |
| 比較 | `45` i32.eqz、`46` i32.eq、`4b` i32.gt_u、`51` i64.eq、`56` i64.gt_u |
| 算術・ビット | `6a/6b/6c` i32 add/sub/mul、`72` i32.or、`7c/7d/7e/80` i64 add/sub/mul/div_u、`ad` i64.extend_i32_u。`avg_span`/`avg4_span` では `76` i32.shr_u を定数カウントに限ってモデルし、`paeth_span`/`paeth4_span` では `4d` i32.le_u と `1b` select を追加し、`png2_span` では direct call による部品合成だけを行う。`crc32_span`/`crc32_chunk_span` では `71` i32.and、`73` i32.xor、`76` i32.shr_u を追加し、ANDは定数マスク側が必要、subによる複製はゼロ/1入力に限定する |
| メモリ | `2d` load8_u、`3a` store8、`29` i64.load、`37` i64.store。align 0 と u32 LEB offset |
| 制御 | `03 40` loop、`04 40` if、`0d` br_if と u32 LEB depth、`0b` end、`0f` return、`01` nop。固定 WASI errno guard では明示 trap の `00` unreachable を `_start` に限って認める |
| 呼出し | `10` と u32 LEB 関数インデックス |
| スタック | `1a` drop。狭い WASI 本文では符号化できるが、errno guard の証明対象は errno を捨てず分岐と trap へ使う |

LEB は正規符号化を要求する。結果なしブロック、固定した関数型とローカル、固定1ページのリニアメモリを検査する。アドレスの有効性はページ全体と、個別の入力・出力・workspace 領域の両方に依存する。

### WASI fd_write errno guard の import/data 形

`wasi.stdout-fd-write-2iov-errno-guard.v1` だけは core Wasm のモジュール形を次のように拡張する。type 0 は `(i32,i32,i32,i32)->i32`、type 1 は `()->()`。import section は `wasi_snapshot_preview1.fd_write` の関数import1つだけで type 0 を参照し、関数インデックス0を占める。定義 `_start` は関数インデックス1として export されるため、ソース構文は `call_import wasi_snapshot_preview1.fd_write` とし、符号化は `10 00` 固定である。memory export はインデックス0、min=max=1ページ。data section は active segment1つだけで、オフセット式は `i32.const 0; end`、内容は35バイトの固定画像 `[18 00 00 00][06 00 00 00][1e 00 00 00][05 00 00 00][00×8]amber-wasi
` である。

意味モデルは fd_write の errno 結果を Preview1 の閉じた有効タグ域 0〜76 の concrete 値として扱い、各値について `_start` 全体を実行する。義務は77件あり、各ケースで順序付きイベントがちょうど1回の `fd_write(fd=1, iovs=0, iovs_len=2, nwritten=16)` であること、errno 0 だけ正常 return、1〜76 では `unreachable` による明示 trap になることを照合する。`unreachable` はパス枝刈りではなく、観測対象の終端である。errno を使う算術や制御は concrete 値のもとで意味を持つが、load/store のアドレスまたは値として観測する一般メモリ経路は unsupported。固定 stdout プロファイルにはゲストから読める論理入力・出力領域を作らず、一般のリニアメモリ意味論は持たない。errno の有効域、固定画像、ホスト書込み範囲は証拠 binding の前提に明示する。errno 0 は要求が受理されたことだけを表し、`nwritten == 11`、全バイト配送、部分書込み完了を証明しない。

## 対応外の範囲

間接呼出し、再帰、任意の既存オブジェクトの取込み、一般的な命令や再配置、実行時の命令変更、Wasm SIMD、AVX 系の自動検出、x86-64 Linux と core Wasm 以外の実行モデルはこの PoC の対応外。CRC chunk 契約は固定4バイトtype接頭辞つき単一片だけを扱い、type文字の合法性、chunk長フィールド、複数chunk走査、streaming、完全なPNG構文は対応外。WASI は前節の fd_write errno guard だけに限定し、`proc_exit`、args/environ、poll、他の fd、3個以上・可変長 iovec、部分書込み完了、errno 名や人間向け意味の解釈、nwritten やバイト配送の証明、その他の Preview1 関数と Component Model は対応外である。動的 ELF は内部参照が位置独立で、外部依存と再配置表を持たない構成に限定する。

- [Intel の命令リファレンス](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html)
- [WebAssembly の命令符号化](https://webassembly.github.io/spec/core/binary/instructions.html)
