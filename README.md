# Amber Machine PoC

Amber の machine-first 処理系です。最終成果物から検証義務を導出し、独立した監査器で証拠を検査します。

- [対応範囲と検証結果](ACCEPTANCE.md)
- [旧処理系](https://github.com/a-kaibu/amber-old)

## 起点と再利用

起点は `ec46f9e8eb58aece21b2fb1cbcb1b5d775a7d38e`。既存の Windows ネイティブの作業環境で開始した。既存の Rust 実行器には `gate`、証明証拠の検査、入力再生があり、Amber のバックエンドには静的 ELF 出力がある。既存の証明入力はソースとコンパイラの IR に結び付く。この PoC は最終ファイルの命令を読み直して義務を導出するため、既存の処理系と別の Rust crate にした。証拠と実行テストを分ける設計、表示用の JSON、ELF の固定配置は既存資産を参考にした。

## 実行の流れ

Rust 1.100.0、Python 3.11 以降、Node 26.14.0 で確認する。Rust はツールのビルドに使う。Node と Python は実行試験に使う。x86-64 Linux 上でテストを全部実行すると配布ゲートも検査できる。

Windows に Visual Studio Build Tools がなくても、rustup の `x86_64-pc-windows-gnullvm` ツールチェーンでは同梱の `rust-lld` でビルドできる。リポジトリの `.cargo/config.toml` がこのターゲットの linker を選ぶ。

```powershell
rustup toolchain install 1.100.0-x86_64-pc-windows-gnullvm --profile minimal --component rust-mingw
cargo +1.100.0-x86_64-pc-windows-gnullvm build --release --locked
```

```sh
cargo build --release --locked
python3 tests/p0.py \\
  --tool target/release/amber-machine \\
  --prover target/release/amber-prover \\
  --node "$(command -v node)" --out target/p0
```

テストは候補、レイアウト、証拠、実行記録、反例を指定先に保存する。Windows で開発する場合は `--tool`、`--prover`、`--node` に各実行ファイルの絶対パスを渡す。Windows だけで実行した試験は Linux 実行を `not_run` と記録する。Linux CI の成果物と実行記録を揃えれば Windows 上でゲートを再監査できる。Wasm は同じ最終モジュールを Node の WebAssembly エンジンで実行する。Linux では最終 ELF を通常のローダーで起動し、同じファイルを RX マップして関数入口に境界入力を渡す。

```text
amber-machine check SOURCE
amber-machine build SOURCE TARGET OUTPUT
amber-machine verify ARTIFACT LAYOUT LOCK GENERATOR PROOF [--fuel N] [--timeout-ms N] [--trust TRUST] [--sign-key SECRET_KEY]
amber-machine audit ARTIFACT LAYOUT LOCK PROOF [--trust TRUST]
amber-machine model ARTIFACT LAYOUT LOCK INPUT
amber-machine replay ARTIFACT LAYOUT LOCK RECORD [--trust TRUST]
amber-machine gate ARTIFACT_DIR LOCK CORPUS [--trust TRUST]
amber-machine keygen SECRET_KEY PUBLIC_KEY [--roles proof,model_test,engine_test,ffi_test]
amber-machine sign INPUT SECRET_KEY OUTPUT
amber-machine trust OUTPUT PUBLIC_KEY...
```

`build` は候補と `.layout.json` を出力する。承認する契約とターゲットは別入力の `examples/contract-set.json` で選ぶ。`verify` は独立したプロセスで `amber-prover` を起動する。`audit` は候補を読んで義務を再導出し、証拠を自分で検査する。Go、LLVM のプログラム向けコード生成、外部リンカー、外部ソルバーは通常の符号化・リンクと監査の経路に含まれない。

### 証拠と実行記録の発行者認証

`keygen` は Ed25519 の発行者鍵と検証鍵を出力し、`trust` は1個以上の検証鍵から信頼集合を作る。検証鍵には `proof`、`model_test`、`engine_test`、`ffi_test` の役割があり、`keygen ... --roles proof,model_test` のように限定できる。`sign` は整数のみを含む JSON 記録を `amber-canonical-json-v1` で正規化して署名し、最上位に `attestation` を追加する。`verify ... --sign-key` は証拠または反例記録へ発行者署名を付ける。`audit`、`replay`、`test`、`gate` に `--trust` を渡すと、証拠・反例記録・モデル/エンジン/FFI/ワークスペース試験記録に、用途に適した役割を持つ信頼済み発行者の署名があることを先に検査する。署名は JSON の正規形に対するもので、インデントやオブジェクトキー順の差だけでは無効にならない。

署名は後方互換のため既定では任意だが、署名付き記録を信頼集合なしで監査することはない。契約セットに `"require_attestation": true` を置くと、対応するポリシーに結び付く監査・再生・ゲートでは `--trust` が必須になる。信頼集合を渡した場合は署名の省略、別鍵、役割違い、payload digest の不一致、本文改変を拒否する。秘密鍵は署名側だけに置き、信頼集合には公開鍵と役割だけを入れる。

`replay` は記録した入口、長さ、入力バッファー、初期状態を使ってモデル上で命令を実行する。契約違反の値が確認できるか、同じ命令位置で同じ実行時の違反に到達した場合に `model_replayed: true` を返す。具体的な入力で再現できない診断には反例ファイルを出力しない。

## 第三者の証拠による帰納的検証（custom 証明書生成）

任意の custom entry に、利用者が書いた不変条件・measure・対応付けを渡して帰納的証明書を発行できる。生成は証拠を検査してから行い、検証できない証拠の証明書は発行されない。

```text
amber-certgen custom ENTRY SOURCE INPUT_CERT CONTRACT_CERT [BODY]
```

証明書・監査契約・証拠入力はすべて deterministic CBOR(RFC 8949 §4.2.1)で、論理項は文書全体で構造的に hash-consing された DAG(項アリーナ)として保持される。形式仕様は CDDL で `docs/cbor-format.md` に定義する。項は子を再帰的に抱えるのではなくノード番号で参照し、子は親より先に現れる(位相順)。人間・LLM 向けの確認には `amber-machine inspect FILE` が表形式を保った JSON を出す。

| フィールド | 内容 |
| --- | --- |
| `evidence` | ループ証拠。`head`(CFG ブロック)、`iter`(反復変数名)、`bounds`(不変条件の境界)、`nats`/`bvs`/`memory`(レジスタ・メモリ対応)、`measure`(終了尺度)、`measure_lower`(従来型式、検査器は参照しない) |
| `bindings` | ABI 対応付け。`[{"reg": 7, "term": ...}]` — 入口レジスタが運ぶ自然数パラメータ |
| `regions` | メモリ領域。`memory`/`base`/`length`/`readable`/`writable`/`initialized` |
| `postcondition` | バイト単位の出力要件 `[{"offset": 0, "term": ...}]`。範囲等価のときは省略し `memory_postcondition` を使う |
| `output_base` | 出力領域のベース項 |
| `memory_postcondition` | コピー範囲の事後条件 `[{"dst","src","len"}]` |

制約と注意:

- 証拠は発行前に `audit` で検証され、失敗時は verdict と理由付きで拒否される(証明書は出力されない)
- 出力要件が byte でも範囲でもない契約は検証できない
- ループを持つ entry には不変条件が必要。ループなし・call なしの直線コードでは evidence の内容は使われないが形だけは必要
- `callees` フィールドに callee 名とその証拠を与えると合成経路になる。各 callee は発行前に監査で再帰的に検証され、caller の証明書はリンク済みテキスト全体と入れ子の callee 証明書を束縛する。callee のエフェクト(読み書き領域・コピー・レジスタ結果)は生成された callee 契約から機械導出され、注釈は受け付けない
- call を含む合成では、callee が返す整数結果は呼出し側の実引数でインスタンス化され、callee のコピーはソースがスコープ内の接頭辞出力範囲と正確に一致すれば初期メモリへ連鎖する。`scratch len` で宣言した読み書き領域も合成できるが、コピー引数の前向き非交差と未一致ソースの pristine 証明を要求する(strict provenance)。アリーナ式配置(`arena + n` などの構造的オフセット)では非交差は線形に決定できる
- ループ本体から検証済み callee を呼ぶ形も検証できる。`examples/copyloop.amber` は1バイトずつ copy helper を呼ぶコピーループで、不変条件「i 反復時点で i バイトコピー済み」の保持は、不変条件の接頭辞と callee の新しいコピーの**正確な隣接合成**(両メモリで隣り合う2つのコピー接頭辞は連結 union になる — バイト等価の連結で近似なし)で証明される。独立監査 verified、負例(1バイト長い不変条件)は生成時拒否。整数結果を返す helper をループで呼ぶ形(rowsum)も監査機構で検証できる。ループ不変条件は caller の語彙で書き、callee の結果インスタンス化と構造的に一致する必要がある(畳込みの再結合のような fold algebra は行わない)。callee が書くレジスタに不変条件の事実を置くと clobber で失われるため、保存レジスタを使うこと。行ごと fold のような入れ子の fold は現行の spec 語彙では書けないため、rowsum 形のユーザーレベル契約は今後の言語拡張である
- 項の変数名は証拠内で一貫させること。検査器は証拠の変数を契約のパラメータと対応付けて使う

例: `examples/byte-sum-certificate.cbor` の証拠部と `examples/byte-sum-audit-contract.cbor` の abi/regions/output bytes/output base が、そのまま入力文書の各フィールドに対応する。`tests/certdoc.py` は文書の decode・再 encode・構造的変更を行う参照実装で、証拠入力の作成にも使える。

## 形式検証の範囲

| 対象 | 入口 | 保証する性質 |
| --- | --- | --- |
| x86-64 Linux 静的 ELF | `start` | Linux の初期スタック条件から、相対 call で到達した `add` の戻り値を終了コードに渡して 1 を返す |
| x86-64 Linux 静的 ELF | `add`、`copy` | SysV AMD64 ABI 下での全 u64 加算と、0〜8 バイトのコピー |
| core Wasm | `add`、`copy` | i64 加算の全入力と、wasm32 の論理領域に対する 0〜8 バイトのコピー |
| WASI Preview1 fd_write errno guard | `wasi_start` | 固定メモリイメージからちょうど1回の `fd_write(fd=1, iovs=0, iovs_len=2, nwritten=16)` 要求を行い、errno 0 だけ return、1〜76 では明示 trap する |

コピーは、長さ以上の有効で非重複な領域、入力の初期化、呼出し中の寿命と排他、領域内と許可した一つ先のポインター計算がラップしないことを前提にする。長さゼロのポインターは参照しない。モデルは全バイト値を記号で保ち、各長さで書込み量、書き込んだ値、未使用部分の保存を確認する。制御フローは有限の各長さを実際の命令でたどり、残った実行経路を `unknown` にする。

証拠形式は有限の義務向けに選んだ。加算は mod 2⁶⁴ のアフィン式、コピーは記号バイトを用いる。別プロセスが差分ゼロの係数または一致するバイトを証拠として返し、独立検査は最終バイト列から再生成した義務に対して各規則を照合する。加算を減算に置き換えた場合は新しい成果物の digest に結び付く反例を保存し、モデルと各実行環境で再生できる。証拠 v19 はこれらに加え、WASI fd_write errno guard の errno、順序付き host event、終端を `checked_wasi_errno_case` で完全に照合する。一般のビットベクトルや SMT/LRAT は対象外。Up の有限長の証拠と帰納ステップは後述。

信頼基盤にはデコーダー、Wasm 部分集合の型検査、ELF ローダーの解釈、命令モデル、義務生成、証拠規則の検査が含まれる。コーパスは承認済み契約セットが digest で固定する。証拠と実行記録は Ed25519 の発行者署名を検査できる。署名の検査に使う公開鍵集合そのものは信頼入力であり、契約セットで `require_attestation` を有効にした場合は信頼集合なしの監査とゲートを拒否する。

## P0 の命令とロードの部分集合

- x86-64 は `mov rax,rdi`、`mov rdi,rax`、`mov edi/esi/eax,imm32`、`add/sub rax,rsi`、`test rdx,rdx`、`jz/jnz rel8`、`call rel32`、`ret`、`movzx eax,byte [rsi]`、`mov byte [rdi],al`、`inc rsi/rdi`、`dec rdx`、`nop`、Linux `exit` の明示的な `syscall` を扱う。許可する正確な符号化は `src/native.rs` にある。モデルが読み取るフラグは ZF。ELF は固定ベースの単一 RX `PT_LOAD` で、配置と rel8/rel32 の計算は内部リンカーが行う。
- Wasm は `local.get/set/tee`、小さい `i32.const`、32/64 ビットの `add/sub`、`i32.eqz`、`i32.load8_u/store8`、結果なしの `if/loop`、ループ向けの `br_if`、`return/end`、`nop` を扱う。P0 のシグネチャは加算とコピーの2つ。P0 では import、追加 locals、メモリ拡張を使わない。固定 WASI stdout 例だけが後述の単一 WASI import、errno 分岐、明示 `unreachable` trap、active data segment を使う。
- ソースでは一行に一命令を記述する。ラベルと明示的な相対参照を解決し、`@` に続く 16 進符号化があればリンク後に一致を検査する。曖昧な命令拡張は行わない。

参照資料
[Intel の命令リファレンス](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html)
[x86-64 psABI](https://gitlab.com/x86-psABIs/x86-64-ABI/-/blob/master/x86-64-ABI/low-level-sys-info.tex)
[WebAssembly の命令符号化](https://webassembly.github.io/spec/core/binary/instructions.html)

全プロファイルの対応符号化は [命令の一覧](ISA.md)、実行・監査・計測の結果は [受け入れ報告](ACCEPTANCE.md) を参照。

## P1 の行処理部品

`examples/p1-parts.amber` は、64 バイトまでの `copy` と PNG の Up フィルターの行処理を同じ二つのターゲットに出力する。`up_span(output, filtered, previous, len)` は各位置で `(filtered[i] + previous[i]) mod 256` を計算する。`up_commit` は `up_span` を呼んでから、実際にリンクされた `copy` で復元済みの接頭辞を `previous` に保存する。三領域は互いに重ならず、入力の寿命と排他が呼出し全体にわたって有効で、対象部分のアドレスと一つ先のポインター値がラップしないことを前提とする。x86-64 の複合入口は SysV のスタックアラインメント、データから分離された呼出しフレーム、入口のスタックポインターから下に最大 72 バイトの書込可能領域を前提とする。

独立検査は成果物の相対変位または Wasm の関数インデックスを解決し、対象入口と実引数、出力の初期化、呼出し順、x86-64 のスタック復元を照合する。すべての長さについて呼出し先自身の証拠も照合する。関数本体の `0..=64` の各長さで、異なるバイトの値を独立した変数とする mod 256 の等式を確認する。範囲外の読書きは領域検査で拒否する。

P0 と同じ引数で専用テストを実行できる。

```sh
python3 tests/p1_parts.py \\
  --tool target/release/amber-machine \\
  --prover target/release/amber-prover \\
  --node "$(command -v node)" --out target/p1-parts
```

P1 の配布ゲートには、状態付きストリームの `requirements`、`init`、`step`、`reset` とその証明・実行記録が必要。P2、ワークスペース、計測の実行方法は後述。

## P3 Sub の行スライス

`examples/p3-sub.amber` は PNG Sub の行スパンを bytes-per-pixel 1 と 4、前行つきの PNG Average bpp=1/bpp=4 と PNG Paeth bpp=1/bpp=4、PNG chunk で使うCRC32、固定4バイト型接頭辞を持つchunk CRC32、および2行合成 `png2_span` を検証する縦断例である。`sub_span(output, input, len)` は `len` を 0〜64 として `output[i] = input[0] + … + input[i] (mod 256)` を満たす。`sub4_span(output, input, len)` は `len` を 0〜64 の4の倍数に限定し、`output[i]` を `j ≤ i` かつ `j ≡ i (mod 4)` の `input[j]` の和 mod 256 とする。どちらも64バイトの物理モデル内で `len` 以降の出力を保存する。bpp4 側は先頭4バイトを peel し、その後は初期化済みの `output[i-4]` を使う。非倍数長はモデル入力として拒否され、証明義務も生成されない。

`avg4_span(output, input, previous, len)` と `paeth4_span(output, input, previous, len)` は `len` を 0〜64 の4の倍数に限定する実際の bpp=4 PNG 行契約である。`i<4` では左と左上を0とし、`i>=4` では左を初期化済み `output[i-4]`、左上を `previous[i-4]`、上を `previous[i]` とする。Average は `(input[i]+floor((left+previous[i])/2)) mod 256`、Paeth は bpp1 と同じ `pa<=pb && pa<=pc ? a : (pb<=pc ? b : c)` tie規則で `input[i]+predictor` を計算する。`i>=len` の物理出力は保存する。非倍数長はモデル入力として拒否され、証明義務も生成されない。x86-64実装は先頭4バイトを peel し、現在の上バイトと現在の出力storeへは trailing base を一時的に4進めて戻す。inc/dec は x86 どおり CF を保存するため、cmp と cmovae の間に挟んでも carry 条件だけは有効だが、SF/ZF 条件は無効化される。core Wasm実装は memory immediate offset 0〜4 を使う。`png2_span(output,input,16)` は row0 Sub を `output[0..16]`、その出力を前行とする row1 Paeth を `output[16..32]` に構成し、`output[32..64]` を保存する。論理前行入力はなく、x86/core Wasm とも検証済み `sub_span` と `paeth_span` だけを順に呼ぶ。len は16固定である。現在の v19 全proofは native 15,314,018 バイト・25,956義務、Wasm 15,317,885 バイト・25,955義務で、共有表は350 entries のまま32MiB上限を約17.4MiB下回る。

`avg_span(output, input, previous, len)` は `len` を 0〜64、`0 <= i < len` として `output[i] = (input[i] + floor((left + previous[i])/2)) mod 256`、ただし `left` は `i=0` で0、それ以外では `output[i-1]` を満たす。これは bpp=1 の実際の PNG Average 行契約であり、`up=0` 固定の特例ではない。実装と期待式は前行・左値・入力を32ビットへゼロ拡張し、left+previous の加算と1ビット論理右シフトを width-32 で行い、最後のバイトstoreでだけ trunc8 する。先に u8 で加算してからシフトする誤った形ではない。`len` 以降の64バイト物理出力は保存する。証拠 v19 / proof v19 の `same_bv_byte` は、8ビット memory atom/const、32ビット const、zext8→32、add32/sub32、lshr32-by-1、ult32/ule32、select32、trunc8、xor32、右辺定数マスク限定のand32 だけのトポロジカル DAG を幅付きで監査する。DAG 自体の正準化は定数畳込み、加算ゼロ除去、可換な operand順、構造共用、`trunc8(zext32(x))` の取消し、xor32 の定数畳込み・ゼロ除去・自己消去・可換順序、and32 の定数畳込みと 0/全1マスク除去だけであり、結合律・分配・carry/bit blasting の同値は扱わない。構造一致は常に意味的一致を含意するが incomplete であり、非正準または未対応の形は fail-closed、具体的な反例は refutation aid にすぎない。v19 では proof と外部生成器 request（`amber-machine-prover-request-v10`）/ response の最上位 `bitvectors` 表に各正準DAGを first-use order で一度だけ置き、証拠stepの `bitvector` と request の `actual` / `expected` は数値 index だけを持つ。重複、未使用、順序変更、範囲外参照、トポロジー違反、非正準DAGは拒否する。数値 index の一致は証明ではなく、独立 checker は復号した機械 artifact から両辺の義務式を再構築し、index が指す唯一の検査済み正準DAGと両辺が構造的に一致することを比較する。意味的同値 oracle や prover 指定の expected への信頼はない。request で `actual == expected` のとき `expected` を省略する従来の短縮形は index 表現でも同じである。WASI errno を反例入力へ加えたため replay schema は v6 である。この共有表とGF(2)証拠により、png2 と固定chunk CRC を含む現在の P3 proof は native 15,314,018 バイト、Wasm 15,317,885 バイトで、外部 request/response も 32 MiB 未満になる。

`crc32_span(output, input, len)` は `len` を 0〜64 として、IEEE reflected CRC32（polynomial `0xedb88320`、初期値 `0xffffffff`、最終xor `0xffffffff`）の4バイトを little-endian で `output[0..4]` に書く。物理64バイトモデルでは `output[4..64]` を常に保存し、`len` 以降を保存するSub契約とは意図的に形が違う。実装はlookup tableを使わないbitwise CRCで、xor、定数マスク、定数論理シフト、ゼロ/1条件の複製だけを使う。GF(2) 証拠は region/index/bit の正準アトムを持つGF(2)線形バイト項を `same_bit_byte` で幅付きに監査する。変数依存どうしのANDや一般の非線形negはunsupportedであり、改変されたxor/shift/maskは反証またはunsupportedになる。len 64の出力byte 3の8レーンは合計2015個の入力bit参照を持つ。プロファイルは `amd64-p3-sub-v9` と `wasm-core-p3-sub-v9`、命令燃料上限は8192である。

`crc32_chunk_span(output,input,len)` は同じ `(output,input,len)` ABIで、`len` を type+data の総長 4〜64 に固定する。`input[0..4]` は PNG 風の4バイトtype、`input[4..len]` はdataであり、CRC は区切りをまたいで `type||data` 全体に進む。出力は同じ little-endian `output[0..4]`、`output[4..64]` 保存である。len 0〜3 は証明義務を持たず、モデル入力も拒否する。実装は新しい命令符号化を増やさず、4個のtypeバイト step を unroll して各stepで総長を decrement し、残り `len-4` を通常のdata loopで処理する。type文字の正当性検査、chunk長フィールドや複数chunkのparse、streaming、CRC結合・分割、完全なPNG構文は非目標である。bpp=4 Average/Paeth は上記の行スパンに限定し、ストリーム状態、完全なchunk構文、一般のフィルター連結、外部リンクも範囲外である。

```sh
python3 tests/p3_sub.py \\
  --tool target/release/amber-machine \\
  --prover target/release/amber-prover \\
  --node "$(command -v node)" --out target/p3-sub
```

## zlib stored-block/Adler32 スライス

`examples/zlib-stored.amber` は、zlib 全体や inflate ではなく、stored block と Adler32 に限定した2つの bounded slice を同じ `amber-zlib-stored` パッケージで検証する。入出力はどちらも重ならない64バイト領域である。

1つ目は従来の `zlib_stored_span(output, input, len)` で、契約 `zlib.stored-final16.v1`、長さ11〜27、final bit を持つ1個の stored block、payload長 `n=len-11` は0〜16である。入力レイアウトは `[0]=0x78`、`[1]=0x01`、`[2]=0x01`、`[3]=n`、`[4]=0`、`[5]=0xff-n`、`[6]=0xff`、payloadが `[7..7+n)`、Adler32のbig-endianバイトが `[7+n..11+n)` に `high(b), low(b), high(a), low(a)` の順で並ぶ。

2つ目は `zlib2_span(output, input, len)` で、契約 `zlib.stored2-final8.v1`、長さ24〜32に限定する。先頭blockは non-final stored header `00 08 00 f7 ff` と固定8バイトpayload、後続blockは final stored header `01 n 00 ff-n ff` と0〜8バイトpayloadで、`n=len-24` である。Adler32は `[20+n..24+n)` にあり、最初の8バイトとfinal blockのpayloadをまたいだ連続した生payload列へ `a=1,b=0` から適用する。これにより checksum 状態が block boundary で初期化されないことを検査する。

両sliceとも、この閉じた長さ域では `a<=4081` かつ `b<=34696` なので32ビットwrapもAdlerのmod 65521も発生しない。証明DAGは modulo を wrapping演算としてごまかさず、この数学的上限の下で ordinary symbolic width-32 additionを使う。出力は、validなら連結payloadをbyte0から置き、短い末尾を0埋めし、invalidならbyte0〜15を0にする。`output[16]` はちょうど0または1のvalidity flag、`output[17..64]` は以前の出力を保存する。LEN/NLEN/BFINAL/checksumはループ制御に使わず、入力バイトやchecksumによる分岐はなく、等式をunsigned `<=` の両方向比較とdataflow select/cmovで左から右へ畳む。`len` 以降の入力は読まず、出力byte0〜16以外へは書かない。

証拠は artifact-first 監査で、復号した x86-64/core Wasm から single-block はlen 11〜27、two-block はlen 24〜32の各出力64バイト義務を再生成し、正準 nonlinear bitvector DAGを構造照合する。現行の義務数は native 3746、Wasm 3745、共有表318 entries、proofは約1.06MiBで32MiB上限を大きく下回る。統合試験は42件のvalid/invalidケースをmodelと実行エンジンで照合し、single/two-blockのvalidation constant、len越えread、出力17へのwrite、validity分岐、bitvector表 substitution、stale/cross-target proofの負例を監査する。zlibヘッダの一般値、3個以上または可変長のblock列、dynamic deflate/inflate全体、streaming、checksumを満たさない入力の復元、実際のファイル形式は非目標である。

```sh
python3 tests/zlib_stored.py   --tool target/release/amber-machine   --prover target/release/amber-prover   --node "$(command -v node)" --out target/zlib-stored
```

## PNG IDAT chunk-envelope スライス

`examples/png-idat.amber` は PNG 全体や inflate ではなく、1個の IDAT chunk envelope に限定した bounded slice `png_idat_span(output,input,len)` を検証する。長さは12〜28、payload長 `n=len-12` は0〜16だけである。入力は big-endian length `00 00 00 n`、ASCII `IDAT`、payload、typeとpayloadだけに対する reflected IEEE CRC32 の big-endianバイトである。validならpayloadをbyte0から置き、残りを0埋めしてbyte16を1にし、invalidならbyte0〜16を0にする。byte17〜63は保存する。length、type、CRCの結果による分岐はなく、両方向 unsigned 比較と select/cmov、CRCの xor/constant-mask AND/shift/neg を dataflow で構成する。CRC を nonlinear equality/select へ接続するため、証拠/proof は v19、外部生成器 request は v10 へ上げ、wire tag 11/12 として canonical `xor32` と右辺定数マスク限定の `and32` を追加した。x86-64/core Wasmの現行義務数は3170/3169、共有 nonlinear bitvector表は201 entries、len 28のvalidity DAGは966 nodesである。一般PNG、任意chunk列、inflate、streaming、長さ28超は範囲外である。

```sh
python3 tests/png_idat.py \
  --tool target/release/amber-machine \
  --prover target/release/amber-prover \
  --node "$(command -v node)" --out target/png-idat
```

## PNG IDAT + zlib stored 合成スライス

`examples/png-zlib.amber` は、IDAT chunk envelope と bounded zlib stored stream をつなぐ24個の合成 slice を検証する。1つ目の `png_zlib_span(output,input,len)` は総長 `len` 23〜39、非圧縮payload長 `n=len-23` 0〜16だけである。入力は big-endian chunk length `00 00 00 (11+n)`、ASCII `IDAT`、zlib header `78 01`、final stored header `01 n 00 ff-n ff`、payload、Adler32、そして `type || zlib-stream` に対する big-endian CRC32 である。2つ目の `png_zlib2_span` は総長36〜44、final block payload長 `n=len-36` 0〜8だけである。chunk lengthは `24+n`、最初の block は non-final stored header `00 08 00 f7 ff` と固定8バイトpayload、2つ目は final stored header `01 n 00 ff-n ff` と0〜8バイトpayloadである。3つ目の `png_zlib_split_span` は総長36〜51、非圧縮payload長 `n=len-35` 1〜16だけで、1つの final stored-block zlib stream を exactly 2つの IDAT chunk に分ける。4つ目の `png_zlib3_span` は総長47〜63で exactly 3chunks、5つ目の `png_zlib4_span` は総長60〜64で exactly 4chunksを検査する。6つ目の `png_image_zlib_span` は総長58〜64、scanline payload長 `n=len-56` 2〜8だけで、固定PNG signature、height1・width `n-1`・grayscale8の IHDR、単一IDAT、final stored-block zlib stream、および scanline filter byte 0 を検査する。7つ目の `png_image_filter1_zlib_span` は同じ container のまま filter byte 1（Sub）を要求し、filtered residual から `recon[0]=filtered[0]`、`recon[i]=filtered[i]+recon[i-1] mod 256` の画素列を復元する。8つ目の `png_image_filter3_zlib_span` は filter byte 3（Average）を要求し、height1かつbpp1なので `recon[0]=filtered[0]`、`recon[i]=(filtered[i]+floor(recon[i-1]/2)) mod 256` の画素列を復元する。9つ目の `png_image_filter2_rows2_zlib_span` は総長60〜64、scan payload長 `n=len-56` 4〜8、height2かつ両行が filter byte 2（Up）の固定containerだけを扱う。幅は `floor((n-2)/2)`、奇数 `n` はexact two-row relation を満たせず常に invalid であり、row0 は residual そのもの、row1 は `(residual+row0) mod 256` として row-major に復元する。10個目の `png_image_sub_up_rows2_zlib_span` は同じ height2 container で row0 filter type 1（Sub）、row1 filter type 2（Up）を要求し、row0 を left predictor 付きで復元したうえで row1 の above predictor に使う。11個目の `png_image_sub_avg_rows2_zlib_span` は同じ height2 container で row0 filter type 1（Sub）、row1 filter type 3（Average）を要求し、row1 を `residual+floor((left+row0)/2) mod 256` として復元する。12個目の `png_image_up_paeth_rows2_zlib_span` は同じ height2 container で row0 filter type 2（Up）、row1 filter type 4（Paeth）を要求し、row1 を PNG Paeth predictor `a,b,c` から `residual+predictor mod 256` として復元する。13個目の `png_image_sub_paeth_rows2_zlib_span` は同じ height2 container で row0 filter type 1（Sub）、row1 filter type 4（Paeth）を要求し、Sub recurrenceで復元した row0 を Paeth の above/upper-left predictor input として使う。14個目の `png_image_up_avg_rows2_zlib_span` は同じ height2 container で row0 filter type 2（Up）、row1 filter type 3（Average）を要求し、row0 residual をそのまま above predictor に使い、row1 を `residual+floor((left+row0)/2) mod 256` として復元する。15個目の `png_image_avg_paeth_rows2_zlib_span` は同じ height2 container で row0 filter type 3（Average）、row1 filter type 4（Paeth）を要求し、Average recurrenceで復元した row0 を Paeth の above/upper-left predictor input として使う。これで {Sub,Up,Average,Paeth} の6つの distinct unordered pairすべてが rows2 sliceとして検証される。16個目の `png_image_sub_sub_rows2_zlib_span` は同じ height2 container で両行とも filter type 1（Sub）を要求し、row1 も above を使わない独立した horizontal recurrence `recon[i]=residual[i]+recon[i-1] mod 256` として復元する最初の diagonal pair である。17個目の `png_image_avg_avg_rows2_zlib_span` は同じ height2 container で両行とも filter type 3（Average）を要求し、row0 は bpp=1/no-above の recurrence `recon[i]=(residual[i]+floor(recon[i-1]/2)) mod 256`、row1 は復元済み row0 を above に使う `residual+floor((left+row0)/2) mod 256` として復元する diagonal pair である。18個目の `png_image_paeth_paeth_rows2_zlib_span` は同じ height2 container で両行とも filter type 4（Paeth）を要求する最後の diagonal pair であり、row0 は implicit zero above row の下で Paeth predictor が常に left を選ぶため Sub recurrence `recon[i]=residual[i]+recon[i-1] mod 256` に退化し、row1 は復元済み row0 を above/upper-left に使う完全な Paeth predictor selection で復元する。19〜24個目は残りの ordered pair を網羅する reverse-order slices で、`png_image_up_sub_rows2_zlib_span`（row0 Up、row1 Sub）、`png_image_avg_sub_rows2_zlib_span`（row0 Average、row1 Sub）、`png_image_avg_up_rows2_zlib_span`（row0 Average、row1 Up）、`png_image_paeth_sub_rows2_zlib_span`（row0 Paeth、row1 Sub）、`png_image_paeth_up_rows2_zlib_span`（row0 Paeth、row1 Up）、`png_image_paeth_avg_rows2_zlib_span`（row0 Paeth、row1 Average）である。Paeth row0 は常に Sub recurrence に退化するため paeth-sub/up/avg の row0 は sub recurrence で復元し、Average-Up では row1 Up が row0 の Average recurrence を inline で再導出する。これで {Sub,Up,Average,Paeth} の ordered 4×4=16通りすべてが rows2 slice として検証される。どのroleでも、validation が valid なら byte0〜15 に payload/zero-fill、byte16 に1を置き、invalid なら byte0〜16 を0にし、byte17〜63は保存する。length/type/CRC、PNG signature/IHDR、zlib header、LEN/NLEN、Adler32、scanline filter の結果による分岐はなく、outer equality fold に inner equality fold を同じ dataflow 上へ接続する。x86-64/core Wasm の現行義務数は12642/12641、proofサイズは21,847,139/21,845,885バイト、共有 nonlinear bitvector 表は995 entries、len64 の fixed-image validity DAG はfilter0/filter1で2124 nodes、filter3で2125 nodes、two-row Up/Sub-Up/Sub-Average で2129 nodes、Up-Paeth/Sub-Paeth/Avg-Paethで2130 nodes、Up-Average/Sub-Sub/Avg-Avgで2129 nodes、Paeth-Paeth/Paeth-Sub/Paeth-Up/Paeth-Avgで2130 nodes、Up-Sub/Avg-Sub/Avg-Upで2129 nodesである。統合corpusは1011件で、全対象長、各chunk/IHDRの length/type/CRC、PNG signature、width/height/bitdepth/color/compression/filter/interlace、scanline filter、second-row filter、zlib header、Adler、payload、length-zlib relationの invalid 入力を含む。5個以上または任意個数のchunk、任意chunk列、streaming、可変block列、fixed/dynamic Huffmanを含む一般inflate、一般 filter 連結の再構築、一般PNG構文、長さ64超は範囲外である。

```sh
python3 tests/png_zlib.py \
  --tool target/release/amber-machine \
  --prover target/release/amber-prover \
  --node "$(command -v node)" --out target/png-zlib
```

## WASI Preview1 fd_write errno guard

`examples/wasi-stdout.amber` は、WASI を一般的に対応付けるのではなく、1つの固定コマンド形と errno 失敗時の明示 trap だけを検査する縦断例である。対象は wasm32-core だけで、パッケージ `amber-wasi-stdout`、入口 `wasi_start`、契約 `wasi.stdout-fd-write-2iov-errno-guard.v1` を持つ。プロファイルは `wasm-core-wasi-2iov-errno-guard-v1`、`wasi-preview1-fd-write-2iov-errno-guard-v1`、`wasm-module-wasi-2iov-errno-guard-v1` に固定する。

モジュール形状は正準で、型セクションは `fd_write: (i32,i32,i32,i32)->i32` と `_start: ()->()` の2つだけ、import は `wasi_snapshot_preview1.fd_write` 1つだけ、定義関数は1つ、memory は min=max=1 ページ、export は `_start`（関数インデックス1）と `memory` の2つだけ、active data segment はオフセット0に固定された1つだけである。データ画像は次の35バイトに完全に固定する。オフセット0に `ciovec[0].buf=24`、4に `buf_len=6`、8に `ciovec[1].buf=30`、12に `buf_len=5` の little-endian u32 を置き、オフセット16に `nwritten` スクラッチ、20〜23はゼロ、24〜34は連続した ASCII の `amber-wasi
`、残りの1ページはゼロである。

証明義務は Preview1 errno の閉じた有効域 0〜76 を昇順に列挙した77件である。各ケースではちょうど1回の `fd_write(fd=1, iovs=0, iovs_len=2, nwritten=16)` と終端を照合し、errno 0 だけ正常 return、1〜76 は wasm `unreachable` による明示 trap を要求する。これは失敗を黙って正常終了しないことの証明であり、errno 0 が `nwritten == 11`、全バイト書込み、または stdout への配送を意味する証明ではない。nwritten は証明モデルでは意図的に `unobserved` であり、部分書込み完了も保証しない。

証拠 v19 / proof v19 の `checked_wasi_errno_case` は errno、順序付き host event、終端を完全に照合し、fd、iovec ポインター、個数、nwritten ポインター、呼出し回数、guard のいずれかを変えた成果物は該当 errno の入力として反例 replay できる。追加 import、import 欠落、export 変更、payload または data segment 変更は loader/profile 検査で拒否する。errno は各ケースで concrete なので、errno を使う意味のある算術や制御は具体値として扱うが、ゲストのリニアメモリ読み書きを含む一般メモリモデルは引き続き unsupported である。

ホスト側の前提は証拠 binding に列挙する。Preview1 のスカラー ABI、errno 結果がゼロ拡張された有効タグ 0〜76 であること、固定メモリ画像、`_start` 前に外部がメモリを変更しないこと、ホストのゲストメモリ書込みがこの呼出しの nwritten セル（オフセット16の4バイト）だけに収まること、`fd_write` がゲストへちょうど1回だけ戻り再入しないことである。`tests/wasi-runner.mjs` は Node で singleton import だけを供給し、iovec テーブルと payload の境界・重なりを検査する。制御 errno は 0〜76 に限り、errno 0 では nwritten セルだけを更新して return、1〜76 ではそのセルへ書かず trap を期待する。契約セットの release 実行器 ID は `node-wasi-stdout-errno-guard`。stdout バイトの実際の配送はこの実行器でも主張しない。統合試験は77ケースすべてを model と Node で実行し、digest 付き receipt を書いて `gate` まで通す。非ストリーム receipt は実行内容そのものではなく承認済み runner の成功記録を束ねるものであり、発行側の信頼前提はほかの release と同じである。

```sh
python3 tests/wasi_stdout.py \\
  --tool target/release/amber-machine \\
  --prover target/release/amber-prover \\
  --node "$(command -v node)" --out target/wasi-stdout
```

範囲外は `proc_exit`、args/environ、clock/random、poll、他の fd、3個以上・可変長 iovec、部分書込みの完了処理、errno の解釈、汎用リニアメモリモデル、WASI の他関数、Component Model である。ワークスペース合成にもこの段階では対応しない。

### ストリームの参照仕様

`amber-machine oracle-up OPERATIONS.json` は、`init`、`step`、`reset` の操作配列から、各回の状態、消費量、書込み量、エラー、出力バッファーを JSON で返す。`step` には `input` と書込み前の `output` をバイト配列で渡し、`final_input` を真偽値で指定する。これは差分試験用の参照計算であり、証明状態は `unknown` のまま返す。

workspace の表現は 88 バイト、8 バイトアラインメントとした。予算はオフセット 0、累計処理量はオフセット 8 にリトルエンディアンの u64 で置く。幅、列、状態はオフセット 16、17、18 の各 1 バイト、前行はオフセット 24 から 64 バイトを使う。参照仕様は実メモリとの対応試験に使うこの表現のエンコードとデコードも持つ。


### 状態付き x86-64 Linux と core Wasm

`examples/up-stream.amber` には `up_requirements`、`up_init`、`up_step`、`up_reset` の x86-64 Linux と core Wasm 実装がある。`step` は復元のたびにリンク先の `up_commit` を呼び、workspace の前行、累計、列を更新する。

`up_requirements` の戻り値では下位 16 ビットがサイズ、上位 16 ビットがアラインメント。残りの入口は、下位から状態 4 ビット、エラー 4 ビット、消費量 8 ビット、書込み量 8 ビットを返す。`up_step` の引数は workspace のオフセット、入力オフセット、入力長、出力オフセット、出力長、最終入力フラグの順。x86-64 Linux ではオフセットの代わりにポインターを使う。長さと最終入力フラグは u32。バッファーと workspace は互いに重ならない有効領域とし、Wasm では同じリニアメモリ内で分離する。長さゼロのバッファーは参照されず、ネイティブ ABI では null を許す。

`tests/p1_stream.py --tool TOOL --prover PROVER --node NODE --out DIR` で、生成した Wasm を Node で実行する。x86-64 Linux では同じテストが最終 ELF を RX マップし、guard page でバッファーを囲んで関数を呼ぶ。両ターゲットで、初期化失敗、空入力、バッファー不足、行途中での終了、予算境界、リセット、幅 1〜64 の分割呼出しを参照仕様と照合する。

### 状態遷移の監査と配布ゲート

`p1-stream-contract-set.json` は4入口、内部部品、`up-le88-v1` の表現、両ターゲットの実行モデル、承認済み操作列を固定する。 `verify` と `audit` は最終 ELF/Wasm から命令と実際の分岐・呼出し先を復号し、到達する条件を比較式ごとに調べる。初期化の幅と64ビット積、リセットの保存とゼロ化、`step` の出口優先順位、ワークスペースの更新幅と位置を照合する。ソースコードや逐次参照器は監査の入力に使わない。

`step` の証明はループ入口の状態、1反復後の後退辺、各出口に分ける。入口では `k=0`、後退辺では `k+span` を検査する。帰納仮定は `k≤min(input_len,output_len)`、`total≤budget`、`col=total mod width` と、前行が最後に書いた復元済みバイトを保持すること。内部呼出しでは残り入力・出力・予算が正で、`previous[col..col+span)` は現在行内にある。実際の `up_commit` の証明に従って上下の範囲を越えず 2×span バイトを書き、残り入力 `input_len-k` が span 減る。`total+span` があふれず、列の剰余関係と復元済み接頭辞が保存される。証拠 v19 は scalar core Wasm の終端到達遷移と検証済み `up_commit` 呼出しを持つ1反復後退辺について、obligation 外部の role/lemma/case から再構築した初期状態、分岐結果、正準な sparse local write と operand-stack pop/push delta、workspace read/write、return 値または loop header 到達、最終 write を含む context-free path certificate を independent checker で検査する。pc/byte offset/next pc は wire に複写せず、checker が decoded instruction vector から再計算する。`store8` は値が byte-width と静的に示せる場合だけを認め、wide値を無 truncating に読み戻す誤った意味論にはしない。scalar x86-64 native でも70件の終端到達遷移と8件の compositional `up_commit` backedge を `checked_native_transition` で検査する。その sparse witness は branch outcome、32ビット write で上位32ビットがゼロになることを含む register write width、ZF/CF provenance と無効化、workspace access、entry-`rsp` 相対 frame、terminal reply packing、return時の empty frame と callee-saved restoration、canonical final workspace writes を照合する。backedge では独立に復号した exact `up_commit` entry、5バイト call の return offset、span、SysV 引数 tuple、stack alignment/private frame、callee-saved 保存、volatile register/flags の post-call 不可用性、loop-header induction state、`total+span` と wrap 条件付き次列 write を照合する。backedge の call step の `callee` evidence は、exact な `up_commit`/`up_span`/`copy` chain を independent decoded artifact から inline expansion した結果である。scalar chain は `output+processed` write と `workspace+24+col` write の2つだけを列挙し、SSE2 vector chain は scalar checker の証拠を使い回さず span 1 と span 16 を別の exact checker で検査する。span 1 の vector artifact でも vector dispatch prologue と scalar tail を実際にたどり、span 16 では `movdqu` を alignment 条件なしの16個の独立バイト lane として、`paddb` を128ビット整数加算ではなく16個の独立な modulo-256 lane 加算として検査する。合成結果は lane ごとに `output+processed+lane` と `workspace+24+col+lane` への恰好32個の data write となり、値は lane-indexed `(input[processed+lane]+previous[col+lane]) mod 256` term である。`up_span`→`copy` の nested order、independent decoder が再計算する call/return offsets、32-byte private stack footprint、balanced return、callee-saved closure も示す。control field や caller frame への write はこの足跡外として fail-closed であり、汎用 callee contract evidence は依存関係として残るがこの instantiation の代わりにはしない。native checker は汎用x86意味論ではなく scalar/vector stream path に現れる exact instruction spelling だけを認め、未知命令は fail-closed である。v19 では両 target の stream term と context-free witness body を proof/request/response の最上位 canonical table に first-use order で置き、checked transition step と untrusted hint は数値参照だけを持つ。重複、未使用、順序変更、範囲外参照、term substitution、cross-case/cross-target transplant、非正準な local/register/frame/final-write ordering、stack underflow は拒否する。scalar P1 proof は Wasm 2,029,317 バイト・8,538義務（78 checked transition、17 witness bodies、43 stream terms）、native 2,037,127 バイト・8,539義務（78 checked transition、16 witness bodies、45 stream terms）である。SSE2/vector native proof は 2,298,616 バイト・9,684義務（1,038 checked transition、1 checked rank、24 witness bodies、98 stream terms）であり、32MiB上限を大きく下回る。SSE2 inventory は1,039 facts、すなわち1,024 vector loop cases と15 non-loop/rank facts であり、1,024件のうち896件が exit、128件が backedge、backedge は120件が span 1、8件が span 16 である。rank は scalar では uniform `[1]`、SSE2 では mixed `[1,16]` の structural span inventory に対し、span ごとの独立した target-independent な算術証書の正準列を `checked_stream_rank` で検査する。checker は StepEntry.0 と全 scalar/vector backedge proof への依存を照合し、有限 bounded arithmetic、measure、invariant、guard、no-wrap/mod recurrence、frame を independent に検査する。したがって SSE2/vector native の全1,038 transition と1件の rank も machine-checked であり、この stream slice に `assumed_transition` は残らない。実行モデルはここで使う算術・ポインターの規則とデコーダーを信頼基盤に含む。AMD64 の呼出し規約には入口 `rsp` の下に最大136バイトの書込可能な私有スタックを要求する。

`model-up ARTIFACT LAYOUT LOCK OPERATIONS.json` は復号した命令を対象に、その操作列の物理 workspace と公開結果を出す。`tests/p1_stream.py --tool TOOL --prover PROVER --node NODE --out DIR` はモデル、実際の Linux ELF と Wasm、逐次参照仕様を照合する。幅の境界、複数の分割方法、呼出し先・状態表現・初期化・保存レジスター・出力範囲の変異も試験する。

`amber-machine gate DIR p1-stream-contract-set.json p1-stream-corpus.json` は両成果物の証明を再監査し、各モデルと実行環境が作成した操作列とトレースの digest を照合する。操作列は契約セットに含まれる。非ストリームのコーパスに `case_count` または明示的な `cases` 一覧がある場合は、receipt の件数とも完全一致を要求する。`--trust` を渡した場合は各記録の発行者署名も検査する。Linux を実行していない出力ではゲートは通らない。

### SSE2 の行処理部品

`examples/p2-parts.amber` は x86-64 の `up_span` に SSE2 実装を追加する。コード中の比較と分岐で、残りが16バイト以上なら未整列ロードと `PADDB` で1ブロックを復元し、残りが16未満になったらスカラーで処理する。Wasm は同じ契約のスカラー実装を使う。[Intel の命令リファレンス](https://cdrdv2-public.intel.com/782151/253667-sdm-vol-2b.pdf#page=208)

`p2-parts-contract-set.json` はネイティブ側の SSE2 利用条件を固定する。監査では0〜64の各長さについて、読み書きした16レーンを独立した記号バイトとして追跡し、復元式と完全な16バイトブロックの選択を確認する。`tests/p1_parts.py --simd` はスカラー経路、15/16/17バイトの境界、複数ブロック、ガードページ、上位ビットあふれを試験する。減算への書換えは反例を再生でき、ガードの削除、ベクトル経路を常に迂回する分岐、SSE2 要件の欠落は拒否する。

状態付き P1 ストリームは1バイトずつ部品を呼ぶ。`examples/up-stream-sse2.amber` の x86-64 版は、残り入力・残り出力・残り行幅・残り処理予算がすべて16以上なら `up_commit` に16バイトを渡し、そのほかでは1バイトを渡す。Wasm 版は1バイトのまま、同じ公開契約に従う。検査器は各分岐の実際の被比較値と、選択された呼出し先・長さ、帰納ステップ、行末での列リセットを照合する。4つの条件を個別に外した成果物の証明も拒否する。

`tests/p1_stream.py --simd --tool TOOL --prover PROVER --node NODE --out DIR` が P2 の状態付き ELF/Wasm を比較する。P2 の状態付き実装と FFI を含む成分ゲートの手順は後述。

### C ABI とライブラリ出力

`amber-machine build-lib examples/up-stream-sse2.amber shared libamber_up.so` と、形式を `static` にした `libamber_up.a` を生成できる。どちらも位置独立の同じ Amber 命令列を持ち、通常の `verify` と `audit` に渡せる。共有 ELF は RX コードと RW 動的テーブルを分け、外部依存や再配置を持たない制限付きプロファイル。静的アーカイブは索引付き ELF オブジェクトを1個含む。公開シンボルは `amber_up_requirements`、`amber_up_init`、`amber_up_step`、`amber_up_reset` の4つ。検査器はコードの証明に加え、ファイル内の配置、公開シンボル表とロード条件を照合する。[ELF gABI](https://gabi.xinuos.com/elf/08-dynamic.html)

正準 relocatable fragment には、厳密に分かれた2つの閉世界プロファイルがある。P2 ストリームの静的アーカイブ用は `start` を除く8役割で、loader は `elf64-amber-p2stream-relobj-pc32-v1`。P3 Sub の固定 RX 実行ファイル用は `start`、`add`、`copy`、`sub_span`、`sub4_span`、`avg_span`、`paeth_span`、`crc32_span`、`avg4_span`、`paeth4_span`、`png2_span`、`crc32_chunk_span` の12役割で、loader は `elf64-amber-p3sub-relobj-pc32-v1`。`build-object SOURCE ROLE[,ROLE...] OUTPUT.o` は入力パッケージの段に対応する profile の連続した非空部分集合だけを出力し、レイアウトや証拠を出さない。`start` を hidden `amber_role_start` として含められるのは P3 実行ファイル profile だけであり、これはシステム linker の入口シンボルではなくこの profile の内部規約である。fragment は `.amber.up`、`.symtab`、`.strtab`、`.rela.amber.up`、空の `.note.GNU-stack`、`.shstrtab` だけを持ち、hidden global function の `amber_role_<role>` だけを使う。呼出しは `e8 00000000`、RELA は displacement フィールドを指す `R_X86_64_PC32`、addend -4 だけである。object 符号化では `call` 行の `@` 注記もこのゼロ変位バイトに適用する。単体・ワークスペース入力のどちらでもよいが、fragment 自体に workspace seal や証明範囲は入らず、常に開いた未証明入力である。

`compose-objects PLAN OUTPUT` は、v1/P2/static/`elf64-amber-p2stream-relobj-pc32-v1` と v2/P3/executable/`elf64-amber-p3sub-relobj-pc32-v1` のどちらか一方に完全に一致する plan だけを受け付ける。object バイト列自体は profile を名乗らないため、composer は自動判別せず、plan の厳密な組合せで選んだ profile だけで復号する。各 object の sha256、宣言役割、profile 長（8または12）の重複なし完全分割を検査し、正準役割順に連結して PC32 を `S + A - P`（A=-4）で解決する。入力 object の列順は出力に影響しない。P2 では同じ役割バイトなら `build-lib ... static` とバイト単位で同じ静的アーカイブと通常の `.layout.json` を生成する。P3 では通常の固定 RX 実行ファイルと同じ ELF 構成を使い、examples/p3-sub.amber では monolithic `build` と実行ファイル・レイアウトがバイト単位で一致する。composer は信頼根拠ではなく、書込み前の最終形式検査は sanity check にすぎない。閉じた成果物の意味的な根拠には、その後の通常の `verify`/`audit` が必要である。任意オブジェクト、ホスト提供シンボル、一般再配置、共有ライブラリ出力、P2/P3 の混合、システムリンカーによる多オブジェクト構成や任意リンクは対象外である。

`ffi/amber_up.h` が C ABI を定義する。C++、Go、Python のクライアントは同一の共有ファイルを開き、同じ操作列の結果を返す。Go クライアントは workspace を C 側で確保し、Go のバイトスライスは同期呼び出しの間だけ渡す。[cgo のポインター規則](https://pkg.go.dev/cmd/cgo#hdr-Passing_pointers)

`tests/p2_ffi.py --tool TOOL --prover PROVER --cxx CXX --go GO --out DIR` はライブラリのビルド・監査、object 分割と再構成のバイト一致、Linux での3言語の実行、C++ ホストへの静的リンクを確認する。ビルド済みライブラリと監査器を通常使う際に C++ コンパイラや Go は不要。外部リンク済みホストも Amber 成分を独立監査する。

### 外部リンク後の成分監査と P2 配布ゲート

`amber-machine attach-static HOST libamber_up.a libamber_up.a.layout.json LOCK HOST.layout.json` は、外部リンカーが残した `.amber.up` の実ファイル位置に入口を対応付ける。そのレイアウトで最終 `HOST` を `verify` と `audit` に渡す。対応するホスト形式は動的ローダーのない x86-64 ELF。実行・読込可能かつ書込不可のマッピング、4つの C エクスポート、Amber の領域と呼出し先、適用可能な再配置を再検査する。静的 glibc の IFUNC は書込み先とリゾルバーが Amber の範囲外の場合に限る。証明の範囲は最終ホスト中の Amber 成分とその呼出し契約であり、ホスト側の挙動は信頼の前提に含む。[ELF gABI](https://gabi.xinuos.com/elf/07-pheader.html)

`tests/p1_stream.py --simd` と `tests/p2_ffi.py --release` を同じ出力ディレクトリに実行すると、P2 の成分ゲートが両ターゲットのバイナリ、共有ライブラリ、静的アーカイブ、最終静的ホストを再監査する。C++・Go・Python が同一の共有 ELF を使用した記録と静的ホストの実行記録は、承認済み操作列、最終バイナリ、対応する証明、公開トレースの digest に結び付く。外部リンク後に加算命令を減算へ置換した場合は実際のバイト列で反例が再現され、実行ページを書込可能に変更したホストは拒否される。


共有 ELF は3言語の FFI に加え、同じファイルを RX でマップし、バッファーをガードページで囲う Linux 実行器でも試験する。ゲートは共有 ELF の digest と証明を検査し、実行器が返す公開結果を承認済み C ABI トレースと照合する。

ゲートは承認済み契約セットの `targets` にある成果物を監査し、`release.engines` に指定した実行器の記録を確認する。`component_loaders` で配布する FFI 形式を選び、`release.ffi_runners` で各形式に必須の実行器を指定する。C エクスポートを持たない単一ターゲットのワークスペースでは、該当ターゲットのモデルと実行器の記録で配布ゲートを通せる。`release` を省略した場合は、宣言済みのターゲットと FFI 形式に既定の実行器を適用する。

## ローカルワークスペース

対応する外側構文は [Amber PoC の EBNF](amber-poc.ebnf) を参照。

`examples/workspace/p1.json` と `p2.json` は、同じ契約・テスト・標準コピー部品から、スカラー版と SSE2 版を選ぶ。manifest はパッケージごとのソース、通常依存とテスト専用依存、対象ごとの実装と名義契約を指定する。実装名と契約名は `package::module::name` で区別される。別ファイルを同じモジュールに置ける。

- 省略時は同一モジュール、`pub(package)` は同一パッケージ、`pub` は明示した依存パッケージへの参照を許す。target recipe と実装が呼ぶ実際の ABI 入口の両方にこの制限を適用する。
- C ABI はエントリーモジュールの `export up_step as amber_up_step` などの4宣言を使う。宣言がないワークスペースから C ライブラリを作るとエラーになる。
- `test NAME contract CONTRACT corpus PATH` は宣言を含むファイルの拡張子に関係なく発見され、製品リンクの入口にならない。コピーと Up ストリームのコーパス形式を検査する。
- `lock` は manifest、入力ファイル、モデルと ABI、実装選択、C エクスポート、テストを固定する。通常の `check`、`build`、`build-lib` はそのロックと再解決結果が一致したときだけ進む。監査では成果物のレイアウトが承認済み契約セットに結び付く。ロックは名前解決の入力を固定し、最終命令列の安全性は独立した成果物証明で検査する。

```text
amber-machine lock examples/workspace/p2.json
amber-machine check examples/workspace/p2.json
amber-machine build examples/workspace/p2.json x86-64-linux DIR/up-stream.elf
amber-machine build examples/workspace/p2.json wasm32-core DIR/up-stream.wasm
amber-machine test-plan examples/workspace/p2.json
amber-machine test examples/workspace/p2.json DIR examples/workspace/p2.contract-set.json
```

`test` の入力は証明済み成果物。組込みのモデル実行と `tests/workspace_runner.py` の Linux・Wasm 実行が同じ宣言とコーパスを使い、ゲートは両記録を要求する。標準の `memory.copy` は `std-memory` の公開契約とターゲット実装として定義され、別パッケージの提供する同じ名義契約の実装を明示選択できる。ネットワーク取得、汎用の `record`・`enum`・`pub use` はこの構文範囲外。

## 計測と証拠再利用

通常のビルドは `phases` に構文・名前解決、符号化、リンクを分けて記録する。Wasm の関数番号の決定は符号化側、セクションの組立てはリンク側に含める。`check` は最終形式の検査を別に記録し、`verify` は復号、義務生成、証拠生成器との通信、生成器内部、独立検査を分け、通信request/responseのバイト数も報告する。`audit` も復号と監査を分ける。

`cargo build --release --features metrics --target-dir DIR` で各段階の生存ヒープのピークも計測する。この値は Rust アロケーターに要求された容量。Linux の `tests/measure.py` は別途、実行プロセスのピーク RSS を GNU `time` で取得し、CPU、OS、各ツールの版、サイズ、初回起動と同じ入力での再実行を `report.json` に保存する。計測の初回は OS キャッシュを消去した状態ではない。1・15・16・17・64バイト幅でスカラー、SSE2、逐次参照実装の1行処理を比較し、共有ライブラリの小さい `requirements` 呼び出しと各 FFI クライアントの一連の処理を別に記録する。

`verify ... --reuse true` は、既存の証拠を現在の最終成果物から再監査できた場合に限り外部生成を省く。アーティファクト、レイアウト、承認された契約セット、実行モデルが証明への結び付けに含まれる。CI の計測は、同一成果物、依存ソースの変更、モデル識別子の変更、レイアウトの変更、外部リンクで配置された成果物について再利用の有無も記録する。

### 明示した表現と証明の範囲

ワークスペースの `representation up_workspace up-le88-v1 88 8 { … }` は、フィールドの幅とオフセットをソースに記述する。選択された表現とターゲット recipe のモデル・ABI・ローダー・CPU 機能が検査器の対応範囲と一致するか確認する。ワークスペースを単一ターゲットに絞った場合、ビルドとテストも宣言されたターゲットだけを扱う。

証拠の `binding.guarantees` は保証範囲、実際の入口のコード範囲、直接呼出しの位置と解決先、契約 ID、workspace 表現、上限、外部操作、前提を記録する。P0 の Linux 起動経路と固定 WASI stdout コマンドの範囲は `whole_program`。公開関数の試験・証明を主目的とする通常の Wasm、Up ライブラリ、外部リンク後の Amber 成分は `component`。証拠の各項目は検査対象の入口と最終バイト列内の位置に結び付く。
