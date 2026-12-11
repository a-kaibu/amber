# Amber PoC 受け入れ報告

対象は 2026-12-03 revision 1 の P0〜P2。実装はリポジトリ直下の Rust クレートにある。旧処理系での開発起点は `ec46f9e8eb58aece21b2fb1cbcb1b5d775a7d38e`。添付文書にあった別ファイルの EBNF は作業ディレクトリで確認できなかったため、この PoC が対応する外側構文を [amber-poc.ebnf](amber-poc.ebnf) に確定した。

## 再実行

Ubuntu の x86-64 Linux で [Machine-first Amber ワークフロー](../.github/workflows/machine-poc.yml) と同じコマンドを使う。Rust 1.100.0 と `Cargo.lock` でビルドする。core Wasm の試験は Node 26.14.0、FFI は C++17 をビルドできる g++、Go 1.27.4 と cgo、Python 3.11 以降を用いる。GNU `time` は Linux での計測に使う。ほかの環境でもプログラムの符号化、リンク、証拠確認は Rust でビルド済みのツールから実行できる。Go と C++ コンパイラーは FFI クライアントの試験にだけ使う。

```sh
cargo +1.100.0 build --release --locked
D=target/release
O=target/reproduce
python3 tests/p0.py --tool "$D/amber-machine" --prover "$D/amber-prover" --node "$(command -v node)" --out "$O/p0"
python3 tests/p1_parts.py --tool "$D/amber-machine" --prover "$D/amber-prover" --node "$(command -v node)" --out "$O/p1-parts"
python3 tests/p1_stream.py --tool "$D/amber-machine" --prover "$D/amber-prover" --node "$(command -v node)" --out "$O/p1"
python3 tests/p1_parts.py --simd --tool "$D/amber-machine" --prover "$D/amber-prover" --node "$(command -v node)" --out "$O/p2-parts"
python3 tests/p1_stream.py --workspace --simd --tool "$D/amber-machine" --prover "$D/amber-prover" --node "$(command -v node)" --out "$O/p2"
python3 tests/workspace_runner.py --regressions --tool "$D/amber-machine" --prover "$D/amber-prover" --node "$(command -v node)" --out "$O/p2"
python3 tests/p2_ffi.py --workspace --release --tool "$D/amber-machine" --prover "$D/amber-prover" --cxx "$(command -v g++)" --go "$(command -v go)" --out "$O/p2"
python3 tests/p3_sub.py --tool "$D/amber-machine" --prover "$D/amber-prover" --node "$(command -v node)" --out "$O/p3-sub"
python3 tests/zlib_stored.py --tool "$D/amber-machine" --prover "$D/amber-prover" --node "$(command -v node)" --out "$O/zlib-stored"
python3 tests/png_idat.py --tool "$D/amber-machine" --prover "$D/amber-prover" --node "$(command -v node)" --out "$O/png-idat"
python3 tests/png_zlib.py --tool "$D/amber-machine" --prover "$D/amber-prover" --node "$(command -v node)" --out "$O/png-zlib"
python3 tests/wasi_stdout.py --tool "$D/amber-machine" --prover "$D/amber-prover" --node "$(command -v node)" --out "$O/wasi-stdout"
python3 tests/attestation.py --tool "$D/amber-machine" --prover "$D/amber-prover" --out "$O/attestation"
python3 tests/certgen_custom.py --tool "$D/amber-machine" --prover "$D/amber-prover" --node "$(command -v node)" --out "$O/certgen-custom"
python3 tests/filter2_certgen.py --tool "$D/amber-machine" --prover "$D/amber-prover" --node "$(command -v node)" --out "$O/filter2-certgen"
python3 tests/byte_sum_inductive.py --tool "$D/amber-machine" --prover "$D/amber-prover" --node "$(command -v node)" --out "$O/byte-sum-inductive"
python3 tests/sum32_bounded.py --tool "$D/amber-machine" --prover "$D/amber-prover" --node "$(command -v node)" --out "$O/sum32-bounded"
```

ゲートのポリシーは P0 が `examples/contract-set.json`、P1 が `examples/p1-stream-contract-set.json`、P2 のワークスペースが `examples/workspace/p2.contract-set.json`、WASI errno guard が `examples/wasi-stdout-contract-set.json`、zlib stored slice が `examples/zlib-stored-contract-set.json`、PNG IDAT slice が `examples/png-idat-contract-set.json`、PNG IDAT+zlib stored 合成 slice が `examples/png-zlib-contract-set.json`。CI は候補、レイアウト、証拠、入力・出力の digest を含む実行記録、反例、計測レポートを保存する。Windows の再監査では、Linux の記録を候補と同じディレクトリに置いて `gate` を実行する。Windows 自身で Linux 実行が済んだという記録は生成しない。WASI は wasm32-core だけの release なので、77 errno ケースの model/Node receipt が揃えば Windows でもゲートを通過する。

## 成果物と保証

| 段階とターゲット | SHA-256 | 範囲 | 義務 | モデル・実行 | FFI | ゲート |
| --- | --- | --- | ---: | --- | --- | --- |
| P0 x86-64-linux | `e5c2334a328d02848d313e514523372af5297719ef65579e1bd097a6c9f85833` | `whole_program` | 74 | 37 ケース一致 | — | 成功 |
| P0 wasm32-core | `947d19772045b2255c397a29c53bbf92db45bb504ed9269a36269a8f374f459b` | `component` | 73 | 37 ケース一致 | — | 成功 |
| P1 x86-64-linux | `2f71bce0d55caebb1f4f579cbf84f8c5d057173e1806fd9f53acb321b575a7cc` | `component` | 8539 | 797 ケース一致 | — | 成功 |
| P1 wasm32-core | `b71c56b27c7cd95ef55bb6a993fc5165012cde8280869a8d3c0d7fecf93b2328` | `component` | 8538 | 797 ケース一致 | — | 成功 |
| P2 x86-64-linux | `dbdf3556f9ac806090b90b5f1de201c2f2994ee5daf1e7de89e207750f29cbe1` | `component` | 9684 | 797 ケース一致 | — | 成功 |
| P2 wasm32-core | `b71c56b27c7cd95ef55bb6a993fc5165012cde8280869a8d3c0d7fecf93b2328` | `component` | 8538 | 797 ケース一致 | — | 成功 |
| P3 x86-64-linux | `5852e0cfecc207dc5ef4e92b39cfb574e52177a1833b1191e0889a2c3639aeec` | `component` | 25956 | 124 ケース一致 | — | 監査済み |
| P3 wasm32-core | `4b5efd86f2b16fdaaae1599092571ae6c5a7842f268566d6d40fda3f355fd0db` | `component` | 25955 | 124 ケース一致 | — | 監査済み |
| zlib stored x86-64-linux | `10bf643d8f111cfb4f0e26f7c77b93e73833391b59e6673918e84a8421c45f9d` | `component` | 3746 | 42 ケース一致（model、Linux実行は未実施） | — | 監査済み |
| zlib stored wasm32-core | `f2d2c65c59af10aed33620ceac764c747e9d68cf00df5af5d4ae8cbdf4bb2504` | `component` | 3745 | 42 ケース一致（model/Node） | — | 監査済み |
| PNG IDAT x86-64-linux | `10bbc2b64b0ecc5015358d049f2d512a562d6399d242f6a6d436aa233208e1cf` | `component` | 3170 | 42 ケース一致（model、Linux実行は未実施） | — | 監査済み |
| PNG IDAT wasm32-core | `5d7079ec6b08a6ca87ed89bdcd8663760add44b16ac5624c2d56a44419e80cae` | `component` | 3169 | 42 ケース一致（model/Node） | — | 監査済み |
| PNG IDAT+zlib stored x86-64-linux | `67b17194e37112912bb988beacac3b297f25a83f86ddf51a4bd7bd611156f037` | `component` | 9122 | 549 ケース一致（model、Linux実行は未実施） | — | 監査済み |
| PNG IDAT+zlib stored wasm32-core | `be1e0a1c1012b45a4b48026057ba473208a7b6f3d54b288594d8526bf0b3a345` | `component` | 9121 | 549 ケース一致（model/Node） | — | 監査済み |
| WASI errno guard wasm32-core | `bc83c56dfae0a71ca1e8fdedf248edf551115156cb88655ff6ba48bd74ee52b0` | `whole_program` | 77 | 77 errno ケース一致 | — | 成功 |
| P2 libamber_up.so | `b4b33597562d0a8b5ee946ac1f8495c6c44156008ea550fda89a2266f5c09c62` | `component` | 9683 | 監査済み | C++・Go・Python と guard page 付きネイティブ実行器 | 成功 |
| P2 libamber_up.a | `43b4d914091dfb5a1622a6ca0fab824fdd573a72cf8c6623e2e3a881fd8f824e` | `component` | 9683 | 監査済み | 静的ホストにリンク | 成功 |
| P2 static-client | `cea3327cd8399025ea01fa74174ef8a51d5118dd930e3a4800a5b75c889b595a` | `component` | 9683 | 監査済み | 外部リンク後の C++ ホスト | 成功 |

P2 のワークスペース宣言から追加で13ケースを発見し、各ターゲットで証明済みモデルと実機・エンジンの結果を照合した。共有 ELF の全4種類のランナーと静的ホストの公開トレースは797操作すべてで一致した。Linux で生成した最終成果物と証拠は PATH を空にした Windows ネイティブ環境でも P2 ゲートを通過した。[成果物と CI ログ](https://github.com/a-kaibu/amber/actions/runs/47145200519)

正準 relocatable fragment の合成は、P2 静的アーカイブ profile（v1、8役割、`elf64-amber-p2stream-relobj-pc32-v1`、static archive）と P3 executable profile（v2、12役割、`elf64-amber-p3sub-relobj-pc32-v1`、固定 RX executable）の厳密に分かれた2系統だけである。P2 の再構成 archive は行40と同じ `43b4d914091dfb5a1622a6ca0fab824fdd573a72cf8c6623e2e3a881fd8f824e`、P3 の再構成 executable は行37と同じ `5852e0cfecc207dc5ef4e92b39cfb574e52177a1833b1191e0889a2c3639aeec` であり、いずれも monolithic な対応成果物およびレイアウトとバイト単位で一致する。fragment と plan は開いた未証明入力であり、composer は信頼根拠ではない。`amber_role_start` は P3 executable profile 内部の規約であってシステム linker の入口 ABI ではなく、ホスト提供シンボル、任意オブジェクト、一般再配置、P2/P3 混合、システムリンカーによる任意リンクは範囲外である。最終成果物は必ず通常の `verify`/`audit` で閉じて評価する。

共通の前提は、生存中の非重複領域、排他利用、初期化済み入力。P0 のバッファー上限は 8。P1・P2 は幅 1〜64、1回の入出力上限は64バイト、予算はオーバーフローを検査した u64。Wasm は1ページのリニアメモリ。SSE2 は x86-64 の対応プロファイルで利用し、CPU と OS の自動検出は行わない。外部静的ホストで証明した範囲は `.amber.up` 成分。ホスト側の挙動は契約の前提に含む。

## 拒否試験

| ID | 改変 | 拒否理由 |
| --- | --- | --- |
| N01 | 最終命令を減算に変更 | 全 u64 加算または SSE2 レーンの復元式に反例。反例を保存して再生 |
| N02 | コピーの境界確認または SSE2 の各残量確認を除去 | 論理領域の範囲外、または16バイト呼出しの前提が未成立 |
| N03 | コード変更前の証拠を添付 | 成果物と証拠の結び付けが不一致 |
| N04 | 実際の call 先を変更、または契約に必要な値を渡さない | 解決済み call 先、ABI、依存契約の不一致 |
| N05 | フィールドオフセットと整数幅を変更、または外部リンク後のコードページを RWX 化 | 状態表現またはロード条件の不一致 |
| N06 | アフィン証拠や状態遷移の節を改変 | 再導出した義務と証拠ステップが不一致 |
| N07 | ISA モデル、ABI、ローダー、CPU 機能、依存ロックを変更 | 独立に承認されたポリシーと不一致 |
| N08 | 公開契約の定義または指定 ID を `true` に置換 | 固定された公開契約のモデルが不明、または承認条件と不一致 |
| N09 | 証明処理量を縮小 | 存続経路に対して `unknown` |
| N10 | 前行のゼロ化または復元した前行への書込みを除去 | 初期化、状態更新、必要な部品呼出しを確認できない |
| N11 | 出力の未使用部分へ書込む、または保存レジスターを入れ替える | 許可された副作用と ABI の違反 |
| N12 | Wasm のリニアメモリ内で論理領域を越える | ページ内でも領域外アクセス |
| N13 | 未対応 opcode、未知の対象モデル、同名の別パッケージの非公開実装を指定 | 未対応または解決違反 |
| N14 | タイムアウト、生成器エラー、未実行・改変済みの試験記録 | 証拠または配布ゲートが未成立 |
| N15 | 証拠署名の省略、別鍵、役割違い、署名後の本文改変、必須ポリシーでの信頼集合省略 | Ed25519 の発行者認証、役割認可、または契約セットの必須条件が未成立 |

N01 の記録を再生するには、変異後の成果物・そのレイアウト・対応する契約セット・`.replay.json` を同じ順で `amber-machine replay` に渡す。安全でない範囲外アクセスの変異はモデルに渡し、実機の成功記録は作らない。

## 計測の読み方

Intel(R) Xeon(R) 6975P-C の Linux CI で、同じ入力による2回目の計測を抜粋した。P2 の ELF は 808 バイト、証拠は 4,635,813 バイト。

| P2 x86-64 の工程 | 時間 ms | ピーク生存ヒープ KiB |
| --- | ---: | ---: |
| 構文・名前解決 | 0.556 | 136.3 |
| 符号化 | 0.026 | 49.6 |
| リンク | 0.010 | 50.9 |
| 義務生成 | 3.551 | 3112.0 |
| 証拠生成器内部 | 0.788 | 9067.4 |
| 証拠生成器との通信を含む処理 | 77.920 | 31029.8 |
| 復号を除く独立監査 | 17.322 | 6580.9 |

| 幅 | スカラー ns/行 | SSE2 ns/行 | 参照ループ ns/行 |
| ---: | ---: | ---: | ---: |
| 1 | 6.1 | 6.4 | 2.1 |
| 15 | 50.2 | 52.1 | 7.3 |
| 16 | 51.6 | 11.5 | 7.6 |
| 17 | 54.3 | 17.0 | 5.9 |
| 64 | 159.5 | 38.7 | 2.1 |

共有ライブラリの小さい `requirements` 呼出しは 1.1 ns/回。完全な結果、各ドライバーの時間とピークメモリ、初回起動、再利用実験は CI の `report.json` にある。[計測レポート付き CI](https://github.com/a-kaibu/amber/actions/runs/47145200519)

SSE2 の効果は16バイト未満では現れない。復元ループだけを実行する参照器は API の状態検査や ABI の費用を含まない。比較では同じ出力を確認した。固定上限64の測定を PNG 全体の性能へ外挿できない。キャッシュ再利用では毎回独立監査を行い、同一成果物では外部生成を省く。依存、モデル、レイアウト、外部リンク後の配置を変えたケースでは証拠を再生成した。

## 方針と限界

検証の信頼基盤は、対象の復号と型検査、領域・ABI・ロード条件、状態表現、記号演算、状態遷移とランクの規則、証拠検査器。検査器は最終バイト列から義務を再構築する。P0 の代数証拠、CRC の GF(2) 証拠、PNG Average/Paeth bpp=1 と bpp=4 の限定非線形 bitvector DAG 証拠と Up の専用状態遷移証拠を採用し、一般の SMT/LRAT には依存しない。証拠 v19 / proof v19 では、WASI errno guard 用の `wasi_errno_case` claim を `checked_wasi_errno_case` で完全に照合し、外部生成器 request/response は schema v10 でその errno・host event・termination を送る。既存の非線形証拠では引き続き、繰り返し出る非線形DAGを proof と外部生成器 request/response の最上位 `bitvectors` 表へ first-use order で一意に置き、等式stepと compact request は数値参照だけを持つ。重複・未使用・順序変更・範囲外参照・非正準DAGを拒否し、checker は参照を唯一の正準DAGへ解決したうえで、artifact から再構築した actual/expected の両方との構造一致だけを受け入れる。構造一致は一方向に健全だが incomplete であり、意味的同値 oracle はない。bpp=4 Average/Paeth を含む`png2_span`と、総長4〜64の固定4バイトtype接頭辞をdataと区別せず1つのCRC状態で通す `crc32_chunk_span` を含む現在の v19 P3 proof はnative 15,314,018 バイト・25,956義務、Wasm 15,317,885 バイト・25,955義務で、共有DAG表は350 entries、外部 request/response も32 MiB上限を約17.4MiB下回る。len 0〜3 に義務はなく、chunk type合法性検査、chunk長フィールド、複数chunk parsing、streaming、完全なPNG構文は非目標である。PNG IDAT envelope の CRC を nonlinear validation へ接続するため、wire tag 11/12 の canonical `xor32` と右辺定数マスク限定 `and32` を持つ形へ evidence/proof v19・request v10 とした。反例入力には `crc32_chunk`・`png_idat`・`png_zlib`・`png_zlib2`・`png_image_zlib`・`png_image_filter1_zlib`・`png_image_filter3_zlib`・`png_image_filter2_rows2_zlib`・`png_image_sub_up_rows2_zlib`・`png_image_sub_avg_rows2_zlib`・`png_image_up_paeth_rows2_zlib`・`png_image_sub_paeth_rows2_zlib`・`png_image_up_avg_rows2_zlib`・`png_image_avg_paeth_rows2_zlib`・`png_image_sub_sub_rows2_zlib`・`png_image_avg_avg_rows2_zlib` と WASI の concrete `errno` があり、replay schema は v6 である。非WASIのbyte/bitbyte/bitvector byte反例では、replayは記号式の再評価だけでなく、 concrete model output の該当byteがactual側と一致しexpected側と違うことも照合する。証拠と試験記録の結び付きは digest を照合する。実行記録（receipt）は schema `amber-machine-test-v3` で、artifact・layout・契約セット・コーパスに加えて、検証に使った命令意味論の版を表す `model_release` を候補 binding の値と一致させる。命令モデルを更新した場合、同じ機械語を再検証しても旧モデルの実行記録は区別されて受理されない。加えて、証拠・反例記録・実行/FFI/ワークスペース試験記録は Ed25519 の発行者署名と用途別役割を検査できる。署名検証に使う公開鍵集合は信頼入力であり、既定では署名は任意だが署名付き記録には `--trust` が必要で、契約セットの `require_attestation` を有効にした場合はすべての対応記録に信頼済み署名が必須になる。

Up stream の状態遷移では、scalar core Wasm と scalar x86-64 native のそれぞれ79件すべてが machine-checked である。内訳はどちらも70件の terminal transition、8件の compositional `up_commit` backedge、1件の rank である。SSE2/vector native stream でも1039件すべてが machine-checked である。内訳は896件の vector loop exit、128件の backedge（120件が span 1、8件が span 16）、14件の non-loop terminal/entry transition、1件の rank であり、`assumed_transition` は残らない。rank は scalar の uniform inventory `[1]` または SSE2 の mixed inventory `[1,16]` に対し、span ごとの独立した算術証書を canonical order で持つ。各証書は measure・invariant・guard・recurrence・frame を明示し、machine state・pc・opcode・target 名を含まない。checker は artifact から再生成した inventory と canonical certificate order、StepEntry.0 と全 scalar/vector backedge proof への依存を照合する。native witness は sparse だが、pc/offset、branch target、register write width、ZF/CF provenance、workspace access、entry-`rsp` 相対 frame、terminal packing/frame/callee-saved restoration、loop-header induction state、canonical final writes を independent checker が artifact から再実行して照合する。backedge は exact `up_commit` target、call-site/return offset、span 1/16、exact SysV argument tuple、stack alignment/private frame、volatile register/flags の post-call 不可用性を照合し、さらに call step の `callee` evidence で exact `up_commit`/`up_span`/`copy` chain を independent decoded artifact から inline expansion する。scalar chain の証拠は `output+processed` と `workspace+24+col` への恰好2つの byte write と `(input[processed]+previous[col]) mod 256` 関係を明示する。SSE2 chain は scalar chain の証拠を再利用せず、span 1 では vector dispatch prologue と scalar tail、span 16 では unaligned `movdqu`、16個の独立な modulo-256 `paddb` lane、unaligned vector store を exact にたどる。span 16 の合成は lane ごとの `output+processed+lane` と `workspace+24+col+lane` への恰好32個の write であり、値は lane-indexed byte-sum term である。nested callee order/footprint/return offsets、32-byte private stack、balanced return/rsp、callee-saved closure も照合する。control-field や caller-frame write は足跡外として fail-closed であり、verified callee contract evidence は依存関係として残るがこの instantiation の代替ではない。witness checker は汎用 Wasm/native 意味論や独立検証済み kernel ではなく、Amber の記号モデルとデコーダーを信頼基盤に含む。

`png_image_filter2_rows2_zlib_span` は、固定PNG signature/IHDR、単一IDAT、final stored-block zlib stream、height2・両行 Up filter type 2、row-major reconstruction、zero-fill、validity byte、物理保存 suffix を artifact-first に検査する。総長は60〜64、scan payload長4〜8、奇数scan payload長は invalid である。

`png_image_sub_up_rows2_zlib_span` は、固定PNG signature/IHDR、単一IDAT、final stored-block zlib stream、height2・row0 Sub filter type 1・row1 Up filter type 2、row-major reconstruction、zero-fill、validity byte、物理保存 suffix を artifact-first に検査する。総長は60〜64、scan payload長4〜8、奇数scan payload長は invalid である。
`png_image_sub_avg_rows2_zlib_span` は、同じ container で row1 が PNG Average filter type 3 の bounded sliceであり、left-plus-above predictor付き row-major reconstruction、zero-fill、validity byte、物理保存 suffix を artifact-first に検査する。総長は60〜64、scan payload長4〜8、奇数scan payload長は invalid である。

`png_image_up_paeth_rows2_zlib_span` は、同じ container で row0 が PNG Up filter type 2、row1 が PNG Paeth filter type 4 の bounded sliceであり、left/above/upper-left から選ぶ Paeth predictor付き row-major reconstruction、zero-fill、validity byte、物理保存 suffix を artifact-first に検査する。総長は60〜64、scan payload長4〜8、奇数scan payload長は invalid である。

`png_image_sub_paeth_rows2_zlib_span` は、同じ container で row0 が PNG Sub filter type 1、row1 が PNG Paeth filter type 4 の bounded sliceであり、Sub recurrenceで復元した row0 を above/upper-left に使う Paeth predictor付き row-major reconstruction、zero-fill、validity byte、物理保存 suffix を artifact-first に検査する。総長は60〜64、scan payload長4〜8、奇数scan payload長は invalid である。

`png_image_up_avg_rows2_zlib_span` は、同じ container で row0 が PNG Up filter type 2、row1 が PNG Average filter type 3 の bounded sliceであり、direct residual row0 を above input に使う left-plus-above predictor付き row-major reconstruction、zero-fill、validity byte、物理保存 suffix を artifact-first に検査する。総長は60〜64、scan payload長4〜8、奇数scan payload長は invalid である。

`png_image_avg_paeth_rows2_zlib_span` は、同じ container で row0 が PNG Average filter type 3、row1 が PNG Paeth filter type 4 の bounded sliceであり、Average recurrenceで復元した row0 を above/upper-left に使う Paeth predictor付き row-major reconstruction、zero-fill、validity byte、物理保存 suffix を artifact-first に検査する。総長は60〜64、scan payload長4〜8、奇数scan payload長は invalid である。

`png_image_sub_sub_rows2_zlib_span` は、同じ container で両行とも PNG Sub filter type 1 の bounded sliceであり、各行が独立した horizontal recurrenceによる row-major reconstruction、zero-fill、validity byte、物理保存 suffix を artifact-first に検査する。総長は60〜64、scan payload長4〜8、奇数scan payload長は invalid である。
`png_image_avg_avg_rows2_zlib_span` は、同じ container で両行とも PNG Average filter type 3 の bounded sliceであり、row0 の half-floor recurrence と row1 の left/above Average reconstruction、zero-fill、validity byte、物理保存 suffix を artifact-first に検査する。総長は60〜64、scan payload長4〜8、奇数scan payload長は invalid である。

対応命令と未対応範囲は [ISA.md](ISA.md) を参照。WASI は README の固定2-iovec fd_write errno guard（errno 0〜76の77義務、errno 0のみ正常 return、1〜76は明示 trap、nwritten と stdout 配送は不請求）だけに限定され、一般の Preview1、Component Model、完全な PNG（一般のフィルター連結、任意の chunk 境界や複数chunk、type合法性検査、bpp>4 または非行スパンの Average/Paeth を含む）、別の ISA、汎用の外部リンカー再配置、ネットワーク取得は指示書の後続範囲。限定 PNG へ進むには、単一IDAT内の bounded stored payload を超える複数chunkの境界とCRC連結、一般inflate、他フィルターの契約を追加し、領域・状態を実際の部品呼出しへ接続する。別 ISA には命令意味と ABI と成果物ローダーが必要。証明サイズとプロセス間転送量は共有DAG表で大きく削減したが、より広いフィルター条件やより大きなモデルでは引き続き規模の制約になる。
