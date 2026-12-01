# 下限13の追補：写像を外して固定した証人に適用する

[査読用第2版](https://www.dropbox.com/preview/Vesta/documents/AK3_COST13_LEAN_REVIEW_R2_2026-12-01.zip) に対する追補です。第2版は変更しません。

- `AK3PhiInjective.lean` の `phiZ_injective`：すべての整数 j で φⱼ は単射。B を2つ並べ、座標を入れ替える群に写します。φⱼ の像は入れ替えを含まない部分に入り、片方の座標を読むと入力が戻ります。
- `AK3ThirdTwistBase.lean`：上流の `FourTwist` 定義と補題。固定コミット `21f33a63eb340e9327c1b627be4f46fa93f86eac` の third-block.tar.gz からそのまま収録。
- `AK3Cap13Connect.lean` の `fixed_witness_requires_cost13`：第三ブロックを表す `FourTwist` で第一変数 a が [-1,2,3,4,5,6]、h=b⁻¹ が ±1・±2・±6 の語 w による場合、2を消去して自由簡約した長さが13以上。d=b⁻¹c や j に上限はありません。

Windows SUB・Lean 4.35.0 で3本を増分検証。単射性・接続定理とも `propext`、`Classical.choice`、`Quot.sound` のみ。全環境のクリーン再ビルドは行っていません。

## 再検査

- 第2版から再構築する場合は第2版の案内に従い、`replay/replay-build` と `fresh-addon` を作成。次に `replay` で `lake env python -B <追補の絶対パス>/recheck.py <第2版の展開先>`。
- 既存のWindows SUB成果物を使う場合は `python -B recheck.py <SUBの研究作業先> --sub-incremental`。どちらも新規一時ディレクトリに3本だけ再コンパイルします。
- 新しい2定理の監査結果は `LEAN_SUB_INCREMENTAL.log`。付属の `SHA256SUMS` は追補内のファイルを固定します。

元の操作列に対する定理は、制約なしで「ある三変数の証人が存在する」までです。今回の定理は制約を満たす証人にだけ効き、そのような証人を全経路から選べるとは主張しません。13での達成や、AK(3)の手数下界・全体不達も主張しません。
