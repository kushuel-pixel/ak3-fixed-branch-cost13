# AK(3): Projected-cost lower bound of 13 for a fixed branch

固定第三ブロックの自由群方程式に対する、射影コストの下限です。ここでのコストは、符号付き生成元 1・2・6 の入力語から ±2 を消し、残りを自由簡約した後の語長です。**AK(3) の操作回数ではありません。**

## 読む順番

1. [査読用第2版の案内](review-r2/START_HERE_ja.md) — 任意の整数 `j` と自由群の元 `d` について、固定方程式に解があれば射影コストは13以上です。最終定理は [original_requires_cost13_kernel](review-r2/AK3-length12-insertion-007/AK3Cap13PackDone.lean)。
2. [追補の案内](connection-supplement/START_HERE_ja.md) — すべての整数 `j` で `phiZ j` が単射であることを示し、第2版の下限を [fixed_witness_requires_cost13](connection-supplement/AK3Cap13Connect.lean) へつなぎます。第一変数を `[-1,2,3,4,5,6]` に固定し、第二変数の逆元が ±1・±2・±6 の語で表される証人が対象です。

元の第三ブロックは**第二行を固定し、第一行に右乗法をちょうど3回**使います。元の操作列から三変数の証人が存在するところまでは帰着できますが、上の制約を満たす証人を任意の経路から選べるとは示していません。コスト13での達成、AK(3) の到達可否、ACC-P000040・059 の更新も主張しません。

## 再現と確認範囲

- `review-r2` で `python -B verify_snapshot.py` を実行すると、収録内容のハッシュと保存証跡を照合できます。Leanの再コンパイルは別手順です。
- 追補の `recheck.py` は第2版の生成物を使って追補3本を再コンパイルします。手順は各案内を参照してください。追補のハッシュ一覧は元の改行のままなので、Git Bash の `sha256sum -c` が改行を解釈できない場合は Python の再検査手順を使ってください。
- SUB（Windows）で第2版と追補を Lean 4.35.0 で確認しました。追補は増分検証で、別環境での全再ビルドは未実施です。最終定理の保存公理監査は `propext`、`Classical.choice`、`Quot.sound` のみ。別レビューはソース・保存ログの照合までで、Leanの再実行や上流の枝選択の数学的査読は行っていません。

各ディレクトリは、下記の査読済みZIPの内容をバイト変更せず展開したものです。

| 元ZIP | SHA-256 |
| --- | --- |
| `AK3_COST13_LEAN_REVIEW_R2_2026-12-01.zip` | `d6b673dcd9df16d8a7743857797e3103532672a8d9e4c7484782940c898a83de` |
| `AK3_COST13_CONNECTION_SUPPLEMENT_2026-12-01.zip` | `7cc1b1c73c721d2bfbffec884bc3d7137fa6d1ea38ce0c9b945b2b9e640e11b8` |
