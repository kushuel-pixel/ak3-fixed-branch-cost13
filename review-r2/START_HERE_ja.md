# 固定第三ブロック：射影語長の下限13
## 何を示したか
固定した方程式 `compareZ j d = target (liftedInput w)` について、解なら `13 ≤ (reducedInput w).length`。j は任意の整数、d は定義された自由群 B の任意の元。入力 w は符号付き生成元1・2・6の列。コストは2とその逆元を消去し、1・6の列を自由簡約した後の語長です。長さ13で解があるとは示しません。この固定方程式の結果をAK(3)の手数下界、全枝の不達、ACC-P000040/059の更新とは扱いません。上流でこの枝を選ぶ根拠は基準資料 `replay/FACTOR_BUDGET_ELEVEN_ja.md` も参照し、形式化済み範囲と区別してください。

## 読む順番
1. `AK3-length12-insertion-007/AK3Cap13PackDone.lean` の `original_requires_cost13_kernel` と `bucketCover`。
2. 同フォルダの `AK3Cost13Selected.lean`（元の等式から有限検査への含意）と `AK3Cap13CoverChecked.lean`（区画被覆）。語長11以下の基礎定理は `replay/src/AK3FactorBridgeBudgetEleven.lean`。
3. `evidence/SUB_CHECK.json`、`evidence/AK3Cap13PackDone.log`、`evidence/AK3Cap13CoverChecked.log`。全972区画（242個の4区画パックと既存4区画）、全36統合グループ、被覆、最終定理の順に照合。完了時刻は12月1日11:19 JST。
4. `CLAUDE_REVIEW_ja.md` はそのままレビュー依頼に使えます。

## 記録の意味
Lean 4.35.0 の最終定理の推移的公理は `propext`、`Classical.choice`、`Quot.sound` のみ。Windows SUB の基準1,116モジュールは空の出力先から開始し、39本目のスタック停止後、同じ回の38成果物から再開して完了しました。追加検証もSUBで実施し、区画の既検証成果物をハッシュ照合して最終定理までつなげています。別環境での追加モジュール再ビルドは未実施です。保存ログは過去の実行記録であり、再実行の代わりではありません。基準ソースの参照コミットは `21f33a63eb340e9327c1b627be4f46fa93f86eac`。今回の追加ソースはコミット参照ではなく本同梱のハッシュで固定しています。`evidence/receipts` はSUBのソース・生成物ハッシュです。生成物と外部依存そのものは同梱していないため、保存された生成物ハッシュの照合はSUBで実施済みですが、ZIP単体では元の生成物を再照合できません。

## 再現
展開先で `python -B verify_snapshot.py`。ZIP内の全内容SHA-256、基準スナップショット、証跡のソースハッシュ、最終監査と、最終定理から見た追加ソース依存順を確認します。Lean実行はしません。

完全な再コンパイルは別途、Lean 4.35.0、Git、Python、外部依存を取得できる環境で実施します。`replay` に移動して:
```sh
lake exe cache get
lake env python -B ../rebuild.py
```
Windowsは `python`、Linuxは必要に応じて `python3` を使ってください。新しい `replay-build` と `fresh-addon` を使用し、既存のプロジェクト生成物を使いません。Leanは直列（基準のメモリ上限7168 MB、追加3072 MB）、外部依存は固定コミットのキャッシュ利用です。数時間かかる見込みです。この新しい一括スクリプトは依存順と構文のみ確認済みで、全再ビルドは未実行です。実行した場合は最後の `PASS_COST13_KERNEL_REBUILD` と最終公理出力を確認してください。SUBで実際に使った個別スクリプトも同梱しています。

## Claude査読後の修正（第2版）
旧進捗文書2本に当時の記録であることを明記しました。Leanソース、保存ログ、実行手順本体は変更していません。

- 射影は `AK3FactorLowerSplit.lean:16` の `skeleton` で符号を問わず `.middle` を落とし、`AK3FactorBridgePackedInput.lean:17` の `packedSkeleton` を経て、`AK3FactorBridgeInputReduced.lean:114` の `reducedInput` で自由簡約します。
- 基準の `AK3FactorWitnessEval.lean:92` には別用途の `native_decide` が残っています。インポートの有無と最終定理の証明依存は別です。SUBの `#print axioms` 保存ログでは最終定理の推移的依存は標準3公理のみです。ZIP全体から `native_decide` を取り除いたという主張ではありません。
- `AK3Cap13BatchDone.lean`、`AK3Cap13Three.lean`、`AK3Cap13PilotPacks.lean` は旧経路・試験用で、最終定理の依存先ではありません。現在の入口は `AK3Cap13PackDone.lean` です。
- ClaudeはZIPの照合・主要ソース・保存ログを確認しました。別環境でのLean実行・再ビルド、上流の固定枝選択の数学的査読は未実施です。
