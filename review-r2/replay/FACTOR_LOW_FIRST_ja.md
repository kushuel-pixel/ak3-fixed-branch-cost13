# 補助レジスタ86本と第1検査の端から端までの接続

今回の範囲は、第3ブロック3回・第一変数固定から得た8生成元の自由群方程式で、共役語が生成元1・2・6とそれらの逆元からなる任意語の場合。

- `original_forces_all_low_registers`（`AK3FactorBridgeLowFinal.lean`）: 方程式に解があるなら、全86本の補助レジスタはその解の対応する像と一致する。各行の保存番号・命令の照合と、先行行だけを使う帰納法で示した。保存値そのものを公理にはしていない。
- `first_original_return` と `first_actual_phase_links`（`AK3FactorBridgeFirstReturn.lean`）: 第1検査の4周期行と2組の同一語制約を、元の方程式および5点置換の作用に接続。
- `original_passes_first`（`AK3FactorBridgeFirstPass.lean`）: 方程式に解があれば探索実装の `Shortlist.first` は必ず true。短い周期への切替、開始点の符号化、4段の周回、同一語制約、積の共役判定まで含む。語長や d、j の上限は前提にない。
- `second_pairs_mod_six`（`AK3FactorBridgePackedPeriods.lean`）: 第2検査の係数は指数が法6で同じなら一致。第2検査全体が true になる定理はまだない。

## 再生

HOME の Lean 4.35.0 と既存の依存を使い、`run-factor-input-replay.sh` が通った状態で:

```bash
sha256sum -c FACTOR_LOW_FIRST_SHA256SUMS
AK3_LOW_JOBS=3 bash run-factor-low-first-replay.sh
```

補助レジスタは1本ずつ86モジュール、並列は最大4、各アドレス空間の上限は8 GiB。有限確認は `decide +kernel`、最終定理の公理は標準3公理のみ。この再生は既存依存を利用する増分確認。

## 次

第2〜6検査の残り82周期行と、旧判定で使う同一語リンクを接続する。第6検査は戻りが不可能なことを既に照合済みだが、それを元の方程式に適用するにはこれらの接続が必要。費用下界とAK(3)全体の不達はいずれも未確定。
