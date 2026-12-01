# 自由群方程式：限定した共役語で費用11以下を排除

今回の定理は第三ブロックの第一変数固定から得た8生成元の自由群方程式を扱う。共役語は `1, 2, 6` とその逆元からなる符号付き語 `w`。費用は `2` とその逆元を除き、残る `1, 6` の列を自由簡約した後の長さ。

**`original_requires_reduced_cost_twelve`**（`AK3FactorBridgeBudgetEleven.lean`）: 任意の整数 `j`、任意の自由群元 `d` について `compareZ j d = target (liftedInput w)` なら上記の費用は12以上。従って、費用が11以下なら元の自由群方程式に解はない。任意個の `2` の挿入、任意の `d`、余分な語長について上限を置いていない。12で解があることや、別の生成元を含む共役語、AK(3)全体の不達は主張しない。

## 証明の接続

1. 第1検査と全86補助レジスタは `FACTOR_LOW_FIRST_ja.md`。保存値を仮定せず、各行の命令照合と先行行の帰納法で元の方程式へ接続。
2. `all_cycle_coefficients`、`original_returns_in_all_plans`: 全6検査の86周期行を照合し、元の解の5点置換がそれぞれの周回を閉じる。
3. `phase_link_actual`: 第1〜5検査の旧プログラムが参照する同一語リンク76組を照合。使われる11個の作用表について全60入力との一致も確認。
4. `original_raw_passes`: すべて同じ骨格と指数で、第1〜5検査の実装が true を返す。既存の費用11以下の分類で残る組を得るが、その第6検査は閉じない。これで元の自由群方程式と矛盾する。

## 再生

HOME の Lean 4.35.0 と既存依存を使う。前段の `run-factor-low-first-replay.sh` と費用11以下の既存有限照合の成果がある状態で:

```bash
sha256sum -c FACTOR_BUDGET_ELEVEN_SHA256SUMS
AK3_BUDGET_JOBS=3 bash run-factor-budget-eleven-replay.sh
```

有限照合は `decide +kernel`、最終定理は `propext`、`Classical.choice`、`Quot.sound` のみ。各プロセスの上限は8 GiB、並列は最大4。この手順は既存依存を使う増分再生であり、クリーンビルドの証拠ではない。
