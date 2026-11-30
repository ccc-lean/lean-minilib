# minilib 待辦事項

原則：**極小化優先，但「誠信與工程」的投資不省**。
排序 = 簡單 × 重要。大塊數學（ε-δ、畢氏、Bayes）排在工程基礎之後。

## P0：簡單且重要

- [x] **`@[simp]` 標記**：把語法可逆、零維護成本的引理標上 `@[simp]`
  （`one_mul`、`mul_one`、`add_zero`、`zero_add`、`mul_zero`、`zero_mul`、
  `sub_self` 等）；不標結合律/交換律。
- [x] **自然數嵌入實數**：`natCast : Nat → Real`（零新公理）＋
  `OfNat Real 2..9` 實例，解鎖具體例子；
  順手補 `natCast_nonneg`、`natCast_pos`、`natCast_add`、
  `mul_nonneg`、`inv_pos`（後兩者馬上被機率模型用到）。
- [x] **關閉 `autoImplicit`**：每個檔案加 `set_option autoImplicit false`，
  杜絕裸名拼錯被自動繫結吞掉的問題（開發期已踩過多次）。
- [x] **CI**：GitHub Actions 跑 `lake build Examples`。

## P1：重要但較難

- [x] **機率公理的具體模型**：非空 list 上的均勻分佈
  `P s = count(s)/length`，證明五條公理全部成立（`uniformProbSpace`）。
  （公理化結構至少要一個非平凡模型，是極小化的誠信底線。）
- [x] **文件**：更新 `architecture.md` 路線圖與 `axioms.md`。

## P2：大塊數學（依需求啟動）

- [ ] ε-δ 極限與導數（`Calculus`）
- [ ] 畢氏定理（`Geometry`；需先補 `sq` 的展開引理）
- [ ] 條件機率與 Bayes（`ProbStat`）
- [ ] 有限統計：平均數、變異數（配合均勻模型）

## 不做（守住極小化）

- 集合理論、測度論、從 ℚ 構造實數、Mathlib 相容層。

## 已知設計限制（記錄，不修）

- `Real` 的 `0`/`1` 字面值實例是 `scoped`（需 `open Minilib`），
  `2..9` 則是全域——不一致但安全，避免與 core 的全域
  `OfNat` 實例衝突。
- 機率模型的 `if` 分案使用已 deprecated 的 `if_pos`/`if_neg`
  已改為 `ite_eq_left`/`ite_eq_right`；無其他技術債。
- `Real` 無模型，一致性是相對的（設計選擇，見 `dev-guide.md`）。
