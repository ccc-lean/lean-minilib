# minilib 路線圖與版本歷史

> **2026-12 重新規劃**：今後方向見 [`plan.md`](plan.md)（階段 A–E）；本檔保留歷史與細項。

## 版本歷史

| 版本 | 內容 |
|---|---|
| v0.1 | 專案骨架：lakefile + Minilib.Basic |
| v0.2 | 六層首批：Logic（排中律）、Set（謂詞集合）、Algebra（群/環/域）、Calculus（實數公理）骨架、Geometry（座標點）、ProbStat（機率公理）；Examples 測試檔 |
| v0.2.1 | doc/ 重組：architecture.md、dev-guide.md |
| v0.3 | natCast 與 Real 字面值（2..9）、均勻分佈模型 uniformProbSpace、@[simp]、autoImplicit off、GitHub Actions CI |
| v0.4 | P1.5：sq 展開引理、distSq_eq_zero_iff、p_mono/p_union/p_compl_union、Set 補強、有限統計（mean/variance） |
| v0.5 | P1.6：p_diff、Set 對稱補齊、natCast_mul、dot 基礎、CI badge |
| v0.6 | P1.7：natCast 完全保序（le/lt/inj）、命題分配律補齊、dot/distSq 存款、統計單調性 |
| v0.7 | P1.8：**Bayes 定理**、**畢氏定理**、條件機率、Set 恆等式、inv_le_inv、variance_eq 前置、doc/theorems.md |
| v0.8 | P1.9：**平行四邊形定律**、機率獨立性、縮放與共線（collinear_scale）、均勻模型正性 |
| v0.9 | 變異數計算公式 variance_eq（E[X²]−E[X]²）、**Archimedean 性質**（完備性第一次兌現） |
| v0.10 | P1.10：自然數冪 npow、**中點**、**sup 刻劃**（exists_lt_of_sup）、**期望值與 Markov 不等式**（統計層與機率層接軌） |
| v0.11 | P1.11：**逆畢氏定理**、**Chebyshev 不等式**、平均數平移不變性、n-ary 全機率公式、eq_zero_of_add_self |
| v0.13 | P1.10-5：**√2 的存在性**（`sqrt2_exists`，完備性第二次兌現）、有序域除法與序輔助引理 |
| v0.14 | P2 第 0 步：ε-δ 基礎設施——`abs`/`min`/`half`、`abs_le` 樞紐、`abs_triangle`、序搬移引理；公理稽核 |
| v0.15 | P2 第 1 步：ε-δ 極限——`TendsTo`、`lim_const`、`lim_add`、`TendsTo_congr`、`lim_unique` |
| v0.16 | P2 第 2 步：導數——`HasDerivAt`、`deriv_const`、`deriv_id`、`deriv_add` |
| v0.17 | P2 第二波：`lim_mul`——`mul_nonpos_*`、`abs_mul`、局部有界估計 |
| v0.18 | P2 第 3 步：`lim_neg`／`lim_sub`、可微⇒連續（`deriv_continuous`）、`deriv_mul`／`deriv_neg`／`deriv_sub`／`deriv_const_mul` |
| v0.19 | P2 第 4 步：鏈式法則——`TendsTo_comp`、`div_mul_div_cancel`、`deriv_comp` |
| v0.20 | P3 第 5 步：連續性基礎——`ContinuousAt`／`ContinuousOn`、const/id/add/neg/sub/mul/const_mul/comp、可微⇒連續 |
| v0.21 | P3 第 6 步：**中間值定理**（`IVT`，sup＋完備性） |
| v0.22 | P3 第 6b 步：**連續⇒有界**、**EVT**（上／下確界可達）；`max`、局部有界／正間隙 |
| v0.23 | P3 第 7 步：**Fermat 引理**、**Rolle 定理**、**均值定理 MVT** |
| v0.24 | P3 第 8 步：**`Complex` 是域**、共軛、模平方乘法性；多項式層（**求值同態**、**因式定理**）；`ring_ac` 迷你正規化 tactic |

## 規劃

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

## P1.5：確定可做的收尾（當前批次）

原則：不碰 ε-δ、不新增公理、只消費現有引理。執行順序 2 → 3 → 1 → 5 → 4。

- [x] **2. `sq` 展開引理**（`Algebra`，畢氏前置，先存起來）
  `Ring.sq` 定義、`sq_add`、`sq_sub`（一般環形式，避開字面值 2）、
  `sq_eq_zero`（Field）
- [x] **3. 幾何基本完備性**（`Geometry`）
  `distSq_eq_zero_iff`（用 `sq_nonneg`＋`sq_eq_zero`）、
  `cross_zero_right`、`cross_self`、共線對稱變體
- [x] **1. 機率推論定理**（`ProbStat`）
  `p_mono`（單調性）、`p_union`（容斥 `P(s∪t) = P s + P t - P(s∩t)`）、
  `p_compl_union`；前置：`Ring.eq_sub_of_add_eq`、
  `Calculus.le_add_of_nonneg_right`
- [x] **5. `Set` 層小補強**
  `eq_union_diff`（`s ⊆ t → t = s ∪ (t\s)`）、`diff_subset`、
  `image_mono`、`preimage_mono`
- [x] **4. 有限統計**（`ProbStat`）
  `listSum`、`mean`、`variance`；`listSum_nonneg`、`mean_nonneg`、
  `variance_nonneg`（前置：`Calculus.add_nonneg`）
  完成後即為「離散統計」最小可用集，配合 `uniformProbSpace`

## P1.6：零風險收尾批次（當前批次）

原則同 P1.5：不碰 ε-δ 凍結區、零新公理。執行順序 1 → 2 → 5 → 3 → 4。

- [x] **1. 機率層收尾**：`p_inter_le_left/right`（各一行，`p_mono`＋
  `inter_subset_*`）、`p_diff`（`P(s\t) = P s − P(s∩t)`，
  日後 Bayes 會消費的形狀）
- [x] **2. `Set` 層對稱補齊**：`compl_compl`、`compl_empty`、`compl_univ`、
  `inter_distrib_right`、`union_distrib_right`（各一行）
- [x] **5. 統計可用性**：`listSum_append`、`listSum_map_const`、
  `mean_map_const`（非空）；前置：`Ring.mul_left_comm`
- [x] **3. `natCast_mul`**：嵌入與乘法相容（Bayes 分式運算的前置）
- [x] **4. `dot` 向量基礎**（畢氏前置）：`dot_comm`、`dot_zero_left/right`、
  `dot_neg_right`、`distSq_eq_dot_self`（`distSq p q = dot (p−q) (p−q)`，定義展開即 rfl）
- [x] **README**：CI badge

## P1.7：零風險收尾批次二（當前批次）

- [x] **Logic**：`and_or_distrib_left`、`or_and_distrib_left`（命題邏輯分配律補齊）
- [x] **Algebra**：`sub_zero`、`neg_sub`、`add_le_add`（Calculus）
- [x] **Calculus**：`natCast_le_natCast`、`natCast_lt_natCast`、`natCast_inj`
  （嵌入完全保序——日後 sup/IVT 論證基礎）
- [x] **Set**：`union_diff_self`（無條件版 `s ∪ (t\s) = s ∪ t`）
- [x] **Geometry**：`distSq_nonneg`、`subP_self`、`subP_zero_left`、
  `cross_neg_left/right`
- [x] **ProbStat**：`p_diff_le`、`listSum_mono`、`mean_mono`（逐點 ≤ 則平均 ≤）

## P1.8：前置存款兌現批次（Bayes 與畢氏提前解鎖）

P1.5–P1.7 的存款使原 P2 兩項提前可證。執行順序 4 → 5 → 3 → 1 → 2 → 6。

- [x] **4. Set 恆等式**：冪等（`inter_self`、`union_self`）、單位
  （`inter_univ`、`union_empty`、`diff_self`）、吸收律
  （`union_inter_self`、`inter_union_self`）
- [x] **5. 序與域**：`Ring.sub_add_cancel`、`sub_le_self`、`sub_nonneg`、
  `lt_of_lt_of_le`、`inv_le_inv`
- [x] **3. 機率周邊**：`p_add_compl`（重構 `p_compl`）、`p_le_one`、
  `p_inter_le` 族已備
- [x] **1. 條件機率＋Bayes**：`p_cond` 定義、`p_cond_le_one`、`p_cond_self`、
  `bayes`、`p_total`（全機率公式，二分割）
- [x] **2. 畢氏定理**：`Add Point`、`pneg`、`dot_pneg_*`、`dot_add_left/right`、
  `dot_add_pneg_self`、`Algebra.sub_add_sub_cancel`、
  `sub_sub_sub_cancel_right`、`pythagoras`
- [x] **6. 統計**：`listSum_eq_zero`（全非負總和為零則各項為零）

## P1.9：零風險收尾批次三（當前批次）

- [x] **1. 條件機率可加性**：`Field.div_add_distrib`、`p_cond_add`
- [x] **2. 平行四邊形定律**：`dot_add_self`、`dot_sub_self`、
  Real 引理 `add_add_neg_add`、`add_add_right`、`add_add_left`、
  `pair_neg_pair`、`parallelogram`
- [x] **4. 均勻模型正性**：`mul_pos`、`setFilter_ne_nil_of_mem`、`uniform_pos`
- [x] **3. 機率獨立性**：`Independent` 定義、`independent_symm`、
  `independent_compl_left/right`、`independent_iff_cond`
- [x] **5. 縮放與共線**：`scale`、`dot_scale_left/right`、`cross_comm`、
  `cross_scale_left/right`、`Algebra.mul_sub`、`subP_scale`、
  `distSq_scale`、`collinear_scale`
- [x] **6. 變異數計算公式** E[X²]−E[X]²（`variance_eq`；前置：
  `listSum_congr`、`listSum_add_map`、`listSum_map_mul_neg_left/right`、
  `listSum_map_id`、`mean_congr`、`mean_add_map`、`mean_neg_map`）
- [x] **7. Archimedean 性質**（`archimedean`：`∀ x, ∃ n, x < natCast n`；
  完備性公理的第一次兌現——sup 論證＋`not_forall`/`not_imp` 反證）

## P1.10：基礎設施與招牌定理批次（當前批次）

- [x] **1. 自然數冪**：`npow`（Mul+One 層級）、`npow_zero/succ`、
  `Monoid.pow_add`、`npow_one`、`CommRing.npow_two`
- [x] **2. 中點**：`midpoint`、`subP_midpoint_left/right`；
  前置：`inv_half_add_half`（有序域專屬——特徵 2 場域反例）、
  `inv_natCast_pair`、`natCast_one`、`sub_add_distrib`、`sub_add_right`、
  `sub_self_add`、`sub_mul_self`
- [x] **4. sup 刻劃**：`sub_lt_self`、`exists_lt_of_sup`
- [x] **3. 期望值與 Markov**：`expectation`、`markov`；前置：
  `listSum_filter_le`、`mem_setFilter_iff`、`listSum_ge_mul_const`、
  `le_div_iff_mul_le`
- [x] **6. n-ary 全機率公式**：`PairwiseDisjoint`、`p_total_list`（相對形式）、
  `p_total_list_univ`、`mem_foldr_union`、`Set.inter_empty`
- [x] **5. √2 的存在性**（完備性第二次兌現——`sqrt2_exists`）
  - 新增：`add_lt_add_left`、`add_lt_add_of_lt_of_le`、`sq_le_self`、
    `le_of_not_lt`、`lt_of_sub_lt_sub`、`inv_one`、`div_mul_cancel`、`div_pos`、
    `two_eq`、`two_pos`、`mul_two`、`two_lt_two_mul_two`、`two_lt_sq_of_le`
  - 以 `sqrtTwoSet = {y | 0 ≤ y ∧ y² < 2}` 取 sup `L`，兩方向反證得 `L² = 2`
    （i）L² < 2 時取 δ = (2−L²)/5：由 L < 2 得 2Lδ < 4δ、δ² ≤ δ（δ ≤ 1）、
        故 (L+δ)² < L² + 5δ = 2，L+δ ∈ S 與 L 為上界矛盾
    （ii）2 < L² 時取 η = (L²−2)/(2L)：由 sup 刻劃取 x ∈ S、L−η < x ≤ L，
        得 (L−x)(L+x) < η·2L = L²−2，故 x² > 2 與 x ∈ S 矛盾

## P2：大塊數學（依需求啟動，交辦外部）

- [ ] ε-δ 極限與導數（`Calculus`）
      —— 設計與風險評估見 [`limits-design.md`](limits-design.md)
      —— 第 0–4 步與 `lim_mul`（v0.19）已完成
  - [x] **第 0 步：基礎設施**（v0.14，引理清單凍結並全數完成）：
    `abs`/`min`/`half` 定義＋`abs_of_nonneg`、`abs_of_nonpos`、`abs_nonneg`、
    `abs_le`、`abs_triangle`、`min_le_left`、`min_le_right`、`lt_min`、
    `half_pos`、`half_add`、`half_lt_self`、`add_lt_add_left`、
    `lt_of_lt_of_le`、`lt_trans`、`le_of_add_le_add_right`
  - [x] **第 1 步：極限**（v0.15）：`TendsTo`、`lim_const`、`lim_add`、
    `TendsTo_congr`、`lim_lt_lim_false`、`lim_unique`
  - [x] **第 2 步：導數**（v0.16）：`HasDerivAt`、`deriv_const`、`deriv_id`、`deriv_add`
  - [x] **第 2.5 步：乘法極限**（v0.17）：`abs_mul`、`mul_nonpos_*`、`lim_mul`（局部有界）
  - [x] **第 3 步：導數代數與連續**（v0.18）：
    `lim_neg`／`lim_sub`／`lim_id`／`lim_sub_id`、可微 ⇒ 連續
    （`deriv_continuous`）、`deriv_mul`、`deriv_neg`、`deriv_sub`、`deriv_const_mul`
  - [x] **第 4 步：鏈式法則**（v0.19）：`TendsTo_comp`（極限合成）、
    `Field.div_mul_div_cancel`、`deriv_comp`（`(g ∘ f)' = g'(f a) · f'(a)`）
- [x] 畢氏定理（`Geometry`；已於 P1.8 提前完成 `pythagoras`）
- [x] 條件機率與 Bayes（`ProbStat`；已於 P1.8 提前完成 `bayes`、`p_total`）
- [ ] ~~有限統計：平均數、變異數~~（已提前至 P1.5-4）

## P3：單變數分析進階與代數擴充（P2 第 4 步之後）

- [ ] **連續性與極值／中間值**（~300–500 行）：
  - [x] **第 5 步：連續性基礎**（v0.20）：`ContinuousAt`／`ContinuousOn`、
    `continuousAt_const`／`id`／`add`／`neg`／`sub`／`mul`／`const_mul`／`comp`、
    `continuousAt_of_deriv`
  - [x] **第 6 步：IVT**（v0.21）：中間值定理（`RealAnalysis.IVT`，sup＋`completeness`）
  - [x] **第 6b 步：EVT**（v0.22）：`continuousOn_bddAbove`、`EVT`、`EVT_min`
  - [x] **第 7 步：Rolle 與 MVT**（v0.23）：`fermat`、`rolle`、`MVT`
    （以 EVT＋局部極值證得，解鎖多項式實根）
- [x] **第 8 步：`Complex` 與多項式層**（v0.24）：
  - [x] `Algebra`：`CommRing.add_left_comm`、迷你正規化 tactic `ring_ac`
    （取代缺席的 `ring`；不做消去，需消去時以 `x + -x` 補項後手動 `add_right_neg`）
  - [x] `Polynomial`（零公理、只依賴 `Algebra`）：`Poly R := List R`、
    `eval`／`add`／`smul`／`mul`、`eval_add`／`eval_smul`／`eval_mul`、
    綜合除法 `divLin`、`length_divLin`、因式定理 `eval_eq_divLin`／`factor_of_root`
  - [x] `Complex`（零公理）：`structure Complex`、`instance : Field Complex`、
    `I_mul_I`、`ofReal`、`conj`（保加、保乘、對合）、`normSq`、`mul_conj`、`normSq_mul`
  - 刻意簡化（相對 Mathlib）：不做 `abs`（需開方）、拓撲、多項式正規化／真次數。
- [ ] **多項式第二波**（候選，依需求）：真次數（去尾端 0）、
      域上「次數 n 的非零多項式至多 n 個根」、實係數多項式複根成對（`conj` 封閉）、
      二次方程求根公式（需 `sqrt2_exists` 的一般化：非負實數開方存在）。
- [ ] **Riemann 積分與 FTC**（暫緩，**先不做**）：分割／上下和、Darboux 可積、
      連續 ⇒ 可積（均勻連續、Heine–Cantor）、變上限積分、`FTC` 兩部分。
      公理足夠，但工作量遠大於現有全部；待 `Complex`／多項式層完成後再評估。
- [ ] ~~代數基本定理（FTA）~~（暫緩）：需 `Complex`、多項式環／次數／根，
      再走 IVT＋實封閉或複分析（Liouville）；與「極小庫」定位衝突。

## 不做（守住極小化）

- 集合理論、測度論、從 ℚ 構造實數、Mathlib 相容層。

## 已知設計限制（記錄，不修）

- `Real` 的 `0`/`1` 字面值實例是 `scoped`（需 `open Minilib`），
  `2..9` 則是全域——不一致但安全，避免與 core 的全域
  `OfNat` 實例衝突。
- 機率模型的 `if` 分案使用已 deprecated 的 `if_pos`/`if_neg`
  已改為 `ite_eq_left`/`ite_eq_right`；無其他技術債。
- `Real` 無模型，一致性是相對的（設計選擇，見 `dev-guide.md`）。
