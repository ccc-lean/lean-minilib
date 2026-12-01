# minilib 定理總覽

本文件列出 minilib 已證明的定義與定理，依模組分層。
每個名字皆可用 `#print axioms Minilib.<名稱>` 稽核其公理依賴；
各層公理來源見 [`axioms.md`](axioms.md)。

標記說明：**粗體**＝該層的招牌定理；`axiom`＝公理；其餘為定理。

---

## 1. 邏輯（`Minilib/Logic.lean`）

公理：`em`（排中律 `p ∨ ¬p`，本庫唯一邏輯公理）。

| 分類 | 定理 |
|---|---|
| 經典推理 | `by_contra`、`dne`、`not_not` |
| 蘊含 | `imp_refl`、`imp_trans` |
| 交換／結合 | `and_comm`、`and_assoc`、`or_comm`、`or_assoc` |
| 德摩根 | `demorgan_or`、`demorgan_and` |
| 否定與蘊含 | `contraposition`、`not_imp`、`not_false_iff_true` |
| 分配律 | `and_or_distrib_left`、`or_and_distrib_left` |
| 量詞 | `forall_and_distrib`、`exists_or_distrib`、`not_forall` |
| Peano | `succ_ne_zero`、`peano_induction` |

---

## 2. 集合（`Minilib/Set.lean`）

定義：`Set α := α → Prop`、`∅`、`univ`、`∪`、`∩`、補集 `compl`、
差集 `\`、`singleton`、`image`、`preimage`（零公理層；僅 `em` 相關者註明）。

| 分類 | 定理 |
|---|---|
| 外延性 | **`ext`**（`funext`＋`propext`）、各 `mem_*` 展開 |
| 子集 | `subset_refl`、`subset_trans`、`subset_antisymm`、`diff_subset` |
| 單調 | `image_mono`、`preimage_mono` |
| 冪等 | `inter_self`、`union_self` |
| 單位 | `inter_univ`、`union_empty`、`diff_self` |
| 吸收 | `union_inter_self`、`inter_union_self` |
| 交換／結合 | `inter_comm`、`union_comm`、`inter_assoc`、`union_assoc` |
| 分配 | `inter_distrib_left/right`、`union_distrib_left/right` |
| 補集 | `compl_inter`、`compl_union`、`compl_compl`、`compl_empty`、`compl_univ` |
| 差集 | `union_compl`（`s ∪ sᶜ = univ`，用 `em`）、`inter_compl_self`、`eq_union_diff`、`union_diff_self` |
| 映像／原像 | `image_union`、`preimage_union`、`preimage_inter`、`preimage_compl` |

---

## 3. 代數（`Minilib/Algebra.lean`）

類別（公理＝欄位）：`Monoid`、`Group`、`Ring`、`CommRing`、`Field`。

| 結構 | 定理 |
|---|---|
| 么半群 | `one_unique`（左單位元唯一） |
| 群 | **`mul_left_cancel`**、`mul_right_inv`（右反元素存在）、`mul_right_cancel`、`inv_unique`、`inv_inv`、`one_inv` |
| 環 | `zero_add`、`add_right_neg`、**`add_left_cancel`**、`add_right_cancel`、`neg_unique`、`neg_neg`、`neg_zero`、`neg_mul`、`mul_neg`、`neg_add`、`neg_sub`、`sub_zero`、`sub_add_cancel`、`sub_add_sub_cancel`、`sub_sub_sub_cancel_right`、`sub_swap`、`sub_eq_zero`、`eq_sub_of_add_eq`、`sub_eq_add_neg` |
| 環（平方） | `sq`、`sq_neg`、`sq_add`、`sq_sub` |
| 交換環 | `mul_left_comm` |
| 域 | **`mul_left_cancel`**、**`mul_eq_zero`**、`inv_mul_cancel`、`inv_ne_zero`、`sq_eq_zero`、`inv_inv`、`div_eq_mul_inv`、`div_self` |
| 環（基本） | `mul_zero`、`zero_mul`、`sub_self`（`@[simp]`） |

---

## 4. 微積分（`Order`／`Real`／`Limits`／`RealAnalysis`）

序、絕對值 → `Order`；嵌入、完備性、√2 → `Real`；極限、導數、連續 → `Limits`；
極值與均值 → `RealAnalysis`。公理（全在 `Real`）：`Real : Type`、`instLinearOrderedFieldReal`（線性有序域）、
`completeness`（Dedekind 完備性）。

定義：`natCast : ℕ → ℝ`、字面值 `OfNat Real 2..9`、序 `<`。

| 分類 | 定理 |
|---|---|
| 序基礎 | `zero_lt_one`、`le_of_lt`、`lt_irrefl`、`lt_of_lt_of_le` |
| 保序運算 | `add_le_add_right`、`add_le_add`、`mul_le_mul_right`、`le_add_of_nonneg_right/left` |
| 非負封閉 | **`add_nonneg`**、**`mul_nonneg`**、`neg_nonneg`、`sub_nonneg`、`add_eq_zero_of_nonneg` |
| 減法與序 | `sub_le_self` |
| 倒數 | **`inv_pos`**（正數倒數為正）、**`inv_le_inv`**（倒數反序） |
| 平方 | **`sq_nonneg`**（平方非負） |
| 嵌入（代數） | `natCast_add`、`natCast_mul` |
| 嵌入（序） | `natCast_nonneg`、`natCast_pos`、**`natCast_le_natCast`**、`natCast_lt_natCast`、**`natCast_inj`** |
| 完備性 | `completeness`（公理：非空有上界集合有最小上界）、**`archimedean`**（Archimedean 性質）、**`exists_lt_of_sup`**（sup 刻劃：sup 與上界差 ε 內必有元素）、`sub_lt_self`、`sqrt2_not_lt`／`sqrt2_not_gt`、**`sqrt2_exists`** |
| 冪 | `npow`、`npow_zero/succ`、`Monoid.pow_add`、`npow_one`、`CommRing.npow_two` |
| 絕對值 | `abs`、`abs_of_nonneg/nonpos`、`abs_le`、`abs_triangle`、`abs_mul`、`abs_sub_of_le`、`abs_sub_self_lt`、`abs_sub_lt_of_mem`、`lt_add_of_pos` |
| 極限 | **`TendsTo`**、`lim_const`、**`lim_add`**、**`lim_mul`**、`lim_sub`、`lim_neg`、`lim_unique`、**`TendsTo_comp`**、`TendsTo_eventually_pos` |
| 導數 | **`HasDerivAt`**、`deriv_const/id/add/mul/neg/sub/const_mul`、**`deriv_comp`**（鏈式法則）、**`deriv_continuous`** |
| 連續 | **`ContinuousAt`**、`ContinuousOn`、`continuousAt_const/id/add/neg/sub/mul/const_mul/comp`、`continuousAt_of_deriv` |
| 極值與均值 | **`bound_extend`**（有界延拓原理）、**`continuousOn_bddAbove`**、**`EVT`**、**`EVT_min`**、**`fermat`**、**`IVT`**、**`rolle`**、**`MVT`** |

---

## 5. 幾何（`Minilib/Geometry.lean`）

定義：`Point := Real × Real`、`distSq`、`subP`、`dot`、`cross`、
`collinear`、`pneg`、向量加法（零新增公理層）。

| 分類 | 定理 |
|---|---|
| 距離平方 | **`distSq_eq_zero_iff`**（`distSq p q = 0 ↔ p = q`）、`distSq_self`、`distSq_comm`、`distSq_nonneg`、**`distSq_eq_dot_self`** |
| 外積 | `cross_zero_left/right`、`cross_self`、`cross_neg_left/right` |
| 內積 | `dot_comm`、`dot_zero_left/right`、`dot_neg_right`、`dot_pneg_left/right/both`、**`dot_add_left`**、**`dot_add_right`**、`dot_add_pneg_self` |
| 共線（退化） | `collinear_self`、`collinear_left`、`collinear_right` |
| 中點 | **`midpoint`**、`subP_midpoint_left/right`（差向量為半差向量） |
| 序（補） | `eq_zero_of_add_self`（兩倍為零則為零） |
| 招牌 | **`pythagoras`**、**`pythagoras_converse`**（逆畢氏：距離平方相加 ⇔ 垂直）、**`parallelogram`**（平行四邊形定律） |
| 縮放 | `scale`、`dot_scale_left/right`、`cross_comm`、`cross_scale_left/right`、`subP_scale`、`distSq_scale`、`collinear_scale`（縮放不破壞共線） |

---

## 6. 機率統計（`Minilib/ProbStat.lean`）

類別 `ProbSpace`（公理＝欄位：`p_nonneg`、`p_empty`、`p_full`、`p_add`）。

| 分類 | 定理 |
|---|---|
| 基本公式 | **`p_compl`**（`P sᶜ = 1 − P s`）、`p_add_compl`、**`p_le_one`**、`mean_add_const`（平均數平移不變性） |
| 單調 | `p_mono`、`p_inter_le_left/right`、`p_diff_le` |
| 容斥 | **`p_union`**（`P(s∪t) = P s + P t − P(s∩t)`）、`p_compl_union` |
| 差集 | `p_diff`（`P(s\t) = P s − P(s∩t)`） |
| 條件機率 | **`p_cond`**（定義 `P(s∩t)/P t`）、`p_cond_le_one`、`p_cond_self`、`p_cond_add`（可加性） |
| 獨立性 | `Independent`（定義 `P(s∩t) = P s·P t`）、`independent_symm`、`independent_compl_left/right`、**`independent_iff_cond`** |
| 招牌 | **`bayes`**（`P(s\|t) = P(t\|s)·P(s)/P(t)`）、**`p_total`**（全機率公式，二分割）、**`p_total_list_univ`**（n-ary 版）、**`chebyshev`**（Chebyshev 不等式） |
| 均勻模型 | `setFilter`＋計數引理（`length_setFilter_union`、`setFilter_ne_nil_of_mem`）、`uniform`、`uniform_empty/full`、`uniform_pos`、**`uniformProbSpace`**（公理的具體模型） |
| 有限統計 | `listSum`、`listSum_append`、`listSum_nonneg`、`listSum_mono`、**`listSum_eq_zero`**、`listSum_congr`、`listSum_add_map`、`listSum_map_mul_neg_left/right`、`listSum_map_id`、`mean`、`mean_congr`、`mean_add_map`、`mean_neg_map`、`mean_nonneg`、`mean_mono`、`mean_map_const`、`variance`、**`variance_nonneg`**、**`variance_eq`**（E[X²]−E[X]²）、`listSum_map_const` |
| 期望值 | `expectation`、**`markov`**（Markov 不等式：`P{x | c ≤ f x} ≤ E[f]/c`）、`listSum_filter_le`、`mem_setFilter_iff`、`listSum_ge_mul_const`、`le_div_iff_mul_le` |

---

## 7. 多項式（`Minilib/Polynomial.lean`）

零公理層，只依賴 `Algebra`；`Poly R := List R`（低次在前）。

| 分類 | 定理 |
|---|---|
| 定義 | `eval`（Horner）、`C`、`X`、`add`、`smul`、`mul`、`natDegree`（形式次數）、`divLin`（綜合除法） |
| 求值 | `eval_nil`、`eval_cons`、`eval_C`、`eval_X`、`eval_add`、`eval_smul`、**`eval_mul`** |
| 因式定理 | `length_divLin`、**`eval_eq_divLin`**（`p(x) = (x−a)q(x) + p(a)`）、**`factor_of_root`** |
| 根的個數（域） | `divLin_append`（綜合除法保留首項）、**`card_roots_le`**（`n` 次至多 `n` 個相異根） |

---

## 8. 複數（`Minilib/Complex.lean`）

零公理層，`Complex := ⟨re, im⟩`。

| 分類 | 定理 |
|---|---|
| 結構 | `ext`、`*_re`／`*_im` 分量引理（`@[simp]`）、**`instance : Field Complex`** |
| 實數嵌入與 `i` | `ofReal`、`I`、**`I_mul_I`**（`i² = −1`）、`I_ne_zero`、`re_add_im`、`ofReal_zero/one/add/neg/mul/inj` |
| 共軛 | `conj`、`conj_conj`、`conj_add`、`conj_neg`、**`conj_mul`**、`conj_ofReal`、`conj_I`、`conj_eq_self` |
| 模平方 | `normSq`、`normSq_nonneg`、`normSq_eq_zero`、`normSq_ne_zero`、`normSq_pos`、**`mul_conj`**、`normSq_conj`、`normSq_ofReal`、`normSq_I`、**`normSq_mul`** |

另：`Algebra` 新增 `CommRing.add_left_comm`、迷你正規化 tactic **`ring_ac`** 與 `ring_ac_cancel`／`ring_ac_cancel_left`
（展開分配律＋結合／交換律有序改寫；不做消去）。

---

## 9. 平方根（`Minilib/Sqrt.lean`）

| 分類 | 定理 |
|---|---|
| 平方比較（泛型） | `mul_self_le_mul_self`、`le_of_mul_self_le`、**`eq_of_mul_self_eq`**、`mul_mul_self`、**`lagrange`**（二維 Lagrange 恆等式）、`cauchy_schwarz_sq` |
| 平方根 | **`exists_sqrt`**（由 IVT）、`sqrt`、`sqrt_nonneg`、**`mul_self_sqrt`**、**`sqrt_eq_of`**（唯一性）、`sqrt_mul_self`、`sqrt_mul_self_eq_abs`、`sqrt_zero/one`、`sqrt_mul`、`sqrt_le_sqrt`、`eq_zero_of_sqrt_eq_zero`、`mul_self_sqrt_two` |
| 不等式 | **`cauchy_schwarz`**、**`sqrt_add_le`**（Minkowski） |
| 二次方程 | `eq_or_eq_neg_of_mul_self_eq`、`complete_square`（配方）、**`quadratic_formula`**（求根公式，雙向） |
| 應用 | `Complex.abs`、`abs_nonneg`、`mul_self_abs`、`abs_eq_zero`、`abs_zero`、`abs_I`、`abs_ofReal`、`abs_conj`、**`abs_mul`**、**`abs_add`**；`Point.dist`、`dist_nonneg`、`mul_self_dist`、`dist_self`、`dist_comm`、`dist_eq_zero_iff`、**`dist_triangle`** |

---

## 10. 多項式與微積分（`Minilib/PolyCalculus.lean`）

多項式以 `q ++ [k]` 寫出首項係數 `k`，次數為 `q.length`。

| 分類 | 定理 |
|---|---|
| 連續與導數 | **`continuousAt_eval`**、`derivPoly`（形式導數）、**`deriv_eval`** |
| 無窮遠行為 | `PosAtTop`、`PosAtBot`、`NegAtBot`、`const_pos`、`step_atTop`、`step_pos_atBot`、`step_neg_atBot`、**`pos_atTop`**、**`atBot_parity`** |
| 輔助 | `mul_le_of_le_div`、`le_mul_of_div_le`、`mul_le_mul_of_nonpos`、`smul_append`、`length_smul` |
| 招牌 | `odd_degree_root_pos`、**`odd_degree_root`**（奇次實多項式必有實根） |

---

## 11. 數列（`Minilib/Sequence.lean`）

| 分類 | 定理 |
|---|---|
| 定義與代數 | **`SeqTendsTo`**、`seq_const`、`seq_add`、`seq_neg`、`seq_lt_false`、**`seq_unique`**、`mono_le` |
| 招牌 | **`seq_inv_nat`**（`1/(n+1) → 0`）、**`monotone_convergence`**（單調收斂定理）、`antitone_convergence` |

---

## 統計數據

- 八層、約 **180 個**定義與定理、零 `sorry`。
- 公理總數：`em`（1）＋ 實數三條（`Real`、有序域、完備性）＋
  各代數類別欄位 ＋ 機率五條。
- 新增招牌的依賴：`parallelogram`、`independent_iff_cond` 僅
  `[Real, instLinearOrderedFieldReal]`。
- 招牌定理的公理依賴（`#print axioms` 實測）：
  - `pythagoras`：`[Real, instLinearOrderedFieldReal]`
  - `bayes`：`[propext, Real, instLinearOrderedFieldReal, Quot.sound]`
  - `Group.mul_left_cancel`、`Ring.mul_zero`、`LinearOrderedField.sq_nonneg`：**零公理**
- 已完成 P2 第 1–4 步與 P3 第 5–7 步：ε-δ 極限、導數（含鏈式法則）、
  連續性、EVT／IVT、Fermat 引理、Rolle 定理與均值定理（MVT）。
  `Complex`（域結構、共軛、模平方）與多項式層（求值同態、因式定理）已完成（v0.24）；
  後續見 [`roadmap.md`](roadmap.md)。
