# overview.md — Minilib 形式化數學庫整體架構與公理依賴總覽

本文件整合 `Minilib.Logic`、`Minilib.Set`、`Minilib.Algebra`、`Minilib.Calculus` 與 `Minilib.ProbStat` 五個模組，說明整體分層架構、公理最小化設計、核心定理演進脈絡，以及跨模組的證明依賴關係。

---

## 1. 分層架構與模組依賴圖

Minilib 採由底層邏輯公理向上建構的嚴格依賴順序：

1. **`Minilib.Logic`**：提供命題邏輯與一階量詞基礎，僅宣告排中律 `em` 為公理，並對接內建自然數 `Nat` 的 Peano 性質。
2. **`Minilib.Set`**：以謂詞 `α → Prop` 定義集合，透過函式外延性與命題外延性建立集合代數、補集與映像／原像性質，本層零新增公理。
3. **`Minilib.Algebra`**：定義 `Monoid`、`Group`、`Ring`、`CommRing`、`Field` 結構與自然數冪 `npow`，將消去律、反元素唯一性、零乘律、減法與除法化約推導為定理。
4. **`Minilib.Calculus`**：直接公理化 `Real`、線性有序域實例 `instLinearOrderedFieldReal` 與 Dedekind 完備性 `completeness`，建立自然數嵌入 `natCast`、阿基米德性質、上確界刻劃、 $`\sqrt{2}`$ 存在性與絕對值分析基礎。
5. **`Minilib.ProbStat`**：定義有限可加機率空間 `ProbSpace` 與均勻分佈具體模型 `uniformProbSpace`，推導補集律、容斥公式、Bayes 定理、全機率公式、獨立性，以及樣本平均、變異數與 Markov／Chebyshev 不等式。

```mermaid
flowchart TD
    L["Minilib.Logic<br/>(公理: em)"] --> S["Minilib.Set<br/>(公理: 0, 依賴 em)"]
    L --> A["Minilib.Algebra<br/>(公理: 結構欄位; Field.mul_eq_zero 依賴 em)"]
    S --> C["Minilib.Calculus<br/>(公理: Real, instLinearOrderedFieldReal, completeness)"]
    A --> C
    S --> P["Minilib.ProbStat<br/>(公理: ProbSpace 欄位; uniformProbSpace 驗證一致性)"]
    C --> P

```

---

## 2. 公理與非公理定理分佈

在形式化數學設計中，區分「公理（假設）」與「定理（可證結論）」有助於掌握各層的邏輯強度與可替換性：

| 模組 | 宣告之公理／結構公理 | 代表性「非公理定理」（由公理推導） | 經典邏輯 `em` 介入點 |
| --- | --- | --- | --- |
| `Minilib.Logic` | `em : p ∨ ¬p` | `by_contra`、`dne`、`not_not`、`demorgan_or`、`forall_and_distrib`、`exists_or_distrib`、`succ_ne_zero`、`peano_induction` | 作為唯一公理，支撐 `by_contra`、`dne`、`demorgan_and`、`not_imp`、`not_forall` |
| `Minilib.Set` | 零新增公理 | `ext`、`subset_antisymm`、冪等／單位／吸收／交換／結合／分配律、`compl_union`、`image_union`、`preimage_*` | `union_compl`、`eq_union_diff`、`union_diff_self`、`compl_compl` |
| `Minilib.Algebra` | 各型別類別欄位（如結合律、單位元、反元素、`0 ≠ 1`） | `mul_left_cancel`、`mul_right_inv`、`inv_unique`、`inv_inv`、`zero_add`、`mul_zero`、`neg_add`、`div_mul_div_cancel` | `Field.mul_eq_zero` 與 `Field.sq_eq_zero` |
| `Minilib.Calculus` | `Real`、`instLinearOrderedFieldReal`、`completeness` | `zero_lt_one`、`inv_pos`、`inv_le_inv`、`sq_nonneg`、`natCast_*`、`archimedean`、`exists_lt_of_sup`、`sqrt2_exists`、`abs_triangle` | `sqrt2_exists`、`le_of_not_lt`、`abs_of_nonpos` 等序與絕對值分支 |
| `Minilib.ProbStat` | `ProbSpace` 四欄位（非負、空集、全集、不相交可加） | `p_add_compl`、`p_compl`、`p_mono`、`p_union`、`bayes`、`p_total_list_univ`、`independent_compl_*`、`markov`、`chebyshev` | `p_union`、`p_diff`、`mem_foldr_union`、`setFilter_ne_nil_of_mem` |

---

## 3. 核心數學主線與跨模組串聯

### 3.1 經典邏輯與集合代數的對應

`Minilib.Set` 將集合視為謂詞 `α → Prop`，因此集合運算直接映射至邏輯聯結詞：

* 交集 `∩` 對應合取 `∧`，聯集 `∪` 對應析取 `∨`，補集 `compl` 對應否定 `¬`。
* 集合相等 `s = t` 透過 `funext` 與 `propext` 轉化為 `∀ a, a ∈ s ↔ a ∈ t`，使邏輯等價定理能直接化為集合恆等式。

### 3.2 從抽象代數到座標幾何與實分析

`Minilib.Algebra` 定義了抽象的環與域，而 `Minilib.Calculus` 將 `Real` 賦予線性有序域與 Dedekind 完備性：

* **代數化簡與無零因數**：在 `Field` 中由 `a ≠ 0` 存在反元素推出 `mul_eq_zero`，再結合 `LinearOrderedField` 推出 `sq_nonneg` 與 `add_eq_zero_of_nonneg`。
* **幾何與分析的橋樑**：`Minilib.Geometry` 以 `Real × Real` 表示點與向量，使用 `distSq`（距離平方）避開平方根公理，並直接呼叫 `Minilib.Calculus` 的 `sq_nonneg`、`eq_zero_of_add_self` 與 `inv_natCast_pair` 證明畢氏定理、逆畢氏定理、平行四邊形定律與中點性質。
* **完備性的兩次核心兌現**：`completeness` 首先證明 `archimedean`（任意實數皆小於某個自然數嵌入），接著透過上確界刻劃 `exists_lt_of_sup` 證明 `sqrt2_exists`（存在 $`L \in \mathbb{R}`$ 使 $`L^2 = 2`$ ）。

### 3.3 從機率公理到離散濃度不等式

`Minilib.ProbStat` 同時兼顧公理化抽象與具體計算模型：

* 在抽象層 `ProbSpace` 上僅憑四條公理即可推導補集律、單調性、容斥公式、條件機率、Bayes 定理與 $`n`$ 元全機率公式。
* 在具體層 `uniformProbSpace` 上以非空列表上的過濾計數比例構造機率空間，證明公理系統具有相對一致性；並於離散列表上建立期望值與變異數恆等式 `variance_eq`，進而以 `markov` 推導 `chebyshev`。

---

## 4. 配套說明文件索引

| 文件名稱 | 對應模組／主題 | 主要內容 |
| --- | --- | --- |
| `Logic.md` | `Minilib.Logic` | 排中律公理、否定消去、邏輯分配律、德摩根律、量詞等價與 Peano 性質對照 |
| `Set.md` | `Minilib.Set` | 謂詞式集合定義、外延性、集合代數恆等式、補集律與映像／原像對照 |
| `Algebra.md` | `Minilib.Algebra` | 字面值、自然數冪、么半群、群、環、交換環與域定理對照 |
| `Calculus.md` | `Minilib.Calculus` | 公理化實數、線性有序域、自然數嵌入、阿基米德性質、 $`\sqrt{2}`$ 存在性與絕對值基礎 |
| `Geometry.md` | `Minilib.Geometry` | 座標化平面幾何、距離平方、內外積、共線性、畢氏定理與中點性質 |
| `ProbStat.md` | `Minilib.ProbStat` | 機率空間公理、容斥／Bayes／全機率、均勻分佈模型、獨立性與 Markov／Chebyshev 不等式 |

---

# README.md — Minilib 形式化說明文件目錄

本目錄收錄 `Minilib` 各模組的程式解說與 Lean 4／TeX 數學證明對照文件，採用標準 GitHub Markdown 格式，支援 TeX 數學公式與 Mermaid 流程圖。

## 文件清單

* **[`overview.md`](https://www.google.com/search?q=./overview.md)** — **整體架構與公理依賴總覽**：說明五個核心模組的分層依賴、公理與定理分佈、跨模組數學主線及文件索引。
* **[`Logic.md`](https://www.google.com/search?q=./Logic.md)** — **`Minilib.Logic` 命題邏輯與一階邏輯核心**：解說 `em` 公理、`by_contra`、`dne`、`not_not`、蘊含／合取／析取分配律、德摩根律、 `not_forall` 與 Peano 公理對接。
* **[`Set.md`](https://www.google.com/search?q=./Set.md)** — **`Minilib.Set` 謂詞式集合**：解說 `Set α := α → Prop`、集合外延性 `ext`、冪等／單位／吸收／交換／結合／分配律、補集與德摩根律、映像與原像性質。
* **[`Algebra.md`](https://www.google.com/search?q=./Algebra.md)** — **`Minilib.Algebra` 群、環、域最小層級**：解說 `0`／ `1` 字面值、 `npow`、 `Monoid`、 `Group` 消去與反元素性質、 `Ring`／ `CommRing` 運算恆等式與 `Field` 除法性質。
* **[`Calculus.md`](https://www.google.com/search?q=./Calculus.md)** — **`Minilib.Calculus` 公理化實數與分析基礎**：解說 `Real`、線性有序域與 `completeness` 公理、 `natCast` 嵌入、 `archimedean`、 `exists_lt_of_sup`、 `sqrt2_exists` 與絕對值／三角不等式。
* **[`Geometry.md`](https://www.google.com/search?q=./Geometry.md)** — **`Minilib.Geometry` 座標化平面幾何**：解說 `Point`、 `distSq`、內積 `dot`、外積 `cross`、共線性 `collinear`、畢氏定理、平行四邊形定律、逆畢氏定理、縮放與中點性質。
* **[`ProbStat.md`](https://www.google.com/search?q=./ProbStat.md)** — **`Minilib.ProbStat` 有限機率空間與離散統計**：解說 `ProbSpace` 公理、補集律、單調性、容斥公式、條件機率、Bayes 定理、全機率公式、均勻分佈模型 `uniformProbSpace`、獨立性與 Markov／Chebyshev 不等式。
