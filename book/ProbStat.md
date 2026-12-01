# ProbStat.md — `Minilib.ProbStat` 有限機率空間與離散統計解說與證明對照

本文件解說 `Minilib.ProbStat` 模組的 Lean 4 實作，涵蓋有限可加機率空間公理（ `ProbSpace` ）、容斥原理、條件機率、Bayes 定理、全機率公式（二元與 $`n`$ 元分割）、均勻分佈模型建構、事件獨立性，以及有限樣本統計量（平均數、變異數）與 Markov／Chebyshev 不等式，並將核心定理的 Lean 證明與標準 TeX 數學證明對照。

---

## 1. 模組架構與依賴總覽

本模組建立於 `Minilib.Set` 與 `Minilib.Calculus` 之上：以四條有限可加公理定義 `ProbSpace Ω` ，並以非空列表上的均勻分佈 `uniformProbSpace` 給出公理系統的具體相對一致性模型；隨後在離散列表上定義期望值與變異數，並以 Markov 不等式直接推導 Chebyshev 不等式。

```mermaid
flowchart TD
    SET["Minilib.Set & Minilib.Calculus"] --> PSP["class ProbSpace (P, p_nonneg, p_empty, p_full, p_add)"]
    PSP --> BASIC["p_compl / p_mono / p_union / p_diff"]
    PSP --> COND["p_cond / bayes / p_total / p_cond_add"]
    PSP --> IND["Independent / independent_compl_* / independent_iff_cond"]
    PSP --> NARY["PairwiseDisjoint / p_total_list / p_total_list_univ"]

    UNIF["setFilter / uniform"] --> MODEL["uniformProbSpace (ProbSpace 公理模型)"]
    STATS["listSum / mean / variance (variance_eq)"] --> EXP["expectation / markov"]
    UNIF --> EXP
    EXP --> CHEB["mean_add_const / chebyshev"]

```

---

## 2. 有限可加機率空間基礎性質

### 2.1 公理與基本推論對照

| 定理名稱 | 機率恆等式／不等式 | Lean 證明要點 | TeX 數學證明 |
| --- | --- | --- | --- |
| `p_add_compl` | $`P(s) + P(s^c) = 1`$ | `p_add` + `union_compl` + `p_full` | 因 $`s \cap s^c = \emptyset`$ 且 $`s \cup s^c = \Omega`$ ，故 $`P(s) + P(s^c) = P(\Omega) = 1`$ 。 |
| `p_compl` | $`P(s^c) = 1 - P(s)`$ | 由 `p_add_compl` 移項消去 $`P(s)`$ | $`P(s^c) = (-P(s) + P(s)) + P(s^c) = -P(s) + 1 = 1 - P(s)`$ 。 |
| `p_le_one` | $`P(s) \le 1`$ | 利用 $`P(s^c) \ge 0`$ | 因 $`P(s^c) \ge 0`$ ，有 $`P(s) \le P(s) + P(s^c) = 1`$ 。 |
| `p_mono` | $`s \subseteq t \implies P(s) \le P(t)`$ | `eq_union_diff` 拆解 $`t = s \cup (t \setminus s)`$ | 若 $`s \subseteq t`$ ，則 $`t = s \sqcup (t \setminus s)`$ ，故 $`P(t) = P(s) + P(t \setminus s) \ge P(s)`$ 。 |
| `p_diff` | $`P(s \setminus t) = P(s) - P(s \cap t)`$ | 互斥分解 $`s = (s \cap t) \sqcup (s \setminus t)`$ | 由 $`s = (s \cap t) \sqcup (s \setminus t)`$ 得 $`P(s) = P(s \cap t) + P(s \setminus t)`$ ，移項即得。 |

### 2.2 容斥公式（ `p_union` ）對照

* **Lean 實作要點**：
```lean
theorem p_union (s t : Set Ω) : P (s ∪ t) = P s + P t - P (s ∩ t) := by
  -- 1. hsplit  : s ∪ t = s ∪ (t \ s)（互斥）→ P (s ∪ t) = P s + P (t \ s)
  -- 2. hsplit2 : t = (s ∩ t) ∪ (t \ s)（互斥）→ P t = P (s ∩ t) + P (t \ s)
  -- 3. 代入 P (t \ s) = P t - P (s ∩ t) 並整理結合律

```


* **TeX 數學證明**：
* 將 $`s \cup t`$ 寫為互斥聯集 $`s \sqcup (t \setminus s)`$ ，由有限可加性得 $`P(s \cup t) = P(s) + P(t \setminus s)`$ 。
* 再將 $`t`$ 寫為互斥聯集 $`(s \cap t) \sqcup (t \setminus s)`$ ，得 $`P(t) = P(s \cap t) + P(t \setminus s)`$ ，即 $`P(t \setminus s) = P(t) - P(s \cap t)`$ 。
* 代入前式即得 $`P(s \cup t) = P(s) + P(t) - P(s \cap t)`$ 。



---

## 3. 條件機率、Bayes 定理、全機率公式與獨立性

### 3.1 條件機率與 Bayes 定理

* **條件機率定義**：當 $`P(t) \neq 0`$ 時，定義 $`P(s \mid t) := \frac{P(s \cap t)}{P(t)}`$ （ `p_cond` ）。
* **`bayes`（Bayes 定理）**：當 $`P(s) \neq 0`$ 且 $`P(t) \neq 0`$ 時，利用交集交換律 $`s \cap t = t \cap s`$ ：
```math
P(s \mid t) = \frac{P(s \cap t)}{P(t)} = \frac{P(t \cap s)}{P(s)} \cdot \frac{P(s)}{P(t)} = P(t \mid s) \cdot \frac{P(s)}{P(t)}

```


* **`p_total` 與 `p_total_list_univ`（二元與 $`n`$ 元全機率公式）**：
* **二元分割**：若 $`t_1 \cup t_2 = \Omega`$ 且 $`t_1 \cap t_2 = \emptyset`$ ，則 $`s = s \cap (t_1 \cup t_2) = (s \cap t_1) \sqcup (s \cap t_2)`$ ，故 $`P(s) = P(s \cap t_1) + P(s \cap t_2)`$ 。
* **$n$ 元分割**：對兩兩不相交的事件列表 $`[t_1, \dots, t_k]`$ （ `PairwiseDisjoint ts` ），對列表結構歸納可證 $`P\left(s \cap \bigcup_{i=1}^k t_i\right) = \sum_{i=1}^k P(s \cap t_i)`$ （ `p_total_list` ）；當聯集為全集 $`\Omega`$ 時即得 $`P(s) = \sum_{i=1}^k P(s \cap t_i)`$ 。



### 3.2 事件獨立性對照

| 定理名稱 | 命題 | Lean 證明要點 | TeX 數學證明 |
| --- | --- | --- | --- |
| `independent_symm` | $`\text{Ind}(s, t) \implies \text{Ind}(t, s)`$ | `inter_comm` 與 `mul_comm` | $`P(t \cap s) = P(s \cap t) = P(s)P(t) = P(t)P(s)`$ 。 |
| `independent_compl_left` | $`\text{Ind}(s, t) \implies \text{Ind}(s^c, t)`$ | 改寫 $`s^c \cap t = t \setminus s`$ 並用 `p_diff` | $`P(s^c \cap t) = P(t \setminus s) = P(t) - P(s \cap t) = P(t) - P(s)P(t) = (1 - P(s))P(t) = P(s^c)P(t)`$ 。 |
| `independent_iff_cond` | $`P(t) \neq 0 \implies (\text{Ind}(s, t) \iff P(s \mid t) = P(s))`$ | 兩邊同乘或同除 $`P(t)`$ | $`P(s \cap t) = P(s)P(t) \iff P(s \cap t) P(t)^{-1} = P(s) \iff P(s \mid t) = P(s)`$ 。 |

---

## 4. 均勻分佈模型（ `uniformProbSpace` ）

為驗證 `ProbSpace` 公理系統的相對一致性，本模組在任意非空有限樣本列表 $`xs \neq []`$ 上構造均勻機率測度：

```math
\text{uniform}(xs, s) := \frac{|\{ x \in xs \mid x \in s \}|}{|xs|}

```

* **非負性（ `p_nonneg` ）**：過濾後長度與原列表長度皆非負，故商非負。
* **空集與全集（ `uniform_empty`、`uniform_full` ）**：過濾 $`\emptyset`$ 得空列表 `[]` ，機率為 $`0`$ ；過濾 `univ` 保留全部元素，機率為 $`\frac{\vert{}xs\vert{}}{\vert{}xs\vert{}} = 1`$ 。
* **有限可加性（ `length_setFilter_union` ）**：當 $`s \cap t = \emptyset`$ 時，列表中每個元素至多滿足 $`s`$ 或 $`t`$ 之一，對列表歸納可得 $`\vert{}\text{filter}(s \cup t, xs)\vert{} = \vert{}\text{filter}(s, xs)\vert{} + \vert{}\text{filter}(t, xs)\vert{}`$ ，同除以 $`\vert{}xs\vert{}`$ 即得可加性。

---

## 5. 有限統計量與 Markov／Chebyshev 不等式

### 5.1 平均數與變異數計算公式（ `variance_eq` ）

對樣本列表 $`xs = [x_1, \dots, x_n]`$ （ $`n \ge 1`$ ），定義平均數 $`\mu = \text{mean}(xs) := \frac{1}{n}\sum_{i=1}^n x_i`$ 與變異數 $`\text{Var}(xs) := \frac{1}{n}\sum_{i=1}^n (x_i - \mu)^2`$ 。

* **Lean 實作（ `variance_eq` ）**：
```lean
theorem variance_eq (xs : List Real) (hne : xs ≠ []) :
    variance xs
      = mean (xs.map fun x => Ring.sq x) - Ring.sq (mean xs)

```


* **TeX 數學證明**：
* 利用平方差展開 $`(x_i - \mu)^2 = x_i^2 - \mu x_i - x_i \mu + \mu^2`$ 與平均數的線性性質（ `mean_add_map` 、 `mean_map_const` ）：
```math
\begin{aligned}
\text{Var}(xs) &= \text{mean}(x_i^2) - \mu \cdot \text{mean}(x_i) - \text{mean}(x_i) \cdot \mu + \mu^2 \\
&= \text{mean}(x_i^2) - \mu^2 - \mu^2 + \mu^2 \\
&= \text{mean}(x_i^2) - \mu^2
\end{aligned}

```





### 5.2 Markov 不等式與 Chebyshev 不等式對照

* **Markov 不等式（ `markov` ）**：
* **Lean 實作要點**：
```lean
theorem markov (xs : List α) (hne : xs ≠ []) (f : α → Real)
    (hpos : ∀ x ∈ xs, 0 ≤ f x) (c : Real) (hc : 0 < c) :
    uniform xs (fun x => c ≤ f x) ≤ expectation xs f / c

```


* **TeX 數學證明**：
* 記過濾集合 $`A = \{ x \in xs \mid f(x) \ge c \}`$ 。在 $`A`$ 上每項皆有 $`f(x) \ge c`$ ，故 $`\vert{}A\vert{} \cdot c \le \sum_{x \in A} f(x)`$ （ `listSum_ge_mul_const` ）。
* 因所有樣本點皆滿足 $`f(x) \ge 0`$ ，子列表總和不超過全列表總和（ `listSum_filter_le` ），即 $`\sum_{x \in A} f(x) \le \sum_{x \in xs} f(x)`$ 。
* 兩邊同除以 $`\vert{}xs\vert{} \cdot c > 0`$ ，即得：
```math
\text{uniform}(xs, \{x \mid f(x) \ge c\}) = \frac{|A|}{|xs|} \le \frac{\frac{1}{|xs|}\sum_{x \in xs} f(x)}{c} = \frac{\mathbb{E}[f]}{c}

```






* **Chebyshev 不等式（ `chebyshev` ）**：
* **Lean 實作**：
```lean
theorem chebyshev (xs : List Real) (hne : xs ≠ []) (c : Real) (hc : 0 < c) :
    uniform xs (fun x => c ≤ Ring.sq (x - mean xs)) ≤ variance xs / c :=
  markov xs hne (fun x => Ring.sq (x - mean xs))
    (fun x (_ : x ∈ xs) => sq_nonneg (x - mean xs)) c hc

```


* **TeX 數學證明**：
* 令非負隨機變數為偏差平方 $`g(x) = (x - \mu)^2 \ge 0`$ （由 `sq_nonneg` 保證非負）。
* 因 $`\mathbb{E}[g] = \text{mean}((x - \mu)^2) = \text{Var}(xs)`$ ，直接將 $`g(x)`$ 代入 Markov 不等式，即得：
```math
\text{uniform}(xs, \{ x \mid (x - \mu)^2 \ge c \}) \le \frac{\text{Var}(xs)}{c}

```