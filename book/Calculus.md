# Calculus.md — `Minilib.Calculus` 公理化實數、完備性與分析基礎解說與證明對照

本文件解說 `Minilib.Calculus` 模組的 Lean 4 實作，涵蓋直接公理化的實數系統（線性有序域與 Dedekind 完備性）、自然數嵌入（ `natCast` ）、阿基米德性質、上確界刻劃、 $`\sqrt{2}`$ 的存在性，以及 $`\varepsilon\text{-}\delta`$ 分析所需的絕對值與序搬移引理，並將核心定理的 Lean 證明與標準 TeX 數學證明對照。

---

## 1. 公理化設計與模組架構總覽

與從 Cauchy 序列或 Dedekind 分割構造實數不同，`Minilib.Calculus` 採用二階公理化方式，直接引入型別 `Real`、線性有序域實例 `instLinearOrderedFieldReal` 與 Dedekind 完備性公理 `completeness`。其餘有序域性質（如 $`0 < 1`$ 、平方非負、兩半之和為 $`1`$ ）、自然數嵌入的單調與單射性、阿基米德性質與 $`\sqrt{2}`$ 存在性皆為嚴格推導出的定理。

```mermaid
flowchart TD
    AX_R["axiom Real / instLinearOrderedFieldReal"] --> ORD["線性有序域定理 (sq_nonneg, inv_pos, eq_zero_of_add_self, inv_half_add_half)"]
    AX_R --> NATC["natCast : Nat → Real (add, mul, lt, inj)"]
    AX_R --> ABS["abs / abs_le / abs_triangle / abs_mul"]

    AX_C["axiom completeness (Dedekind 完備性)"] --> ARCH["archimedean (∀ x, ∃ n, x < natCast n)"]
    AX_C --> SUPL["exists_lt_of_sup (∀ ε > 0, ∃ x ∈ s, L - ε < x)"]
    SUPL --> SQRT2["sqrt2_exists (∃ L, L² = 2)"]

```

---

## 2. 線性有序域基礎與自然數嵌入

### 2.1 線性有序域核心定理對照

| 定理名稱 | 邏輯／代數命題 | Lean 證明要點 | TeX 數學證明 |
| --- | --- | --- | --- |
| `zero_lt_one` | $`0 < 1`$ | `⟨zero_le_one, zero_ne_one⟩` | 結合序公理 $`0 \le 1`$ 與環公理 $`0 \neq 1`$ 即得 $`0 < 1`$ 。 |
| `add_eq_zero_of_nonneg` | $`0 \le a \land 0 \le b \land a + b = 0 \implies a = 0 \land b = 0`$ | 利用 $`a \le a + b = 0`$ 與反對稱性 | 因 $`b \ge 0`$ ，有 $`0 \le a \le a + b = 0`$ ，由反對稱性得 $`a = 0`$ ；同理 $`b = 0`$ 。 |
| `inv_pos` | $`0 < a \implies 0 < a^{-1}`$ | 由 `le_total` 反證 $`a^{-1} \le 0`$ | 若 $`a^{-1} \le 0`$ ，兩邊同乘 $`a > 0`$ 得 $`1 = a^{-1}a \le 0 \cdot a = 0`$ ，與 $`0 < 1`$ 矛盾；故 $`a^{-1} > 0`$ 。 |
| `inv_le_inv` | $`0 < a \le b \implies b^{-1} \le a^{-1}`$ | 兩邊同乘正數 $`b^{-1}`$ 與 $`a^{-1}`$ | 由 $`a \le b`$ 同乘 $`b^{-1} > 0`$ 得 $`ab^{-1} \le 1`$ ，再同乘 $`a^{-1} > 0`$ 得 $`b^{-1} \le a^{-1}`$ 。 |
| `eq_zero_of_add_self` | $`a + a = 0 \implies a = 0`$ | 推出 $`a = -a`$ 並用序總性夾擊 | 若 $`a + a = 0`$ 則 $`a = -a`$ ；無論 $`0 \le a`$ 或 $`a \le 0`$ 皆得 $`0 \le a`$ ，進而 $`a = 0 + a \le a + a = 0`$ ，故 $`a = 0`$ 。 |
| `inv_half_add_half` | $`(1 + 1)^{-1} + (1 + 1)^{-1} = 1`$ | 證 $`1 + 1 > 0`$ 非零，分配律展開 | 因 $`0 < 1 \le 1 + 1`$ ，故 $`1 + 1 \neq 0`$ ；於是 $`(1+1)^{-1} + (1+1)^{-1} = (1+1)^{-1}(1+1) = 1`$ 。 |
| `sq_nonneg` | $`0 \le a^2`$ | 分 $`0 \le a`$ 與 $`a \le 0`$ 兩種情況 | 若 $`a \ge 0`$ 則 $`a^2 \ge 0`$ ；若 $`a \le 0`$ 則 $`-a \ge 0`$ ，且 $`a^2 = (-a)^2 \ge 0`$ 。 |

### 2.2 自然數嵌入 `natCast` 的性質

透過遞歸定義 $`\iota(0) = 0`$ 與 $`\iota(n + 1) = \iota(n) + 1`$ ，`natCast` 構成半環的保序單射嵌入：

* **代數相容性**：由對 $`n`$ 歸納可證 $`\iota(m + n) = \iota(m) + \iota(n)`$ （ `natCast_add` ）與 $`\iota(m \cdot n) = \iota(m) \cdot \iota(n)`$ （ `natCast_mul` ）。
* **保序與單射**：因 $`1 > 0`$ ，每次加 $`1`$ 嚴格遞增，故 $`m < n \implies \iota(m) < \iota(n)`$ （ `natCast_lt_natCast` ）；再由線性序三分律推得 $`\iota(m) = \iota(n) \implies m = n`$ （ `natCast_inj` ）。

---

## 3. Dedekind 完備性的應用：阿基米德性質與上確界刻劃

### 3.1 阿基米德性質（ `archimedean` ）對照

* **Lean 實作要點**：
```lean
theorem archimedean (x : Real) : ∃ n : Nat, x < natCast n := by
  cases le_total x 0 with
  | inl h => exact ⟨1, lt_of_le_of_lt h (natCast_pos 1 (by decide))⟩
  | inr h =>
    -- 構造集合 S = { y | ∃ n : Nat, y = natCast n ∧ y ≤ x }
    -- S 非空（含 natCast 0）且以 x 為上界，由 completeness 得最小上界 L
    ...

```


* **TeX 數學證明**：
* 若 $`x \le 0`$ ，取 $`n = 1`$ 即有 $`x \le 0 < 1 = \iota(1)`$ 。
* 若 $`x \ge 0`$ ，考慮集合 $`S = \{ \iota(n) \mid n \in \mathbb{N},\ \iota(n) \le x \}`$ 。因 $`\iota(0) = 0 \le x`$ ， $`S`$ 非空且以 $`x`$ 為上界。由 Dedekind 完備性公理， $`S`$ 存在最小上界 $`L \in \mathbb{R}`$ 且 $`L \le x`$ 。
* 因 $`L - 1 < L`$ ， $`L - 1`$ 不是 $`S`$ 的上界，故存在 $`n \in \mathbb{N}`$ 使 $`\iota(n) \in S`$ 且 $`L - 1 < \iota(n)`$ ，兩邊加 $`1`$ 得 $`L < \iota(n) + 1 = \iota(n + 1)`$ 。
* 若 $`\iota(n + 1) \le x`$ ，則 $`\iota(n + 1) \in S`$ ，與 $`L`$ 為 $`S`$ 的上界（ $`\iota(n + 1) \le L`$ ）矛盾；因此必有 $`x < \iota(n + 1)`$ 。



### 3.2 上確界刻劃引理（ `exists_lt_of_sup` ）對照

* **Lean 實作**：
```lean
theorem exists_lt_of_sup {s : Set Real} {L ε : Real} (hε : 0 < ε)
    (_hne : ∃ x, x ∈ s) (_hbd : ∃ b, ∀ x ∈ s, x ≤ b)
    (hL : (∀ x ∈ s, x ≤ L) ∧ (∀ b, (∀ x ∈ s, x ≤ b) → L ≤ b)) :
    ∃ x, x ∈ s ∧ L - ε < x

```


* **TeX 數學證明**：
* 用反證法。假設不存在 $`x \in s`$ 使得 $`L - \varepsilon < x`$ ，則對所有 $`x \in s`$ 皆有 $`x \le L - \varepsilon`$ ，即 $`L - \varepsilon`$ 亦為 $`s`$ 的上界。
* 由最小上界定義（ `hL.right` ），必有 $`L \le L - \varepsilon`$ ；但因 $`\varepsilon > 0`$ ，有 $`L - \varepsilon < L`$ ，產生矛盾。故必存在 $`x \in s`$ 滿足 $`L - \varepsilon < x`$ 。



---

## 4. $`\sqrt{2}`$ 的存在性證明（ `sqrt2_exists` ）

### 4.1 構造集合與排除不相等

本定理是 Dedekind 完備性的第二次核心應用，透過考慮集合 $`S = \{ y \in \mathbb{R} \mid 0 \le y \land y^2 < 2 \}`$ 的上確界 $`L`$ ，並分別排除 $`L^2 < 2`$ 與 $`L^2 > 2`$ 兩種可能。

* **Lean 實作架構**：
```lean
def sqrtTwoSet : Set Real := fun y => 0 ≤ y ∧ sq y < 2

theorem sqrt2_exists : ∃ L : Real, sq L = 2 := by
  -- 1. 0 ∈ sqrtTwoSet（非空），且 2 為上界（若 y ≥ 2 則 y² ≥ 4 > 2）
  -- 2. 由 completeness 得最小上界 L ≥ 0
  -- 3. 排除 sq L < 2：取 δ = (2 - sq L) / (2 * 2 + 1)，證 (L + δ)² < 2 與上界矛盾
  -- 4. 排除 2 < sq L：取 η = (sq L - 2) / (2 * L)，由 exists_lt_of_sup 取 x ∈ S 使 L - η < x，導出 2 < x² 矛盾
  -- 5. 由反對稱性得 sq L = 2

```


* **TeX 數學證明**：
1. **非空與有界**： $`0 \in S`$ （因 $`0^2 = 0 < 2`$ ）；若 $`y \ge 2`$ 則 $`y^2 \ge 4 > 2`$ ，故 $`2`$ 是 $`S`$ 的上界。由完備性公理， $`S`$ 有最小上界 $`L \ge 0`$ ，且 $`L \le 2`$ 。
2. **排除 $`L^2 < 2`$** ：假設 $`L^2 < 2`$ ，令
```math
\delta = \frac{2 - L^2}{2 \cdot 2 + 1} = \frac{2 - L^2}{5} > 0

```


因 $`2 - L^2 \le 2 \le 5`$ ，故 $`0 < \delta \le 1`$ ，從而 $`\delta^2 \le \delta`$ 。又因 $`L < 2`$ （若 $`L = 2`$ 則 $`L^2 = 4 \not< 2`$ ），展開平方得：
```math
(L + \delta)^2 = L^2 + 2L\delta + \delta^2 < L^2 + 4\delta + \delta = L^2 + 5\delta = L^2 + (2 - L^2) = 2

```


於是 $`L + \delta \in S`$ ，與 $`L`$ 為上界（ $`L + \delta \le L`$ ）矛盾。
3. **排除 $`L^2 > 2`$** ：假設 $`L^2 > 2`$ ，則 $`L > 0`$ 。令
```math
\eta = \frac{L^2 - 2}{2L} > 0

```


由上確界刻劃引理（ `exists_lt_of_sup` ），存在 $`x \in S`$ 使得 $`L - \eta < x`$ ，即 $`L - x < \eta`$ 。因 $`0 \le x \le L`$ ，有 $`0 < L + x \le 2L`$ ，故：
```math
L^2 - x^2 = (L - x)(L + x) < \eta (L + x) \le \eta (2L) = L^2 - 2

```


移項得 $`2 < x^2`$ ，與 $`x \in S`$ （ $`x^2 < 2`$ ）矛盾。
4. **結論**：既非 $`L^2 < 2`$ 亦非 $`L^2 > 2`$ ，由線性序反對稱性得 $`L^2 = 2`$ 。



---

## 5. $`\varepsilon\text{-}\delta`$ 基礎設施：絕對值與三角不等式

### 5.1 樞紐引理 `abs_le` 與三角不等式對照

在 `LinearOrderedField` 中，絕對值定義為 `abs x := if 0 ≤ x then x else -x`。所有絕對值不等式皆以 `abs_le` 為核心橋樑，將絕對值化約為雙邊線性不等式：

| 定理名稱 | 數學性質 | Lean 證明要點 | TeX 數學證明 |
| --- | --- | --- | --- |
| `abs_neg` | $`\Vert{}-x\Vert{} = \Vert{}x\Vert{}`$ | 分 $`0 \le x`$ 與 $`x \le 0`$ 展開 `ite` | 若 $`x \ge 0`$ 則 $`-x \le 0`$ ， $`\Vert{}-x\Vert{} = -(-x) = x = \Vert{}x\Vert{}`$ ；若 $`x \le 0`$ 同理。 |
| `abs_sub_of_le` | $`x \le y \implies \Vert{}x - y\Vert{} = y - x`$ | 改寫 $`x - y = -(y - x)`$ 並用 `abs_neg` | 因 $`x \le y`$ 故 $`y - x \ge 0`$ ，於是有 $`\Vert{}x - y\Vert{} = \Vert{}-(y - x)\Vert{} = \Vert{}y - x\Vert{} = y - x`$ 。 |
| `abs_le` | $`\Vert{}x\Vert{} \le y \iff -y \le x \land x \le y`$ | 正向用 `-x ≤ |x|` 與 `x ≤ |x|` ；反向分類討論 | $`(\Rightarrow)`$ 由 $`-y \le -\Vert{}x\Vert{} \le x \le \Vert{}x\Vert{} \le y`$ 即得。 $`(\Leftarrow)`$ 若 $`x \ge 0`$ 則 $`\Vert{}x\Vert{} = x \le y`$ ；若 $`x \le 0`$ 則由 $`-y \le x`$ 得 $`\Vert{}x\Vert{} = -x \le y`$ 。 |
| `abs_triangle` | $`\Vert{}a + b\Vert{} \le \Vert{}a\Vert{} + \Vert{}b\Vert{}`$ | 套用 `abs_le.mpr` 分證上下界 | 由 $`-\Vert{}a\Vert{} \le a \le \Vert{}a\Vert{}`$ 與 $`-\Vert{}b\Vert{} \le b \le \Vert{}b\Vert{}`$ 相加，得 $`-(\Vert{}a\Vert{} + \Vert{}b\Vert{}) \le a + b \le \Vert{}a\Vert{} + \Vert{}b\Vert{}`$ ，由 `abs_le` 即得三角不等式。 |
| `abs_mul` | $`\Vert{}a \cdot b\Vert{} = \Vert{}a\Vert{} \cdot \Vert{}b\Vert{}`$ | 對 $`a, b`$ 正負四象限分類討論 | 依 $`a, b \ge 0`$ 或 $`\le 0`$ 分四種情形展開符號即可驗證兩側相等。 |