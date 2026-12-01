# Algebra.md — `Minilib.Algebra` 群、環、域最小層級解說與數學證明對照

本文件解說 `Minilib.Algebra` 模組的 Lean 4 實作，涵蓋字面值、自然數冪、么半群（ `Monoid` ）、群（ `Group` ）、環（ `Ring` ）、交換環（ `CommRing` ）與域（ `Field` ），並將各核心定理的 Lean 證明與標準 TeX 數學證明對照。

---

## 1. 代數結構階層與依賴總覽

本模組將各結構的公理直接列為型別類別（ `class` ）欄位；右反元素、消去律、雙重反元素、零乘律、減法與除法恆等式皆由結構公理推導為定理，僅 `Field.mul_eq_zero` 使用 `Minilib.Logic` 的排中律 `em` 做零或非零分支。

```mermaid
flowchart TD
    LOGIC["Minilib.Logic (em)"] --> FEQ0["Field.mul_eq_zero / sq_eq_zero"]

    NPOW["npow (Mul + One)"] --> MON["Monoid (pow_add, npow_one, one_unique)"]
    MON --> GRP["Group (inv, mul_left_inv → mul_right_inv, cancel, inv_inv)"]
    GRP --> RING["Ring (+, -, *, 0, 1 → zero_add, mul_zero, neg_add, sq_add)"]
    RING --> CRING["CommRing (mul_comm → mul_left_comm, sq_mul, mul_sub_mul_add)"]
    CRING --> FLD["Field (inv, mul_inv_cancel → /, div_mul_div_cancel)"]

```

---

## 2. 字面值與自然數冪

### 2.1 `0`、`1` 實例與 `npow` 定義

* **字面值實例**：透過 `scoped instance` 將 `Zero.zero` 與 `One.one` 對應至數值字面值 `0` 與 `1` 。
* **自然數冪 `npow**`：對具乘法與單位元之型別 $`R`$ ，遞歸定義 $`a^0 = 1`$ 與 $`a^{n+1} = a^n \cdot a`$ 。

### 2.2 `Monoid.pow_add` 與 `Monoid.one_unique` 對照

* **Lean 實作**：
```lean
theorem pow_add (a : G) (m n : Nat) : npow a (m + n) = npow a m * npow a n := by
  induction n with
  | zero =>
    rw [npow_zero]
    show npow a m = npow a m * one
    rw [mul_one]
  | succ n ih =>
    have he : m + (n + 1) = m + n + 1 := by omega
    rw [he, npow_succ, ih, npow_succ, mul_assoc]

theorem one_unique (e : G) (h1 : ∀ a, e * a = a) : e = one :=
  calc e = e * one := (mul_one e).symm
    _ = one := h1 one

```


* **TeX 數學證明**：
* **`pow_add`**（ $`a^{m+n} = a^m a^n`$ ）：對 $`n \in \mathbb{N}`$ 歸納。基底 $`n = 0`$ ： $`a^{m+0} = a^m = a^m \cdot 1 = a^m a^0`$ 。歸納步驟：假設 $`a^{m+n} = a^m a^n`$ ，則 $`a^{m+(n+1)} = a^{(m+n)+1} = a^{m+n} a = (a^m a^n) a = a^m (a^n a) = a^m a^{n+1}`$ 。
* **`one_unique`**（單位元唯一）：若 $`e \in G`$ 滿足對所有 $`a \in G`$ 皆有 $`ea = a`$ ，取 $`a = 1`$ 得 $`e = e \cdot 1 = 1`$ 。



---

## 3. 群（ `Group` ）

### 3.1 核心定理對照表

| 定理名稱 | 邏輯／代數命題 | Lean 證明要點 | TeX 數學證明 |
| --- | --- | --- | --- |
| `mul_left_cancel` | $`ax = ay \implies x = y`$ | 左乘 $`a^{-1}`$ 並用結合律與 `mul_left_inv` | 若 $`ax = ay`$ ，兩邊左乘 $`a^{-1}`$ 得 $`(a^{-1}a)x = (a^{-1}a)y \implies 1\cdot x = 1\cdot y \implies x = y`$ 。 |
| `mul_right_inv` | $`a \cdot a^{-1} = 1`$ | 由 `mul_left_cancel` 證 $`a^{-1}(a a^{-1}) = a^{-1} \cdot 1`$ | 因 $`a^{-1}(a a^{-1}) = (a^{-1}a)a^{-1} = 1\cdot a^{-1} = a^{-1} \cdot 1`$ ，由左消去律得 $`a a^{-1} = 1`$ 。 |
| `mul_right_cancel` | $`xa = ya \implies x = y`$ | 右乘 $`a^{-1}`$ 並用結合律與 `mul_right_inv` | 若 $`xa = ya`$ ，兩邊右乘 $`a^{-1}`$ 得 $`x(aa^{-1}) = y(aa^{-1}) \implies x\cdot 1 = y\cdot 1 \implies x = y`$ 。 |
| `inv_unique` | $`ba = 1 \land ac = 1 \implies b = c`$ | `calc` 鏈 $`b = b(ac) = (ba)c = c`$ | $`b = b \cdot 1 = b(ac) = (ba)c = 1\cdot c = c`$ 。 |
| `inv_inv` | $`(a^{-1})^{-1} = a`$ | 套用 `inv_unique` 於左右反元素 | 因 $`(a^{-1})^{-1} a^{-1} = 1`$ 且 $`a^{-1} a = 1`$ ，由反元素唯一性得 $`(a^{-1})^{-1} = a`$ 。 |
| `one_inv` | $`1^{-1} = 1`$ | 由 `mul_right_inv 1` 化簡左單位元 | $`1 \cdot 1^{-1} = 1 \implies 1^{-1} = 1`$ 。 |

---

## 4. 環（ `Ring` ）與交換環（ `CommRing` ）

### 4.1 加法消去、零乘律與相反數運算

* **Lean 實作（ `mul_zero` 與 `neg_add` ）**：
```lean
@[simp] theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + 0 = a * 0 + a * 0 := by
    rw [add_zero, ← left_distrib, add_zero]
  exact (add_left_cancel _ _ _ h).symm

theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  refine (neg_unique (a := a + b) (b := -a + -b) ?_).symm
  calc -a + -b + (a + b) = -a + (-b + (a + b)) := add_assoc _ _ _
    _ = -a + ((-b + a) + b) := by rw [← add_assoc (-b) a b]
    _ = -a + ((a + -b) + b) := by rw [add_comm (-b) a]
    _ = -a + (a + (-b + b)) := by rw [add_assoc a (-b) b]
    _ = -a + (a + 0) := by rw [add_left_neg]
    _ = -a + a := by rw [add_zero]
    _ = 0 := add_left_neg a

```


* **TeX 數學證明**：
* **`mul_zero`**（ $`a \cdot 0 = 0`$ ）： $`a \cdot 0 + 0 = a \cdot 0 = a(0 + 0) = a \cdot 0 + a \cdot 0`$ ，由加法左消去律得 $`a \cdot 0 = 0`$ 。同理可證 $`0 \cdot a = 0`$ 。
* **`neg_add`**（ $`-(a + b) = -a + -b`$ ）：計算 $`(-a + -b) + (a + b) = -a + (-b + a) + b = -a + (a + -b) + b = (-a + a) + (-b + b) = 0 + 0 = 0`$ ，由加法反元素唯一性得 $`-(a + b) = -a + -b`$ 。



### 4.2 減法、平方展開與交換環恆等式

| 定理名稱 | 恆等式 | Lean 證明要點 | TeX 數學證明 |
| --- | --- | --- | --- |
| `sub_eq_add_neg` | $`a - b = a + (-b)`$ | 定義式 `rfl` | 減法定義為加上加法反元素 $`a - b := a + (-b)`$ 。 |
| `sub_add_sub_cancel` | $`(a - b) + (b - c) = a - c`$ | 展開減法並消去 $`-b + b = 0`$ | $`(a - b) + (b - c) = a + (-b + b) + (-c) = a + (-c) = a - c`$ 。 |
| `sq_add` | $`(a + b)^2 = a^2 + ba + (ab + b^2)`$ | 左右分配律展開，保留一般環順序 | $`(a+b)(a+b) = (a+b)a + (a+b)b = a^2 + ba + ab + b^2`$ 。 |
| `mul_left_comm` | $`a(bc) = b(ac)`$ | 結合律與 `mul_comm` （ `CommRing` ） | $`a(bc) = (ab)c = (ba)c = b(ac)`$ 。 |
| `mul_sub_mul_add` | $`(a - b)(a + b) = a^2 - b^2`$ | 分配律展開並以 `sub_add_sub_cancel` 消去中間項 | $`(a-b)(a+b) = a^2 + ab - ba - b^2 = a^2 - b^2`$ （由 $`ab = ba`$ ）。 |

---

## 5. 域（ `Field` ）

### 5.1 乘法反元素、零因數排除與除法

* **Lean 實作（ `mul_eq_zero` 與 `div_mul_div_cancel` ）**：
```lean
theorem mul_eq_zero (a b : F) (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases em (a = 0) with
  | inl h0 => exact Or.inl h0
  | inr h0 =>
    refine Or.inr ?_
    calc b = 1 * b := (one_mul b).symm
      _ = (inv a * a) * b := by rw [inv_mul_cancel a h0]
      _ = inv a * (a * b) := mul_assoc _ _ _
      _ = inv a * 0 := by rw [h]
      _ = 0 := mul_zero _

theorem div_mul_div_cancel (a b c : F) (hb : b ≠ 0) :
    (a / b) * (b / c) = a / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    mul_assoc a (inv b) (b * inv c), ← mul_assoc (inv b) b (inv c),
    inv_mul_cancel b hb, one_mul]

```


* **TeX 數學證明**：
* **`mul_eq_zero`**（ $`ab = 0 \implies a = 0 \lor b = 0`$ ）：由排中律分 $`a = 0`$ 或 $`a \neq 0`$ 。若 $`a \neq 0`$ ，則 $`a^{-1}`$ 存在且 $`a^{-1}a = 1`$ ，故 $`b = 1\cdot b = (a^{-1}a)b = a^{-1}(ab) = a^{-1}\cdot 0 = 0`$ 。
* **`inv_ne_zero`**（ $`a \neq 0 \implies a^{-1} \neq 0`$ ）：若 $`a^{-1} = 0`$ ，則 $`1 = a \cdot a^{-1} = a \cdot 0 = 0`$ ，與域公理 $`0 \neq 1`$ 矛盾。
* **`div_mul_div_cancel`**（ $`\frac{a}{b} \cdot \frac{b}{c} = \frac{a}{c}`$ ， $`b \neq 0`$ ）：將除法改寫為乘上反元素 $`a b^{-1} \cdot (b c^{-1}) = a (b^{-1} b) c^{-1} = a \cdot 1 \cdot c^{-1} = a c^{-1}`$ 。
* **`div_add_distrib`**（ $`\frac{a + b}{c} = \frac{a}{c} + \frac{b}{c}`$ ）：由分配律得 $`(a + b)c^{-1} = ac^{-1} + bc^{-1}`$ 。
* **`mul_div_mul`、`mul_div_assoc**`：利用交換律與結合律調整 $`a`$ 、 $`b`$ 與 $`c^{-1}`$ 的相乘順序，得 $`\frac{ab}{c} = \frac{a}{c}b = a\frac{b}{c}`$ 。