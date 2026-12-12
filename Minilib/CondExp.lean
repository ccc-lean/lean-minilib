/-
# Minilib.CondExp

**有限機率空間的條件期望**（給定有限分割）與**鞅**的定義和基本性質。
**本層零公理**（只用 `Real` 與有序域結構，不用完備性，與 `DiscreteProb` 同層），依賴 `DiscreteProb`。

有限模型：樣本點串列 `xs : List Ω` 與權重 `w : Ω → Real`（非負；不要求總和為 1，
所以均勻模型 `w ≡ 1`、機率模型 `Σ w = 1` 都適用）。分割由標籤函數
`c : Ω → Nat` 給出：第 `k` 格是 `{x | c x = k}`，這正是分割生成的子 σ-代數的原子。

- `wExpect xs w X = Σ_{x∈xs} w x · X x`：加權期望（`w ≡ 1/|xs|` 時即 `Stats.expectation`）。
- **`condExp xs w c X x`**：`X` 在 `x` 所在格上的加權平均
  `Σ_{c y = c x} w y X y / Σ_{c y = c x} w y`（格權重為 0 時定義為 0）。
- **`expect_condExp`**：`E[E[X|c]] = E[X]`（全期望公式）。
- 線性性、**提出已知因子**（`condExp_pull_out`：格上常數的因子可提出）、
  指標函數的條件期望 = **條件機率**（`condExp_indicator`）。
- **`tower`**：巢狀分割的塔性質 `E[E[X|粗]|細] = E[X|粗]`（在細格權重非零處）。
- **`IsMartingale`**：對分割濾過（filtration）的鞅；**期望恆定**
  （`martingale_expect_const`）、增量期望為零；**Doob 鞅**
  `Xₙ = E[Y|cₙ]` 是鞅（`doob_martingale`）。
  測度論版的實例見 `WalkMartingale`：簡單隨機漫步 `Sₙ` 與 `Sₙ² − n`
  在 Bernoulli 過程上滿足同一條「增量在過去每個事件上平均為 0」。
-/

import Minilib.DiscreteProb

set_option autoImplicit false

namespace Minilib

open Set Ring CommRing Field LinearOrderedField Real Stats Binomial

attribute [local instance] Classical.propDecidable

variable {Ω : Type}

/-! ## 有限加權期望與分割 -/

/-- 加權期望 `E[X] = Σ_{x∈xs} w x · X x`。 -/
noncomputable def wExpect (xs : List Ω) (w : Ω → Real) (X : Ω → Real) : Real :=
  listSum (xs.map fun x => w x * X x)

/-- 第 `k` 格的總權重 `Σ_{c x = k} w x`。 -/
noncomputable def cellProb (xs : List Ω) (w : Ω → Real) (c : Ω → Nat) (k : Nat) : Real :=
  listSum (xs.map fun x => if c x = k then w x else 0)

/-- 第 `k` 格上 `w·X` 的總和 `Σ_{c x = k} w x · X x`。 -/
noncomputable def cellNum (xs : List Ω) (w : Ω → Real) (c : Ω → Nat)
    (X : Ω → Real) (k : Nat) : Real :=
  listSum (xs.map fun x => if c x = k then w x * X x else 0)

/-- **條件期望**：`X` 在 `x` 所在格上的加權平均（格權重為 0 時為 0）。 -/
noncomputable def condExp (xs : List Ω) (w : Ω → Real) (c : Ω → Nat)
    (X : Ω → Real) (x : Ω) : Real :=
  cellNum xs w c X (c x) / cellProb xs w c (c x)

/-- 逐點相等的函數，列表總和相等（任意樣本型別）。 -/
theorem listSum_map_congr {xs : List Ω} {f g : Ω → Real}
    (h : ∀ x ∈ xs, f x = g x) :
    listSum (xs.map f) = listSum (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    show f a + listSum (xs.map f) = g a + listSum (xs.map g)
    rw [h a (List.Mem.head xs), ih (fun x hx => h x (List.Mem.tail _ hx))]

/-- 條件期望只依賴所在格：同格的點取值相同（即對分割可測）。 -/
theorem condExp_of_cell_eq {xs : List Ω} {w : Ω → Real} {c : Ω → Nat}
    {X : Ω → Real} {x y : Ω} (h : c x = c y) :
    condExp xs w c X x = condExp xs w c X y := by
  unfold condExp; rw [h]

/-- 在 `xs` 上逐點相等，則條件期望相等。 -/
theorem condExp_congr {xs : List Ω} {w : Ω → Real} {c : Ω → Nat}
    {X Y : Ω → Real} (h : ∀ y ∈ xs, X y = Y y) (x : Ω) :
    condExp xs w c X x = condExp xs w c Y x := by
  unfold condExp cellNum
  congr 1
  apply listSum_map_congr
  intro y hy
  by_cases hc : c y = c x
  · rw [ite_eq_left hc, ite_eq_left hc, h y hy]
  · rw [ite_eq_right hc, ite_eq_right hc]

/-- 總和右乘常數（任意樣本型別）。 -/
theorem listSum_map_mul_right' {xs : List Ω} (f : Ω → Real) (a : Real) :
    listSum (xs.map fun x => f x * a) = listSum (xs.map f) * a := by
  induction xs with
  | nil => show (0 : Real) = 0 * a; rw [zero_mul]
  | cons b xs ih =>
    show f b * a + listSum (xs.map fun x => f x * a)
      = (f b + listSum (xs.map f)) * a
    rw [ih, right_distrib]

/-- 總和取負（任意樣本型別）。 -/
theorem listSum_map_neg {xs : List Ω} (f : Ω → Real) :
    listSum (xs.map fun x => -f x) = -listSum (xs.map f) := by
  induction xs with
  | nil => show (0 : Real) = -0; rw [neg_zero]
  | cons b xs ih =>
    show -f b + listSum (xs.map fun x => -f x) = -(f b + listSum (xs.map f))
    rw [ih, neg_add]

/-- 全零項的列表總和為零。 -/
theorem listSum_map_zero {xs : List Ω} : listSum (xs.map fun _ => (0 : Real)) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    show (0 : Real) + listSum (xs.map fun _ => 0) = 0
    rw [zero_add, ih]

/-! ## 分組求和引理 -/

/-- 單點和：`Σ_{k<n} [j = k]·v = [j < n]·v`。 -/
theorem sumRange_point_eq (j : Nat) (v : Real) : ∀ n,
    sumRange (fun k => if j = k then v else 0) n = if j < n then v else 0
  | 0 => by show (0 : Real) = if j < 0 then v else 0
            rw [ite_eq_right (Nat.not_lt_zero j)]
  | n + 1 => by
    show sumRange (fun k => if j = k then v else 0) n + (if j = n then v else 0)
      = if j < n + 1 then v else 0
    rw [sumRange_point_eq j v n]
    by_cases h1 : j < n
    · rw [ite_eq_left h1, ite_eq_right (by omega : ¬ j = n),
        ite_eq_left (by omega : j < n + 1), add_zero]
    · by_cases h2 : j = n
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (by omega : j < n + 1),
          zero_add]
      · rw [ite_eq_right h1, ite_eq_right h2,
          ite_eq_right (by omega : ¬ j < n + 1), add_zero]

/-- 單點和：`Σ_{k<n} [j = k]·v = v`（`j < n`）。 -/
theorem sumRange_point {j n : Nat} (hj : j < n) (v : Real) :
    sumRange (fun k => if j = k then v else 0) n = v := by
  rw [sumRange_point_eq, ite_eq_left hj]

/-- 全零的有限和為零。 -/
theorem sumRange_zero (n : Nat) : sumRange (fun _ => (0 : Real)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => show sumRange (fun _ => (0 : Real)) n + 0 = 0; rw [ih, add_zero]

/-- **分組求和**：各格的 `cellNum` 加總就是全期望
    `Σ_{k<n} Σ_{c x = k} w x X x = E[X]`（標籤都在 `n` 之內）。 -/
theorem sumRange_cellNum {xs : List Ω} {w : Ω → Real} {c : Ω → Nat} {n : Nat}
    (hc : ∀ x ∈ xs, c x < n) (X : Ω → Real) :
    sumRange (cellNum xs w c X) n = wExpect xs w X := by
  induction xs with
  | nil =>
    show sumRange (cellNum ([] : List Ω) w c X) n = wExpect [] w X
    have : cellNum ([] : List Ω) w c X = fun _ => 0 := funext fun _ => rfl
    rw [this, sumRange_zero]; rfl
  | cons a xs ih =>
    have hsplit : ∀ k, cellNum (a :: xs) w c X k
        = (if c a = k then w a * X a else 0) + cellNum xs w c X k := fun k => rfl
    rw [sumRange_congr (fun k _ => hsplit k), sumRange_add,
      sumRange_point (hc a (List.Mem.head xs)) (w a * X a),
      ih (fun x hx => hc x (List.Mem.tail _ hx))]
    rfl

/-- **分組求和（格上常數函數）**：`E[F ∘ c] = Σ_{k<n} F k · P(第 k 格)`。 -/
theorem wExpect_cell_const {xs : List Ω} {w : Ω → Real} {c : Ω → Nat} {n : Nat}
    (hc : ∀ x ∈ xs, c x < n) (F : Nat → Real) :
    wExpect xs w (fun x => F (c x))
      = sumRange (fun k => F k * cellProb xs w c k) n := by
  induction xs with
  | nil =>
    show wExpect ([] : List Ω) w (fun x => F (c x))
      = sumRange (fun k => F k * cellProb [] w c k) n
    have : (fun k => F k * cellProb ([] : List Ω) w c k) = fun _ => 0 :=
      funext fun k => by show F k * (0 : Real) = 0; rw [mul_zero]
    rw [this, sumRange_zero]; rfl
  | cons a xs ih =>
    have hsplit : ∀ k, F k * cellProb (a :: xs) w c k
        = F k * (if c a = k then w a else 0) + F k * cellProb xs w c k :=
      fun k => by show F k * ((if c a = k then w a else 0) + cellProb xs w c k) = _
                  rw [left_distrib]
    have hpoint : ∀ k, F k * (if c a = k then w a else 0)
        = if c a = k then F (c a) * w a else 0 := fun k => by
      by_cases h : c a = k
      · rw [ite_eq_left h, ite_eq_left h, ← h]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    rw [sumRange_congr (fun k _ => hsplit k), sumRange_add,
      sumRange_congr (fun k _ => hpoint k),
      sumRange_point (hc a (List.Mem.head xs)) (F (c a) * w a),
      ← ih (fun x hx => hc x (List.Mem.tail _ hx))]
    show w a * F (c a) + wExpect xs w (fun x => F (c x))
      = F (c a) * w a + wExpect xs w (fun x => F (c x))
    rw [mul_comm (w a) (F (c a))]

/-! ## 全期望公式 -/

/-- 格權重為零（權重非負）⇒ 該格的 `cellNum` 也為零。 -/
theorem cellNum_eq_zero_of_cellProb_eq_zero {xs : List Ω} {w : Ω → Real}
    {c : Ω → Nat} {X : Ω → Real} {k : Nat}
    (hw : ∀ x ∈ xs, 0 ≤ w x) (h0 : cellProb xs w c k = 0) :
    cellNum xs w c X k = 0 := by
  have hterm : ∀ y ∈ xs.map (fun x => if c x = k then w x else 0), y = 0 :=
    listSum_eq_zero (fun y hy => by
      cases List.mem_map.mp hy with
      | intro x hx =>
        rw [← hx.right]
        by_cases hc : c x = k
        · rw [ite_eq_left hc]; exact hw x hx.left
        · rw [ite_eq_right hc]; exact le_refl 0) h0
  unfold cellNum
  have : ∀ x ∈ xs, (if c x = k then w x * X x else 0) = 0 := fun x hx => by
    by_cases hc : c x = k
    · have hwx : w x = 0 := by
        have h := hterm (if c x = k then w x else 0)
          (List.mem_map.mpr ⟨x, hx, rfl⟩)
        rwa [ite_eq_left hc] at h
      rw [ite_eq_left hc, hwx, zero_mul]
    · rw [ite_eq_right hc]
  rw [listSum_map_congr (fun x hx => this x hx), listSum_map_zero]

/-- **全期望公式**：`E[E[X|c]] = E[X]`。 -/
theorem expect_condExp {xs : List Ω} {w : Ω → Real} {c : Ω → Nat} {n : Nat}
    (hw : ∀ x ∈ xs, 0 ≤ w x) (hc : ∀ x ∈ xs, c x < n) (X : Ω → Real) :
    wExpect xs w (condExp xs w c X) = wExpect xs w X := by
  have hF : wExpect xs w (condExp xs w c X)
      = wExpect xs w (fun x => (fun k => cellNum xs w c X k / cellProb xs w c k) (c x)) :=
    rfl
  rw [hF, wExpect_cell_const hc (fun k => cellNum xs w c X k / cellProb xs w c k),
    ← sumRange_cellNum hc X]
  apply sumRange_congr
  intro k _
  by_cases hp : cellProb xs w c k = 0
  · rw [hp, mul_zero, cellNum_eq_zero_of_cellProb_eq_zero hw hp]
  · show cellNum xs w c X k / cellProb xs w c k * cellProb xs w c k
      = cellNum xs w c X k
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel _ hp, mul_one]

/-! ## 線性性與提出已知因子 -/

/-- `cellNum` 對 `X` 可加。 -/
theorem cellNum_add (xs : List Ω) (w : Ω → Real) (c : Ω → Nat)
    (X Y : Ω → Real) (k : Nat) :
    cellNum xs w c (fun x => X x + Y x) k
      = cellNum xs w c X k + cellNum xs w c Y k := by
  unfold cellNum
  rw [← listSum_map_add]
  apply listSum_map_congr
  intro x _
  by_cases hc : c x = k
  · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc, left_distrib]
  · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc, add_zero]

/-- **條件期望的線性性（加法）**。 -/
theorem condExp_add (xs : List Ω) (w : Ω → Real) (c : Ω → Nat)
    (X Y : Ω → Real) (x : Ω) :
    condExp xs w c (fun y => X y + Y y) x
      = condExp xs w c X x + condExp xs w c Y x := by
  unfold condExp
  rw [cellNum_add, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, right_distrib]

/-- `cellNum` 對 `X` 齊次。 -/
theorem cellNum_smul (xs : List Ω) (w : Ω → Real) (c : Ω → Nat)
    (a : Real) (X : Ω → Real) (k : Nat) :
    cellNum xs w c (fun x => a * X x) k = a * cellNum xs w c X k := by
  unfold cellNum
  rw [← listSum_map_const_mul]
  apply listSum_map_congr
  intro x _
  by_cases hc : c x = k
  · rw [ite_eq_left hc, ite_eq_left hc]; grind
  · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]

/-- **條件期望的線性性（常數倍）**。 -/
theorem condExp_smul (xs : List Ω) (w : Ω → Real) (c : Ω → Nat)
    (a : Real) (X : Ω → Real) (x : Ω) :
    condExp xs w c (fun y => a * X y) x = a * condExp xs w c X x := by
  unfold condExp
  rw [cellNum_smul, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

/-- 常數的條件期望是常數本身（格權重非零處）。 -/
theorem condExp_const {xs : List Ω} {w : Ω → Real} {c : Ω → Nat}
    (a : Real) {x : Ω} (hp : cellProb xs w c (c x) ≠ 0) :
    condExp xs w c (fun _ => a) x = a := by
  have hnum : cellNum xs w c (fun _ => a) (c x) = cellProb xs w c (c x) * a := by
    unfold cellNum cellProb
    rw [← listSum_map_mul_right']
    apply listSum_map_congr
    intro y _
    by_cases hc : c y = c x
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc, zero_mul]
  unfold condExp
  rw [hnum, div_eq_mul_inv]
  have h := mul_inv_cancel (cellProb xs w c (c x)) hp
  grind

/-- **提出已知因子**：`Y` 在每格上是常數（`Y y = h (c y)`）時，
    `E[Y·X|c] = Y · E[X|c]`。 -/
theorem condExp_pull_out {xs : List Ω} {w : Ω → Real} {c : Ω → Nat}
    {Y X : Ω → Real} {h : Nat → Real}
    (hY : ∀ y ∈ xs, Y y = h (c y)) (x : Ω) :
    condExp xs w c (fun y => Y y * X y) x = h (c x) * condExp xs w c X x := by
  have hnum : cellNum xs w c (fun y => Y y * X y) (c x)
      = h (c x) * cellNum xs w c X (c x) := by
    unfold cellNum
    rw [← listSum_map_const_mul]
    apply listSum_map_congr
    intro y hy
    by_cases hc : c y = c x
    · rw [ite_eq_left hc, ite_eq_left hc]
      show w y * (Y y * X y) = h (c x) * (w y * X y)
      rw [hY y hy, hc]; grind
    · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
  unfold condExp
  rw [hnum, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

/-! ## 條件機率 -/

/-- 事件的指標函數 `1_A`。 -/
noncomputable def indicator (A : Set Ω) (x : Ω) : Real := if x ∈ A then 1 else 0

/-- **條件機率** `P(A | c = c x)`：`x` 所在格中 `A` 的權重比例。 -/
noncomputable def condProb (xs : List Ω) (w : Ω → Real) (c : Ω → Nat)
    (A : Set Ω) (x : Ω) : Real :=
  cellNum xs w c (indicator A) (c x) / cellProb xs w c (c x)

/-- **指標函數的條件期望 = 條件機率**。 -/
theorem condExp_indicator (xs : List Ω) (w : Ω → Real) (c : Ω → Nat)
    (A : Set Ω) (x : Ω) :
    condExp xs w c (indicator A) x = condProb xs w c A x := rfl

/-- 條件機率的分子是「同格且屬於 `A`」的權重和。 -/
theorem condProb_eq (xs : List Ω) (w : Ω → Real) (c : Ω → Nat)
    (A : Set Ω) (x : Ω) :
    condProb xs w c A x
      = listSum (xs.map fun y => if c y = c x ∧ y ∈ A then w y else 0)
        / cellProb xs w c (c x) := by
  unfold condProb cellNum indicator
  congr 1
  apply listSum_map_congr
  intro y _
  by_cases hc : c y = c x
  · by_cases hA : y ∈ A
    · rw [ite_eq_left hc, ite_eq_left hA, ite_eq_left ⟨hc, hA⟩, mul_one]
    · rw [ite_eq_left hc, ite_eq_right hA, ite_eq_right (fun h => hA h.right), mul_zero]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.left)]

/-! ## 塔性質 -/

/-- **塔性質**：粗分割 `c` 由細分割 `d` 決定（`c y = φ (d y)`）時，
    `E[E[X|c]|d] = E[X|c]`（在細格權重非零處）。 -/
theorem tower {xs : List Ω} {w : Ω → Real} {c d : Ω → Nat} {φ : Nat → Nat}
    (hcd : ∀ y ∈ xs, c y = φ (d y)) (X : Ω → Real) {x : Ω}
    (hcx : c x = φ (d x)) (hp : cellProb xs w d (d x) ≠ 0) :
    condExp xs w d (condExp xs w c X) x = condExp xs w c X x := by
  have hY : ∀ y ∈ xs, condExp xs w c X y
      = (fun j => cellNum xs w c X (φ j) / cellProb xs w c (φ j)) (d y) := by
    intro y hy
    unfold condExp
    rw [hcd y hy]
  have h1 : condExp xs w d (condExp xs w c X) x
      = condExp xs w d (fun y => condExp xs w c X y * 1) x :=
    condExp_congr (fun y _ => by rw [mul_one]) x
  rw [h1, @condExp_pull_out Ω xs w d (condExp xs w c X) (fun _ => 1)
      (fun j => cellNum xs w c X (φ j) / cellProb xs w c (φ j)) hY x,
    condExp_const 1 hp, mul_one]
  unfold condExp
  rw [hcx]


/-- **分組求和（一般形式）**：`Σ_x G x · F (d x) = Σ_{j<m} F j · Σ_{d x = j} G x`。 -/
theorem listSum_mul_cell_const {xs : List Ω} {d : Ω → Nat} {m : Nat}
    (hd : ∀ x ∈ xs, d x < m) (G : Ω → Real) (F : Nat → Real) :
    listSum (xs.map fun x => G x * F (d x))
      = sumRange (fun j => F j
          * listSum (xs.map fun x => if d x = j then G x else 0)) m := by
  induction xs with
  | nil =>
    have : (fun j => F j * listSum (([] : List Ω).map fun x => if d x = j then G x else 0))
        = fun _ => 0 := funext fun j => by show F j * (0 : Real) = 0; rw [mul_zero]
    show listSum (([] : List Ω).map fun x => G x * F (d x)) = _
    rw [this, sumRange_zero]; rfl
  | cons a xs ih =>
    have hsplit : ∀ j, F j
          * listSum ((a :: xs).map fun x => if d x = j then G x else 0)
        = F j * (if d a = j then G a else 0)
          + F j * listSum (xs.map fun x => if d x = j then G x else 0) :=
      fun j => by
        show F j * ((if d a = j then G a else 0)
          + listSum (xs.map fun x => if d x = j then G x else 0)) = _
        rw [left_distrib]
    have hpoint : ∀ j, F j * (if d a = j then G a else 0)
        = if d a = j then G a * F (d a) else 0 := fun j => by
      by_cases h : d a = j
      · rw [ite_eq_left h, ite_eq_left h, ← h, mul_comm]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    rw [sumRange_congr (fun j _ => hsplit j), sumRange_add,
      sumRange_congr (fun j _ => hpoint j),
      sumRange_point (hd a (List.Mem.head xs)) (G a * F (d a)),
      ← ih (fun x hx => hd x (List.Mem.tail _ hx))]
    show G a * F (d a) + listSum (xs.map fun x => G x * F (d x))
      = G a * F (d a) + listSum (xs.map fun x => G x * F (d x))
    rfl

/-- **塔性質（粗化方向）**：粗分割 `c` 由細分割 `d` 決定時，
    `E[E[Y|d]|c] = E[Y|c]`（無條件成立）。 -/
theorem tower_coarse {xs : List Ω} {w : Ω → Real} {c d : Ω → Nat}
    {φ : Nat → Nat} {m : Nat}
    (hw : ∀ x ∈ xs, 0 ≤ w x) (hd : ∀ x ∈ xs, d x < m)
    (hcd : ∀ y ∈ xs, c y = φ (d y)) (Y : Ω → Real) (x : Ω) :
    condExp xs w c (condExp xs w d Y) x = condExp xs w c Y x := by
  have hnum : cellNum xs w c (condExp xs w d Y) (c x) = cellNum xs w c Y (c x) := by
    -- 左邊依細格分組
    have hL : cellNum xs w c (condExp xs w d Y) (c x)
        = sumRange (fun j => (if φ j = c x then cellNum xs w d Y j else 0)) m := by
      have hterm : ∀ y ∈ xs,
          (if c y = c x then w y * condExp xs w d Y y else 0)
            = (if c y = c x then w y else 0)
              * (fun j => cellNum xs w d Y j / cellProb xs w d j) (d y) := by
        intro y _
        by_cases hc : c y = c x
        · rw [ite_eq_left hc, ite_eq_left hc]; rfl
        · rw [ite_eq_right hc, ite_eq_right hc, zero_mul]
      unfold cellNum
      rw [listSum_map_congr hterm,
        listSum_mul_cell_const hd (fun y => if c y = c x then w y else 0)
          (fun j => cellNum xs w d Y j / cellProb xs w d j)]
      apply sumRange_congr
      intro j _
      have hS : listSum (xs.map fun y => if d y = j
            then (if c y = c x then w y else 0) else 0)
          = if φ j = c x then cellProb xs w d j else 0 := by
        by_cases hφ : φ j = c x
        · rw [ite_eq_left hφ]
          unfold cellProb
          apply listSum_map_congr
          intro y hy
          by_cases hdy : d y = j
          · rw [ite_eq_left hdy, ite_eq_left hdy,
              ite_eq_left (by rw [hcd y hy, hdy]; exact hφ)]
          · rw [ite_eq_right hdy, ite_eq_right hdy]
        · rw [ite_eq_right hφ]
          have hz : ∀ y ∈ xs, (if d y = j
              then (if c y = c x then w y else 0) else 0) = 0 := by
            intro y hy
            by_cases hdy : d y = j
            · rw [ite_eq_left hdy,
                ite_eq_right (by rw [hcd y hy, hdy]; exact hφ)]
            · rw [ite_eq_right hdy]
          rw [listSum_map_congr hz, listSum_map_zero]
      rw [hS]
      by_cases hφ : φ j = c x
      · rw [ite_eq_left hφ, ite_eq_left hφ]
        by_cases hp : cellProb xs w d j = 0
        · rw [hp, mul_zero]
          show (0 : Real) = cellNum xs w d Y j
          exact (cellNum_eq_zero_of_cellProb_eq_zero hw hp).symm
        · show cellNum xs w d Y j / cellProb xs w d j * cellProb xs w d j
            = cellNum xs w d Y j
          rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel _ hp, mul_one]
      · rw [ite_eq_right hφ, ite_eq_right hφ, mul_zero]
    -- 右邊依細格分組
    have hR : cellNum xs w c Y (c x)
        = sumRange (fun j => (if φ j = c x then cellNum xs w d Y j else 0)) m := by
      have hterm : ∀ y ∈ xs,
          (if c y = c x then w y * Y y else 0)
            = (w y * Y y) * (fun j => if φ j = c x then 1 else 0) (d y) := by
        intro y hy
        by_cases hc : c y = c x
        · rw [ite_eq_left hc]
          show w y * Y y = w y * Y y * (if φ (d y) = c x then 1 else 0)
          rw [ite_eq_left (show φ (d y) = c x by rw [← hcd y hy]; exact hc), mul_one]
        · rw [ite_eq_right hc]
          show (0 : Real) = w y * Y y * (if φ (d y) = c x then 1 else 0)
          rw [ite_eq_right (show ¬ φ (d y) = c x by
              rw [← hcd y hy]; exact hc), mul_zero]
      unfold cellNum
      rw [listSum_map_congr hterm,
        listSum_mul_cell_const hd (fun y => w y * Y y)
          (fun j => if φ j = c x then 1 else 0)]
      apply sumRange_congr
      intro j _
      by_cases hφ : φ j = c x
      · rw [ite_eq_left hφ, ite_eq_left hφ, one_mul]
      · rw [ite_eq_right hφ, ite_eq_right hφ, zero_mul]
    rw [hL, hR]
  show cellNum xs w c (condExp xs w d Y) (c x) / cellProb xs w c (c x)
    = cellNum xs w c Y (c x) / cellProb xs w c (c x)
  rw [hnum]

/-! ## 鞅 -/

/-- **鞅**（對分割濾過 `cₙ`，標籤界 `bnd n`）：
    `Xₙ` 對 `cₙ` 可測（適應），且 `E[Xₙ₊₁|cₙ] = Xₙ`（在權重非零的點上）。 -/
def IsMartingale (xs : List Ω) (w : Ω → Real) (c : Nat → Ω → Nat)
    (bnd : Nat → Nat) (X : Nat → Ω → Real) : Prop :=
  (∀ n x, x ∈ xs → c n x < bnd n)
    ∧ (∀ n, ∃ h : Nat → Real, ∀ x ∈ xs, X n x = h (c n x))
    ∧ (∀ n x, x ∈ xs → w x ≠ 0 → condExp xs w (c n) (X (n + 1)) x = X n x)

/-- 在支撐上逐點相等 ⇒ 期望相等。 -/
theorem wExpect_congr_support {xs : List Ω} {w : Ω → Real} {X Y : Ω → Real}
    (h : ∀ x ∈ xs, w x ≠ 0 → X x = Y x) :
    wExpect xs w X = wExpect xs w Y := by
  unfold wExpect
  apply listSum_map_congr
  intro x hx
  by_cases hw : w x = 0
  · rw [hw, zero_mul, zero_mul]
  · rw [h x hx hw]

/-- **鞅的期望恆定**：`E[Xₙ] = E[X₀]`。 -/
theorem martingale_expect_const {xs : List Ω} {w : Ω → Real}
    {c : Nat → Ω → Nat} {bnd : Nat → Nat} {X : Nat → Ω → Real}
    (hw : ∀ x ∈ xs, 0 ≤ w x) (hM : IsMartingale xs w c bnd X) :
    ∀ n, wExpect xs w (X n) = wExpect xs w (X 0)
  | 0 => rfl
  | n + 1 => by
    have hstep : wExpect xs w (X (n + 1)) = wExpect xs w (X n) := by
      rw [← expect_condExp hw (fun x hx => hM.left n x hx) (X (n + 1))]
      exact wExpect_congr_support (fun x hx hwx => hM.right.right n x hx hwx)
    rw [hstep, martingale_expect_const hw hM n]

/-- **鞅增量的期望為零**：`E[Xₙ₊₁ − Xₙ] = 0`。 -/
theorem martingale_increment_expect {xs : List Ω} {w : Ω → Real}
    {c : Nat → Ω → Nat} {bnd : Nat → Nat} {X : Nat → Ω → Real}
    (hw : ∀ x ∈ xs, 0 ≤ w x) (hM : IsMartingale xs w c bnd X) (n : Nat) :
    wExpect xs w (fun x => X (n + 1) x - X n x) = 0 := by
  have hsub : wExpect xs w (fun x => X (n + 1) x - X n x)
      = wExpect xs w (X (n + 1)) - wExpect xs w (X n) := by
    unfold wExpect
    have hterm : ∀ x ∈ xs, w x * (X (n + 1) x - X n x)
        = w x * X (n + 1) x + -(w x * X n x) := fun x _ => by grind
    rw [listSum_map_congr hterm, listSum_map_add]
    have hneg : listSum (xs.map fun x => -(w x * X n x))
        = -listSum (xs.map fun x => w x * X n x) :=
      listSum_map_neg (fun x => w x * X n x)
    rw [hneg]; grind
  rw [hsub, martingale_expect_const hw hM (n + 1),
    martingale_expect_const hw hM n]
  grind

/-- 支撐點所在格的權重為正。 -/
theorem cellProb_pos_of_mem {xs : List Ω} {w : Ω → Real} {c : Ω → Nat}
    (hw : ∀ x ∈ xs, 0 ≤ w x) {x : Ω} (hx : x ∈ xs) (hwx : 0 < w x) :
    0 < cellProb xs w c (c x) := by
  unfold cellProb
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    show 0 < (if c a = c x then w a else 0)
      + listSum (xs.map fun y => if c y = c x then w y else 0)
    have hnn : 0 ≤ listSum (xs.map fun y => if c y = c x then w y else 0) :=
      listSum_nonneg (fun y hy => by
        cases List.mem_map.mp hy with
        | intro z hz =>
          rw [← hz.right]
          by_cases hc : c z = c x
          · rw [ite_eq_left hc]; exact hw z (List.Mem.tail _ hz.left)
          · rw [ite_eq_right hc]; exact le_refl 0)
    cases hx with
    | head =>
      rw [ite_eq_left rfl]
      exact lt_of_lt_of_le hwx (le_add_of_nonneg_right hnn)
    | tail _ hx' =>
      have hhead : 0 ≤ (if c a = c x then w a else 0) := by
        by_cases hc : c a = c x
        · rw [ite_eq_left hc]; exact hw a (List.Mem.head xs)
        · rw [ite_eq_right hc]; exact le_refl 0
      exact lt_of_lt_of_le
        (ih (fun y hy => hw y (List.Mem.tail _ hy)) hx')
        (le_add_of_nonneg_left hhead)

/-- **Doob 鞅**：巢狀分割 `cₙ = φₙ ∘ cₙ₊₁`（粗化）時，
    `Xₙ = E[Y|cₙ]` 是鞅。 -/
theorem doob_martingale {xs : List Ω} {w : Ω → Real}
    {c : Nat → Ω → Nat} {bnd : Nat → Nat} {φ : Nat → Nat → Nat}
    (hw : ∀ x ∈ xs, 0 ≤ w x)
    (hbnd : ∀ n x, x ∈ xs → c n x < bnd n)
    (hnest : ∀ n y, y ∈ xs → c n y = φ n (c (n + 1) y))
    (Y : Ω → Real) :
    IsMartingale xs w c bnd (fun n => condExp xs w (c n) Y) := by
  refine ⟨hbnd, fun n => ⟨fun k => cellNum xs w (c n) Y k / cellProb xs w (c n) k,
    fun x _ => rfl⟩, ?_⟩
  intro n x _ _
  show condExp xs w (c n) (condExp xs w (c (n + 1)) Y) x
    = condExp xs w (c n) Y x
  exact tower_coarse hw (fun y hy => hbnd (n + 1) y hy) (hnest n) Y x

end Minilib
