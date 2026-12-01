/-
# Minilib.Complex

複數 `Complex := Real × Real`（以結構 `⟨re, im⟩` 表示），**本層零公理**。

- 證明 `Complex` 是**域**（`instance : Field Complex`），因此 `Algebra`
  層所有環／域定理自動適用於複數。
- 共軛 `conj`、模平方 `normSq`（避開開方，同 `Geometry` 的 `distSq`）。
- 招牌結果：`I * I = -1`、`z * conj z = normSq z`、`normSq` 乘法性、
  `conj` 是域自同構（保加、保乘、對合）。

參考 Mathlib `Mathlib/Data/Complex/Basic.lean`，大幅簡化：
不做拓撲、不做 `abs`（需開方）、不做 `ℂ` 上的序。
-/

import Minilib.Calculus

set_option autoImplicit false

namespace Minilib

/-- 複數：實部與虛部。 -/
structure Complex where
  re : Real
  im : Real

namespace Complex

open Ring CommRing Field LinearOrderedField

/-- 外延性：實部虛部皆等則相等。 -/
theorem ext {z w : Complex} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w
  cases h1; cases h2
  rfl

/-! ## 運算 -/

noncomputable instance : Zero Complex := ⟨⟨0, 0⟩⟩
noncomputable instance : One Complex := ⟨⟨1, 0⟩⟩
noncomputable instance : Add Complex := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
noncomputable instance : Neg Complex := ⟨fun z => ⟨-z.re, -z.im⟩⟩
noncomputable instance : Mul Complex :=
  ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩

@[simp] theorem zero_re : (0 : Complex).re = 0 := rfl
@[simp] theorem zero_im : (0 : Complex).im = 0 := rfl
@[simp] theorem one_re : (1 : Complex).re = 1 := rfl
@[simp] theorem one_im : (1 : Complex).im = 0 := rfl
@[simp] theorem add_re (z w : Complex) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : Complex) : (z + w).im = z.im + w.im := rfl
@[simp] theorem neg_re (z : Complex) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : Complex) : (-z).im = -z.im := rfl
@[simp] theorem mul_re (z w : Complex) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : Complex) : (z * w).im = z.re * w.im + z.im * w.re := rfl

/-- 模平方 `|z|² = re² + im²`。 -/
noncomputable def normSq (z : Complex) : Real := z.re * z.re + z.im * z.im

/-- 倒數：`z⁻¹ = conj z / |z|²`（`z = 0` 時給出 `0`）。 -/
noncomputable def inv (z : Complex) : Complex :=
  ⟨z.re * Field.inv (normSq z), -z.im * Field.inv (normSq z)⟩

theorem normSq_nonneg (z : Complex) : 0 ≤ normSq z :=
  add_nonneg (sq_nonneg z.re) (sq_nonneg z.im)

/-- `|z|² = 0 ↔ z = 0`。 -/
theorem normSq_eq_zero {z : Complex} (h : normSq z = 0) : z = 0 := by
  have h2 := add_eq_zero_of_nonneg (sq_nonneg z.re) (sq_nonneg z.im) h
  exact ext (Field.sq_eq_zero h2.left) (Field.sq_eq_zero h2.right)

theorem normSq_ne_zero {z : Complex} (hz : z ≠ 0) : normSq z ≠ 0 :=
  fun h => hz (normSq_eq_zero h)

/-! ## 域結構 -/

/-- **複數是域**：環公理逐分量化為實數恆等式，以 `ring_ac` 正規化。 -/
noncomputable instance : Field Complex where
  add_assoc a b c := ext (by simp only [add_re]; ring_ac) (by simp only [add_im]; ring_ac)
  add_comm a b := ext (by simp only [add_re]; ring_ac) (by simp only [add_im]; ring_ac)
  add_zero a := ext (add_zero a.re) (add_zero a.im)
  add_left_neg a := ext (add_left_neg a.re) (add_left_neg a.im)
  mul_assoc a b c := ext (by simp only [mul_re, mul_im]; ring_ac)
    (by simp only [mul_re, mul_im]; ring_ac)
  one_mul a := ext (by simp only [mul_re, one_re, one_im]; ring_ac)
    (by simp only [mul_im, one_re, one_im]; ring_ac)
  mul_one a := ext (by simp only [mul_re, one_re, one_im]; ring_ac)
    (by simp only [mul_im, one_re, one_im]; ring_ac)
  left_distrib a b c := ext (by simp only [mul_re, add_re, add_im]; ring_ac)
    (by simp only [mul_im, add_re, add_im]; ring_ac)
  right_distrib a b c := ext (by simp only [mul_re, add_re, add_im]; ring_ac)
    (by simp only [mul_im, add_re, add_im]; ring_ac)
  zero_ne_one h := zero_ne_one (congrArg Complex.re h)
  mul_comm a b := ext (by simp only [mul_re]; ring_ac) (by simp only [mul_im]; ring_ac)
  inv := inv
  mul_inv_cancel z hz := by
    have hn := Field.mul_inv_cancel (normSq z) (normSq_ne_zero hz)
    apply ext
    · show z.re * (z.re * Field.inv (normSq z)) - z.im * (-z.im * Field.inv (normSq z)) = 1
      rw [← hn]; simp only [normSq]; ring_ac
    · show z.re * (-z.im * Field.inv (normSq z)) + z.im * (z.re * Field.inv (normSq z)) = 0
      have h : z.re * (-z.im * Field.inv (normSq z)) + z.im * (z.re * Field.inv (normSq z))
          = -(z.re * z.im * Field.inv (normSq z)) + z.re * z.im * Field.inv (normSq z) := by
        ring_ac
      rw [h, add_left_neg]

@[simp] theorem inv_re (z : Complex) : (Field.inv z).re = z.re * Field.inv (normSq z) := rfl
@[simp] theorem inv_im (z : Complex) : (Field.inv z).im = -z.im * Field.inv (normSq z) := rfl

/-! ## 實數嵌入與虛數單位 -/

/-- 實數嵌入 `r ↦ r + 0i`。 -/
noncomputable def ofReal (r : Real) : Complex := ⟨r, 0⟩

/-- 虛數單位 `i`。 -/
noncomputable def I : Complex := ⟨0, 1⟩

@[simp] theorem ofReal_re (r : Real) : (ofReal r).re = r := rfl
@[simp] theorem ofReal_im (r : Real) : (ofReal r).im = 0 := rfl
@[simp] theorem I_re : I.re = 0 := rfl
@[simp] theorem I_im : I.im = 1 := rfl

theorem ofReal_zero : ofReal 0 = 0 := rfl
theorem ofReal_one : ofReal 1 = 1 := rfl

theorem ofReal_inj {r s : Real} (h : ofReal r = ofReal s) : r = s :=
  congrArg Complex.re h

theorem ofReal_add (r s : Real) : ofReal (r + s) = ofReal r + ofReal s :=
  ext rfl (by simp)

theorem ofReal_neg (r : Real) : ofReal (-r) = -ofReal r :=
  ext rfl (by simp only [ofReal_im, neg_im, neg_zero])

theorem ofReal_mul (r s : Real) : ofReal (r * s) = ofReal r * ofReal s :=
  ext (by simp only [ofReal_re, mul_re, ofReal_im]; ring_ac)
    (by simp only [ofReal_im, mul_im, ofReal_re]; ring_ac)

/-- **`i² = −1`**。 -/
theorem I_mul_I : I * I = -1 :=
  ext (by simp only [mul_re, I_re, I_im, neg_re, one_re]; ring_ac)
    (by simp only [mul_im, I_re, I_im, neg_im, one_im]; ring_ac)

theorem I_ne_zero : I ≠ 0 := fun h => zero_ne_one (congrArg Complex.im h).symm

/-- 標準形：`z = re + im · i`。 -/
theorem re_add_im (z : Complex) : z = ofReal z.re + ofReal z.im * I :=
  ext (by simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]; ring_ac)
    (by simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im]; ring_ac)

/-! ## 共軛 -/

/-- 共軛 `conj (a + bi) = a − bi`。 -/
noncomputable def conj (z : Complex) : Complex := ⟨z.re, -z.im⟩

@[simp] theorem conj_re (z : Complex) : (conj z).re = z.re := rfl
@[simp] theorem conj_im (z : Complex) : (conj z).im = -z.im := rfl

/-- 共軛是對合：`conj (conj z) = z`。 -/
theorem conj_conj (z : Complex) : conj (conj z) = z :=
  ext rfl (neg_neg z.im)

theorem conj_add (z w : Complex) : conj (z + w) = conj z + conj w :=
  ext rfl (by simp only [conj_im, add_im]; ring_ac)

theorem conj_neg (z : Complex) : conj (-z) = -conj z := ext rfl rfl

/-- 共軛保乘法。 -/
theorem conj_mul (z w : Complex) : conj (z * w) = conj z * conj w :=
  ext (by simp only [conj_re, mul_re, conj_im]; ring_ac)
    (by simp only [conj_im, mul_im, conj_re]; ring_ac)

theorem conj_ofReal (r : Real) : conj (ofReal r) = ofReal r :=
  ext rfl (by simp only [conj_im, ofReal_im, neg_zero])

theorem conj_I : conj I = -I := ext (by simp only [conj_re, I_re, neg_re, neg_zero]) rfl

/-- 共軛不動 ⇔ 是實數。 -/
theorem conj_eq_self {z : Complex} (h : conj z = z) : z = ofReal z.re := by
  have him : -z.im = z.im := congrArg Complex.im h
  have h2 : z.im + z.im = 0 := by
    have h3 := congrArg (· + z.im) him
    simp only [add_left_neg] at h3
    exact h3.symm
  exact ext rfl (eq_zero_of_add_self h2)

/-! ## 模平方 -/

/-- **`z · conj z = |z|²`**。 -/
theorem mul_conj (z : Complex) : z * conj z = ofReal (normSq z) := by
  apply ext
  · simp only [mul_re, conj_re, conj_im, ofReal_re, normSq]; ring_ac
  · show z.re * -z.im + z.im * z.re = 0
    rw [mul_neg, mul_comm z.im, add_left_neg]

theorem normSq_conj (z : Complex) : normSq (conj z) = normSq z := by
  simp only [normSq, conj_re, conj_im]; ring_ac

theorem normSq_ofReal (r : Real) : normSq (ofReal r) = r * r := by
  simp only [normSq, ofReal_re, ofReal_im]; ring_ac

theorem normSq_I : normSq I = 1 := by
  simp only [normSq, I_re, I_im]; ring_ac

/-- **模平方乘法性**：`|zw|² = |z|²|w|²`（Brahmagupta–Fibonacci 恆等式）。 -/
theorem normSq_mul (z w : Complex) : normSq (z * w) = normSq z * normSq w := by
  have h : normSq (z * w) = normSq z * normSq w
      + ((z.re * z.im * w.re * w.im + -(z.re * z.im * w.re * w.im))
        + (z.re * z.im * w.re * w.im + -(z.re * z.im * w.re * w.im))) := by
    simp only [normSq, mul_re, mul_im]; ring_ac
  rw [h, add_right_neg, add_zero, add_zero]

/-- 非零複數的模平方為正。 -/
theorem normSq_pos {z : Complex} (hz : z ≠ 0) : 0 < normSq z :=
  ⟨normSq_nonneg z, fun h => normSq_ne_zero hz h.symm⟩

end Complex

end Minilib
