/-
# Minilib.Calculus

實數**直接公理化**，不從有理數構造。

## 公理清單（本層三條）
- `Real`：實數型別。
- `instLinearOrderedFieldReal`：實數是線性有序域（序公理見類別欄位）。
- `completeness`：Dedekind 完備性（非空有上界集合有最小上界）。

其餘（`lt`、序引理、平方非負等）皆為定理。
-/

import Minilib.Algebra
import Minilib.Set

namespace Minilib

/-- 實數型別（公理化）。 -/
axiom Real : Type

/-- 線性有序域：域加上線性序與兩條相容性公理。 -/
class LinearOrderedField (F : Type) extends Field F, LE F where
  le_refl : ∀ a : F, a ≤ a
  le_trans : ∀ a b c : F, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : F, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : F, a ≤ b ∨ b ≤ a
  add_le_add_left : ∀ {a b : F}, a ≤ b → ∀ c : F, c + a ≤ c + b
  mul_le_mul_left : ∀ {a b : F}, a ≤ b → ∀ c : F, 0 ≤ c → c * a ≤ c * b
  zero_le_one : (0 : F) ≤ 1

/-- 實數的有序域結構（公理）。 -/
axiom instLinearOrderedFieldReal : LinearOrderedField Real

attribute [instance] instLinearOrderedFieldReal

/-- Dedekind 完備性：非空且有上界的實數子集必有最小上界。 -/
axiom completeness (s : Set Real) :
    (∃ x, x ∈ s) → (∃ b, ∀ x ∈ s, x ≤ b) →
    ∃ L, (∀ x ∈ s, x ≤ L) ∧ (∀ b, (∀ x ∈ s, x ≤ b) → L ≤ b)

namespace LinearOrderedField

open Ring CommRing

variable {F : Type} [LinearOrderedField F]

/-- 嚴格序。 -/
instance : LT F := ⟨fun a b => a ≤ b ∧ a ≠ b⟩

theorem le_of_lt {a b : F} (h : a < b) : a ≤ b := h.left

theorem lt_irrefl (a : F) : ¬ a < a := fun h => h.right rfl

/-- `0 < 1`。 -/
theorem zero_lt_one : (0 : F) < 1 :=
  ⟨zero_le_one, zero_ne_one⟩

/-- 左加法保序的右版本。 -/
theorem add_le_add_right {a b : F} (h : a ≤ b) (c : F) : a + c ≤ b + c := by
  have h1 := add_le_add_left h c
  rw [add_comm a c, add_comm b c]
  exact h1

/-- 非正數的相反數非負。 -/
theorem neg_nonneg {a : F} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := add_le_add_left h (-a)
  rw [add_left_neg, add_zero] at h1
  exact h1

/-- 右乘法保序（由左乘法保序與交換律）。 -/
theorem mul_le_mul_right {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_left h c hc

/-- 平方非負。 -/
theorem sq_nonneg (a : F) : 0 ≤ a * a := by
  cases le_total 0 a with
  | inl h =>
    have h1 := mul_le_mul_left h a h
    rw [mul_zero] at h1
    exact h1
  | inr h =>
    have hn : 0 ≤ -a := neg_nonneg h
    have heq : a * a = -a * -a := by rw [neg_mul, mul_neg, neg_neg]
    have h2 := mul_le_mul_left hn (-a) hn
    rw [mul_zero, ← heq] at h2
    exact h2

end LinearOrderedField

end Minilib
