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

set_option autoImplicit false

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

/-! ## 自然數嵌入 -/

/-- 自然數嵌入實數（遞迴定義，零新公理）。 -/
noncomputable def natCast : Nat → Real
  | 0 => 0
  | n + 1 => natCast n + 1

/-- `2` 到 `9` 的字面值（`0`、`1` 由 `Zero`/`One` 實例提供）。 -/
noncomputable instance : OfNat Real 2 := ⟨natCast 2⟩

noncomputable instance : OfNat Real 3 := ⟨natCast 3⟩

noncomputable instance : OfNat Real 4 := ⟨natCast 4⟩

noncomputable instance : OfNat Real 5 := ⟨natCast 5⟩

noncomputable instance : OfNat Real 6 := ⟨natCast 6⟩

noncomputable instance : OfNat Real 7 := ⟨natCast 7⟩

noncomputable instance : OfNat Real 8 := ⟨natCast 8⟩

noncomputable instance : OfNat Real 9 := ⟨natCast 9⟩

/-- Dedekind 完備性：非空且有上界的實數子集必有最小上界。 -/
axiom completeness (s : Set Real) :
    (∃ x, x ∈ s) → (∃ b, ∀ x ∈ s, x ≤ b) →
    ∃ L, (∀ x ∈ s, x ≤ L) ∧ (∀ b, (∀ x ∈ s, x ≤ b) → L ≤ b)

namespace LinearOrderedField

open Ring CommRing Field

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

/-- 非負數相乘非負。 -/
theorem mul_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have h := mul_le_mul_right ha hb
  rwa [zero_mul] at h

/-- 正數相乘為正。 -/
theorem mul_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg ha.left hb.left, ?_⟩
  intro heq
  cases mul_eq_zero a b heq.symm with
  | inl h0 => exact ha.right (by rw [h0])
  | inr h0 => exact hb.right (by rw [h0])

/-- 非負數相加非負。 -/
theorem add_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h1 : a + 0 ≤ a + b := add_le_add_left hb a
  rw [add_zero] at h1
  exact le_trans _ _ _ ha h1

/-- 右加非負數不改變大小。 -/
theorem le_add_of_nonneg_right {a b : F} (h : 0 ≤ b) : a ≤ a + b := by
  have h1 := add_le_add_left h a
  rwa [add_zero] at h1

/-- 左加非負數不改變大小。 -/
theorem le_add_of_nonneg_left {a b : F} (h : 0 ≤ a) : b ≤ a + b := by
  have h1 := add_le_add_right h b
  rwa [zero_add] at h1

/-- 雙邊保序加法。 -/
theorem add_le_add {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h : a + c ≤ b + c := add_le_add_right h1 c
  exact le_trans _ _ _ h (add_le_add_left h2 b)

/-- 非負數和為零則兩數皆為零。 -/
theorem add_eq_zero_of_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a + b = 0) : a = 0 ∧ b = 0 := by
  have h1 : a ≤ a + b := le_add_of_nonneg_right hb
  rw [h] at h1
  refine ⟨le_antisymm _ _ h1 ha, ?_⟩
  have h2 : b ≤ a + b := le_add_of_nonneg_left ha
  rw [h] at h2
  exact le_antisymm _ _ h2 hb

/-- 減去非負數不超過原數。 -/
theorem sub_le_self {a b : F} (h : 0 ≤ b) : a - b ≤ a := by
  have h1 : a - b ≤ (a - b) + b := le_add_of_nonneg_right h
  have h2 : (a - b) + b = a := Ring.sub_add_cancel a b
  rw [h2] at h1
  exact h1

/-- 被減數不小於減數，則差非負。 -/
theorem sub_nonneg {a b : F} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := add_le_add_right h (-b)
  rw [Ring.add_right_neg] at h1
  exact h1

/-- 嚴格小於與 ≤ 的傳遞。 -/
theorem lt_of_lt_of_le {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c := by
  refine ⟨le_trans _ _ _ hab.left hbc, ?_⟩
  intro heq
  rw [← heq] at hbc
  exact hab.right (le_antisymm _ _ hab.left hbc)

/-- 正數的倒數為正。 -/
theorem inv_pos {a : F} (h : 0 < a) : 0 < inv a := by
  have hne : inv a ≠ 0 := inv_ne_zero a h.right.symm
  refine ⟨?_, Ne.symm hne⟩
  cases le_total 0 (inv a) with
  | inl hle => exact hle
  | inr hle =>
    exfalso
    have h1 : inv a * a ≤ 0 * a := mul_le_mul_right hle h.left
    rw [zero_mul, inv_mul_cancel a h.right.symm] at h1
    exact absurd (le_antisymm _ _ h1 zero_le_one).symm zero_ne_one

/-- 倒數反序。 -/
theorem inv_le_inv {a b : F} (ha : 0 < a) (h : a ≤ b) : inv b ≤ inv a := by
  have hb : 0 < b := lt_of_lt_of_le ha h
  have h1 : a * inv b ≤ b * inv b := mul_le_mul_right h (le_of_lt (inv_pos hb))
  rw [mul_inv_cancel b (Ne.symm hb.right)] at h1
  have h2 : a * inv b * inv a ≤ 1 * inv a :=
    mul_le_mul_right h1 (le_of_lt (inv_pos ha))
  rw [Ring.one_mul, Ring.mul_assoc, CommRing.mul_comm (inv b) (inv a),
    ← Ring.mul_assoc, mul_inv_cancel a (Ne.symm ha.right), Ring.one_mul] at h2
  exact h2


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

/-! ## 嵌入的基本性質 -/

section NatCast

open LinearOrderedField Ring

/-- 嵌入非負。 -/
theorem natCast_nonneg (n : Nat) : 0 ≤ natCast n := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    have h1 : 0 + 1 ≤ natCast n + 1 := add_le_add_right ih 1
    rw [zero_add] at h1
    rw [show natCast (n + 1) = natCast n + 1 from rfl]
    exact le_trans _ _ _ zero_le_one h1

/-- 嵌入正實數。 -/
theorem natCast_pos (n : Nat) (h : 0 < n) : 0 < natCast n := by
  cases n with
  | zero => exact absurd h (by decide)
  | succ n =>
    have h1 : 0 + 1 ≤ natCast n + 1 := add_le_add_right (natCast_nonneg n) 1
    rw [zero_add] at h1
    have h2 : natCast (n + 1) = natCast n + 1 := rfl
    refine ⟨?_, ?_⟩
    · rw [h2]
      exact le_trans _ _ _ zero_le_one h1
    · intro heq
      rw [← h2, ← heq] at h1
      exact absurd (le_antisymm _ _ h1 zero_le_one).symm zero_ne_one

/-- 嵌入與加法相容。 -/
theorem natCast_add (m n : Nat) : natCast (m + n) = natCast m + natCast n := by
  induction n with
  | zero => show natCast m = natCast m + 0; rw [add_zero]
  | succ n ih =>
    have he : m + (n + 1) = m + n + 1 := by omega
    rw [he, show natCast (m + n + 1) = natCast (m + n) + 1 from rfl, ih, add_assoc]
    rfl

/-- 嵌入與乘法相容。 -/
theorem natCast_mul (m n : Nat) : natCast (m * n) = natCast m * natCast n := by
  induction n with
  | zero =>
    rw [Nat.mul_zero]
    show (0 : Real) = natCast m * (0 : Real)
    exact (Ring.mul_zero _).symm
  | succ n ih =>
    have he : m * (n + 1) = m * n + m := Nat.mul_succ m n
    rw [he, natCast_add, ih, show natCast (n + 1) = natCast n + 1 from rfl,
      Ring.left_distrib, Ring.mul_one]

/-- 嵌入保持 ≤。 -/
theorem natCast_le_natCast {m n : Nat} (h : m ≤ n) : natCast m ≤ natCast n := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.le_zero.mp h
    rw [hm]
    exact le_refl 0
  | succ n ih =>
    cases Nat.eq_or_lt_of_le h with
    | inl heq =>
      rw [heq]
      exact le_refl _
    | inr hlt =>
      rw [show natCast (n + 1) = natCast n + 1 from rfl]
      exact le_trans _ _ _ (ih (Nat.lt_succ_iff.mp hlt))
        (le_add_of_nonneg_right zero_le_one)

/-- 嵌入保持 <。 -/
theorem natCast_lt_natCast {m n : Nat} (h : m < n) : natCast m < natCast n := by
  have h2 : natCast (m + 1) ≤ natCast n :=
    natCast_le_natCast (Nat.succ_le_of_lt h)
  rw [show natCast (m + 1) = natCast m + 1 from rfl] at h2
  refine ⟨natCast_le_natCast (Nat.le_of_lt h), ?_⟩
  intro heq
  rw [← heq] at h2
  have h3 : natCast m ≤ natCast m + 1 := le_add_of_nonneg_right zero_le_one
  have h4 : natCast m + 1 = natCast m := le_antisymm _ _ h2 h3
  have h5 : natCast m + 1 = natCast m + 0 := by rw [h4, add_zero]
  exact zero_ne_one (add_left_cancel _ _ _ h5).symm

/-- 嵌入單射。 -/
theorem natCast_inj {m n : Nat} (h : natCast m = natCast n) : m = n := by
  cases Nat.lt_or_ge m n with
  | inl hlt => exact absurd h (natCast_lt_natCast hlt).right
  | inr hge =>
    cases Nat.lt_or_ge n m with
    | inl hlt => exact absurd h.symm (natCast_lt_natCast hlt).right
    | inr hle => exact Nat.le_antisymm hle hge

end NatCast


end Minilib
