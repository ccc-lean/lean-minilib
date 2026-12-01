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

theorem lt_of_le_of_lt {a b c : F} (hab : a ≤ b) (hbc : b < c) : a < c := by
  refine ⟨le_trans _ _ _ hab hbc.left, ?_⟩
  intro heq
  rw [heq] at hab
  exact hbc.right (le_antisymm _ _ hbc.left hab)

theorem add_lt_add_right {a b : F} (h : a < b) (c : F) : a + c < b + c :=
  ⟨add_le_add_right h.left c, fun h' => h.right (add_right_cancel _ _ _ h')⟩

/-- 右乘消去（非零乘數）。 -/
theorem mul_right_cancel {a b c : F} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 : a * c * inv c = b * c * inv c := by rw [h]
  rw [mul_assoc, mul_assoc, mul_inv_cancel c hc, mul_one, mul_one] at h1
  exact h1


/-- 右乘保持嚴格序（正乘數）。 -/
theorem mul_lt_mul_right {a b c : F} (h : a < b) (hc : 0 < c) : a * c < b * c :=
  ⟨mul_le_mul_right h.left (le_of_lt hc),
    fun h' => h.right (mul_right_cancel (Ne.symm hc.right) h')⟩

/-- 被減數較大則差為正。 -/
theorem sub_pos {a b : F} (h : b < a) : 0 < a - b := by
  refine ⟨sub_nonneg h.left, ?_⟩
  intro heq
  exact h.right (sub_eq_zero heq.symm).symm

theorem lt_add_one (a : F) : a < a + 1 := by
  refine ⟨le_add_of_nonneg_right zero_le_one, ?_⟩
  intro heq
  have h : (0 : F) + a = 1 + a := by
    rw [add_comm (1 : F) a, zero_add]
    exact heq
  exact zero_ne_one (add_right_cancel _ _ _ h)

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


/-- 兩倍為零則為零（有序域版）。 -/
theorem eq_zero_of_add_self {a : F} (h : a + a = 0) : a = 0 := by
  have ha : a = -a :=
    calc a = a + 0 := (add_zero a).symm
      _ = a + (a + -a) := by rw [add_right_neg]
      _ = (a + a) + -a := (add_assoc a a (-a)).symm
      _ = 0 + -a := by rw [h]
      _ = -a := zero_add _
  have h0 : 0 ≤ a := by
    cases le_total 0 a with
    | inl hle => exact hle
    | inr hge => rw [ha]; exact neg_nonneg hge
  have h2 : a ≤ 0 := by
    have h3 : 0 + a ≤ a + a := add_le_add_right h0 a
    rwa [zero_add, h] at h3
  exact le_antisymm _ _ h2 h0

/-- The sum of two halves equals one（有序域專屬：特徵不為 2）。 -/
theorem inv_half_add_half :
    inv ((1 + 1 : F)) + inv ((1 + 1 : F)) = (1 : F) := by
  have hpos : (0 : F) < (1 + 1 : F) :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left zero_le_one)
  have hne : (1 + 1 : F) ≠ 0 := Ne.symm hpos.right
  have hc : inv ((1 + 1 : F)) * (1 + 1 : F)
      = inv (1 + 1 : F) + inv (1 + 1 : F) := by
    rw [left_distrib, mul_one]
  rw [← hc, mul_comm, mul_inv_cancel (1 + 1 : F) hne]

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

/-- `natCast 1 = 1`。 -/
theorem natCast_one : natCast 1 = 1 := by
  show natCast 0 + 1 = 1
  rw [show natCast 0 = (0 : Real) from rfl, zero_add]

open LinearOrderedField Field in
/-- 兩半之和為一（`natCast` 形式，供幾何中點使用）。 -/
theorem inv_natCast_pair : inv (natCast 2) + inv (natCast 2) = 1 := by
  have h2 : natCast 2 = 1 + 1 := by
    show natCast (1 + 1) = One.one + One.one
    rw [natCast_add, natCast_one]
    rfl
  rw [h2]
  exact inv_half_add_half

end NatCast


section Archimedean

open LinearOrderedField Ring

/-- **Archimedean 性質**：每個實數嚴格小於某個自然數的嵌入
    （完備性公理的第一次兌現）。 -/
theorem archimedean (x : Real) : ∃ n : Nat, x < natCast n := by
  cases le_total x 0 with
  | inl h => exact ⟨1, lt_of_le_of_lt h (natCast_pos 1 (by decide))⟩
  | inr h =>
    have h0 : 0 ≤ x := h
    cases completeness (fun y => ∃ n : Nat, y = natCast n ∧ y ≤ x)
      (⟨natCast 0, ⟨0, rfl, (h0 : natCast 0 ≤ x)⟩⟩ :
        ∃ y, ∃ n : Nat, y = natCast n ∧ y ≤ x)
      (⟨x, fun y hy => by
        have hy2 : ∃ n : Nat, y = natCast n ∧ y ≤ x := hy
        cases hy2 with
        | intro n hn => exact hn.right⟩ :
        ∃ b, ∀ y, y ∈ (fun y => ∃ n : Nat, y = natCast n ∧ y ≤ x) → y ≤ b) with
    | intro L hL =>
      have hLx : L ≤ x := by
        refine hL.right x ?_
        intro y hy
        have hy2 : ∃ n : Nat, y = natCast n ∧ y ≤ x := hy
        cases hy2 with
        | intro n hn => exact hn.right
      have h1 : L - 1 ≤ L := by
        have h2 : L - 1 ≤ (L - 1) + 1 := le_add_of_nonneg_right zero_le_one
        rwa [Ring.sub_add_cancel] at h2
      have hLt : L - 1 < L := by
        refine ⟨h1, ?_⟩
        intro heq
        have hL' : L = L + 1 :=
          calc L = (L - 1) + 1 := (Ring.sub_add_cancel L 1).symm
            _ = L + 1 := by rw [heq]
        have h4 : L + 0 = L + 1 := by rw [← hL', Ring.add_zero]
        rw [add_comm L 0, add_comm L 1] at h4
        exact zero_ne_one (add_right_cancel _ _ _ h4)
      have hnotub : ¬ ∀ y ∈ (fun y => ∃ n : Nat, y = natCast n ∧ y ≤ x), y ≤ L - 1 :=
        fun hub => hLt.right (le_antisymm _ _ (hL.right (L - 1) hub) h1).symm
      have hex := not_forall.mp hnotub
      cases hex with
      | intro y hy =>
        have hyS : ∃ n : Nat, y = natCast n ∧ y ≤ x := (not_imp.mp hy).left
        have hny : ¬ (y ≤ L - 1) := (not_imp.mp hy).right
        have hlt : L - 1 < y := by
          refine ⟨?_, ?_⟩
          · cases le_total (L - 1) y with
            | inl hle => exact hle
            | inr hge => exact absurd hge hny
          · intro heq
            exact hny (by rw [← heq]; exact le_refl _)
        cases hyS with
        | intro n hn =>
          have hup : L < natCast (n + 1) := by
            have h4 := add_lt_add_right hlt 1
            rw [Ring.sub_add_cancel, hn.left] at h4
            show L < natCast n + 1
            exact h4
          cases le_total (natCast (n + 1)) x with
          | inl hle =>
            have hmem : (natCast (n + 1) ∈
                (fun y => ∃ m : Nat, y = natCast m ∧ y ≤ x)) :=
              ⟨n + 1, rfl, hle⟩
            exact absurd (le_antisymm _ _ (hL.left _ hmem) hup.left)
              (Ne.symm hup.right)
          | inr hge =>
            cases em (x = natCast (n + 1)) with
            | inl heq' =>
              refine ⟨n + 2, ?_⟩
              have hx : x + 1 = natCast (n + 2) := by
                show x + 1 = natCast (n + 1) + 1
                rw [heq']
              rw [← hx]
              exact lt_add_one x
            | inr hne' => exact ⟨n + 1, ⟨hge, hne'⟩⟩

end Archimedean

/-! ## 上確界的刻劃 -/

section SupLemma

open LinearOrderedField Ring

variable {F : Type} [LinearOrderedField F]

/-- 減去正數嚴格變小。 -/
theorem sub_lt_self {a ε : F} (hε : 0 < ε) : a - ε < a := by
  have h1 : a - ε ≤ (a - ε) + ε := le_add_of_nonneg_right hε.left
  rw [Ring.sub_add_cancel] at h1
  refine ⟨h1, ?_⟩
  intro heq
  have h3 : a = a + ε :=
    calc a = (a - ε) + ε := (Ring.sub_add_cancel a ε).symm
      _ = a + ε := by rw [heq]
  have h2 : a + 0 = a + ε := by
    rw [add_zero]
    exact h3
  rw [add_comm a 0, add_comm a ε] at h2
  exact hε.right (add_right_cancel _ _ _ h2)

end SupLemma

/-- **上確界刻劃**：若 `L` 是非空有上界集合 `s` 的最小上界，則對任意
    `ε > 0` 存在 `x ∈ s` 使 `L − ε < x`（ε-δ 時代的地基）。 -/
theorem exists_lt_of_sup {s : Set Real} {L ε : Real} (hε : 0 < ε)
    (_hne : ∃ x, x ∈ s) (_hbd : ∃ b, ∀ x ∈ s, x ≤ b)
    (hL : (∀ x ∈ s, x ≤ L) ∧ (∀ b, (∀ x ∈ s, x ≤ b) → L ≤ b)) :
    ∃ x, x ∈ s ∧ L - ε < x := by
  refine by_contra fun hcon => ?_
  have hub : ∀ x ∈ s, x ≤ L - ε := by
    intro x hx
    cases LinearOrderedField.le_total (L - ε) x with
    | inl hle =>
      cases em (x = L - ε) with
      | inl heq => rw [heq]; exact LinearOrderedField.le_refl _
      | inr hne =>
        exact absurd (⟨x, hx, ⟨hle, Ne.symm hne⟩⟩ : ∃ x, x ∈ s ∧ L - ε < x) hcon
    | inr hge => exact hge
  have hcon2 : L ≤ L - ε := hL.right (L - ε) hub
  exact (sub_lt_self hε).right
    (LinearOrderedField.le_antisymm _ _ hcon2 (sub_lt_self hε).left).symm

/-! ## √2 的存在性 -/

namespace LinearOrderedField

open Ring CommRing Field

variable {F : Type} [LinearOrderedField F]

/-- 嚴格加法保序（左版本）。 -/
theorem add_lt_add_left {a b : F} (h : a < b) (c : F) : c + a < c + b :=
  ⟨add_le_add_left h.left c, fun heq => h.right (Ring.add_left_cancel c a b heq)⟩

/-- 嚴格與非嚴格不等式相加。 -/
theorem add_lt_add_of_lt_of_le {a b c d : F} (h1 : a < b) (h2 : c ≤ d) :
    a + c < b + d :=
  lt_of_lt_of_le (add_lt_add_right h1 c) (add_le_add_left h2 b)

/-- 平方不超過自身（對 `0 ≤ a ≤ 1`）。 -/
theorem sq_le_self {a : F} (h0 : 0 ≤ a) (h1 : a ≤ 1) : sq a ≤ a := by
  have h := mul_le_mul_right h1 h0
  rwa [Ring.one_mul] at h

/-- 由 `¬ a < b` 得 `b ≤ a`。 -/
theorem le_of_not_lt {a b : F} (h : ¬ a < b) : b ≤ a := by
  cases le_total b a with
  | inl hle => exact hle
  | inr hab =>
    cases em (a = b) with
    | inl heq => rw [heq]; exact le_refl b
    | inr hne => exact absurd ⟨hab, hne⟩ h

/-- 由 `a − b < a − c` 得 `c < b`。 -/
theorem lt_of_sub_lt_sub {a b c : F} (h : a - b < a - c) : c < b := by
  have h1 : a + c < a + b := by
    have hl : (a - b) + (b + c) = a + c := by
      rw [← Ring.add_assoc, Ring.sub_add_cancel]
    have hr : (a - c) + (b + c) = a + b := by
      rw [Ring.add_comm b c, ← Ring.add_assoc, Ring.sub_add_cancel]
    have hh := add_lt_add_right h (b + c)
    rwa [hl, hr] at hh
  have h2 := add_lt_add_left h1 (-a)
  have hl : (-a) + (a + c) = c := by
    rw [← Ring.add_assoc, Ring.add_left_neg, Ring.zero_add]
  have hr : (-a) + (a + b) = b := by
    rw [← Ring.add_assoc, Ring.add_left_neg, Ring.zero_add]
  rwa [hl, hr] at h2

/-- 單位元的倒數。 -/
theorem inv_one : inv (1 : F) = 1 := by
  have h := Field.inv_mul_cancel (1 : F) (Ne.symm Ring.zero_ne_one)
  rwa [Ring.mul_one] at h

/-- 除以非零元素再乘回。 -/
theorem div_mul_cancel (a b : F) (hb : b ≠ 0) : a / b * b = a := by
  rw [Field.div_eq_mul_inv, Ring.mul_assoc, Field.inv_mul_cancel b hb, Ring.mul_one]

/-- 兩正數相除為正。 -/
theorem div_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  mul_pos ha (inv_pos hb)

end LinearOrderedField

section SqrtTwo

open LinearOrderedField Ring CommRing Field

/-- `2 = 1 + 1`。 -/
theorem two_eq : (2 : Real) = 1 + 1 := by
  show natCast (1 + 1) = (1 : Real) + 1
  rw [natCast_add, natCast_one]

/-- `0 < 2`。 -/
theorem two_pos : (0 : Real) < 2 := by
  show (0 : Real) < natCast 2
  exact natCast_pos 2 (by decide)

/-- `a * 2 = a + a`。 -/
theorem mul_two (a : Real) : a * 2 = a + a := by
  rw [two_eq, Ring.left_distrib, Ring.mul_one]

/-- `2 < 2 * 2`。 -/
theorem two_lt_two_mul_two : (2 : Real) < 2 * 2 := by
  have h : (2 : Real) + 0 < 2 + 2 := add_lt_add_left two_pos 2
  rw [Ring.add_zero] at h
  rw [mul_two]
  exact h

/-- `2 ≤ y` 則 `2 < y²`。 -/
theorem two_lt_sq_of_le {y : Real} (h : (2 : Real) ≤ y) : (2 : Real) < sq y := by
  have h20 : (0 : Real) ≤ 2 := le_of_lt two_pos
  have hy0 : (0 : Real) ≤ y := le_trans _ _ _ h20 h
  have h22y : (2 : Real) * 2 ≤ 2 * y := mul_le_mul_left h 2 h20
  have hyy : (2 : Real) * y ≤ y * y := mul_le_mul_right h hy0
  have h222 : (2 : Real) < 2 * 2 := two_lt_two_mul_two
  have h2y : (2 : Real) < 2 * y := lt_of_lt_of_le h222 h22y
  show (2 : Real) < sq y
  exact lt_of_lt_of_le h2y hyy

/-- 集合 `{y | 0 ≤ y ∧ y² < 2}`。 -/
def sqrtTwoSet : Set Real := fun y => 0 ≤ y ∧ sq y < 2

/-- **√2 的存在性**：存在實數 `L` 使 `L² = 2`（完備性第二次兌現）。 -/
theorem sqrt2_exists : ∃ L : Real, sq L = 2 := by
  have h0S : (0 : Real) ∈ sqrtTwoSet := by
    show 0 ≤ 0 ∧ sq 0 < 2
    refine ⟨le_refl 0, ?_⟩
    show sq (0 : Real) < 2
    rw [show sq (0 : Real) = 0 from by show (0 : Real) * 0 = 0; rw [mul_zero]]
    exact two_pos
  have hSne : ∃ x, x ∈ sqrtTwoSet := ⟨0, h0S⟩
  have hSbd : ∃ b, ∀ y ∈ sqrtTwoSet, y ≤ b := by
    refine ⟨2, ?_⟩
    intro y hy
    have hy' : 0 ≤ y ∧ sq y < 2 := hy
    cases le_total y 2 with
    | inl hle => exact hle
    | inr h2y =>
      exfalso
      have hlt : (2 : Real) < sq y := two_lt_sq_of_le h2y
      exact lt_irrefl (2 : Real) (lt_of_lt_of_le hlt (le_of_lt hy'.right))
  cases completeness sqrtTwoSet hSne hSbd with
  | intro L hL =>
    have hL0 : (0 : Real) ≤ L := hL.left 0 h0S
    have hnotlt : ¬ sq L < 2 := by
      intro hlt
      have h2sub : 0 < 2 - sq L := sub_pos hlt
      have hdpos : (0 : Real) < 2 * 2 + 1 := by
        have h22pos : (0 : Real) < 2 * 2 := mul_pos two_pos two_pos
        exact lt_of_lt_of_le h22pos (le_add_of_nonneg_right zero_le_one)
      have hdne : (2 * 2 + 1 : Real) ≠ 0 := Ne.symm hdpos.right
      let δ : Real := (2 - sq L) / (2 * 2 + 1)
      have hδpos : 0 < δ := div_pos h2sub hdpos
      have h2led : (2 : Real) ≤ 2 * 2 + 1 := by
        have h1 : (2 : Real) ≤ 2 * 2 := by
          rw [mul_two]
          exact le_add_of_nonneg_right (le_of_lt two_pos)
        exact le_trans _ _ _ h1 (le_add_of_nonneg_right zero_le_one)
      have hδle1 : δ ≤ 1 := by
        have hsuble : 2 - sq L ≤ 2 * 2 + 1 :=
          le_trans _ _ _ (sub_le_self (sq_nonneg L)) h2led
        have hle := mul_le_mul_right hsuble (le_of_lt (inv_pos hdpos))
        rw [mul_inv_cancel (2 * 2 + 1) hdne] at hle
        show (2 - sq L) * inv (2 * 2 + 1) ≤ 1
        exact hle
      have hδsq : sq δ ≤ δ := sq_le_self (le_of_lt hδpos) hδle1
      have hLlt2 : L < 2 := by
        cases le_total L 2 with
        | inl hle =>
          cases em (L = 2) with
          | inl heq =>
            exfalso
            have hsq : sq L = 2 * 2 := by rw [heq]; rfl
            have hlt22 : (2 * 2 : Real) < 2 := by rw [← hsq]; exact hlt
            exact lt_irrefl (2 : Real)
              (lt_of_lt_of_le two_lt_two_mul_two (le_of_lt hlt22))
          | inr hne => exact ⟨hle, hne⟩
        | inr h2L =>
          exfalso
          have hlt2 : (2 : Real) < sq L := two_lt_sq_of_le h2L
          exact lt_irrefl (2 : Real) (lt_of_lt_of_le hlt2 (le_of_lt hlt))
      have hLδlt : L * δ < 2 * δ := mul_lt_mul_right hLlt2 hδpos
      have h1 : δ * L + L * δ < (2 * 2) * δ := by
        have hδL : δ * L < 2 * δ := by
          rw [mul_comm δ L]
          exact hLδlt
        have hadd := add_lt_add_of_lt_of_le hδL (le_of_lt hLδlt)
        have h24 : (2 : Real) * δ + 2 * δ = (2 * 2) * δ := by
          rw [← Ring.right_distrib,
            show (2 : Real) + 2 = 2 * 2 from (mul_two 2).symm]
        rwa [h24] at hadd
      have h45 : (2 * 2) * δ + δ = (2 * 2 + 1) * δ := by
        rw [Ring.right_distrib, Ring.one_mul]
      have hsum : δ * L + (L * δ + sq δ) < (2 * 2 + 1) * δ := by
        have hcomb := add_lt_add_of_lt_of_le h1 hδsq
        rw [← Ring.add_assoc, ← h45]
        exact hcomb
      have hdδ : (2 * 2 + 1) * δ = 2 - sq L := by
        show (2 * 2 + 1) * ((2 - sq L) / (2 * 2 + 1)) = 2 - sq L
        rw [mul_comm (2 * 2 + 1)]
        exact div_mul_cancel (2 - sq L) (2 * 2 + 1) hdne
      have hlsq : sq (L + δ) < 2 := by
        rw [Ring.sq_add, Ring.add_assoc (sq L) (δ * L) (L * δ + sq δ)]
        have hstep : sq L + (δ * L + (L * δ + sq δ)) < sq L + ((2 * 2 + 1) * δ) :=
          add_lt_add_left hsum (sq L)
        have hfin : sq L + ((2 * 2 + 1) * δ) = 2 := by
          rw [hdδ, add_comm (sq L) (2 - sq L), Ring.sub_add_cancel]
        rw [hfin] at hstep
        exact hstep
      have hmem : (L + δ) ∈ sqrtTwoSet := by
        show 0 ≤ L + δ ∧ sq (L + δ) < 2
        exact ⟨add_nonneg hL0 (le_of_lt hδpos), hlsq⟩
      have hle : L + δ ≤ L := hL.left (L + δ) hmem
      have hlt' : L < L + δ := by
        have hh := add_lt_add_left hδpos L
        rwa [Ring.add_zero] at hh
      exact lt_irrefl L (lt_of_lt_of_le hlt' hle)
    have hnotgt : ¬ 2 < sq L := by
      intro hgt
      have hLpos : 0 < L := by
        refine ⟨hL0, ?_⟩
        intro heq
        have hsq0 : sq L = 0 := by
          rw [← heq]
          show (0 : Real) * 0 = 0
          rw [mul_zero]
        have h20 : (2 : Real) < 0 := by rw [hsq0] at hgt; exact hgt
        exact lt_irrefl (0 : Real) (lt_of_le_of_lt (le_of_lt two_pos) h20)
      have hnumpos : 0 < sq L - 2 := sub_pos hgt
      have hdenpos : 0 < 2 * L := mul_pos two_pos hLpos
      let η : Real := (sq L - 2) / (2 * L)
      have hηpos : 0 < η := div_pos hnumpos hdenpos
      cases exists_lt_of_sup hηpos hSne hSbd hL with
      | intro x hx =>
        have hxmem : x ∈ sqrtTwoSet := hx.left
        have hLηx : L - η < x := hx.right
        have hxS : 0 ≤ x ∧ sq x < 2 := hxmem
        have hx0 : (0 : Real) ≤ x := hxS.left
        have hxsq : sq x < 2 := hxS.right
        have hxle : x ≤ L := hL.left x hxmem
        have hLxpos : 0 < L + x :=
          lt_of_lt_of_le hLpos (le_add_of_nonneg_right hx0)
        have hLxlt : L - x < η := by
          have h1 : L < x + η := by
            have hh := add_lt_add_right hLηx η
            rwa [Ring.sub_add_cancel] at hh
          have h2 := add_lt_add_right h1 (-x)
          rw [show (x + η) + -x = η from by
            rw [Ring.add_assoc x η (-x), Ring.add_comm η (-x),
              ← Ring.add_assoc x (-x) η, Ring.add_right_neg, Ring.zero_add]] at h2
          exact h2
        have hprod_lt : (L - x) * (L + x) < η * (L + x) :=
          mul_lt_mul_right hLxlt hLxpos
        have hLxle : L + x ≤ 2 * L := by
          have hh : L + x ≤ L + L := add_le_add_left hxle L
          have hLL : L + L = 2 * L := by
            have hm := mul_two L
            rw [mul_comm L 2] at hm
            exact hm.symm
          rwa [hLL] at hh
        have hηle : η * (L + x) ≤ η * (2 * L) :=
          mul_le_mul_left hLxle η (le_of_lt hηpos)
        have hprod_lt2 : (L - x) * (L + x) < η * (2 * L) :=
          lt_of_lt_of_le hprod_lt hηle
        have hprod_eq : (L - x) * (L + x) = sq L - sq x := by
          show (L - x) * (L + x) = L * L - x * x
          exact CommRing.mul_sub_mul_add L x
        have hη2L : η * (2 * L) = sq L - 2 := by
          show ((sq L - 2) / (2 * L)) * (2 * L) = sq L - 2
          exact div_mul_cancel (sq L - 2) (2 * L) (Ne.symm hdenpos.right)
        have hlt_sub : sq L - sq x < sq L - 2 := by
          rw [← hprod_eq, ← hη2L]
          exact hprod_lt2
        have h2lt : (2 : Real) < sq x := lt_of_sub_lt_sub hlt_sub
        exact lt_irrefl (2 : Real) (lt_of_lt_of_le h2lt (le_of_lt hxsq))
    refine ⟨L, ?_⟩
    exact le_antisymm (sq L) 2 (le_of_not_lt hnotgt) (le_of_not_lt hnotlt)

end SqrtTwo

/-! ## ε-δ 基礎設施（第 0 步）

只用有序域公理：`abs`、`min`、`half` 與序搬移引理。
`abs_le` 是樞紐（把 `<` 化約成序），三角不等式由它導出。 -/

namespace LinearOrderedField

open Ring CommRing Field

variable {F : Type} [LinearOrderedField F]

attribute [local instance] Classical.propDecidable

/-! ### 嚴格序搬移 -/

/-- 嚴格序的傳遞。 -/
theorem lt_trans {a b c : F} (hab : a < b) (hbc : b < c) : a < c :=
  ⟨le_trans _ _ _ hab.left hbc.left, fun heq =>
    have hba : b ≤ a := by rw [heq]; exact hbc.left
    lt_irrefl a (lt_of_lt_of_le hab hba)⟩

/-- 由右加法的不等式還原。 -/
theorem le_of_add_le_add_right {a b c : F} (h : a + c ≤ b + c) : a ≤ b := by
  refine by_contra fun hnab => ?_
  cases le_total a b with
  | inl hle => exact hnab hle
  | inr hba =>
    have hne : b ≠ a := fun hba' => hnab (by rw [hba']; exact le_refl a)
    have hlt : b < a := ⟨hba, hne⟩
    have h1 : b + c < a + c := add_lt_add_right hlt c
    exact lt_irrefl (b + c) (lt_of_lt_of_le h1 h)

/-! ### 絕對值 -/

/-- 絕對值（以 `ite` 定義，非可計算）。 -/
noncomputable def abs (x : F) : F := if 0 ≤ x then x else -x

/-- 相反數反序。 -/
theorem neg_le_neg {a b : F} (h : a ≤ b) : -b ≤ -a := by
  have h1 : -b + a ≤ -b + b := add_le_add_left h (-b)
  rw [Ring.add_left_neg] at h1
  have h2 : (-b + a) + (-a) ≤ 0 + (-a) := add_le_add_right h1 (-a)
  rw [Ring.add_assoc, Ring.add_right_neg, Ring.add_zero, Ring.zero_add] at h2
  exact h2

/-- 非負數的相反數非正。 -/
theorem neg_nonpos {a : F} (h : 0 ≤ a) : -a ≤ 0 := by
  have hh := neg_le_neg h
  rwa [Ring.neg_zero] at hh

/-- 非負時的絕對值。 -/
theorem abs_of_nonneg {x : F} (h : 0 ≤ x) : abs x = x := by
  show (if 0 ≤ x then x else -x) = x
  rw [ite_eq_left h]

/-- 非正時的絕對值。 -/
theorem abs_of_nonpos {x : F} (h : x ≤ 0) : abs x = -x := by
  show (if 0 ≤ x then x else -x) = -x
  cases em (0 ≤ x) with
  | inl hpos =>
    have hx0 : x = 0 := le_antisymm _ _ h hpos
    rw [ite_eq_left hpos, hx0, Ring.neg_zero]
  | inr hneg => rw [ite_eq_right hneg]

/-- `|−x| = |x|`。 -/
theorem abs_neg (x : F) : abs (-x) = abs x := by
  cases le_total 0 x with
  | inl hx =>
    rw [abs_of_nonneg hx, abs_of_nonpos (neg_nonpos hx), Ring.neg_neg]
  | inr hx =>
    rw [abs_of_nonpos hx, abs_of_nonneg (neg_nonneg hx)]

/-- 若 `x ≤ y`，則 `|x − y| = y − x`。 -/
theorem abs_sub_of_le {x y : F} (h : x ≤ y) : abs (x - y) = y - x := by
  have h1 : x - y = -(y - x) := by
    rw [Ring.neg_sub, Ring.sub_eq_add_neg, Ring.add_comm]
  rw [h1, abs_neg, abs_of_nonneg (sub_nonneg h)]

/-- 絕對值非負。 -/
theorem abs_nonneg (x : F) : 0 ≤ abs x := by
  cases le_total 0 x with
  | inl hpos => rw [abs_of_nonneg hpos]; exact hpos
  | inr hx0 => rw [abs_of_nonpos hx0]; exact neg_nonneg hx0

/-- `x ≤ |x|`。 -/
theorem le_abs_self (x : F) : x ≤ abs x := by
  cases le_total 0 x with
  | inl hpos => rw [abs_of_nonneg hpos]; exact le_refl x
  | inr hx0 =>
    rw [abs_of_nonpos hx0]
    exact le_trans _ _ _ hx0 (neg_nonneg hx0)

/-- `-x ≤ |x|`。 -/
theorem neg_le_abs_self (x : F) : -x ≤ abs x := by
  cases le_total 0 x with
  | inl hpos =>
    rw [abs_of_nonneg hpos]
    exact le_trans _ _ _ (neg_nonpos hpos) hpos
  | inr hx0 => rw [abs_of_nonpos hx0]; exact le_refl (-x)

/-- **樞紐引理**：`|x| ≤ y ↔ -y ≤ x ∧ x ≤ y`。 -/
theorem abs_le {x y : F} : abs x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 : -y ≤ -(abs x) := neg_le_neg h
      have h2 : -(abs x) ≤ x := by
        have hh := neg_le_neg (neg_le_abs_self x)
        rwa [Ring.neg_neg] at hh
      exact le_trans _ _ _ h1 h2
    · exact le_trans _ _ _ (le_abs_self x) h
  · intro h
    cases le_total 0 x with
    | inl hpos => rw [abs_of_nonneg hpos]; exact h.right
    | inr hx0 =>
      rw [abs_of_nonpos hx0]
      have hh := neg_le_neg h.left
      rwa [Ring.neg_neg] at hh

/-- 三角不等式。 -/
theorem abs_triangle (a b : F) : abs (a + b) ≤ abs a + abs b := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [Ring.neg_add]
    refine add_le_add ?_ ?_
    · have hh := neg_le_neg (neg_le_abs_self a)
      rwa [Ring.neg_neg] at hh
    · have hh := neg_le_neg (neg_le_abs_self b)
      rwa [Ring.neg_neg] at hh
  · exact add_le_add (le_abs_self a) (le_abs_self b)

/-- 非正乘非負為非正。 -/
theorem mul_nonpos_left {a b : F} (ha : a ≤ 0) (hb : 0 ≤ b) : a * b ≤ 0 := by
  have h1 : 0 ≤ -a := neg_nonneg ha
  have h2 : 0 ≤ -a * b := mul_nonneg h1 hb
  rw [Ring.neg_mul] at h2
  have h3 := add_le_add_right h2 (a * b)
  rw [Ring.zero_add, Ring.add_left_neg] at h3
  exact h3

/-- 非負乘非正為非正。 -/
theorem mul_nonpos_right {a b : F} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  rw [CommRing.mul_comm a b]
  exact mul_nonpos_left hb ha

/-- 非正乘非正為非負。 -/
theorem mul_nonneg_of_nonpos {a b : F} (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a * b := by
  have h1 : 0 ≤ -a := neg_nonneg ha
  have h2 : 0 ≤ -b := neg_nonneg hb
  have h3 : 0 ≤ (-a) * (-b) := mul_nonneg h1 h2
  have heq : (-a) * (-b) = a * b := by
    rw [Ring.neg_mul, Ring.mul_neg, Ring.neg_neg]
  rwa [heq] at h3

/-- 負數的相反數為正。 -/
theorem neg_pos_of_neg {a : F} (h : a < 0) : 0 < -a := by
  refine ⟨neg_nonneg h.left, ?_⟩
  intro hzero
  have hz : a = 0 := by
    rw [← Ring.neg_neg a, hzero.symm, Ring.neg_zero]
  exact h.right hz

/-- 正數的相反數為負。 -/
theorem neg_neg_of_pos {a : F} (h : 0 < a) : -a < 0 := by
  refine ⟨neg_nonpos h.left, ?_⟩
  intro hzero
  have hz : a = 0 := by
    rw [← Ring.neg_neg a, hzero, Ring.neg_zero]
  exact h.right hz.symm

/-- 負乘負為正。 -/
theorem mul_pos_of_neg {a b : F} (ha : a < 0) (hb : b < 0) : 0 < a * b := by
  refine ⟨mul_nonneg_of_nonpos ha.left hb.left, ?_⟩
  intro hzero
  cases mul_eq_zero a b hzero.symm with
  | inl h0 => exact ha.right h0
  | inr h0 => exact hb.right h0

/-- 絕對值與乘法相容。 -/
theorem abs_mul (a b : F) : abs (a * b) = abs a * abs b := by
  cases le_total 0 a with
  | inl ha =>
    cases le_total 0 b with
    | inl hb =>
      rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (mul_nonneg ha hb)]
    | inr hb =>
      rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonpos (mul_nonpos_right ha hb),
        Ring.mul_neg]
  | inr ha =>
    cases le_total 0 b with
    | inl hb =>
      rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos (mul_nonpos_left ha hb),
        Ring.neg_mul]
    | inr hb =>
      rw [abs_of_nonpos ha, abs_of_nonpos hb,
        abs_of_nonneg (mul_nonneg_of_nonpos ha hb)]
      rw [Ring.neg_mul, Ring.mul_neg, Ring.neg_neg]

/-- 左側嚴格乘單調。 -/
theorem mul_lt_mul_left {a b c : F} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [CommRing.mul_comm c a, CommRing.mul_comm c b]
  exact mul_lt_mul_right h hc

/-! ### `min` 與 ε/2 -/

/-- 兩數的較小者。 -/
noncomputable def min (a b : F) : F := if a ≤ b then a else b

/-- `min a b ≤ a`。 -/
theorem min_le_left (a b : F) : min a b ≤ a := by
  show (if a ≤ b then a else b) ≤ a
  cases em (a ≤ b) with
  | inl h => rw [ite_eq_left h]; exact le_refl a
  | inr h =>
    rw [ite_eq_right h]
    cases le_total a b with
    | inl hle => exact absurd hle h
    | inr hba => exact hba

/-- `min a b ≤ b`。 -/
theorem min_le_right (a b : F) : min a b ≤ b := by
  show (if a ≤ b then a else b) ≤ b
  cases em (a ≤ b) with
  | inl h => rw [ite_eq_left h]; exact h
  | inr h => rw [ite_eq_right h]; exact le_refl b

/-- 小於兩數則小於其較小者。 -/
theorem lt_min {a b c : F} (hb : a < b) (hc : a < c) : a < min b c := by
  show a < (if b ≤ c then b else c)
  cases em (b ≤ c) with
  | inl h => rw [ite_eq_left h]; exact hb
  | inr h => rw [ite_eq_right h]; exact hc

/-- 兩數的較大者。 -/
noncomputable def max (a b : F) : F := if a ≤ b then b else a

/-- `a ≤ max a b`。 -/
theorem le_max_left (a b : F) : a ≤ max a b := by
  show a ≤ (if a ≤ b then b else a)
  cases em (a ≤ b) with
  | inl h => rw [ite_eq_left h]; exact h
  | inr h => rw [ite_eq_right h]; exact le_refl a

/-- `b ≤ max a b`。 -/
theorem le_max_right (a b : F) : b ≤ max a b := by
  show b ≤ (if a ≤ b then b else a)
  cases em (a ≤ b) with
  | inl h => rw [ite_eq_left h]; exact le_refl b
  | inr h =>
    rw [ite_eq_right h]
    cases le_total a b with
    | inl hle => exact absurd hle h
    | inr hba => exact hba

/-- 兩數皆小於 `c` 則其較大者小於 `c`。 -/
theorem max_lt {a b c : F} (ha : a < c) (hb : b < c) : max a b < c := by
  show (if a ≤ b then b else a) < c
  cases em (a ≤ b) with
  | inl h => rw [ite_eq_left h]; exact hb
  | inr h => rw [ite_eq_right h]; exact ha

/-- `0 < 1 + 1`。 -/
theorem one_add_one_pos : (0 : F) < 1 + 1 :=
  lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right zero_le_one)

/-- 一半（`ε * inv (1+1)`，避免字面值 `2`）。 -/
noncomputable def half (ε : F) : F := ε * inv (1 + 1)

/-- 一半為正。 -/
theorem half_pos {ε : F} (h : 0 < ε) : 0 < half ε := by
  show 0 < ε * inv (1 + 1)
  exact mul_pos h (inv_pos one_add_one_pos)

/-- 兩半相加為原數。 -/
theorem half_add (ε : F) : half ε + half ε = ε := by
  show ε * inv (1 + 1) + ε * inv (1 + 1) = ε
  rw [← Ring.left_distrib, inv_half_add_half, Ring.mul_one]

/-- `inv (1+1) < 1`。 -/
theorem inv_two_lt_one : inv (1 + 1 : F) < 1 := by
  refine ⟨?_, ?_⟩
  · have h : inv (1 + 1 : F) ≤ inv (1 : F) :=
      inv_le_inv zero_lt_one (le_add_of_nonneg_right zero_le_one)
    rwa [inv_one] at h
  · intro heq
    have hm : inv (1 + 1 : F) * (1 + 1) = 1 :=
      inv_mul_cancel (1 + 1) (Ne.symm one_add_one_pos.right)
    rw [heq, Ring.one_mul] at hm
    have hc : (1 : F) + 1 = 1 + 0 := by rw [hm, Ring.add_zero]
    exact Ring.zero_ne_one (Ring.add_left_cancel 1 1 0 hc).symm

/-- 一半嚴格小於原數。 -/
theorem half_lt_self {ε : F} (h : 0 < ε) : half ε < ε := by
  have hmul : inv (1 + 1) * ε < 1 * ε := mul_lt_mul_right inv_two_lt_one h
  rw [Ring.one_mul] at hmul
  show ε * inv (1 + 1) < ε
  rw [mul_comm ε (inv (1 + 1))]
  exact hmul

/-! ### 極限（第 1 步） -/

/-- ε-δ 極限：`f x → L` 當 `x → a`。 -/
def TendsTo (f : F → F) (a L : F) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x, x ≠ a → abs (x - a) < δ → abs (f x - L) < ε

/-- 常函數的極限。 -/
theorem lim_const (c a : F) : TendsTo (fun _ => c) a c := by
  intro ε hε
  refine ⟨1, zero_lt_one, ?_⟩
  intro x _ _
  show abs (c - c) < ε
  rw [Ring.sub_self, abs_of_nonneg (le_refl 0)]
  exact hε

/-- 極限對加法封閉（ε/2 與 `min`）。 -/
theorem lim_add {f g : F → F} {a L M : F}
    (hf : TendsTo f a L) (hg : TendsTo g a M) :
    TendsTo (fun x => f x + g x) a (L + M) := by
  intro ε hε
  have hh : 0 < half ε := half_pos hε
  cases hf (half ε) hh with
  | intro δ1 h1 =>
    cases hg (half ε) hh with
    | intro δ2 h2 =>
      refine ⟨min δ1 δ2, lt_min h1.left h2.left, ?_⟩
      intro x hx hd
      have hd1 : abs (x - a) < δ1 := lt_of_lt_of_le hd (min_le_left δ1 δ2)
      have hd2 : abs (x - a) < δ2 := lt_of_lt_of_le hd (min_le_right δ1 δ2)
      have hfε : abs (f x - L) < half ε := h1.right x hx hd1
      have hgε : abs (g x - M) < half ε := h2.right x hx hd2
      have hsum : abs (f x - L) + abs (g x - M) < half ε + half ε :=
        add_lt_add_of_lt_of_le hfε (le_of_lt hgε)
      rw [half_add] at hsum
      have htri : abs (f x + g x - (L + M)) ≤
          abs (f x - L) + abs (g x - M) := by
        rw [CommRing.add_sub_add]
        exact abs_triangle (f x - L) (g x - M)
      exact lt_of_le_of_lt htri hsum

/-- 極限對取負封閉。 -/
theorem lim_neg {f : F → F} {a L : F} (hf : TendsTo f a L) :
    TendsTo (fun x => -f x) a (-L) := by
  intro ε hε
  cases hf ε hε with
  | intro δ hδ =>
    refine ⟨δ, hδ.left, ?_⟩
    intro x hx hd
    have hx' := hδ.right x hx hd
    have heq : -f x - -L = -(f x - L) := by
      rw [Ring.neg_sub, Ring.sub_eq_add_neg, Ring.neg_neg]
    rw [heq, abs_neg]
    exact hx'

/-- 極限對乘法封閉（局部有界＋兩個 ε/2）。 -/
theorem lim_mul {f g : F → F} {a L M : F}
    (hf : TendsTo f a L) (hg : TendsTo g a M) :
    TendsTo (fun x => f x * g x) a (L * M) := by
  intro ε hε
  have hKpos : 0 < abs M + 1 := lt_of_le_of_lt (abs_nonneg M) (lt_add_one (abs M))
  have hK'pos : 0 < abs L + 1 := lt_of_le_of_lt (abs_nonneg L) (lt_add_one (abs L))
  have hεf : 0 < half ε / (abs M + 1) := div_pos (half_pos hε) hKpos
  have hεg : 0 < half ε / (abs L + 1) := div_pos (half_pos hε) hK'pos
  cases hf (half ε / (abs M + 1)) hεf with
  | intro δ1 h1 =>
    cases hg (half ε / (abs L + 1)) hεg with
    | intro δ2 h2 =>
      cases hg 1 zero_lt_one with
      | intro δ0 h0 =>
        refine ⟨min δ0 (min δ1 δ2),
          lt_min h0.left (lt_min h1.left h2.left), ?_⟩
        intro x hx hd
        have hd0 : abs (x - a) < δ0 :=
          lt_of_lt_of_le hd (min_le_left δ0 (min δ1 δ2))
        have hd12 : abs (x - a) < min δ1 δ2 :=
          lt_of_lt_of_le hd (min_le_right δ0 (min δ1 δ2))
        have hd1 : abs (x - a) < δ1 :=
          lt_of_lt_of_le hd12 (min_le_left δ1 δ2)
        have hd2 : abs (x - a) < δ2 :=
          lt_of_lt_of_le hd12 (min_le_right δ1 δ2)
        have hgM1 : abs (g x - M) < 1 := h0.right x hx hd0
        have hfx : abs (f x - L) < half ε / (abs M + 1) := h1.right x hx hd1
        have hgx : abs (g x - M) < half ε / (abs L + 1) := h2.right x hx hd2
        have hgK : abs (g x) ≤ abs M + 1 := by
          have htri : abs (g x) ≤ abs (g x - M) + abs M := by
            calc abs (g x) = abs ((g x - M) + M) :=
                  congrArg abs (Ring.sub_add_cancel (g x) M).symm
              _ ≤ abs (g x - M) + abs M := abs_triangle _ _
          have hlt : abs (g x - M) + abs M < 1 + abs M :=
            add_lt_add_right hgM1 (abs M)
          have hh := lt_of_le_of_lt htri hlt
          rw [Ring.add_comm 1 (abs M)] at hh
          exact le_of_lt hh
        have hterm1 : abs (f x - L) * abs (g x) < half ε := by
          have hle : abs (f x - L) * abs (g x) ≤
              abs (f x - L) * (abs M + 1) :=
            mul_le_mul_left hgK (abs (f x - L)) (abs_nonneg (f x - L))
          have hlt : abs (f x - L) * (abs M + 1) <
              (half ε / (abs M + 1)) * (abs M + 1) :=
            mul_lt_mul_right hfx hKpos
          have hh := lt_of_le_of_lt hle hlt
          rwa [div_mul_cancel (half ε) (abs M + 1) (Ne.symm hKpos.right)] at hh
        have hterm2 : abs L * abs (g x - M) < half ε := by
          have hLK : abs L ≤ abs L + 1 := le_add_of_nonneg_right zero_le_one
          have hle : abs L * abs (g x - M) ≤
              (abs L + 1) * abs (g x - M) :=
            mul_le_mul_right hLK (abs_nonneg (g x - M))
          have hlt : (abs L + 1) * abs (g x - M) <
              (abs L + 1) * (half ε / (abs L + 1)) :=
            mul_lt_mul_left hgx hK'pos
          have hh := lt_of_le_of_lt hle hlt
          rwa [CommRing.mul_comm (abs L + 1) (half ε / (abs L + 1)),
            div_mul_cancel (half ε) (abs L + 1) (Ne.symm hK'pos.right)] at hh
        have hdecomp : f x * g x - L * M =
            (f x - L) * g x + L * (g x - M) := by
          rw [Ring.sub_mul, Ring.mul_sub, Ring.sub_add_sub_cancel]
        have htri : abs (f x * g x - L * M) ≤
            abs (f x - L) * abs (g x) + abs L * abs (g x - M) := by
          calc abs (f x * g x - L * M)
              = abs ((f x - L) * g x + L * (g x - M)) := by rw [hdecomp]
            _ ≤ abs ((f x - L) * g x) + abs (L * (g x - M)) :=
                abs_triangle _ _
            _ = abs (f x - L) * abs (g x) + abs L * abs (g x - M) := by
                rw [abs_mul, abs_mul]
        have hsum : abs (f x - L) * abs (g x) + abs L * abs (g x - M) < ε := by
          have hh := add_lt_add_of_lt_of_le hterm1 (le_of_lt hterm2)
          rwa [half_add] at hh
        exact lt_of_le_of_lt htri hsum

/-- 恆等函數的極限。 -/
theorem lim_id (a : F) : TendsTo (fun x => x) a a := by
  intro ε hε
  exact ⟨ε, hε, fun x _ h => h⟩

/-- 極限對減法封閉。 -/
theorem lim_sub {f g : F → F} {a L M : F}
    (hf : TendsTo f a L) (hg : TendsTo g a M) :
    TendsTo (fun x => f x - g x) a (L - M) := by
  have h := lim_add hf (lim_neg hg)
  simpa [Ring.sub_eq_add_neg] using h

/-- `x → a` 時 `x - a → 0`。 -/
theorem lim_sub_id (a : F) : TendsTo (fun x => x - a) a 0 := by
  have h := lim_sub (lim_id a) (lim_const a a)
  simpa [Ring.sub_self] using h

/-- 極限合成：若 `h` 在 `b` 的值恰為 `L`，則 `h ∘ f → L`。 -/
theorem TendsTo_comp {f h : F → F} {a b L : F}
    (hf : TendsTo f a b) (hh : TendsTo h b L) (hval : h b = L) :
    TendsTo (fun x => h (f x)) a L := by
  intro ε hε
  cases hh ε hε with
  | intro δ hδ =>
    cases hf δ hδ.left with
    | intro η hη =>
      refine ⟨η, hη.left, ?_⟩
      intro x hx hxd
      have hfy : abs (f x - b) < δ := hη.right x hx hxd
      cases em (f x = b) with
      | inl heq =>
        change abs (h (f x) - L) < ε
        rw [heq, hval, Ring.sub_self, abs_of_nonneg (le_refl 0)]
        exact hε
      | inr hne =>
        exact hδ.right (f x) hne hfy

/-- 極限的函數替換（在 `a` 之外相等）。 -/
theorem TendsTo_congr {f g : F → F} {a L : F}
    (h : ∀ x, x ≠ a → f x = g x) (hf : TendsTo f a L) :
    TendsTo g a L := by
  intro ε hε
  cases hf ε hε with
  | intro δ hδ =>
    refine ⟨δ, hδ.left, ?_⟩
    intro x hx hd
    have hx' := hδ.right x hx hd
    rwa [h x hx] at hx'

/-- 若 `L < M`，則 `f` 不可能同時趨近 `L` 與 `M`。 -/
theorem lim_lt_lim_false {f : F → F} {a L M : F}
    (hLM : L < M) (hL : TendsTo f a L) (hM : TendsTo f a M) : False := by
  have hd : 0 < M - L := sub_pos hLM
  let ε : F := half (M - L)
  have hε : 0 < ε := half_pos hd
  have hεε : ε + ε = M - L := half_add (M - L)
  cases hL ε hε with
  | intro δ1 h1 =>
    cases hM ε hε with
    | intro δ2 h2 =>
      let δ : F := min δ1 δ2
      have hδpos : 0 < δ := lt_min h1.left h2.left
      have hδhalf : 0 < half δ := half_pos hδpos
      let x : F := a + half δ
      have hxne : x ≠ a := by
        intro heq
        have hh : a + half δ = a + 0 := by
          rw [show a + half δ = a from heq, Ring.add_zero]
        have hc : half δ = 0 := Ring.add_left_cancel a (half δ) 0 hh
        exact absurd hc (Ne.symm hδhalf.right)
      have hxa : x - a = half δ := by
        show (a + half δ) - a = half δ
        apply Ring.add_right_cancel (a := a)
        rw [Ring.sub_add_cancel, Ring.add_comm (half δ) a]
      have hxabs : abs (x - a) = half δ := by
        rw [hxa, abs_of_nonneg (le_of_lt hδhalf)]
      have hd1 : abs (x - a) < δ1 := by
        rw [hxabs]
        exact lt_of_lt_of_le (half_lt_self hδpos) (min_le_left δ1 δ2)
      have hd2 : abs (x - a) < δ2 := by
        rw [hxabs]
        exact lt_of_lt_of_le (half_lt_self hδpos) (min_le_right δ1 δ2)
      have hLx : abs (f x - L) < ε := h1.right x hxne hd1
      have hMx : abs (f x - M) < ε := h2.right x hxne hd2
      have hupper0 : f x - L < ε :=
        lt_of_le_of_lt (le_abs_self (f x - L)) hLx
      have hupper : f x < L + ε := by
        have hh := add_lt_add_right hupper0 L
        rwa [Ring.sub_add_cancel, Ring.add_comm ε L] at hh
      have hMbound := abs_le.mp (le_of_lt hMx)
      have hlower : M - ε ≤ f x := by
        have hh := add_le_add_left hMbound.left M
        rw [Ring.add_comm M (f x - M), Ring.sub_add_cancel] at hh
        rwa [← Ring.sub_eq_add_neg] at hh
      have hLMeq : (L + ε) + ε = M := by
        rw [Ring.add_assoc L ε ε, hεε, Ring.add_comm L (M - L), Ring.sub_add_cancel]
      have hmid : L + ε = M - ε := by
        rw [← hLMeq, Ring.add_sub_cancel]
      have hcontra : M - ε < M - ε :=
        lt_of_le_of_lt hlower (by rw [hmid] at hupper; exact hupper)
      exact lt_irrefl (M - ε) hcontra

/-- **正極限的最終正性**：若 `f → L > 0`，則在 `a` 附近 `f > 0`。 -/
theorem TendsTo_eventually_pos {f : F → F} {a L : F}
    (hL : 0 < L) (hf : TendsTo f a L) :
    ∃ δ, 0 < δ ∧ ∀ x, x ≠ a → abs (x - a) < δ → 0 < f x := by
  have hhalf : 0 < half L := half_pos hL
  cases hf (half L) hhalf with
  | intro δ hδ =>
    refine ⟨δ, hδ.left, ?_⟩
    intro x hx hd
    have hlt : abs (f x - L) < half L := hδ.right x hx hd
    have hle : -(half L) ≤ f x - L := (abs_le.mp (le_of_lt hlt)).left
    have hLhalf : L - half L = half L := by
      apply Ring.add_right_cancel (L - half L) (half L) (half L)
      rw [Ring.sub_add_cancel]
      exact (half_add L).symm
    have hge : half L ≤ f x := by
      have hh := add_le_add_right hle L
      rw [Ring.add_comm (-(half L)) L, ← Ring.sub_eq_add_neg,
        Ring.sub_add_cancel, hLhalf] at hh
      exact hh
    exact lt_of_lt_of_le hhalf hge

/-- 極限唯一。 -/
theorem lim_unique {f : F → F} {a L M : F}
    (hL : TendsTo f a L) (hM : TendsTo f a M) : L = M := by
  cases le_total L M with
  | inl hle =>
    cases em (L = M) with
    | inl heq => exact heq
    | inr hne => exact False.elim (lim_lt_lim_false ⟨hle, hne⟩ hL hM)
  | inr hle =>
    cases em (M = L) with
    | inl heq => exact heq.symm
    | inr hne => exact False.elim (lim_lt_lim_false ⟨hle, hne⟩ hM hL)

/-! ### 導數（第 2 步） -/

/-- `f` 在 `a` 的導數為 `f'`（差商的 ε-δ 極限）。 -/
def HasDerivAt (f : F → F) (a f' : F) : Prop :=
  TendsTo (fun x => (f x - f a) / (x - a)) a f'

/-- 常函數導數為零。 -/
theorem deriv_const (c a : F) : HasDerivAt (fun _ => c) a 0 := by
  unfold HasDerivAt
  apply TendsTo_congr (f := fun _ => (0 : F)) ?_ (lim_const 0 a)
  intro x _
  rw [Ring.sub_self, Field.div_eq_mul_inv, Ring.zero_mul]

/-- 恆等函數導數為一。 -/
theorem deriv_id (a : F) : HasDerivAt (fun x => x) a 1 := by
  unfold HasDerivAt
  apply TendsTo_congr (f := fun _ => (1 : F)) ?_ (lim_const 1 a)
  intro x hx
  exact (Field.div_self (x - a)
    (by intro h; exact hx (Ring.sub_eq_zero h))).symm

/-- 導數對加法封閉。 -/
theorem deriv_add {f g : F → F} {a f' g' : F}
    (hf : HasDerivAt f a f') (hg : HasDerivAt g a g') :
    HasDerivAt (fun x => f x + g x) a (f' + g') := by
  unfold HasDerivAt at *
  apply TendsTo_congr
    (f := fun x => (f x - f a) / (x - a) + (g x - g a) / (x - a)) ?_
    (lim_add hf hg)
  intro x _
  rw [CommRing.add_sub_add, Field.div_add_distrib]

/-- 可微 ⇒ 連續。 -/
theorem deriv_continuous {f : F → F} {a f' : F} (hf : HasDerivAt f a f') :
    TendsTo f a (f a) := by
  have hlin : TendsTo
      (fun x => f a + ((f x - f a) / (x - a)) * (x - a)) a
      (f a + f' * 0) :=
    lim_add (lim_const (f a) a) (lim_mul hf (lim_sub_id a))
  have hval : f a + f' * 0 = f a := by rw [Ring.mul_zero, Ring.add_zero]
  rw [hval] at hlin
  apply TendsTo_congr
    (f := fun x => f a + ((f x - f a) / (x - a)) * (x - a)) ?_ hlin
  intro x hx
  have hxa : x - a ≠ 0 := fun h => hx (Ring.sub_eq_zero h)
  rw [div_mul_cancel (f x - f a) (x - a) hxa]
  rw [Ring.add_comm (f a) (f x - f a), Ring.sub_add_cancel]

/-- 導數的乘法法則。 -/
theorem deriv_mul {f g : F → F} {a f' g' : F}
    (hf : HasDerivAt f a f') (hg : HasDerivAt g a g') :
    HasDerivAt (fun x => f x * g x) a (f' * g a + f a * g') := by
  have h1 : TendsTo (fun x => (f x - f a) / (x - a) * g x) a (f' * g a) :=
    lim_mul hf (deriv_continuous hg)
  have h2 : TendsTo (fun x => f a * ((g x - g a) / (x - a))) a (f a * g') :=
    lim_mul (lim_const (f a) a) hg
  have hsum := lim_add h1 h2
  apply TendsTo_congr
    (f := fun x => (f x - f a) / (x - a) * g x +
      f a * ((g x - g a) / (x - a))) ?_ hsum
  intro x _
  show (f x - f a) / (x - a) * g x + f a * ((g x - g a) / (x - a))
      = (f x * g x - f a * g a) / (x - a)
  have heq : f x * g x - f a * g a =
      (f x - f a) * g x + f a * (g x - g a) := by
    rw [Ring.sub_mul, Ring.mul_sub, Ring.sub_add_sub_cancel]
  rw [heq, Field.div_add_distrib, Field.mul_div_mul, Field.mul_div_assoc]

/-- 導數對取負封閉。 -/
theorem deriv_neg {f : F → F} {a f' : F} (hf : HasDerivAt f a f') :
    HasDerivAt (fun x => -f x) a (-f') := by
  apply TendsTo_congr (f := fun x => -((f x - f a) / (x - a))) ?_
    (lim_neg hf)
  intro x _
  show -((f x - f a) / (x - a)) = (-f x - -f a) / (x - a)
  have heq : -f x - -f a = -(f x - f a) := by
    rw [Ring.neg_sub, Ring.sub_eq_add_neg, Ring.neg_neg]
  rw [heq, Field.div_eq_mul_inv (f x - f a) (x - a),
    Field.div_eq_mul_inv (-(f x - f a)) (x - a), Ring.neg_mul]

/-- 導數對減法封閉。 -/
theorem deriv_sub {f g : F → F} {a f' g' : F}
    (hf : HasDerivAt f a f') (hg : HasDerivAt g a g') :
    HasDerivAt (fun x => f x - g x) a (f' - g') :=
  deriv_add hf (deriv_neg hg)

/-- 常數倍法則。 -/
theorem deriv_const_mul (c : F) {f : F → F} {a f' : F}
    (hf : HasDerivAt f a f') :
    HasDerivAt (fun x => c * f x) a (c * f') := by
  simpa [Ring.zero_mul, Ring.zero_add] using
    (deriv_mul (deriv_const c a) hf)

/-- 鏈式法則：`(g ∘ f)' = g'(f a) · f'(a)`。 -/
theorem deriv_comp {f g : F → F} {a f' g' : F}
    (hf : HasDerivAt f a f') (hg : HasDerivAt g (f a) g') :
    HasDerivAt (fun x => g (f x)) a (g' * f') := by
  let H : F → F := fun y =>
    if y = f a then g' else (g y - g (f a)) / (y - f a)
  have hHval : H (f a) = g' := by
    dsimp [H]
    rw [ite_eq_left (Eq.refl (f a))]
  have hH : TendsTo H (f a) g' := by
    apply TendsTo_congr (f := fun y => (g y - g (f a)) / (y - f a)) ?_ hg
    intro y hy
    dsimp [H]
    rw [ite_eq_right hy]
  have hcomp : TendsTo (fun x => H (f x)) a g' :=
    TendsTo_comp (deriv_continuous hf) hH hHval
  apply TendsTo_congr
    (f := fun x => H (f x) * ((f x - f a) / (x - a))) ?_
    (lim_mul hcomp hf)
  intro x hx
  show H (f x) * ((f x - f a) / (x - a)) =
      (g (f x) - g (f a)) / (x - a)
  cases em (f x = f a) with
  | inl heq =>
    rw [heq]
    dsimp [H]
    rw [ite_eq_left (Eq.refl (f a))]
    have h0 : (f a - f a) / (x - a) = 0 := by
      rw [Ring.sub_self, Field.div_eq_mul_inv, Ring.zero_mul]
    have h1 : (g (f a) - g (f a)) / (x - a) = 0 := by
      rw [Ring.sub_self, Field.div_eq_mul_inv, Ring.zero_mul]
    rw [h0, h1, Ring.mul_zero]
  | inr hne =>
    dsimp [H]
    rw [ite_eq_right hne]
    exact Field.div_mul_div_cancel (g (f x) - g (f a))
      (f x - f a) (x - a) (fun h => hne (Ring.sub_eq_zero h))

/-- **Fermat 引理**：內點取得局部極大且可微，則導數為零。 -/
theorem fermat {f : F → F} {c f' : F}
    (hmax : ∃ δ, 0 < δ ∧ ∀ y, abs (y - c) < δ → f y ≤ f c)
    (hf : HasDerivAt f c f') : f' = 0 := by
  refine by_contra fun hne => ?_
  have htri : f' < 0 ∨ 0 < f' := by
    cases le_total 0 f' with
    | inl h0 =>
      refine Or.inr ⟨h0, ?_⟩
      intro hz
      exact hne hz.symm
    | inr h0 =>
      cases em (f' = 0) with
      | inl heq => exact False.elim (hne heq)
      | inr hn => exact Or.inl ⟨h0, hn⟩
  let q : F → F := fun x => (f x - f c) / (x - c)
  have hq : TendsTo q c f' := hf
  cases hmax with
  | intro δ2 hδ2 =>
  cases htri with
  | inl hneg =>
    have hneg' : 0 < -f' := neg_pos_of_neg hneg
    have hqn : TendsTo (fun x => -q x) c (-f') := lim_neg hq
    cases TendsTo_eventually_pos hneg' hqn with
    | intro δ1 h1 =>
      let δ : F := min δ1 δ2
      have hδpos : 0 < δ := lt_min h1.left hδ2.left
      let x : F := c - half δ
      have hxsub : x - c = -(half δ) := by
        dsimp [x]
        rw [Ring.sub_eq_add_neg, Ring.sub_eq_add_neg]
        rw [Ring.add_assoc, Ring.add_comm (-half δ) (-c),
          ← Ring.add_assoc, Ring.add_right_neg, Ring.zero_add]
      have hxsubne : x - c ≠ 0 := by
        rw [hxsub]
        intro h0
        have hz : half δ = 0 := by
          rw [← Ring.neg_neg (half δ), h0, Ring.neg_zero]
        exact (half_pos hδpos).right hz.symm
      have hxne : x ≠ c := by
        intro heq
        exact hxsubne (by rw [heq, Ring.sub_self])
      have hxabs : abs (x - c) < δ := by
        rw [hxsub, abs_neg, abs_of_nonneg (le_of_lt (half_pos hδpos))]
        exact half_lt_self hδpos
      have hxd1 : abs (x - c) < δ1 :=
        lt_of_lt_of_le hxabs (min_le_left δ1 δ2)
      have hxd2 : abs (x - c) < δ2 :=
        lt_of_lt_of_le hxabs (min_le_right δ1 δ2)
      have hposq : 0 < -q x := h1.right x hxne hxd1
      have hqle : q x ≤ 0 := by
        have hh := neg_le_neg hposq.left
        rwa [Ring.neg_neg, Ring.neg_zero] at hh
      have hqne : q x ≠ 0 := by
        intro h0
        have hz : -q x = 0 := by rw [h0, Ring.neg_zero]
        exact hposq.right hz.symm
      have hqxneg : q x < 0 := ⟨hqle, hqne⟩
      have hxneg : x - c < 0 := by
        rw [hxsub]
        exact neg_neg_of_pos (half_pos hδpos)
      have hprod : 0 < q x * (x - c) := mul_pos_of_neg hqxneg hxneg
      have hsub : q x * (x - c) = f x - f c :=
        div_mul_cancel (f x - f c) (x - c) hxsubne
      rw [hsub] at hprod
      have hgt : f c < f x := by
        have hh := add_lt_add_right hprod (f c)
        rwa [Ring.zero_add, Ring.sub_add_cancel] at hh
      exact lt_irrefl (f c) (lt_of_lt_of_le hgt (hδ2.right x hxd2))
  | inr hpos =>
    cases TendsTo_eventually_pos hpos hq with
    | intro δ1 h1 =>
      let δ : F := min δ1 δ2
      have hδpos : 0 < δ := lt_min h1.left hδ2.left
      let x : F := c + half δ
      have hxsub : x - c = half δ := by
        dsimp [x]
        apply Ring.add_right_cancel (a := c)
        rw [Ring.sub_add_cancel, Ring.add_comm (half δ) c]
      have hxsubne : x - c ≠ 0 := by
        rw [hxsub]
        intro h0
        exact (half_pos hδpos).right h0.symm
      have hxne : x ≠ c := by
        intro heq
        exact hxsubne (by rw [heq, Ring.sub_self])
      have hxabs : abs (x - c) < δ := by
        rw [hxsub, abs_of_nonneg (le_of_lt (half_pos hδpos))]
        exact half_lt_self hδpos
      have hxd1 : abs (x - c) < δ1 :=
        lt_of_lt_of_le hxabs (min_le_left δ1 δ2)
      have hxd2 : abs (x - c) < δ2 :=
        lt_of_lt_of_le hxabs (min_le_right δ1 δ2)
      have hqx : 0 < q x := h1.right x hxne hxd1
      have hxpos : 0 < x - c := by rw [hxsub]; exact half_pos hδpos
      have hprod : 0 < q x * (x - c) := mul_pos hqx hxpos
      have hsub : q x * (x - c) = f x - f c :=
        div_mul_cancel (f x - f c) (x - c) hxsubne
      rw [hsub] at hprod
      have hgt : f c < f x := by
        have hh := add_lt_add_right hprod (f c)
        rwa [Ring.zero_add, Ring.sub_add_cancel] at hh
      exact lt_irrefl (f c) (lt_of_lt_of_le hgt (hδ2.right x hxd2))

/-- 全域上界在內點成為局部上界。 -/
theorem local_max_of_global {f : F → F} {a b c M : F}
    (hac : a < c) (hcb : c < b)
    (hM : ∀ y, a ≤ y → y ≤ b → f y ≤ M) (hcM : f c = M) :
    ∃ δ, 0 < δ ∧ ∀ y, abs (y - c) < δ → f y ≤ f c := by
  let δ : F := min (c - a) (b - c)
  have hδpos : 0 < δ := lt_min (sub_pos hac) (sub_pos hcb)
  refine ⟨δ, hδpos, ?_⟩
  intro y hy
  cases le_total c y with
  | inl hcy =>
    have h1 : y - c < δ := by
      rw [abs_of_nonneg (sub_nonneg hcy)] at hy
      exact hy
    have hyb : y < b := by
      have h2 := lt_of_lt_of_le h1 (min_le_right (c - a) (b - c))
      have h3 := add_lt_add_right h2 c
      have h4 : (y - c) + c = y := Ring.sub_add_cancel y c
      have h5 : (b - c) + c = b := Ring.sub_add_cancel b c
      rwa [h4, h5] at h3
    rw [hcM]
    exact hM y (le_trans a c y (le_of_lt hac) hcy) (le_of_lt hyb)
  | inr hyc =>
    have h1 : c - y < δ := by
      rw [abs_sub_of_le hyc] at hy
      exact hy
    have hay : a < y := by
      have h2 := lt_of_lt_of_le h1 (min_le_left (c - a) (b - c))
      exact lt_of_sub_lt_sub h2
    rw [hcM]
    exact hM y (le_of_lt hay) (le_trans y c b hyc (le_of_lt hcb))

/-! ### 連續性（第 5 步） -/

/-- 函數在 `a` 連續。 -/
def ContinuousAt (f : F → F) (a : F) : Prop :=
  TendsTo f a (f a)

/-- 函數在閉區間 `[a, b]` 上連續。 -/
def ContinuousOn (f : F → F) (a b : F) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ContinuousAt f x

/-- 常函數連續。 -/
theorem continuousAt_const (c a : F) : ContinuousAt (fun _ => c) a :=
  lim_const c a

/-- 恆等函數連續。 -/
theorem continuousAt_id (a : F) : ContinuousAt (fun x => x) a :=
  lim_id a

/-- 連續對加法封閉。 -/
theorem continuousAt_add {f g : F → F} {a : F}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x => f x + g x) a :=
  lim_add hf hg

/-- 連續對取負封閉。 -/
theorem continuousAt_neg {f : F → F} {a : F} (hf : ContinuousAt f a) :
    ContinuousAt (fun x => -f x) a :=
  lim_neg hf

/-- 連續對減法封閉。 -/
theorem continuousAt_sub {f g : F → F} {a : F}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x => f x - g x) a :=
  lim_sub hf hg

/-- 連續對乘法封閉。 -/
theorem continuousAt_mul {f g : F → F} {a : F}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x => f x * g x) a :=
  lim_mul hf hg

/-- 連續的常數倍。 -/
theorem continuousAt_const_mul (c : F) {f : F → F} {a : F}
    (hf : ContinuousAt f a) :
    ContinuousAt (fun x => c * f x) a :=
  lim_mul (lim_const c a) hf

/-- 連續的合成。 -/
theorem continuousAt_comp {f g : F → F} {a : F}
    (hf : ContinuousAt f a) (hg : ContinuousAt g (f a)) :
    ContinuousAt (fun x => g (f x)) a :=
  TendsTo_comp hf hg rfl

/-- 連續點的局部上界。 -/
theorem continuousAt_local_bound {f : F → F} {x : F}
    (hx : ContinuousAt f x) :
    ∃ δ, 0 < δ ∧ ∃ M, ∀ y, abs (y - x) < δ → f y ≤ M := by
  cases hx 1 zero_lt_one with
  | intro δ hδ =>
    refine ⟨δ, hδ.left, abs (f x) + 1, ?_⟩
    intro y hy
    have hM : f x ≤ abs (f x) + 1 :=
      le_trans (f x) (abs (f x)) (abs (f x) + 1)
        (le_abs_self (f x)) (le_add_of_nonneg_right zero_le_one)
    cases em (y = x) with
    | inl hyx => rw [hyx]; exact hM
    | inr hyx =>
      have hlt : abs (f y - f x) < 1 := hδ.right y hyx hy
      have h1 : f y - f x < 1 := lt_of_le_of_lt (le_abs_self _) hlt
      have h2 : f y < f x + 1 := by
        have hh := add_lt_add_right h1 (f x)
        rw [Ring.sub_add_cancel, Ring.add_comm 1 (f x)] at hh
        exact hh
      exact le_of_lt (lt_of_lt_of_le h2
        (add_le_add_right (le_abs_self (f x)) 1))

/-- **局部正間隙**：若 `f x < M` 且 `f` 在 `x` 連續，則在 `x` 附近
    `f` 被某個嚴格小於 `M` 的常數 `C` 控制。 -/
theorem continuousAt_gap {f : F → F} {x M : F}
    (hx : ContinuousAt f x) (hxM : f x < M) :
    ∃ δ, 0 < δ ∧ ∃ C, C < M ∧ ∀ y, abs (y - x) < δ → f y ≤ C := by
  have hpos : 0 < M - f x := sub_pos hxM
  have hhalf : 0 < half (M - f x) := half_pos hpos
  cases hx (half (M - f x)) hhalf with
  | intro δ hδ =>
    refine ⟨δ, hδ.left, f x + half (M - f x), ?_, ?_⟩
    · have hh := add_lt_add_left (half_lt_self hpos) (f x)
      rw [Ring.add_comm (f x) (M - f x), Ring.sub_add_cancel] at hh
      exact hh
    · intro y hy
      have hC : f x ≤ f x + half (M - f x) :=
        le_add_of_nonneg_right (le_of_lt hhalf)
      cases em (y = x) with
      | inl hyx => rw [hyx]; exact hC
      | inr hyx =>
        have hlt : abs (f y - f x) < half (M - f x) := hδ.right y hyx hy
        have h1 : f y - f x < half (M - f x) :=
          lt_of_le_of_lt (le_abs_self _) hlt
        have h2 : f y < f x + half (M - f x) := by
          have hh := add_lt_add_right h1 (f x)
          rw [Ring.sub_add_cancel, Ring.add_comm (half (M - f x)) (f x)] at hh
          exact hh
        exact le_of_lt h2

/-- 可微 ⇒ 連續。 -/
theorem continuousAt_of_deriv {f : F → F} {a f' : F}
    (hf : HasDerivAt f a f') : ContinuousAt f a :=
  deriv_continuous hf

end LinearOrderedField

/-! ## 中間值定理（Real，第 6 步） -/

namespace RealAnalysis

open LinearOrderedField Ring CommRing Field

/-- **連續 ⇒ 有界**：在閉區間 `[a,b]` 上連續的實函數有上界。
    以「有界前段」集合的上確界配合局部有界性逐步延拓。 -/
theorem continuousOn_bddAbove {f : Real → Real} {a b : Real}
    (hab : a ≤ b) (hcont : ContinuousOn f a b) :
    ∃ B, ∀ x, a ≤ x → x ≤ b → f x ≤ B := by
  let S : Set Real := fun x => a ≤ x ∧ x ≤ b ∧
    ∃ B, ∀ y, a ≤ y → y ≤ x → f y ≤ B
  have haS : a ∈ S :=
    ⟨le_refl a, hab, f a, fun y hay hya => by
      rw [le_antisymm y a hya hay]; exact le_refl (f a)⟩
  have hSne : ∃ x, x ∈ S := ⟨a, haS⟩
  have hSbd : ∃ B, ∀ x ∈ S, x ≤ B := ⟨b, fun x hx => hx.right.left⟩
  cases completeness S hSne hSbd with
  | intro s hs =>
    have hSA : a ≤ s := hs.left a haS
    have hSB : s ≤ b := hs.right b (fun x hx => hx.right.left)
    have hbs : b ≤ s := by
      refine by_contra fun hnot => ?_
      have hsltb : s < b := by
        refine ⟨hSB, ?_⟩
        intro hsb
        exact hnot (by rw [hsb]; exact le_refl b)
      have hcs : ContinuousAt f s := hcont s hSA hSB
      cases continuousAt_local_bound hcs with
      | intro δ hδ =>
        cases hδ.right with
        | intro M hM =>
          have hdpos : 0 < min (b - s) δ := lt_min (sub_pos hsltb) hδ.left
          cases exists_lt_of_sup (half_pos hdpos) hSne hSbd hs with
          | intro x hx =>
            have hxS : x ∈ S := hx.left
            have hxlt : s - half (min (b - s) δ) < x := hx.right
            have hxs : x ≤ s := hs.left x hxS
            cases hxS.right.right with
            | intro Bx hBx =>
              let t : Real := s + half (min (b - s) δ)
              have hst : s < t := by
                dsimp [t]
                have hh := add_lt_add_left (half_pos hdpos) s
                rwa [Ring.add_zero] at hh
              have htle : t ≤ b := by
                dsimp [t]
                have h1 := add_lt_add_left (half_lt_self hdpos) s
                have h2 := add_le_add_left (min_le_left (b - s) δ) s
                have h3 : s + (b - s) = b := by
                  rw [Ring.add_comm s (b - s), Ring.sub_add_cancel]
                have h2' : s + min (b - s) δ ≤ b := by rwa [h3] at h2
                exact le_of_lt (lt_of_lt_of_le h1 h2')
              have htS : t ∈ S := by
                refine ⟨le_trans a s t hSA (le_of_lt hst), htle, ?_⟩
                refine ⟨max Bx M, ?_⟩
                intro y hay hyt
                cases le_total y x with
                | inl hyx =>
                  exact le_trans (f y) Bx (max Bx M)
                    (hBx y hay hyx) (le_max_left Bx M)
                | inr hxy =>
                  have hys_lo : s - half (min (b - s) δ) < y :=
                    lt_of_lt_of_le hxlt hxy
                  have hys_hi : y ≤ s + half (min (b - s) δ) := by
                    dsimp [t] at hyt; exact hyt
                  have h1 : y - s ≤ half (min (b - s) δ) := by
                    have hh := add_le_add_right hys_hi (-s)
                    rw [Ring.add_assoc, Ring.add_comm (half (min (b - s) δ)) (-s),
                      ← Ring.add_assoc, Ring.add_right_neg, Ring.zero_add] at hh
                    rwa [← Ring.sub_eq_add_neg] at hh
                  have h2 : s - y < half (min (b - s) δ) := by
                    have hh := add_lt_add_right hys_lo (half (min (b - s) δ))
                    rw [Ring.sub_add_cancel] at hh
                    have hh2 := add_lt_add_right hh (-y)
                    rw [Ring.add_assoc, Ring.add_comm (half (min (b - s) δ)) (-y),
                      ← Ring.add_assoc, Ring.add_right_neg, Ring.zero_add] at hh2
                    rwa [← Ring.sub_eq_add_neg] at hh2
                  have hlt : half (min (b - s) δ) < δ :=
                    lt_of_lt_of_le (half_lt_self hdpos) (min_le_right (b - s) δ)
                  have hyd : abs (y - s) < δ := by
                    cases le_total s y with
                    | inl hsy =>
                      rw [abs_of_nonneg (sub_nonneg hsy)]
                      exact lt_of_le_of_lt h1 hlt
                    | inr hys =>
                      rw [abs_sub_of_le hys]
                      exact lt_trans h2 hlt
                  exact le_trans (f y) M (max Bx M)
                    (hM y hyd) (le_max_right Bx M)
              exact lt_irrefl s (lt_of_lt_of_le hst (hs.left t htS))
    have hsb : s = b := le_antisymm s b hSB hbs
    have hcs : ContinuousAt f b := hcont b hab (le_refl b)
    cases continuousAt_local_bound hcs with
    | intro δ hδ =>
      cases hδ.right with
      | intro M hM =>
        have hbS : b ∈ S := by
          refine ⟨hab, le_refl b, ?_⟩
          cases exists_lt_of_sup (half_pos hδ.left) hSne hSbd hs with
          | intro x hx =>
            have hxS : x ∈ S := hx.left
            have hxlt : b - half δ < x := by
              have hh := hx.right
              rwa [hsb] at hh
            have hxs : x ≤ b := by
              rw [← hsb]; exact hs.left x hxS
            cases hxS.right.right with
            | intro Bx hBx =>
              refine ⟨max Bx M, ?_⟩
              intro y hay hyb
              cases le_total y x with
              | inl hyx =>
                exact le_trans (f y) Bx (max Bx M)
                  (hBx y hay hyx) (le_max_left Bx M)
              | inr hxy =>
                have hyl : b - half δ < y := lt_of_lt_of_le hxlt hxy
                have h2 : b - y < half δ := by
                  have hh := add_lt_add_right hyl (half δ)
                  rw [Ring.sub_add_cancel] at hh
                  have hh2 := add_lt_add_right hh (-y)
                  rw [Ring.add_assoc, Ring.add_comm (half δ) (-y),
                    ← Ring.add_assoc, Ring.add_right_neg, Ring.zero_add] at hh2
                  rwa [← Ring.sub_eq_add_neg] at hh2
                have hyd : abs (y - b) < δ := by
                  cases le_total b y with
                  | inl hby =>
                    have : y = b := le_antisymm y b hyb hby
                    rw [this, Ring.sub_self]
                    rw [show abs (0 : Real) = 0 from abs_of_nonneg (le_refl 0)]
                    exact hδ.left
                  | inr hyb' =>
                    rw [abs_sub_of_le hyb']
                    exact lt_trans h2 (half_lt_self hδ.left)
                exact le_trans (f y) M (max Bx M)
                  (hM y hyd) (le_max_right Bx M)
        cases hbS.right.right with
        | intro B hB => exact ⟨B, hB⟩

/-- **極值定理（上確界可達）**：在閉區間 `[a,b]` 上連續的實函數在某點取得最大值。 -/
theorem EVT {f : Real → Real} {a b : Real}
    (hab : a ≤ b) (hcont : ContinuousOn f a b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → f y ≤ f x := by
  cases continuousOn_bddAbove hab hcont with
  | intro B hB =>
    let R : Set Real := fun v => ∃ x, a ≤ x ∧ x ≤ b ∧ v = f x
    have hRne : ∃ v, v ∈ R := ⟨f a, a, le_refl a, hab, rfl⟩
    have hRbd : ∃ C, ∀ v ∈ R, v ≤ C :=
      ⟨B, fun v hv => by
        cases hv with
        | intro x hx =>
          rw [hx.right.right]
          exact hB x hx.left hx.right.left⟩
    cases completeness R hRne hRbd with
    | intro M hM =>
      have hattain : ∃ x, a ≤ x ∧ x ≤ b ∧ f x = M := by
        refine by_contra fun hno => ?_
        have hltM : ∀ x, a ≤ x → x ≤ b → f x < M := by
          intro x hax hxb
          have hle : f x ≤ M := hM.left (f x) ⟨x, hax, hxb, rfl⟩
          refine ⟨hle, ?_⟩
          intro heq
          exact hno ⟨x, hax, hxb, heq⟩
        let S : Set Real := fun x => a ≤ x ∧ x ≤ b ∧
          ∃ C, C < M ∧ ∀ y, a ≤ y → y ≤ x → f y ≤ C
        have haS : a ∈ S := by
          cases continuousAt_gap (hcont a (le_refl a) hab)
            (hltM a (le_refl a) hab) with
          | intro δ hδ =>
            cases hδ.right with
            | intro C hC =>
              refine ⟨le_refl a, hab, C, hC.left, ?_⟩
              intro y hay hya
              have heq : y = a := le_antisymm y a hya hay
              rw [heq]
              have h0 : abs (a - a) < δ := by
                rw [Ring.sub_self]
                rw [show abs (0 : Real) = 0 from abs_of_nonneg (le_refl 0)]
                exact hδ.left
              exact hC.right a h0
        have hSne : ∃ x, x ∈ S := ⟨a, haS⟩
        have hSbd : ∃ C, ∀ x ∈ S, x ≤ C := ⟨b, fun x hx => hx.right.left⟩
        cases completeness S hSne hSbd with
        | intro s hs =>
          have hSA : a ≤ s := hs.left a haS
          have hSB : s ≤ b := hs.right b (fun x hx => hx.right.left)
          have hbs : b ≤ s := by
            refine by_contra fun hnot => ?_
            have hsltb : s < b := by
              refine ⟨hSB, ?_⟩
              intro hsb
              exact hnot (by rw [hsb]; exact le_refl b)
            cases continuousAt_gap (hcont s hSA hSB) (hltM s hSA hSB) with
            | intro δ hδ =>
              cases hδ.right with
              | intro C hC =>
                have hdpos : 0 < min (b - s) δ := lt_min (sub_pos hsltb) hδ.left
                cases exists_lt_of_sup (half_pos hdpos) hSne hSbd hs with
                | intro x hx =>
                  have hxS : x ∈ S := hx.left
                  have hxlt : s - half (min (b - s) δ) < x := hx.right
                  have hxs : x ≤ s := hs.left x hxS
                  cases hxS.right.right with
                  | intro Bx hBx =>
                    let t : Real := s + half (min (b - s) δ)
                    have hst : s < t := by
                      dsimp [t]
                      have hh := add_lt_add_left (half_pos hdpos) s
                      rwa [Ring.add_zero] at hh
                    have htle : t ≤ b := by
                      dsimp [t]
                      have h1 := add_lt_add_left (half_lt_self hdpos) s
                      have h2 := add_le_add_left (min_le_left (b - s) δ) s
                      have h3 : s + (b - s) = b := by
                        rw [Ring.add_comm s (b - s), Ring.sub_add_cancel]
                      have h2' : s + min (b - s) δ ≤ b := by rwa [h3] at h2
                      exact le_of_lt (lt_of_lt_of_le h1 h2')
                    have htS : t ∈ S := by
                      refine ⟨le_trans a s t hSA (le_of_lt hst), htle, ?_⟩
                      refine ⟨max Bx C, max_lt hBx.left hC.left, ?_⟩
                      intro y hay hyt
                      cases le_total y x with
                      | inl hyx =>
                        exact le_trans (f y) Bx (max Bx C)
                          (hBx.right y hay hyx) (le_max_left Bx C)
                      | inr hxy =>
                        have hys_lo : s - half (min (b - s) δ) < y :=
                          lt_of_lt_of_le hxlt hxy
                        have hys_hi : y ≤ s + half (min (b - s) δ) := by
                          dsimp [t] at hyt; exact hyt
                        have h1 : y - s ≤ half (min (b - s) δ) := by
                          have hh := add_le_add_right hys_hi (-s)
                          rw [Ring.add_assoc,
                            Ring.add_comm (half (min (b - s) δ)) (-s),
                            ← Ring.add_assoc, Ring.add_right_neg,
                            Ring.zero_add] at hh
                          rwa [← Ring.sub_eq_add_neg] at hh
                        have h2 : s - y < half (min (b - s) δ) := by
                          have hh := add_lt_add_right hys_lo
                            (half (min (b - s) δ))
                          rw [Ring.sub_add_cancel] at hh
                          have hh2 := add_lt_add_right hh (-y)
                          rw [Ring.add_assoc,
                            Ring.add_comm (half (min (b - s) δ)) (-y),
                            ← Ring.add_assoc, Ring.add_right_neg,
                            Ring.zero_add] at hh2
                          rwa [← Ring.sub_eq_add_neg] at hh2
                        have hlt : half (min (b - s) δ) < δ :=
                          lt_of_lt_of_le (half_lt_self hdpos)
                            (min_le_right (b - s) δ)
                        have hyd : abs (y - s) < δ := by
                          cases le_total s y with
                          | inl hsy =>
                            rw [abs_of_nonneg (sub_nonneg hsy)]
                            exact lt_of_le_of_lt h1 hlt
                          | inr hys =>
                            rw [abs_sub_of_le hys]
                            exact lt_trans h2 hlt
                        exact le_trans (f y) C (max Bx C)
                          (hC.right y hyd) (le_max_right Bx C)
                    exact lt_irrefl s (lt_of_lt_of_le hst (hs.left t htS))
          have hsb : s = b := le_antisymm s b hSB hbs
          have hbS : b ∈ S := by
            cases continuousAt_gap (hcont b hab (le_refl b))
              (hltM b hab (le_refl b)) with
            | intro δ hδ =>
              cases hδ.right with
              | intro C hC =>
                refine ⟨hab, le_refl b, ?_⟩
                cases exists_lt_of_sup (half_pos hδ.left) hSne hSbd hs with
                | intro x hx =>
                  have hxS : x ∈ S := hx.left
                  have hxlt : b - half δ < x := by
                    have hh := hx.right
                    rwa [hsb] at hh
                  have hxs : x ≤ b := by
                    rw [← hsb]; exact hs.left x hxS
                  cases hxS.right.right with
                  | intro Bx hBx =>
                    refine ⟨max Bx C, max_lt hBx.left hC.left, ?_⟩
                    intro y hay hyb
                    cases le_total y x with
                    | inl hyx =>
                      exact le_trans (f y) Bx (max Bx C)
                        (hBx.right y hay hyx) (le_max_left Bx C)
                    | inr hxy =>
                      have hyl : b - half δ < y := lt_of_lt_of_le hxlt hxy
                      have h2 : b - y < half δ := by
                        have hh := add_lt_add_right hyl (half δ)
                        rw [Ring.sub_add_cancel] at hh
                        have hh2 := add_lt_add_right hh (-y)
                        rw [Ring.add_assoc, Ring.add_comm (half δ) (-y),
                          ← Ring.add_assoc, Ring.add_right_neg,
                          Ring.zero_add] at hh2
                        rwa [← Ring.sub_eq_add_neg] at hh2
                      have hyd : abs (y - b) < δ := by
                        cases le_total b y with
                        | inl hby =>
                          have heq : y = b := le_antisymm y b hyb hby
                          rw [heq, Ring.sub_self]
                          rw [show abs (0 : Real) = 0 from abs_of_nonneg (le_refl 0)]
                          exact hδ.left
                        | inr hyb' =>
                          rw [abs_sub_of_le hyb']
                          exact lt_trans h2 (half_lt_self hδ.left)
                      exact le_trans (f y) C (max Bx C)
                        (hC.right y hyd) (le_max_right Bx C)
          cases hbS.right.right with
          | intro C hC =>
            have hub : ∀ v ∈ R, v ≤ C := by
              intro v hv
              cases hv with
              | intro x hx =>
                rw [hx.right.right]
                exact hC.right x hx.left hx.right.left
            exact lt_irrefl C (lt_of_lt_of_le hC.left (hM.right C hub))
      cases hattain with
      | intro x hx =>
        exact ⟨x, hx.left, hx.right.left, fun y hay hyb => by
          rw [hx.right.right]
          exact hM.left (f y) ⟨y, hay, hyb, rfl⟩⟩

/-- **極值定理（下確界可達）**：在閉區間 `[a,b]` 上連續的實函數在某點取得最小值。 -/
theorem EVT_min {f : Real → Real} {a b : Real}
    (hab : a ≤ b) (hcont : ContinuousOn f a b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → f x ≤ f y := by
  cases EVT (f := fun x => -f x) hab
    (fun x hx hy => continuousAt_neg (hcont x hx hy)) with
  | intro x hx =>
    refine ⟨x, hx.left, hx.right.left, ?_⟩
    intro y hay hyb
    have hh := neg_le_neg (hx.right.right y hay hyb)
    rwa [Ring.neg_neg, Ring.neg_neg] at hh

/-- **Rolle 定理**：`g` 在 `[a,b]` 連續、在 `(a,b)` 可微且 `g a = g b`，
    則存在內點 `c` 使 `g' c = 0`。 -/
theorem rolle {g g' : Real → Real} {a b : Real}
    (hab : a < b) (hcont : ContinuousOn g a b)
    (hdiff : ∀ x, a < x → x < b → HasDerivAt g x (g' x))
    (hend : g a = g b) :
    ∃ c, a < c ∧ c < b ∧ g' c = 0 := by
  cases EVT hab.left hcont with
  | intro xM hxM =>
    cases EVT_min hab.left hcont with
    | intro xm hxm =>
      have hM : ∀ y, a ≤ y → y ≤ b → g y ≤ g xM := hxM.right.right
      have hm : ∀ y, a ≤ y → y ≤ b → g xm ≤ g y := hxm.right.right
      cases em (g xm = g xM) with
      | inl heqconst =>
        let c : Real := a + half (b - a)
        have hba : 0 < b - a := sub_pos hab
        have hca : a < c := by
          dsimp [c]
          have hh := add_lt_add_left (half_pos hba) a
          rwa [Ring.add_zero] at hh
        have hcb : c < b := by
          dsimp [c]
          have hh := add_lt_add_left (half_lt_self hba) a
          rw [Ring.add_comm a (b - a), Ring.sub_add_cancel] at hh
          exact hh
        have hconst : ∀ y, a ≤ y → y ≤ b → g y = g xM := by
          intro y hay hyb
          have h1 : g xm ≤ g y := hm y hay hyb
          have h2 : g y ≤ g xM := hM y hay hyb
          rw [heqconst] at h1
          exact le_antisymm (g y) (g xM) h2 h1
        have hcM : g c = g xM := hconst c (le_of_lt hca) (le_of_lt hcb)
        have hzero : HasDerivAt g c 0 := by
          unfold HasDerivAt
          intro ε hε
          let δ : Real := min (c - a) (b - c)
          have hδpos : 0 < δ := lt_min (sub_pos hca) (sub_pos hcb)
          refine ⟨δ, hδpos, ?_⟩
          intro x hx hd
          have hxab : a ≤ x ∧ x ≤ b := by
            constructor
            · cases le_total c x with
              | inl hcx => exact le_trans a c x (le_of_lt hca) hcx
              | inr hxc =>
                have h1 : c - x < δ := by
                  rw [abs_sub_of_le hxc] at hd
                  exact hd
                have h2 := lt_of_lt_of_le h1 (min_le_left (c - a) (b - c))
                exact le_of_lt (lt_of_sub_lt_sub h2)
            · cases le_total c x with
              | inl hcx =>
                have h1 : x - c < δ := by
                  rw [abs_of_nonneg (sub_nonneg hcx)] at hd
                  exact hd
                have h2 := lt_of_lt_of_le h1 (min_le_right (c - a) (b - c))
                have h3 := add_lt_add_right h2 c
                have h4 : (x - c) + c = x := Ring.sub_add_cancel x c
                have h5 : (b - c) + c = b := Ring.sub_add_cancel b c
                exact le_of_lt (by rwa [h4, h5] at h3)
              | inr hxc => exact le_trans x c b hxc (le_of_lt hcb)
          have hgx : g x = g c := by
            rw [hconst x hxab.left hxab.right, hcM]
          change abs ((g x - g c) / (x - c) - 0) < ε
          have hq0 : (g x - g c) / (x - c) = 0 := by
            rw [hgx, Ring.sub_self, Field.div_eq_mul_inv, Ring.zero_mul]
          rw [hq0]
          rw [Ring.sub_self, abs_of_nonneg (le_refl 0)]
          exact hε
        have hder := hdiff c hca hcb
        exact ⟨c, hca, hcb, lim_unique hder hzero⟩
      | inr hneconst =>
        have hmax : g a = g xM ∨ g a < g xM := by
          have hle : g a ≤ g xM := hM a (le_refl a) (le_of_lt hab)
          cases em (g a = g xM) with
          | inl heq => exact Or.inl heq
          | inr hne => exact Or.inr ⟨hle, hne⟩
        cases hmax with
        | inl heqmax =>
          have hltmin : g xm < g a := by
            have hle : g xm ≤ g a := hm a (le_refl a) (le_of_lt hab)
            refine ⟨hle, ?_⟩
            intro heq
            exact hneconst (heq.trans heqmax)
          have hxma : a < xm := by
            refine ⟨hxm.left, ?_⟩
            intro heq
            exact hltmin.right (by rw [heq])
          have hxmb : xm < b := by
            refine ⟨hxm.right.left, ?_⟩
            intro heq
            exact hltmin.right (by rw [heq]; exact hend.symm)
          have hMneg : ∀ y, a ≤ y → y ≤ b → -g y ≤ -g xm := by
            intro y hay hyb
            exact neg_le_neg (hm y hay hyb)
          have hloc := local_max_of_global (f := fun y => -g y)
            hxma hxmb hMneg rfl
          have hderneg : HasDerivAt (fun y => -g y) xm (-(g' xm)) :=
            deriv_neg (hdiff xm hxma hxmb)
          have hzero := fermat hloc hderneg
          have hg' : g' xm = 0 := by
            have hh := congrArg Neg.neg hzero
            rwa [Ring.neg_neg, Ring.neg_zero] at hh
          exact ⟨xm, hxma, hxmb, hg'⟩
        | inr hltM =>
          have hxMa : a < xM := by
            refine ⟨hxM.left, ?_⟩
            intro heq
            exact hltM.right (by rw [heq])
          have hxMb : xM < b := by
            refine ⟨hxM.right.left, ?_⟩
            intro heq
            exact hltM.right (by rw [heq]; exact hend)
          have hloc := local_max_of_global hxMa hxMb hM rfl
          have hzero := fermat hloc (hdiff xM hxMa hxMb)
          exact ⟨xM, hxMa, hxMb, hzero⟩

/-- **均值定理（MVT）**：`f` 在 `[a,b]` 連續、在 `(a,b)` 可微，則存在內點
    `c` 使 `f' c = (f b − f a)/(b − a)`。 -/
theorem MVT {f f' : Real → Real} {a b : Real}
    (hab : a < b) (hcont : ContinuousOn f a b)
    (hdiff : ∀ x, a < x → x < b → HasDerivAt f x (f' x)) :
    ∃ c, a < c ∧ c < b ∧ f' c = (f b - f a) / (b - a) := by
  let k : Real := (f b - f a) / (b - a)
  let g : Real → Real := fun x => f x - k * x
  let g' : Real → Real := fun x => f' x - k
  have hba_ne : b - a ≠ 0 := by
    intro h
    exact hab.right (Ring.sub_eq_zero h).symm
  have hk : k * (b - a) = f b - f a := by
    dsimp [k]
    exact div_mul_cancel (f b - f a) (b - a) hba_ne
  have hmul : k * b - k * a = f b - f a := by
    rw [← Ring.mul_sub k b a]
    exact hk
  have hgend : g a = g b := by
    dsimp [g]
    apply Ring.add_right_cancel (f a - k * a) (k * b) (f b - k * b)
    have hL : (f a - k * a) + k * b = f a + (k * b - k * a) := by
      rw [Ring.sub_eq_add_neg, Ring.add_assoc,
        Ring.add_comm (-(k * a)) (k * b), ← Ring.sub_eq_add_neg]
    rw [hL, Ring.sub_add_cancel, hmul]
    rw [Ring.add_comm (f a) (f b - f a), Ring.sub_add_cancel]
  have hcontg : ContinuousOn g a b := by
    intro x hax hxb
    dsimp [g]
    exact continuousAt_sub (hcont x hax hxb)
      (continuousAt_const_mul k (continuousAt_id x))
  have hdiffg : ∀ x, a < x → x < b → HasDerivAt g x (g' x) := by
    intro x hax hxb
    dsimp [g, g']
    have hkder : HasDerivAt (fun y => k * y) x k := by
      simpa [Ring.mul_one] using deriv_const_mul k (deriv_id x)
    exact deriv_sub (hdiff x hax hxb) hkder
  cases rolle hab hcontg hdiffg hgend with
  | intro c hc =>
    refine ⟨c, hc.left, hc.right.left, ?_⟩
    have hzero : g' c = 0 := hc.right.right
    dsimp [g'] at hzero
    have hh := congrArg (fun z => z + k) hzero
    rw [Ring.sub_add_cancel, Ring.zero_add] at hh
    exact hh

/-- **中間值定理**：`f` 在 `[a,b]` 連續、`f a ≤ c ≤ f b`，則存在 `x ∈ [a,b]` 使 `f x = c`。 -/
theorem IVT {f : Real → Real} {a b c : Real}
    (hab : a ≤ b) (hcont : ContinuousOn f a b)
    (hfa : f a ≤ c) (hfc : c ≤ f b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ f x = c := by
  let S : Set Real := fun x => a ≤ x ∧ x ≤ b ∧ f x ≤ c
  have hSne : ∃ x, x ∈ S := ⟨a, le_refl a, hab, hfa⟩
  have hSbd : ∃ B, ∀ x ∈ S, x ≤ B := ⟨b, fun x hx => hx.right.left⟩
  cases completeness S hSne hSbd with
  | intro s hs =>
    have hSA : a ≤ s := hs.left a ⟨le_refl a, hab, hfa⟩
    have hSB : s ≤ b := hs.right b (fun x hx => hx.right.left)
    have hfsle : f s ≤ c := by
      refine by_contra fun hnot => ?_
      have hcfs : c < f s := by
        have hle : c ≤ f s := by
          cases le_total (f s) c with
          | inl h => exact absurd h hnot
          | inr h => exact h
        refine ⟨hle, ?_⟩
        intro hceq
        exact hnot (by rw [hceq]; exact le_refl (f s))
      have hcsT : TendsTo f s (f s) := hcont s hSA hSB
      cases hcsT (f s - c) (sub_pos hcfs) with
      | intro δ hδ =>
        cases exists_lt_of_sup hδ.left hSne hSbd hs with
        | intro x hx =>
          have hxS : x ∈ S := hx.left
          have hxlt : s - δ < x := hx.right
          have hfx : f x ≤ c := hxS.right.right
          have hxs : x ≤ s := hs.left x hxS
          have hxne : x ≠ s := by
            intro heq
            have hfsx : f s = f x := by rw [heq]
            exact lt_irrefl c (lt_of_lt_of_le hcfs (by rw [hfsx]; exact hfx))
          have hxd : abs (x - s) < δ := by
            rw [abs_sub_of_le hxs]
            have h1 := add_lt_add_right hxlt δ
            rw [Ring.sub_add_cancel] at h1
            have h2 := add_lt_add_right h1 (-x)
            rw [Ring.add_assoc, Ring.add_comm δ (-x), ← Ring.add_assoc,
              Ring.add_right_neg, Ring.zero_add] at h2
            rwa [← Ring.sub_eq_add_neg] at h2
          have hlt2 := hδ.right x hxne hxd
          have hle1 : f s - c ≤ f s - f x := by
            have hh := add_le_add_left (neg_le_neg hfx) (f s)
            rwa [← Ring.sub_eq_add_neg, ← Ring.sub_eq_add_neg] at hh
          have hle2 : f s - f x ≤ abs (f x - f s) := by
            have heq : f s - f x = -(f x - f s) := by
              rw [Ring.neg_sub, Ring.sub_eq_add_neg, Ring.add_comm]
            rw [heq]
            exact neg_le_abs_self (f x - f s)
          exact lt_irrefl (f s - c)
            (lt_of_le_of_lt hle1 (lt_of_le_of_lt hle2 hlt2))
    have hcfsle : c ≤ f s := by
      refine by_contra fun hnot => ?_
      have hfsc : f s < c := by
        have hle : f s ≤ c := by
          cases le_total (f s) c with
          | inl h => exact h
          | inr h => exact absurd h hnot
        refine ⟨hle, ?_⟩
        intro hceq
        exact hnot (by rw [hceq]; exact le_refl c)
      have hcsT : TendsTo f s (f s) := hcont s hSA hSB
      cases hcsT (c - f s) (sub_pos hfsc) with
      | intro δ hδ =>
        cases em (s = b) with
        | inl hsb =>
          have hcle : c ≤ f s := by
            rw [← hsb] at hfc
            exact hfc
          exact lt_irrefl c (lt_of_le_of_lt hcle hfsc)
        | inr hne =>
          have hsltb : s < b := ⟨hSB, hne⟩
          have hdpos : 0 < min (b - s) δ := lt_min (sub_pos hsltb) hδ.left
          let x : Real := s + half (min (b - s) δ)
          have hsx : s < x := by
            dsimp [x]
            have hh := add_lt_add_left (half_pos hdpos) s
            rwa [Ring.add_zero] at hh
          have hxne : x ≠ s := by
            intro h
            exact lt_irrefl s (by rwa [h] at hsx)
          have hxbound : x ≤ b := by
            dsimp [x]
            have h1 := add_lt_add_left (half_lt_self hdpos) s
            have h2 := add_le_add_left (min_le_left (b - s) δ) s
            have h3 : s + (b - s) = b := by
              rw [Ring.add_comm s (b - s), Ring.sub_add_cancel]
            have h2' : s + min (b - s) δ ≤ b := by rwa [h3] at h2
            exact le_of_lt (lt_of_lt_of_le h1 h2')
          have hxd : abs (x - s) < δ := by
            have hxsub : x - s = half (min (b - s) δ) := by
              dsimp [x]
              apply Ring.add_right_cancel (a := s)
              rw [Ring.sub_add_cancel, Ring.add_comm (half (min (b - s) δ)) s]
            rw [hxsub, abs_of_nonneg (le_of_lt (half_pos hdpos))]
            exact lt_of_lt_of_le (half_lt_self hdpos) (min_le_right (b - s) δ)
          have hlt2 := hδ.right x hxne hxd
          have h1 : f x - f s < c - f s :=
            lt_of_le_of_lt (le_abs_self (f x - f s)) hlt2
          have hfxc : f x ≤ c := by
            have hh := add_lt_add_right h1 (f s)
            have hx' : (f x - f s) + f s = f x := Ring.sub_add_cancel (f x) (f s)
            have hc' : (c - f s) + f s = c := Ring.sub_add_cancel c (f s)
            rw [hx', hc'] at hh
            exact le_of_lt hh
          have hxS : x ∈ S :=
            ⟨le_trans a s x hSA (le_of_lt hsx), hxbound, hfxc⟩
          exact lt_irrefl s (lt_of_lt_of_le hsx (hs.left x hxS))
    exact ⟨s, hSA, hSB, le_antisymm (f s) c hfsle hcfsle⟩

end RealAnalysis

end Minilib
