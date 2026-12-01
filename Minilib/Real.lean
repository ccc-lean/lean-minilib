/-
# Minilib.Real

實數 `Real` 的**直接公理化**，不從有理數構造。

## 公理清單（本層三條）
- `Real`：實數型別。
- `instLinearOrderedFieldReal`：實數是線性有序域（序公理見 `Order` 的類別欄位）。
- `completeness`：Dedekind 完備性（非空有上界集合有最小上界）。

內容：自然數嵌入 `natCast` 與字面值 `2..9`、Archimedean 性質、上確界刻劃、√2 的存在性。
-/

import Minilib.Order
import Minilib.Set

set_option autoImplicit false

namespace Minilib

/-- 實數型別（公理化）。 -/
axiom Real : Type

/-- 實數的有序域結構（公理）。 -/
axiom instLinearOrderedFieldReal : LinearOrderedField Real

attribute [instance] instLinearOrderedFieldReal

/-! ## 自然數嵌入 -/

/-- 自然數嵌入實數（遞迴定義，零新公理）。 -/
noncomputable def natCast : Nat → Real
  | 0 => 0
  | n + 1 => natCast n + 1

/-- 所有 `≥ 2` 的自然數字面值（`0`、`1` 由 `Zero`/`One` 實例提供）：
    `(n : Real)` 就是 `natCast n`，例如 `4 * a * c` 可直接書寫。 -/
noncomputable instance (n : Nat) : OfNat Real (n + 2) := ⟨natCast (n + 2)⟩

/-- Dedekind 完備性：非空且有上界的實數子集必有最小上界。 -/
axiom completeness (s : Set Real) :
    (∃ x, x ∈ s) → (∃ b, ∀ x ∈ s, x ≤ b) →
    ∃ L, (∀ x ∈ s, x ≤ L) ∧ (∀ b, (∀ x ∈ s, x ≤ b) → L ≤ b)

namespace Real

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
  exact (LinearOrderedField.sub_lt_self hε).right
    (LinearOrderedField.le_antisymm _ _ hcon2 (LinearOrderedField.sub_lt_self hε).left).symm

/-! ## √2 的存在性 -/

section SqrtTwo

open LinearOrderedField Ring CommRing Field

/-- `2 = 1 + 1`。 -/
theorem two_eq : (2 : Real) = 1 + 1 := by
  show natCast (1 + 1) = (1 : Real) + 1
  rw [natCast_add, natCast_one]

/-- `4 = 2 · 2`（字面值與乘法接軌的例子）。 -/
theorem four_eq : (4 : Real) = 2 * 2 := by
  show natCast (2 * 2) = natCast 2 * natCast 2
  rw [natCast_mul]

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

/-- √2 第一步：`L = sup S` 時 `L² < 2` 不可能——取 `δ = (2 − L²)/5`，
    則 `(L + δ)² < 2`，`L + δ ∈ S` 與 `L` 為上界矛盾。 -/
theorem sqrt2_not_lt {L : Real} (hL0 : 0 ≤ L)
    (hL : (∀ x ∈ sqrtTwoSet, x ≤ L) ∧ (∀ b, (∀ x ∈ sqrtTwoSet, x ≤ b) → L ≤ b)) :
    ¬ sq L < 2 := by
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
/-- √2 第二步：`L = sup S` 時 `L² > 2` 不可能——取 `η = (L² − 2)/(2L)`，
    由 sup 刻劃得 `x ∈ S` 且 `L − η < x`，推出 `x² > 2` 矛盾。 -/
theorem sqrt2_not_gt {L : Real} (hL0 : 0 ≤ L)
    (hSne : ∃ x, x ∈ sqrtTwoSet) (hSbd : ∃ b, ∀ y ∈ sqrtTwoSet, y ≤ b)
    (hL : (∀ x ∈ sqrtTwoSet, x ≤ L) ∧ (∀ b, (∀ x ∈ sqrtTwoSet, x ≤ b) → L ≤ b)) :
    ¬ 2 < sq L := by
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
    have hnotlt := sqrt2_not_lt hL0 hL
    have hnotgt := sqrt2_not_gt hL0 hSne hSbd hL
    refine ⟨L, ?_⟩
    exact le_antisymm (sq L) 2 (le_of_not_lt hnotgt) (le_of_not_lt hnotlt)

end SqrtTwo

open LinearOrderedField Ring CommRing Field in
/-- **Bernoulli 不等式**：`x ≥ −1` ⇒ `(1 + x)ⁿ ≥ 1 + n·x`。 -/
theorem bernoulli {x : Real} (hx : -1 ≤ x) (n : Nat) : 1 + natCast n * x ≤ npow (1 + x) n := by
  have h1x : 0 ≤ 1 + x := by
    have := add_le_add_left hx 1
    rwa [add_right_neg] at this
  induction n with
  | zero =>
    show 1 + (0 : Real) * x ≤ One.one
    rw [zero_mul, add_zero]; exact le_refl _
  | succ n ih =>
    -- `(1 + x)ⁿ⁺¹ ≥ (1 + nx)(1 + x) = 1 + (n+1)x + nx² ≥ 1 + (n+1)x`
    have h := mul_le_mul_right ih h1x
    rw [← npow_succ] at h
    refine le_trans _ _ _ ?_ h
    have e : (1 + natCast n * x) * (1 + x) = 1 + (natCast n + 1) * x + natCast n * (x * x) := by
      ring_ac
    rw [e]
    exact le_add_of_nonneg_right (mul_nonneg (natCast_nonneg n) (sq_nonneg x))

end Real

end Minilib
