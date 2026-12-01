/-
# Minilib.Series

實數**級數**與指數函數 `exp`。**本層零公理**。

- 部分和 `partialSum`、級數和 `HasSum u S`（部分和收斂到 `S`）；**等差數列求和** `gauss_sum`。
- 收斂判別：非負且部分和有界 ⇒ 收斂；**比較判別法**；**絕對收斂 ⇒ 收斂**（拆成正部與負部）；
  **比值判別法（1/2 版）**：從某項起 `2·uₙ₊₁ ≤ uₙ`（以不變量 `Sₙ + 2uₙ` 遞減證明，不需幾何級數）。
- **`exp x = Σ xⁿ/n!`**：收斂、`exp 0 = 1`、`x ≥ 0` 時 `exp x ≥ 1 + x`。

全部建立在 `Sequence` 的單調收斂定理上，不另做 Cauchy 數列。
刻意暫緩：`exp(x + y) = exp x · exp y`（需級數乘積）、`exp' = exp`（需逐項微分）。
-/

import Minilib.Sequence

set_option autoImplicit false

namespace Minilib

namespace Series

open LinearOrderedField Ring CommRing Field Real RealAnalysis

attribute [local instance] Classical.propDecidable

/-! ## 數列的兩個序性質 -/

/-- 數列每項 `≤ T` 且收斂到 `S` ⇒ `S ≤ T`。 -/
theorem lim_le_of_le {u : Nat → Real} {S T : Real} (h : ∀ n, u n ≤ T)
    (hu : SeqTendsTo u S) : S ≤ T := by
  refine by_contra fun hn => ?_
  have hlt : T < S := lt_of_not_ge hn
  obtain ⟨N, hN⟩ := hu (S - T) (sub_pos hlt)
  have h1 : S - u N < S - T :=
    lt_of_le_of_lt (by rw [sub_swap]; exact neg_le_abs_self _) (hN N (Nat.le_refl N))
  exact lt_irrefl _ (lt_of_le_of_lt (h N) (lt_of_sub_lt_sub h1))

/-- 遞增數列收斂到 `L` ⇒ 每項 `≤ L`。 -/
theorem le_lim_of_mono {u : Nat → Real} {L : Real} (hmono : ∀ n, u n ≤ u (n + 1))
    (hu : SeqTendsTo u L) (n : Nat) : u n ≤ L := by
  refine by_contra fun hn => ?_
  have hlt : L < u n := lt_of_not_ge hn
  obtain ⟨N, hN⟩ := hu (u n - L) (sub_pos hlt)
  have h1 : u (N + n) - L < u n - L :=
    lt_of_le_of_lt (le_abs_self _) (hN (N + n) (Nat.le_add_right N n))
  have h2 : u n ≤ u (N + n) := mono_le hmono (Nat.le_add_left n N)
  have h3 := add_lt_add_right h1 L
  rw [Ring.sub_add_cancel, Ring.sub_add_cancel] at h3
  exact lt_irrefl _ (lt_of_le_of_lt h2 h3)

/-! ## 部分和與級數和 -/

/-- 前 `n` 項和 `u₀ + ⋯ + uₙ₋₁`。 -/
noncomputable def partialSum (u : Nat → Real) : Nat → Real
  | 0 => 0
  | n + 1 => partialSum u n + u n

/-- 級數 `Σ uₙ` 的和是 `S`：部分和收斂到 `S`。 -/
def HasSum (u : Nat → Real) (S : Real) : Prop := SeqTendsTo (partialSum u) S

/-- 級數和唯一。 -/
theorem hasSum_unique {u : Nat → Real} {S T : Real} (hS : HasSum u S) (hT : HasSum u T) :
    S = T := seq_unique hS hT

/-- 非負項 ⇒ 部分和遞增。 -/
theorem partialSum_mono {u : Nat → Real} (h : ∀ n, 0 ≤ u n) (n : Nat) :
    partialSum u n ≤ partialSum u (n + 1) :=
  le_add_of_nonneg_right (h n)

/-- 逐項相等 ⇒ 部分和相等。 -/
theorem partialSum_congr {u v : Nat → Real} (h : ∀ n, u n = v n) (n : Nat) :
    partialSum u n = partialSum v n := by
  induction n with
  | zero => rfl
  | succ n ih => show partialSum u n + u n = partialSum v n + v n; rw [ih, h n]

/-- 部分和對減法線性。 -/
theorem partialSum_sub (u v : Nat → Real) (n : Nat) :
    partialSum (fun k => u k - v k) n = partialSum u n - partialSum v n := by
  induction n with
  | zero => show (0 : Real) = 0 - 0; rw [sub_self]
  | succ n ih =>
    show partialSum (fun k => u k - v k) n + (u n - v n)
      = partialSum u n + u n - (partialSum v n + v n)
    rw [ih]; ring_ac

/-- **非負且部分和有界 ⇒ 收斂**（單調收斂定理）。 -/
theorem hasSum_of_nonneg_bdd {u : Nat → Real} (h0 : ∀ n, 0 ≤ u n)
    (hB : ∃ B, ∀ n, partialSum u n ≤ B) : ∃ S, HasSum u S ∧ ∀ n, partialSum u n ≤ S :=
  monotone_convergence (partialSum_mono h0) hB

/-- **比較判別法**：`0 ≤ uₙ ≤ vₙ` 且 `Σ vₙ = T` ⇒ `Σ uₙ` 收斂，和 `≤ T`。 -/
theorem hasSum_of_le {u v : Nat → Real} {T : Real} (h0 : ∀ n, 0 ≤ u n)
    (hle : ∀ n, u n ≤ v n) (hv : HasSum v T) : ∃ S, HasSum u S ∧ S ≤ T := by
  have hv0 : ∀ n, 0 ≤ v n := fun n => le_trans _ _ _ (h0 n) (hle n)
  have hpart : ∀ n, partialSum u n ≤ partialSum v n := by
    intro n
    induction n with
    | zero => exact le_refl _
    | succ n ih => exact add_le_add ih (hle n)
  have hvT := le_lim_of_mono (partialSum_mono hv0) hv
  obtain ⟨S, hS, _⟩ := hasSum_of_nonneg_bdd h0 ⟨T, fun n => le_trans _ _ _ (hpart n) (hvT n)⟩
  exact ⟨S, hS, lim_le_of_le (fun n => le_trans _ _ _ (hpart n) (hvT n)) hS⟩

/-- **絕對收斂 ⇒ 收斂**：`Σ |uₙ|` 收斂 ⇒ `Σ uₙ` 收斂。
    拆成正部 `max uₙ 0` 與負部 `max (−uₙ) 0`，兩者都被 `|uₙ|` 控制。 -/
theorem hasSum_of_abs {u : Nat → Real} {T : Real}
    (habs : HasSum (fun n => LinearOrderedField.abs (u n)) T) : ∃ S, HasSum u S := by
  have hpos0 : ∀ n, 0 ≤ max (u n) 0 := fun n => le_max_right _ _
  have hneg0 : ∀ n, 0 ≤ max (-u n) 0 := fun n => le_max_right _ _
  have hposle : ∀ n, max (u n) 0 ≤ LinearOrderedField.abs (u n) :=
    fun n => max_le (le_abs_self _) (abs_nonneg _)
  have hnegle : ∀ n, max (-u n) 0 ≤ LinearOrderedField.abs (u n) :=
    fun n => max_le (neg_le_abs_self _) (abs_nonneg _)
  obtain ⟨P, hP, _⟩ := hasSum_of_le hpos0 hposle habs
  obtain ⟨Q, hQ, _⟩ := hasSum_of_le hneg0 hnegle habs
  have hsplit : ∀ n, max (u n) 0 - max (-u n) 0 = u n := by
    intro n
    cases le_total 0 (u n) with
    | inl h =>
      rw [max_eq_left h, max_eq_right (neg_nonpos h), sub_zero]
    | inr h =>
      rw [max_eq_right h, max_eq_left (neg_nonneg h), sub_eq_add_neg, zero_add, neg_neg]
  refine ⟨P - Q, ?_⟩
  have h := seq_add hP (seq_neg hQ)
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  have e : partialSum u n = partialSum (fun k => max (u k) 0) n
      + -partialSum (fun k => max (-u k) 0) n := by
    rw [← sub_eq_add_neg, ← partialSum_sub]
    exact (partialSum_congr (fun k => hsplit k) n).symm
  rw [e]
  exact hN n hn

/-- **比值判別法（1/2 版）**：非負項，且從第 `N` 項起 `2·uₙ₊₁ ≤ uₙ` ⇒ 收斂。
    不變量：`Sₙ + 2uₙ` 從 `N` 起遞減，所以部分和以 `S_N + 2u_N` 為上界。 -/
theorem hasSum_of_ratio_half {u : Nat → Real} (h0 : ∀ n, 0 ≤ u n) (N : Nat)
    (hr : ∀ n, N ≤ n → u (n + 1) + u (n + 1) ≤ u n) :
    ∃ S, HasSum u S ∧ ∀ n, partialSum u n ≤ S := by
  have hinv : ∀ k, partialSum u (N + k) + (u (N + k) + u (N + k))
      ≤ partialSum u N + (u N + u N) := by
    intro k
    induction k with
    | zero => exact le_refl _
    | succ k ih =>
      have h1 := hr (N + k) (Nat.le_add_right N k)
      have e : partialSum u (N + (k + 1)) + (u (N + (k + 1)) + u (N + (k + 1)))
          = partialSum u (N + k) + u (N + k) + (u (N + k + 1) + u (N + k + 1)) := rfl
      rw [e, add_assoc]
      refine le_trans _ _ _ (add_le_add_left (add_le_add_left h1 _) _) ?_
      exact ih
  refine hasSum_of_nonneg_bdd h0 ⟨partialSum u N + (u N + u N), fun n => ?_⟩
  have hB0 : partialSum u N ≤ partialSum u N + (u N + u N) :=
    le_add_of_nonneg_right (add_nonneg (h0 N) (h0 N))
  cases Nat.le_total n N with
  | inl hn => exact le_trans _ _ _ (mono_le (partialSum_mono h0) hn) hB0
  | inr hn =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact le_trans _ _ _ (le_add_of_nonneg_right (add_nonneg (h0 _) (h0 _))) (hinv k)

/-- **等差數列求和（Gauss）**：`2·(0 + 1 + ⋯ + n) = n(n + 1)`。 -/
theorem gauss_sum (n : Nat) :
    2 * partialSum (fun k => natCast k) (n + 1) = natCast n * (natCast n + 1) := by
  induction n with
  | zero =>
    show 2 * ((0 : Real) + natCast 0) = natCast 0 * (natCast 0 + 1)
    show 2 * ((0 : Real) + 0) = (0 : Real) * (0 + 1)
    rw [zero_add, mul_zero, zero_mul]
  | succ n ih =>
    show 2 * (partialSum (fun k => natCast k) (n + 1) + natCast (n + 1))
      = natCast (n + 1) * (natCast (n + 1) + 1)
    rw [left_distrib, ih]
    show natCast n * (natCast n + 1) + 2 * (natCast n + 1) = (natCast n + 1) * (natCast n + 1 + 1)
    rw [two_eq]; ring_ac

/-! ## 指數函數 `exp` -/

/-- `exp` 的第 `n` 項 `xⁿ/n!`（遞迴：`t₀ = 1`，`tₙ₊₁ = tₙ · x/(n+1)`）。 -/
noncomputable def expTerm (x : Real) : Nat → Real
  | 0 => 1
  | n + 1 => expTerm x n * x * inv (natCast n + 1)

theorem natCast_succ_pos (n : Nat) : (0 : Real) < natCast n + 1 :=
  lt_of_le_of_lt (natCast_nonneg n) (lt_add_one _)

/-- `x ≥ 0` ⇒ 每項非負。 -/
theorem expTerm_nonneg {x : Real} (hx : 0 ≤ x) (n : Nat) : 0 ≤ expTerm x n := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    exact mul_nonneg (mul_nonneg ih hx) (le_of_lt (inv_pos (natCast_succ_pos n)))

/-- `|xⁿ/n!| = |x|ⁿ/n!`。 -/
theorem abs_expTerm (x : Real) (n : Nat) :
    LinearOrderedField.abs (expTerm x n) = expTerm (LinearOrderedField.abs x) n := by
  induction n with
  | zero => exact abs_of_nonneg zero_le_one
  | succ n ih =>
    show LinearOrderedField.abs (expTerm x n * x * inv (natCast n + 1))
      = expTerm (LinearOrderedField.abs x) n * LinearOrderedField.abs x * inv (natCast n + 1)
    rw [LinearOrderedField.abs_mul, LinearOrderedField.abs_mul, ih,
      abs_of_nonneg (le_of_lt (inv_pos (natCast_succ_pos n)))]

/-- 比值條件：`y ≥ 0` 時，從某項起 `2·tₙ₊₁ ≤ tₙ`。 -/
theorem expTerm_ratio {y : Real} (hy : 0 ≤ y) :
    ∃ N, ∀ n, N ≤ n → expTerm y (n + 1) + expTerm y (n + 1) ≤ expTerm y n := by
  obtain ⟨N, hN⟩ := archimedean (y + y)
  refine ⟨N, fun n hn => ?_⟩
  have hpos := natCast_succ_pos n
  have hle : y + y ≤ natCast n + 1 :=
    le_of_lt (lt_trans (lt_of_lt_of_le hN (natCast_le_natCast hn)) (lt_add_one _))
  have hq : (y + y) * inv (natCast n + 1) ≤ 1 := by
    have h := mul_le_mul_right hle (le_of_lt (inv_pos hpos))
    rwa [Field.mul_inv_cancel _ (Ne.symm hpos.right)] at h
  have e : expTerm y (n + 1) + expTerm y (n + 1)
      = expTerm y n * ((y + y) * inv (natCast n + 1)) := by
    show expTerm y n * y * inv (natCast n + 1) + expTerm y n * y * inv (natCast n + 1) = _
    ring_ac
  rw [e]
  have h := mul_le_mul_left hq (expTerm y n) (expTerm_nonneg hy n)
  rwa [mul_one] at h

/-- **指數級數收斂**（對所有實數 `x`）：比值判別法＋絕對收斂。 -/
theorem exp_summable (x : Real) : ∃ S, HasSum (expTerm x) S := by
  have hy := abs_nonneg x
  obtain ⟨N, hN⟩ := expTerm_ratio hy
  obtain ⟨T, hT, _⟩ := hasSum_of_ratio_half (expTerm_nonneg hy) N hN
  have habs : HasSum (fun n => LinearOrderedField.abs (expTerm x n)) T := by
    have e : (fun n => LinearOrderedField.abs (expTerm x n)) = expTerm (LinearOrderedField.abs x) :=
      funext (abs_expTerm x)
    rw [e]; exact hT
  exact hasSum_of_abs habs

/-- **指數函數** `exp x = Σ xⁿ/n!`。 -/
noncomputable def exp (x : Real) : Real := Classical.choose (exp_summable x)

theorem hasSum_exp (x : Real) : HasSum (expTerm x) (exp x) :=
  Classical.choose_spec (exp_summable x)

/-- **`exp 0 = 1`**：除第一項外都是 0。 -/
theorem exp_zero : exp 0 = 1 := by
  have hps : ∀ n, partialSum (expTerm 0) (n + 1) = 1 := by
    intro n
    induction n with
    | zero => show (0 : Real) + 1 = 1; exact zero_add 1
    | succ n ih =>
      show partialSum (expTerm 0) (n + 1) + expTerm 0 n * 0 * inv (natCast n + 1) = 1
      rw [ih, mul_zero, zero_mul, add_zero]
  have h1 : HasSum (expTerm 0) 1 := by
    intro ε hε
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm, hps k]
    exact abs_sub_self_lt hε
  exact hasSum_unique (hasSum_exp 0) h1

/-- 前兩項：`1 + x`。 -/
theorem partialSum_expTerm_two (x : Real) : partialSum (expTerm x) 2 = 1 + x := by
  show (0 : Real) + 1 + 1 * x * inv (natCast 0 + 1) = 1 + x
  rw [zero_add, one_mul]
  show 1 + x * inv ((0 : Real) + 1) = 1 + x
  rw [zero_add, LinearOrderedField.inv_one, mul_one]

/-- **`x ≥ 0` ⇒ `1 + x ≤ exp x`**。 -/
theorem one_add_le_exp {x : Real} (hx : 0 ≤ x) : 1 + x ≤ exp x := by
  rw [← partialSum_expTerm_two]
  exact le_lim_of_mono (partialSum_mono (expTerm_nonneg hx)) (hasSum_exp x) 2

/-- `x ≥ 0` ⇒ `exp x ≥ 1 > 0`。 -/
theorem one_le_exp {x : Real} (hx : 0 ≤ x) : 1 ≤ exp x :=
  le_trans _ _ _ (le_add_of_nonneg_right hx) (one_add_le_exp hx)

end Series

end Minilib
