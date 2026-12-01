/-
# Minilib.Sequence

數列極限 `SeqTendsTo` 與**單調收斂定理**。**本層零公理**。

- 數列極限的定義與代數（常數、和、負、唯一性）對任意有序域成立。
- `seq_inv_nat`：`1/(n+1) → 0`（Archimedean 性質）。
- **單調收斂定理**：遞增且有上界的實數列收斂到其上確界（完備性）；遞減版本取負號即得。
- **兩種極限的橋**：函數極限把收斂數列送到收斂數列（`tendsTo_seq`、`continuousAt_seq`）；
  在實數上反之亦然（`continuousAt_iff_seq`，連續的數列刻劃）。

函數極限 `TendsTo`（`Limits`）與數列極限是兩套定義：本庫沒有 Filter 抽象，
這是刻意的取捨（見 `doc/dev-guide.md` §4）；兩者由本檔的數列刻劃接起來。
-/

import Minilib.Real
import Minilib.Limits

set_option autoImplicit false

namespace Minilib

namespace LinearOrderedField

open Ring CommRing Field Real

variable {F : Type} [LinearOrderedField F]

attribute [local instance] Classical.propDecidable

/-- 數列 `u` 收斂到 `L`：`∀ ε > 0, ∃ N, ∀ n ≥ N, |uₙ − L| < ε`。 -/
def SeqTendsTo (u : Nat → F) (L : F) : Prop :=
  ∀ ε, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → abs (u n - L) < ε

theorem seq_const (c : F) : SeqTendsTo (fun _ => c) c :=
  fun ε hε => ⟨0, fun _ _ => by show abs (c - c) < ε; exact abs_sub_self_lt hε⟩

/-- 和的極限。 -/
theorem seq_add {u v : Nat → F} {L M : F} (hu : SeqTendsTo u L) (hv : SeqTendsTo v M) :
    SeqTendsTo (fun n => u n + v n) (L + M) := by
  intro ε hε
  obtain ⟨N1, h1⟩ := hu (half ε) (half_pos hε)
  obtain ⟨N2, h2⟩ := hv (half ε) (half_pos hε)
  refine ⟨(N1 + N2), fun n hn => ?_⟩
  have hs := add_lt_add_of_lt_of_le (h1 n (by omega)) (le_of_lt (h2 n (by omega)))
  rw [half_add] at hs
  show abs (u n + v n - (L + M)) < ε
  rw [CommRing.add_sub_add]
  exact lt_of_le_of_lt (abs_triangle _ _) hs

/-- 負的極限。 -/
theorem seq_neg {u : Nat → F} {L : F} (hu : SeqTendsTo u L) :
    SeqTendsTo (fun n => -u n) (-L) := by
  intro ε hε
  obtain ⟨N, h⟩ := hu ε hε
  refine ⟨N, fun n hn => ?_⟩
  have he : -u n - -L = -(u n - L) := by ring_ac
  show abs (-u n - -L) < ε
  rw [he, abs_neg]
  exact h n hn

/-- 輔助：`L < M` 時不可能同時收斂到 `L` 與 `M`。 -/
theorem seq_lt_false {u : Nat → F} {L M : F} (hLM : L < M)
    (hL : SeqTendsTo u L) (hM : SeqTendsTo u M) : False := by
  have hd : 0 < half (M - L) := half_pos (sub_pos hLM)
  obtain ⟨N1, h1⟩ := hL _ hd
  obtain ⟨N2, h2⟩ := hM _ hd
  have hn1 := h1 ((N1 + N2)) (by omega)
  have hn2 := h2 ((N1 + N2)) (by omega)
  have he : M - L = (u (N1 + N2) - L) + -(u (N1 + N2) - M) := by
    ring_ac_cancel_left (u (N1 + N2))
  have htri := abs_triangle (u (N1 + N2) - L) (-(u (N1 + N2) - M))
  rw [← he, abs_neg, abs_of_nonneg (le_of_lt (sub_pos hLM))] at htri
  have hs := add_lt_add_of_lt_of_le hn1 (le_of_lt hn2)
  rw [half_add] at hs
  exact lt_irrefl _ (lt_of_le_of_lt htri hs)

/-- **數列極限唯一**。 -/
theorem seq_unique {u : Nat → F} {L M : F} (hL : SeqTendsTo u L) (hM : SeqTendsTo u M) :
    L = M := by
  refine by_contra fun hne => ?_
  cases le_total L M with
  | inl h => exact seq_lt_false ⟨h, hne⟩ hL hM
  | inr h => exact seq_lt_false ⟨h, fun e => hne e.symm⟩ hM hL

/-- **夾擠定理（數列）**：`uₙ ≤ vₙ ≤ wₙ`，`uₙ → L` 且 `wₙ → L` ⇒ `vₙ → L`。 -/
theorem seq_squeeze {u v w : Nat → F} {L : F} (huv : ∀ n, u n ≤ v n) (hvw : ∀ n, v n ≤ w n)
    (hu : SeqTendsTo u L) (hw : SeqTendsTo w L) : SeqTendsTo v L := by
  intro ε hε
  obtain ⟨N1, h1⟩ := hu ε hε
  obtain ⟨N2, h2⟩ := hw ε hε
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have hlo := lt_of_abs_sub_lt_lo (h1 n (by omega))
  have hhi := lt_of_abs_sub_lt_hi (h2 n (by omega))
  exact abs_sub_lt_of_lt (lt_of_lt_of_le hlo (huv n)) (lt_of_le_of_lt (hvw n) hhi)

/-- 遞增數列：逐項遞增 ⇒ 整體遞增。 -/
theorem mono_le {u : Nat → F} (hmono : ∀ n, u n ≤ u (n + 1)) {m n : Nat} (h : m ≤ n) :
    u m ≤ u n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact le_refl _
  | succ k ih => exact le_trans _ _ _ (ih (by omega)) (hmono (m + k))

/-! ## 數列與函數極限的橋 -/

/-- **數列刻劃（函數極限 ⇒ 數列極限）**：`f x → L`（`x → a`），
    `uₙ → a` 且 `uₙ ≠ a`，則 `f(uₙ) → L`。 -/
theorem tendsTo_seq {f : F → F} {a L : F} (hf : TendsTo f a L) {u : Nat → F}
    (hu : SeqTendsTo u a) (hne : ∀ n, u n ≠ a) : SeqTendsTo (fun n => f (u n)) L := by
  intro ε hε
  obtain ⟨δ, hδ, hfδ⟩ := hf ε hε
  obtain ⟨N, hN⟩ := hu δ hδ
  exact ⟨N, fun n hn => hfδ (u n) (hne n) (hN n hn)⟩

/-- **連續 ⇒ 保持數列收斂**：`f` 在 `a` 連續、`uₙ → a`，則 `f(uₙ) → f(a)`
    （不需 `uₙ ≠ a`：`uₙ = a` 的項誤差為零）。 -/
theorem continuousAt_seq {f : F → F} {a : F} (hf : ContinuousAt f a) {u : Nat → F}
    (hu : SeqTendsTo u a) : SeqTendsTo (fun n => f (u n)) (f a) := by
  intro ε hε
  obtain ⟨δ, hδ, hfδ⟩ := hf ε hε
  obtain ⟨N, hN⟩ := hu δ hδ
  refine ⟨N, fun n hn => ?_⟩
  cases em (u n = a) with
  | inl h => show abs (f (u n) - f a) < ε; rw [h]; exact abs_sub_self_lt hε
  | inr h => exact hfδ (u n) h (hN n hn)

end LinearOrderedField

namespace RealAnalysis

open LinearOrderedField Ring CommRing Field Real

/-- **`1/(n+1) → 0`**（Archimedean 性質）。 -/
theorem seq_inv_nat : SeqTendsTo (fun n => inv (natCast n + 1)) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := archimedean (inv ε)
  refine ⟨N, fun n hn => ?_⟩
  have hd : inv ε < natCast n + 1 :=
    lt_trans (lt_of_lt_of_le hN (natCast_le_natCast hn)) (lt_add_one _)
  have hdpos : 0 < natCast n + 1 := lt_of_le_of_lt (natCast_nonneg n) (lt_add_one _)
  have hle : inv (natCast n + 1) ≤ ε := by
    have h := inv_le_inv (inv_pos hε) (le_of_lt hd)
    rwa [Field.inv_inv ε (Ne.symm hε.right)] at h
  have hlt : inv (natCast n + 1) < ε := ⟨hle, fun heq => hd.right (by
    rw [← heq, Field.inv_inv _ (Ne.symm hdpos.right)])⟩
  show abs (inv (natCast n + 1) - 0) < ε
  rw [sub_zero, abs_of_nonneg (le_of_lt (inv_pos hdpos))]
  exact hlt

/-- **單調收斂定理**：遞增且有上界的實數列收斂（極限為上確界，且是一個上界）。 -/
theorem monotone_convergence {u : Nat → Real} (hmono : ∀ n, u n ≤ u (n + 1))
    (hbd : ∃ B, ∀ n, u n ≤ B) : ∃ L, SeqTendsTo u L ∧ ∀ n, u n ≤ L := by
  let S : Set Real := fun v => ∃ n, v = u n
  have hSne : ∃ v, v ∈ S := ⟨u 0, 0, rfl⟩
  obtain ⟨B, hB⟩ := hbd
  have hSbd : ∃ b, ∀ v ∈ S, v ≤ b := ⟨B, fun v ⟨n, hv⟩ => by rw [hv]; exact hB n⟩
  obtain ⟨L, hL⟩ := completeness S hSne hSbd
  have hub : ∀ n, u n ≤ L := fun n => hL.left (u n) ⟨n, rfl⟩
  refine ⟨L, fun ε hε => ?_, hub⟩
  obtain ⟨x, ⟨N, hxN⟩, hx⟩ := exists_lt_of_sup (half_pos hε) hSne hSbd hL
  refine ⟨N, fun n hn => ?_⟩
  rw [hxN] at hx
  exact abs_sub_lt_of_mem (lt_of_lt_of_le hx (mono_le hmono hn))
    (le_trans _ _ _ (hub n) (le_of_lt (lt_add_of_pos (half_pos hε)))) (half_lt_self hε)

/-- **單調收斂定理（遞減版）**：遞減且有下界的實數列收斂。 -/
theorem antitone_convergence {u : Nat → Real} (hanti : ∀ n, u (n + 1) ≤ u n)
    (hbd : ∃ B, ∀ n, B ≤ u n) : ∃ L, SeqTendsTo u L ∧ ∀ n, L ≤ u n := by
  obtain ⟨B, hB⟩ := hbd
  obtain ⟨L, hL, hub⟩ := monotone_convergence (u := fun n => -u n)
    (fun n => neg_le_neg (hanti n)) ⟨-B, fun n => neg_le_neg (hB n)⟩
  refine ⟨-L, ?_, fun n => ?_⟩
  · have h := seq_neg hL
    simp only [neg_neg] at h
    exact h
  · have h := neg_le_neg (hub n)
    rwa [neg_neg] at h

/-- **連續的數列刻劃（反方向）**：若每個收斂到 `a` 的數列 `uₙ` 都使 `f(uₙ) → f(a)`，
    則 `f` 在 `a` 連續。反證：不連續時對每個 `n` 取 `|xₙ − a| < 1/(n+1)` 而
    `|f(xₙ) − f(a)| ≥ ε` 的點（`Classical.choose`），得到矛盾。 -/
theorem continuousAt_of_seq {f : Real → Real} {a : Real}
    (h : ∀ u : Nat → Real, SeqTendsTo u a → SeqTendsTo (fun n => f (u n)) (f a)) :
    ContinuousAt f a := by
  intro ε hε
  refine by_contra fun hno => ?_
  -- 不連續：每個 δ > 0 都有反例點
  have hbad : ∀ δ, 0 < δ → ∃ x, abs (x - a) < δ ∧ ε ≤ abs (f x - f a) := by
    intro δ hδ
    refine by_contra fun hx => hno ⟨δ, hδ, fun x _ hxd => ?_⟩
    refine by_contra fun hlt => hx ⟨x, hxd, le_of_not_lt hlt⟩
  have hpos : ∀ n : Nat, (0 : Real) < Field.inv (natCast n + 1) := fun n =>
    inv_pos (lt_of_le_of_lt (natCast_nonneg n) (lt_add_one _))
  let u : Nat → Real := fun n => Classical.choose (hbad _ (hpos n))
  have hu : ∀ n, abs (u n - a) < Field.inv (natCast n + 1) ∧ ε ≤ abs (f (u n) - f a) :=
    fun n => Classical.choose_spec (hbad _ (hpos n))
  have hconv : SeqTendsTo u a := by
    intro η hη
    obtain ⟨N, hN⟩ := seq_inv_nat η hη
    refine ⟨N, fun n hn => lt_trans (hu n).left ?_⟩
    have h1 := hN n hn
    rwa [sub_zero, abs_of_nonneg (le_of_lt (hpos n))] at h1
  obtain ⟨N, hN⟩ := h u hconv ε hε
  exact lt_irrefl _ (lt_of_lt_of_le (hN N (Nat.le_refl N)) (hu N).right)

/-- **連續的數列刻劃**：`f` 在 `a` 連續 ⇔ 每個 `uₙ → a` 都有 `f(uₙ) → f(a)`。 -/
theorem continuousAt_iff_seq {f : Real → Real} {a : Real} :
    ContinuousAt f a ↔
      ∀ u : Nat → Real, SeqTendsTo u a → SeqTendsTo (fun n => f (u n)) (f a) :=
  ⟨fun hf _ hu => continuousAt_seq hf hu, continuousAt_of_seq⟩

end RealAnalysis

end Minilib
