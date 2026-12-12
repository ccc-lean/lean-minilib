/-
# Minilib.FundamentalGroupPrep

**基本群的連續性工具**（v1.198 前置層）。本層不新增公理，依賴 `ProdTop`。

- 乘積定義域實值函數的 ε-δ 判準，及仿射、`min`、`max`、和、積、取負的連續性。
- **貼合引理**：一元版、乘積第二座標版、乘積第一座標版
  （在接縫兩側分別連續且相接，則整體連續）。
-/

import Minilib.ProdTop

set_option autoImplicit false

namespace Minilib

namespace TopSp

open Set LinearOrderedField Ring CommRing Field Real RealAnalysis

attribute [local instance] Classical.propDecidable

variable {α β : Type} {T : TopSpace α} {T' : TopSpace β}

/-! ## 連續性工具 -/

/-- 常函數連續。 -/
theorem continuous_const {c : α} : Continuous T' T (fun _ => c) :=
  fun V _ => by
    by_cases hc : c ∈ V
    · have e : preimage (fun _ : β => c) V = univ := Set.ext fun _ => ⟨fun _ => trivial, fun _ => hc⟩
      rw [e]; exact T'.open_univ
    · have e : preimage (fun _ : β => c) V = ∅ := Set.ext fun _ => ⟨fun h => absurd h hc, fun h => h.elim⟩
      rw [e]; exact T'.open_empty

/-- 實值函數在乘積上連續的 ε-δ 判準（盒子鄰域）。 -/
theorem continuous_prod_real {φ : Real × Real → Real}
    (h : ∀ a : Real × Real, ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ b : Real × Real,
      abs (b.1 - a.1) < δ → abs (b.2 - a.2) < δ → abs (φ b - φ a) < ε) :
    Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real) φ := by
  intro V hV p hp
  obtain ⟨ε, hε, hb⟩ := hV (φ p) hp
  obtain ⟨δ, hδ, hδ'⟩ := h p ε hε
  refine ⟨fun s => abs (s - p.1) < δ, fun t => abs (t - p.2) < δ, ?_, ?_,
    by show abs (p.1 - p.1) < δ; rw [sub_self, abs_of_nonneg (le_refl 0)]; exact hδ,
    by show abs (p.2 - p.2) < δ; rw [sub_self, abs_of_nonneg (le_refl 0)]; exact hδ, fun q hq1 hq2 => hb (φ q) (hδ' q hq1 hq2)⟩
  · exact Topology.isOpen_ball p.1 δ
  · exact Topology.isOpen_ball p.2 δ

/-- 連續蘊含逐點 ε-δ（乘積定義域、實值）。 -/
theorem eps_delta_of_continuous_prod_real {φ : Real × Real → Real}
    (hφ : Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real) φ)
    (a : Real × Real) {ε : Real} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ b : Real × Real, abs (b.1 - a.1) < δ → abs (b.2 - a.2) < δ →
      abs (φ b - φ a) < ε := by
  have hopen := hφ (fun y => abs (y - φ a) < ε) (Topology.isOpen_ball (φ a) ε)
  obtain ⟨A, B, hA, hB, haA, haB, hsub⟩ := hopen a (by
    show abs (φ a - φ a) < ε; rw [sub_self, abs_of_nonneg (le_refl 0)]; exact hε)
  obtain ⟨δ₁, hδ₁, hb₁⟩ := hA a.1 haA
  obtain ⟨δ₂, hδ₂, hb₂⟩ := hB a.2 haB
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun b hb1 hb2 => hsub b ?_ ?_⟩
  · exact hb₁ b.1 (by rw [dist_eq_abs]; exact lt_of_lt_of_le hb1 (min_le_left _ _))
  · exact hb₂ b.2 (by rw [dist_eq_abs]; exact lt_of_lt_of_le hb2 (min_le_right _ _))

/-- Lipschitz 型估計蘊含連續（乘積定義域、實值）。 -/
theorem continuous_prod_real_of_lip {φ : Real × Real → Real} {K : Real} (hK : 0 ≤ K)
    (h : ∀ a b : Real × Real, abs (φ b - φ a) ≤ K * abs (b.1 - a.1) + K * abs (b.2 - a.2)) :
    Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real) φ := by
  apply continuous_prod_real
  intro a ε hε
  have hK1 : (0 : Real) < K + 1 := by grind
  refine ⟨half ε * inv (K + 1), mul_pos (half_pos hε) (inv_pos hK1), fun b hb1 hb2 => ?_⟩
  have h1 : K * abs (b.1 - a.1) ≤ K * (half ε * inv (K + 1)) :=
    mul_le_mul_left (le_of_lt hb1) K hK
  have h2 : K * abs (b.2 - a.2) ≤ K * (half ε * inv (K + 1)) :=
    mul_le_mul_left (le_of_lt hb2) K hK
  have h3 : K * (half ε * inv (K + 1)) + K * (half ε * inv (K + 1)) < ε := by
    have h4 : K * inv (K + 1) < 1 := by
      have hh := mul_lt_mul_right (by grind : K < K + 1) (inv_pos hK1)
      rwa [Field.mul_inv_cancel (K + 1) (fun h => by rw [h] at hK1; exact lt_irrefl _ hK1)] at hh
    have h5 := half_pos hε
    have h6 : K * (half ε * inv (K + 1)) = half ε * (K * inv (K + 1)) := by grind
    rw [h6]
    have h7 : half ε * (K * inv (K + 1)) < half ε := by
      have := mul_lt_mul_left h4 h5
      rwa [mul_one] at this
    have h8 := half_add ε
    grind
  exact lt_of_le_of_lt (le_trans _ _ _ (h a b) (add_le_add h1 h2)) h3

/-- 仿射函數 `(s, t) ↦ a * s + b * t + c` 連續。 -/
theorem continuous_affine (a b c : Real) :
    Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real)
      (fun p : Real × Real => a * p.1 + b * p.2 + c) := by
  apply continuous_prod_real_of_lip (K := abs a + abs b) (by
    have := abs_nonneg a; have := abs_nonneg b; grind)
  intro p q
  have e : (a * q.1 + b * q.2 + c) - (a * p.1 + b * p.2 + c) = a * (q.1 - p.1) + b * (q.2 - p.2) := by
    grind
  rw [e]
  refine le_trans _ _ _ (abs_triangle _ _) ?_
  have h1 : abs (a * (q.1 - p.1)) = abs a * abs (q.1 - p.1) := abs_mul _ _
  have h2 : abs (b * (q.2 - p.2)) = abs b * abs (q.2 - p.2) := abs_mul _ _
  rw [h1, h2]
  have ha := abs_nonneg (q.1 - p.1)
  have hb := abs_nonneg (q.2 - p.2)
  have haa := abs_nonneg a
  have hbb := abs_nonneg b
  have u1 := mul_le_mul_left ha (abs b) hbb
  have u2 := mul_le_mul_left hb (abs a) haa
  grind

/-- `min` 的 Lipschitz 估計。 -/
theorem abs_min_sub_le (a b c d : Real) :
    abs (LinearOrderedField.min a b - LinearOrderedField.min c d) ≤ abs (a - c) + abs (b - d) := by
  unfold LinearOrderedField.min
  by_cases h1 : a ≤ b <;> by_cases h2 : c ≤ d <;> simp only [h1, h2, ite_true, ite_false] <;>
    grind [abs]

/-- 兩個連續實值函數的 `min` 連續（乘積定義域）。 -/
theorem continuous_min_prod {φ ψ : Real × Real → Real}
    (hφ : Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real) φ)
    (hψ : Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real) ψ) :
    Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real)
      (fun p => LinearOrderedField.min (φ p) (ψ p)) := by
  apply continuous_prod_real
  intro a ε hε
  obtain ⟨δ₁, hδ₁, hb₁⟩ := eps_delta_of_continuous_prod_real hφ a (half_pos hε)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := eps_delta_of_continuous_prod_real hψ a (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun b hb1 hb2 => ?_⟩
  have e1 := hb₁ b (lt_of_lt_of_le hb1 (min_le_left _ _)) (lt_of_lt_of_le hb2 (min_le_left _ _))
  have e2 := hb₂ b (lt_of_lt_of_le hb1 (min_le_right _ _)) (lt_of_lt_of_le hb2 (min_le_right _ _))
  have h8 := half_add ε
  exact lt_of_le_of_lt (abs_min_sub_le _ _ _ _) (by grind)

/-- 非負情形的乘積單調性。 -/
theorem mul_le_mul_of_nonneg {a b c d : Real} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  le_trans _ _ _ (mul_le_mul_right h1 hc) (mul_le_mul_left h2 b hb)

/-- 兩個連續實值函數的乘積連續（乘積定義域）。 -/
theorem continuous_mul_prod {φ ψ : Real × Real → Real}
    (hφ : Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real) φ)
    (hψ : Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real) ψ) :
    Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real)
      (fun p => φ p * ψ p) := by
  apply continuous_prod_real
  intro a ε hε
  -- 先讓 `ψ` 在附近有界，再控制兩項
  obtain ⟨δ₀, hδ₀, hb₀⟩ := eps_delta_of_continuous_prod_real hψ a zero_lt_one
  have hMpos : (0 : Real) < abs (ψ a) + 1 := by have := abs_nonneg (ψ a); grind
  obtain ⟨δ₁, hδ₁, hb₁⟩ := eps_delta_of_continuous_prod_real hφ a
    (mul_pos (half_pos hε) (inv_pos hMpos))
  obtain ⟨δ₂, hδ₂, hb₂⟩ := eps_delta_of_continuous_prod_real hψ a
    (mul_pos (half_pos hε) (inv_pos (by have := abs_nonneg (φ a); grind : (0:Real) < abs (φ a) + 1)))
  refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁ hδ₂), fun b hb1 hb2 => ?_⟩
  have g0 := hb₀ b (lt_of_lt_of_le hb1 (min_le_left _ _)) (lt_of_lt_of_le hb2 (min_le_left _ _))
  have g1 := hb₁ b (lt_of_lt_of_le hb1 (le_trans _ _ _ (min_le_right _ _) (min_le_left _ _)))
    (lt_of_lt_of_le hb2 (le_trans _ _ _ (min_le_right _ _) (min_le_left _ _)))
  have g2 := hb₂ b (lt_of_lt_of_le hb1 (le_trans _ _ _ (min_le_right _ _) (min_le_right _ _)))
    (lt_of_lt_of_le hb2 (le_trans _ _ _ (min_le_right _ _) (min_le_right _ _)))
  have hψb : abs (ψ b) ≤ abs (ψ a) + 1 := by grind [abs]
  have e : φ b * ψ b - φ a * ψ a = (φ b - φ a) * ψ b + φ a * (ψ b - ψ a) := by grind
  rw [e]
  refine lt_of_le_of_lt (abs_triangle _ _) ?_
  have t1 : abs ((φ b - φ a) * ψ b) < half ε := by
    rw [abs_mul]
    refine lt_of_le_of_lt (mul_le_mul_left hψb (abs (φ b - φ a)) (abs_nonneg _)) ?_
    have hh := mul_lt_mul_right g1 hMpos
    rwa [mul_assoc, inv_mul_cancel (abs (ψ a) + 1)
      (fun h => by rw [h] at hMpos; exact lt_irrefl _ hMpos), mul_one] at hh
  have t2 : abs (φ a * (ψ b - ψ a)) < half ε := by
    rw [abs_mul]
    have hφa : abs (φ a) ≤ abs (φ a) + 1 := by grind
    have hNpos : (0 : Real) < abs (φ a) + 1 := by have := abs_nonneg (φ a); grind
    refine lt_of_le_of_lt (mul_le_mul_right hφa (abs_nonneg _)) ?_
    have hh := mul_lt_mul_left g2 hNpos
    rwa [← mul_assoc, mul_comm (abs (φ a) + 1) (half ε), mul_assoc,
      Field.mul_inv_cancel (abs (φ a) + 1)
        (fun h => by rw [h] at hNpos; exact lt_irrefl _ hNpos), mul_one] at hh
  have h8 := half_add ε
  grind

/-- 兩個連續實值函數的和連續（乘積定義域）。 -/
theorem continuous_add_prod {φ ψ : Real × Real → Real}
    (hφ : Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real) φ)
    (hψ : Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real) ψ) :
    Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real)
      (fun p => φ p + ψ p) := by
  apply continuous_prod_real
  intro a ε hε
  obtain ⟨δ₁, hδ₁, hb₁⟩ := eps_delta_of_continuous_prod_real hφ a (half_pos hε)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := eps_delta_of_continuous_prod_real hψ a (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun b hb1 hb2 => ?_⟩
  have e1 := hb₁ b (lt_of_lt_of_le hb1 (min_le_left _ _)) (lt_of_lt_of_le hb2 (min_le_left _ _))
  have e2 := hb₂ b (lt_of_lt_of_le hb1 (min_le_right _ _)) (lt_of_lt_of_le hb2 (min_le_right _ _))
  have e : (φ b + ψ b) - (φ a + ψ a) = (φ b - φ a) + (ψ b - ψ a) := by grind
  rw [e]
  have h8 := half_add ε
  exact lt_of_le_of_lt (abs_triangle _ _) (by grind)

/-- 一元仿射函數 `t ↦ a * t + b` 連續。 -/
theorem continuous_affine_one (a b : Real) :
    Continuous (metricTop Real Real) (metricTop Real Real) (fun t => a * t + b) := by
  intro V hV
  rw [show (metricTop Real Real).IsOpen (preimage (fun t => a * t + b) V) ↔
    Topology.IsOpen (F := Real) (fun t => (fun t => a * t + b) t ∈ V) from Iff.rfl]
  exact (Topology.continuous_iff_isOpen_preimage).mp
    (fun t => continuousAt_add (continuousAt_mul (continuousAt_const a t) (continuousAt_id t))
      (continuousAt_const b t)) V hV

/-- `{t | t < c}` 是開集。 -/
theorem isOpen_lt (c : Real) : (metricTop Real Real).IsOpen (fun t => t < c) := by
  intro x hx
  exact ⟨c - x, sub_pos hx, fun y hy => by rw [dist_eq_abs] at hy; show y < c; grind [abs]⟩

/-- `{t | c < t}` 是開集。 -/
theorem isOpen_gt (c : Real) : (metricTop Real Real).IsOpen (fun t => c < t) := by
  intro x hx
  exact ⟨x - c, sub_pos hx, fun y hy => by rw [dist_eq_abs] at hy; show c < y; grind [abs]⟩

/-- **貼合引理（一元）**：在 `c` 兩側分別連續且在 `c` 相接，則整體連續。 -/
theorem continuous_paste_one {f g : Real → α} {c : Real}
    (hf : Continuous (metricTop Real Real) T f) (hg : Continuous (metricTop Real Real) T g)
    (hfg : f c = g c) :
    Continuous (metricTop Real Real) T (fun t => if t ≤ c then f t else g t) := by
  intro V hV x hx
  by_cases hxc : x ≤ c
  · by_cases hxlt : x < c
    · have hx' : x ∈ preimage f V := by
        have : (if x ≤ c then f x else g x) ∈ V := hx
        rwa [ite_eq_left hxc] at this
      obtain ⟨δ, hδ, hb⟩ := hf V hV x hx'
      refine ⟨min δ (c - x), lt_min hδ (sub_pos hxlt), fun y hy => ?_⟩
      rw [dist_eq_abs] at hy
      have hy1 : abs (y - x) < δ := lt_of_lt_of_le hy (min_le_left _ _)
      have hy2 : y ≤ c := by
        have := lt_of_lt_of_le hy (min_le_right _ _); grind [abs]
      show (if y ≤ c then f y else g y) ∈ V
      rw [ite_eq_left hy2]
      exact hb y (by rw [dist_eq_abs]; exact hy1)
    · have hxc' : x = c := le_antisymm _ _ hxc (le_of_not_lt hxlt)
      have hx' : x ∈ preimage f V := by
        have : (if x ≤ c then f x else g x) ∈ V := hx
        rwa [ite_eq_left hxc] at this
      have hfc : f c ∈ V := by have h := hx'; rw [hxc'] at h; exact h
      have hx'' : x ∈ preimage g V := by rw [hxc']; show g c ∈ V; rwa [← hfg]
      obtain ⟨δ₁, hδ₁, hb₁⟩ := hf V hV x hx'
      obtain ⟨δ₂, hδ₂, hb₂⟩ := hg V hV x hx''
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy => ?_⟩
      rw [dist_eq_abs] at hy
      show (if y ≤ c then f y else g y) ∈ V
      by_cases hyc : y ≤ c
      · rw [ite_eq_left hyc]
        exact hb₁ y (by rw [dist_eq_abs]; exact lt_of_lt_of_le hy (min_le_left _ _))
      · rw [ite_eq_right hyc]
        exact hb₂ y (by rw [dist_eq_abs]; exact lt_of_lt_of_le hy (min_le_right _ _))
  · have hxgt : c < x := lt_of_not_ge hxc
    have hx' : x ∈ preimage g V := by
      have : (if x ≤ c then f x else g x) ∈ V := hx
      rwa [ite_eq_right hxc] at this
    obtain ⟨δ, hδ, hb⟩ := hg V hV x hx'
    refine ⟨min δ (x - c), lt_min hδ (sub_pos hxgt), fun y hy => ?_⟩
    rw [dist_eq_abs] at hy
    have hy1 : abs (y - x) < δ := lt_of_lt_of_le hy (min_le_left _ _)
    have hy2 : ¬ y ≤ c := by
      have := lt_of_lt_of_le hy (min_le_right _ _); grind [abs]
    show (if y ≤ c then f y else g y) ∈ V
    rw [ite_eq_right hy2]
    exact hb y (by rw [dist_eq_abs]; exact hy1)

/-- **貼合引理（乘積、第二座標）**：在 `t = c` 兩側分別連續且相接，則整體連續。 -/
theorem continuous_paste_snd {Tβ : TopSpace β} {H₁ H₂ : β × Real → α} {c : Real}
    (h₁ : Continuous (prodTop Tβ (metricTop Real Real)) T H₁)
    (h₂ : Continuous (prodTop Tβ (metricTop Real Real)) T H₂)
    (h12 : ∀ z, H₁ (z, c) = H₂ (z, c)) :
    Continuous (prodTop Tβ (metricTop Real Real)) T
      (fun p => if p.2 ≤ c then H₁ p else H₂ p) := by
  intro V hV p hp
  by_cases hpc : p.2 ≤ c
  · by_cases hplt : p.2 < c
    · have hp' : p ∈ preimage H₁ V := by
        have : (if p.2 ≤ c then H₁ p else H₂ p) ∈ V := hp
        rwa [ite_eq_left hpc] at this
      obtain ⟨A, B, hA, hB, hpA, hpB, hsub⟩ := h₁ V hV p hp'
      refine ⟨A, B ∩ (fun t => t < c), hA, (metricTop Real Real).open_inter _ _ hB (isOpen_lt c),
        hpA, ⟨hpB, hplt⟩, fun q hqA hqB => ?_⟩
      show (if q.2 ≤ c then H₁ q else H₂ q) ∈ V
      rw [ite_eq_left (le_of_lt hqB.2)]
      exact hsub q hqA hqB.1
    · have hpeq : p.2 = c := le_antisymm _ _ hpc (le_of_not_lt hplt)
      have hp' : p ∈ preimage H₁ V := by
        have : (if p.2 ≤ c then H₁ p else H₂ p) ∈ V := hp
        rwa [ite_eq_left hpc] at this
      have hp'' : p ∈ preimage H₂ V := by
        have e : p = (p.1, c) := by rw [← hpeq]
        have h1 : H₁ (p.1, c) ∈ V := by rw [← e]; exact hp'
        rw [e]; show H₂ (p.1, c) ∈ V; rwa [← h12 p.1]
      obtain ⟨A₁, B₁, hA₁, hB₁, hpA₁, hpB₁, hsub₁⟩ := h₁ V hV p hp'
      obtain ⟨A₂, B₂, hA₂, hB₂, hpA₂, hpB₂, hsub₂⟩ := h₂ V hV p hp''
      refine ⟨A₁ ∩ A₂, B₁ ∩ B₂, Tβ.open_inter _ _ hA₁ hA₂,
        (metricTop Real Real).open_inter _ _ hB₁ hB₂, ⟨hpA₁, hpA₂⟩, ⟨hpB₁, hpB₂⟩,
        fun q hqA hqB => ?_⟩
      show (if q.2 ≤ c then H₁ q else H₂ q) ∈ V
      by_cases hqc : q.2 ≤ c
      · rw [ite_eq_left hqc]; exact hsub₁ q hqA.1 hqB.1
      · rw [ite_eq_right hqc]; exact hsub₂ q hqA.2 hqB.2
  · have hpgt : c < p.2 := lt_of_not_ge hpc
    have hp' : p ∈ preimage H₂ V := by
      have : (if p.2 ≤ c then H₁ p else H₂ p) ∈ V := hp
      rwa [ite_eq_right hpc] at this
    obtain ⟨A, B, hA, hB, hpA, hpB, hsub⟩ := h₂ V hV p hp'
    refine ⟨A, B ∩ (fun t => c < t), hA, (metricTop Real Real).open_inter _ _ hB (isOpen_gt c),
      hpA, ⟨hpB, hpgt⟩, fun q hqA hqB => ?_⟩
    show (if q.2 ≤ c then H₁ q else H₂ q) ∈ V
    rw [ite_eq_right (fun h => hqB.2.2 (le_antisymm _ _ hqB.2.1 h))]
    exact hsub q hqA hqB.1

/-- **貼合引理（乘積、第一座標）**：由第二座標版經交換座標得到。 -/
theorem continuous_paste_fst {H₁ H₂ : Real × Real → α} {c : Real}
    (h₁ : Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) T H₁)
    (h₂ : Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) T H₂)
    (h12 : ∀ t, H₁ (c, t) = H₂ (c, t)) :
    Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) T
      (fun p => if p.1 ≤ c then H₁ p else H₂ p) := by
  have hswap : Continuous (prodTop (metricTop Real Real) (metricTop Real Real))
      (prodTop (metricTop Real Real) (metricTop Real Real)) (fun p : Real × Real => (p.2, p.1)) :=
    continuous_pair (continuous_snd _ _) (continuous_fst _ _)
  have key := continuous_paste_snd (Tβ := metricTop Real Real)
    (H₁ := fun p : Real × Real => H₁ (p.2, p.1)) (H₂ := fun p : Real × Real => H₂ (p.2, p.1))
    (continuous_comp hswap h₁) (continuous_comp hswap h₂) (fun z => h12 z)
  exact continuous_comp hswap key

/-- `t ↦ t - a` 連續。 -/
theorem continuous_sub_const (a : Real) :
    Continuous (metricTop Real Real) (metricTop Real Real) (fun t => t - a) := by
  have e : (fun t => t - a) = (fun t => 1 * t + -a) := funext fun t => by grind
  rw [e]; exact continuous_affine_one 1 (-a)

/-- `t ↦ a - t` 連續。 -/
theorem continuous_const_sub (a : Real) :
    Continuous (metricTop Real Real) (metricTop Real Real) (fun t => a - t) := by
  have e : (fun t => a - t) = (fun t => -1 * t + a) := funext fun t => by grind
  rw [e]; exact continuous_affine_one (-1) a


end TopSp

end Minilib
