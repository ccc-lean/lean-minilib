/-
# Minilib.FundamentalGroup

**道路同倫與基本群**。本層不新增公理（用既有 `Real`／`em`；完備性只經
`ProdTop` 的依賴鏈進入，基本群本身的證明不用完備性），依賴 `ProdTop`。

採用 **Moore 道路**：道路帶一個長度 `L ≥ 0`，`t ≤ 0` 時停在起點、
`t ≥ L` 時停在終點。好處是串接的結合律與單位元律**逐點相等**，
不需要重參數化同倫；只有逆元律需要真正的同倫（沿原路走一半再折返）。

- `Path T x y`：Moore 道路；`constPath`、`Path.concat`（串接）、`Path.reverse`（反向）。
- `PathHomotopic p q`：固定端點的同倫（同倫參數 `s`、道路參數 `t`，
  `H` 在乘積拓樸下連續）；證明它是等價關係，且與串接相容
  （等待時間不影響同倫類：`delay_homotopic`）。
- **`FundamentalGroup T x`**：基點 `x` 的迴路同倫類（`Quotient`），
  並給出 `Group` 實例——**基本群是群**（`fundamentalGroup_group`）。
- **可縮空間的基本群平凡**（`fundamentalGroup_trivial_of_contractible`），
  特別是 `π₁(ℝ)` 平凡（`fundamentalGroup_real_trivial`，直線同倫）。
- 連續映射誘導基本群同態（`mapFundamentalGroup` 保乘法與單位元）。

限制（誠實範圍）：未算 `π₁(S¹) ≅ ℤ`（需要覆疊空間／提升引理，
roadmap v1.198 只要求「道路同倫；基本群是群」）；未做基點變換同構、
Van Kampen；凸子集版本以 `ℝ` 本身與一般可縮空間陳述，未對子型別陳述。
-/

import Minilib.FundamentalGroupPrep

set_option autoImplicit false

namespace Minilib

namespace TopSp

open Set LinearOrderedField Ring CommRing Field Real RealAnalysis

attribute [local instance] Classical.propDecidable

variable {α β : Type} {T : TopSpace α} {T' : TopSpace β}

/-! ## Moore 道路 -/

/-- **Moore 道路**：長度 `length ≥ 0`，`t ≤ 0` 停在起點 `x`，`t ≥ length` 停在終點 `y`。 -/
structure Path (T : TopSpace α) (x y : α) where
  toFun : Real → α
  length : Real
  length_nonneg : 0 ≤ length
  cont : Continuous (metricTop Real Real) T toFun
  start : ∀ t, t ≤ 0 → toFun t = x
  finish : ∀ t, length ≤ t → toFun t = y

namespace Path

variable {x y z w : α}

/-- 常值道路（長度 0）。 -/
noncomputable def constPath (T : TopSpace α) (x : α) : Path T x x where
  toFun := fun _ => x
  length := 0
  length_nonneg := le_refl 0
  cont := continuous_const
  start := fun _ _ => rfl
  finish := fun _ _ => rfl

/-- **串接**：先走 `p`（長度 `p.length`），再走 `q`；總長度相加。 -/
noncomputable def concat (p : Path T x y) (q : Path T y z) : Path T x z where
  toFun := fun t => if t ≤ p.length then p.toFun t else q.toFun (t - p.length)
  length := p.length + q.length
  length_nonneg := by have := p.length_nonneg; have := q.length_nonneg; grind
  cont := continuous_paste_one p.cont
    (continuous_comp (continuous_sub_const p.length) q.cont)
    (by rw [show p.length - p.length = 0 by grind,
      q.start 0 (le_refl 0), p.finish p.length (le_refl _)])
  start := fun t ht => by
    rw [ite_eq_left (le_trans _ _ _ ht p.length_nonneg)]; exact p.start t ht
  finish := fun t ht => by
    by_cases htp : t ≤ p.length
    · rw [ite_eq_left htp]
      have hql : q.length ≤ 0 := by grind
      have hyz : y = z := (q.start 0 (le_refl 0)).symm.trans (q.finish 0 hql)
      have hpt : p.length ≤ t := by have := q.length_nonneg; grind
      rw [le_antisymm _ _ htp hpt]; exact (p.finish _ (le_refl _)).trans hyz
    · rw [ite_eq_right htp]; exact q.finish _ (by grind)

/-- **反向道路**：沿 `p` 倒著走。 -/
noncomputable def reverse (p : Path T x y) : Path T y x where
  toFun := fun t => p.toFun (p.length - t)
  length := p.length
  length_nonneg := p.length_nonneg
  cont := continuous_comp (continuous_const_sub p.length) p.cont
  start := fun t ht => p.finish _ (by grind)
  finish := fun t ht => p.start _ (by grind)

/-- **延遲**：先在起點等 `a ≥ 0`，再走 `p`。 -/
noncomputable def delay (p : Path T x y) {a : Real} (ha : 0 ≤ a) : Path T x y where
  toFun := fun t => p.toFun (t - a)
  length := p.length + a
  length_nonneg := by have := p.length_nonneg; grind
  cont := continuous_comp (continuous_sub_const a) p.cont
  start := fun t ht => p.start _ (by grind)
  finish := fun t ht => p.finish _ (by grind)

/-- 串接結合律（逐點相等，Moore 道路的優點）。 -/
theorem concat_assoc (p : Path T x y) (q : Path T y z) (r : Path T z w) :
    (p.concat q).concat r = p.concat (q.concat r) := by
  obtain ⟨pf, pl, _pln, _pc, _ps, _pf⟩ := p
  obtain ⟨qf, ql, _qln, _qc, _qs, _qf⟩ := q
  obtain ⟨rf, rl, _rln, _rc, _rs, _rf⟩ := r
  simp only [concat, Path.mk.injEq]
  refine ⟨funext fun t => ?_, by grind⟩
  by_cases h1 : t ≤ pl + ql
  · rw [ite_eq_left h1]
    by_cases h2 : t ≤ pl
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_left (by grind : t - pl ≤ ql)]
  · rw [ite_eq_right h1, ite_eq_right (by grind : ¬ t ≤ pl), ite_eq_right (by grind : ¬ t - pl ≤ ql)]
    congr 1; grind

/-- 左單位元：常值道路串接 `p` 等於 `p`（逐點相等）。 -/
theorem const_concat (p : Path T x y) : (constPath T x).concat p = p := by
  obtain ⟨pf, pl, _pln, _pc, ps, _pf⟩ := p
  simp only [concat, constPath, Path.mk.injEq]
  refine ⟨funext fun t => ?_, by grind⟩
  by_cases h : t ≤ 0
  · simp only [h, ite_true]; exact (ps t h).symm
  · simp only [h, ite_false]; congr 1; grind

/-- 右單位元：`p` 串接常值道路等於 `p`（逐點相等）。 -/
theorem concat_const (p : Path T x y) : p.concat (constPath T y) = p := by
  obtain ⟨pf, pl, _pln, _pc, _ps, pf'⟩ := p
  simp only [concat, constPath, Path.mk.injEq]
  refine ⟨funext fun t => ?_, by grind⟩
  by_cases h : t ≤ pl
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; exact (pf' t (le_of_lt (lt_of_not_ge h))).symm

/-- 反向的反向是原道路。 -/
theorem reverse_reverse (p : Path T x y) : p.reverse.reverse = p := by
  obtain ⟨pf, pl, _pln, _pc, _ps, _pf⟩ := p
  simp only [reverse, Path.mk.injEq]
  exact ⟨funext fun t => by congr 1; grind, trivial⟩

end Path


/-! ## 同倫 -/

/-- 把參數夾進 `[0, 1]`。 -/
noncomputable def clamp01 (s : Real) : Real :=
  LinearOrderedField.min (LinearOrderedField.max s 0) 1

theorem clamp01_nonneg (s : Real) : 0 ≤ clamp01 s := by
  unfold clamp01 LinearOrderedField.min
  by_cases h : LinearOrderedField.max s 0 ≤ 1
  · rw [ite_eq_left h]; exact le_max_right s 0
  · rw [ite_eq_right h]; exact le_of_lt zero_lt_one

theorem clamp01_le_one (s : Real) : clamp01 s ≤ 1 := min_le_right _ _

theorem clamp01_of_mem {s : Real} (h0 : 0 ≤ s) (h1 : s ≤ 1) : clamp01 s = s := by
  unfold clamp01
  rw [max_eq_left h0]
  unfold LinearOrderedField.min
  rw [ite_eq_left h1]

theorem clamp01_zero : clamp01 0 = 0 := clamp01_of_mem (le_refl 0) (le_of_lt zero_lt_one)

theorem clamp01_one : clamp01 1 = 1 := clamp01_of_mem (le_of_lt zero_lt_one) (le_refl 1)

/-- `max` 的 Lipschitz 估計。 -/
theorem abs_max_sub_le (a b c d : Real) :
    abs (LinearOrderedField.max a b - LinearOrderedField.max c d) ≤ abs (a - c) + abs (b - d) := by
  unfold LinearOrderedField.max
  by_cases h1 : a ≤ b <;> by_cases h2 : c ≤ d <;> simp only [h1, h2, ite_true, ite_false] <;>
    grind [abs]

/-- 兩個連續實值函數的 `max` 連續（乘積定義域）。 -/
theorem continuous_max_prod {φ ψ : Real × Real → Real}
    (hφ : Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real) φ)
    (hψ : Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real) ψ) :
    Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real)
      (fun p => LinearOrderedField.max (φ p) (ψ p)) := by
  apply continuous_prod_real
  intro a ε hε
  obtain ⟨δ₁, hδ₁, hb₁⟩ := eps_delta_of_continuous_prod_real hφ a (half_pos hε)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := eps_delta_of_continuous_prod_real hψ a (half_pos hε)
  refine ⟨LinearOrderedField.min δ₁ δ₂, lt_min hδ₁ hδ₂, fun b hb1 hb2 => ?_⟩
  have e1 := hb₁ b (lt_of_lt_of_le hb1 (min_le_left _ _)) (lt_of_lt_of_le hb2 (min_le_left _ _))
  have e2 := hb₂ b (lt_of_lt_of_le hb1 (min_le_right _ _)) (lt_of_lt_of_le hb2 (min_le_right _ _))
  have h8 := half_add ε
  exact lt_of_le_of_lt (abs_max_sub_le _ _ _ _) (by grind)

/-- 連續實值函數取負連續（乘積定義域）。 -/
theorem continuous_neg_prod {φ : Real × Real → Real}
    (hφ : Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real) φ) :
    Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real)
      (fun p => -φ p) := by
  apply continuous_prod_real
  intro a ε hε
  obtain ⟨δ, hδ, hb⟩ := eps_delta_of_continuous_prod_real hφ a hε
  exact ⟨δ, hδ, fun b hb1 hb2 => by have := hb b hb1 hb2; grind [abs]⟩

/-- 第一座標（實值）連續。 -/
theorem continuous_fst_real :
    Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real)
      (fun p : Real × Real => p.1) := by
  have e : (fun p : Real × Real => p.1) = (fun p : Real × Real => 1 * p.1 + 0 * p.2 + 0) :=
    funext fun p => by grind
  rw [e]; exact continuous_affine 1 0 0

/-- 第二座標（實值）連續。 -/
theorem continuous_snd_real :
    Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real)
      (fun p : Real × Real => p.2) := by
  have e : (fun p : Real × Real => p.2) = (fun p : Real × Real => 0 * p.1 + 1 * p.2 + 0) :=
    funext fun p => by grind
  rw [e]; exact continuous_affine 0 1 0

/-- 常值實值函數連續（乘積定義域）。 -/
theorem continuous_const_real (c : Real) :
    Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real)
      (fun _ : Real × Real => c) := by
  have e : (fun _ : Real × Real => c) = (fun p : Real × Real => 0 * p.1 + 0 * p.2 + c) :=
    funext fun p => by grind
  rw [e]; exact continuous_affine 0 0 c

/-- `(s, t) ↦ clamp01 s` 連續。 -/
theorem continuous_clamp01_fst :
    Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real)
      (fun p : Real × Real => clamp01 p.1) :=
  continuous_min_prod (continuous_max_prod continuous_fst_real (continuous_const_real 0))
    (continuous_const_real 1)

/-- 同倫與連續參數函數合成仍連續。 -/
theorem continuous_homotopy_comp {H : Real → Real → α} {φ ψ : Real × Real → Real}
    (hH : Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) T
      (fun p => H p.1 p.2))
    (hφ : Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real) φ)
    (hψ : Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) (metricTop Real Real) ψ) :
    Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) T
      (fun p => H (φ p) (ψ p)) :=
  continuous_comp (continuous_pair hφ hψ) hH

variable {x y z : α}

/-- **道路同倫**（固定端點）：`H 0 = p`、`H 1 = q`，且每個 `H s` 都是
    從 `x` 到 `y` 的 Moore 道路（共同長度上界 `L`）。 -/
def PathHomotopic (p q : Path T x y) : Prop :=
  ∃ L, ∃ H : Real → Real → α, Continuous (prodTop (metricTop Real Real) (metricTop Real Real)) T
      (fun p => H p.1 p.2) ∧
    (∀ t, H 0 t = p.toFun t) ∧ (∀ t, H 1 t = q.toFun t) ∧
    (∀ s t, t ≤ 0 → H s t = x) ∧ (∀ s t, L ≤ t → H s t = y) ∧
    p.length ≤ L ∧ q.length ≤ L

/-- 同倫自反。 -/
theorem PathHomotopic.refl (p : Path T x y) : PathHomotopic p p :=
  ⟨p.length, fun _ t => p.toFun t,
    continuous_comp (continuous_snd _ _) p.cont,
    fun _ => rfl, fun _ => rfl, fun _ t ht => p.start t ht,
    fun _ t ht => p.finish t ht, le_refl _, le_refl _⟩

/-- 同倫對稱。 -/
theorem PathHomotopic.symm {p q : Path T x y} (h : PathHomotopic p q) : PathHomotopic q p := by
  obtain ⟨L, H, hcont, h0, h1, hstart, hfinish, hpL, hqL⟩ := h
  refine ⟨L, fun s t => H (1 - clamp01 s) t, ?_, ?_, ?_, ?_, ?_, hqL, hpL⟩
  · exact continuous_homotopy_comp hcont
      (continuous_add_prod (continuous_const_real 1) (continuous_neg_prod continuous_clamp01_fst))
      continuous_snd_real
  · intro t; show H (1 - clamp01 0) t = q.toFun t; rw [clamp01_zero]
    rw [show (1 : Real) - 0 = 1 by grind]; exact h1 t
  · intro t; show H (1 - clamp01 1) t = p.toFun t; rw [clamp01_one]
    rw [show (1 : Real) - 1 = 0 by grind]; exact h0 t
  · intro s t ht; exact hstart _ t ht
  · intro s t ht; exact hfinish _ t ht

/-- 同倫傳遞（在 `s = 1/2` 貼合）。 -/
theorem PathHomotopic.trans {p q r : Path T x y} (h₁ : PathHomotopic p q)
    (h₂ : PathHomotopic q r) : PathHomotopic p r := by
  obtain ⟨L₁, H₁, hc₁, h₁0, h₁1, hs₁, hf₁, hpL, hqL₁⟩ := h₁
  obtain ⟨L₂, H₂, hc₂, h₂0, h₂1, hs₂, hf₂, hqL₂, hrL⟩ := h₂
  have hhalf : (0 : Real) < half (1 : Real) := half_pos zero_lt_one
  have hhalf1 : half (1 : Real) < 1 := half_lt_self (show (0 : Real) < 1 from zero_lt_one)
  have hL₁ : 0 ≤ L₁ := le_trans _ _ _ p.length_nonneg hpL
  have hL₂ : 0 ≤ L₂ := le_trans _ _ _ q.length_nonneg hqL₂
  refine ⟨L₁ + L₂, fun s t => if s ≤ half (1 : Real) then H₁ (clamp01 (2 * s)) t
    else H₂ (clamp01 (2 * s - 1)) t, ?_, ?_, ?_, ?_, ?_, by grind, by grind⟩
  · apply continuous_paste_fst
    · exact continuous_homotopy_comp hc₁
        (continuous_min_prod
          (continuous_max_prod (continuous_mul_prod (continuous_const_real 2) continuous_fst_real)
            (continuous_const_real 0)) (continuous_const_real 1)) continuous_snd_real
    · exact continuous_homotopy_comp hc₂
        (continuous_min_prod
          (continuous_max_prod
            (continuous_add_prod (continuous_mul_prod (continuous_const_real 2) continuous_fst_real)
              (continuous_const_real (-1))) (continuous_const_real 0))
          (continuous_const_real 1)) continuous_snd_real
    · intro t
      have e1 : clamp01 (2 * half (1 : Real)) = 1 := by
        have hh := half_add (1 : Real); rw [show 2 * half (1 : Real) = 1 by grind]; exact clamp01_one
      have e2 : clamp01 (2 * half (1 : Real) - 1) = 0 := by
        have hh := half_add (1 : Real); rw [show 2 * half (1 : Real) - 1 = 0 by grind]; exact clamp01_zero
      rw [e1, e2, h₁1 t, h₂0 t]
  · intro t
    show (if (0 : Real) ≤ half (1 : Real) then H₁ (clamp01 (2 * 0)) t else H₂ (clamp01 (2 * 0 - 1)) t) =
      p.toFun t
    rw [ite_eq_left (le_of_lt hhalf)]
    rw [show (2 : Real) * 0 = 0 by grind, clamp01_zero]; exact h₁0 t
  · intro t
    show (if (1 : Real) ≤ half (1 : Real) then H₁ (clamp01 (2 * 1)) t else H₂ (clamp01 (2 * 1 - 1)) t) =
      r.toFun t
    rw [ite_eq_right (by grind : ¬ (1 : Real) ≤ half (1 : Real))]
    rw [show (2 : Real) * 1 - 1 = 1 by grind, clamp01_one]; exact h₂1 t
  · intro s t ht
    show (if s ≤ half (1 : Real) then H₁ (clamp01 (2 * s)) t else H₂ (clamp01 (2 * s - 1)) t) = x
    by_cases hs : s ≤ half (1 : Real)
    · rw [ite_eq_left hs]; exact hs₁ _ t ht
    · rw [ite_eq_right hs]; exact hs₂ _ t ht
  · intro s t ht
    show (if s ≤ half (1 : Real) then H₁ (clamp01 (2 * s)) t else H₂ (clamp01 (2 * s - 1)) t) = y
    by_cases hs : s ≤ half (1 : Real)
    · rw [ite_eq_left hs]; exact hf₁ _ t (by grind)
    · rw [ite_eq_right hs]; exact hf₂ _ t (by grind)

/-- **等待時間不影響同倫類**：`p` 與延遲版同倫。 -/
theorem delay_homotopic (p : Path T x y) {a : Real} (ha : 0 ≤ a) :
    PathHomotopic p (p.delay ha) := by
  refine ⟨p.length + a, fun s t => p.toFun (t - clamp01 s * a), ?_, ?_, ?_, ?_, ?_,
    by grind, le_refl _⟩
  · exact continuous_comp
      (continuous_add_prod continuous_snd_real
        (continuous_neg_prod (continuous_mul_prod continuous_clamp01_fst (continuous_const_real a))))
      p.cont
  · intro t; show p.toFun (t - clamp01 0 * a) = p.toFun t; rw [clamp01_zero, show t - 0 * a = t by grind]
  · intro t; show p.toFun (t - clamp01 1 * a) = (p.delay ha).toFun t; rw [clamp01_one, show t - 1 * a = t - a by grind]; rfl
  · intro s t ht; apply p.start
    have h1 := clamp01_nonneg s
    have h2 : 0 ≤ clamp01 s * a := by
      have hh := mul_le_mul_of_nonneg h1 (le_refl a) ha h1; grind
    grind
  · intro s t ht; apply p.finish
    have h1 := clamp01_le_one s
    have h2 : clamp01 s * a ≤ a :=
      le_trans _ _ _ (mul_le_mul_right h1 ha) (by rw [one_mul]; exact le_refl a)
    grind

/-- 串接對第二個因子同倫相容。 -/
theorem concat_congr_right (p : Path T x y) {q q' : Path T y z}
    (h : PathHomotopic q q') : PathHomotopic (p.concat q) (p.concat q') := by
  obtain ⟨L, H, hcont, h0, h1, hstart, hfinish, hqL, hq'L⟩ := h
  refine ⟨p.length + L, fun s t => if t ≤ p.length then p.toFun t else H s (t - p.length),
    ?_, ?_, ?_, ?_, ?_, by show p.length + q.length ≤ p.length + L; grind,
    by show p.length + q'.length ≤ p.length + L; grind⟩
  · apply continuous_paste_snd
    · exact continuous_comp (continuous_snd _ _) p.cont
    · exact continuous_homotopy_comp hcont continuous_fst_real
        (continuous_add_prod continuous_snd_real (continuous_const_real (-p.length)))
    · intro s
      rw [show p.length - p.length = 0 by grind, hstart s 0 (le_refl 0),
        p.finish p.length (le_refl _)]
  · intro t
    show (if t ≤ p.length then p.toFun t else H 0 (t - p.length)) =
        (if t ≤ p.length then p.toFun t else q.toFun (t - p.length))
    by_cases ht : t ≤ p.length
    · rw [ite_eq_left ht, ite_eq_left ht]
    · rw [ite_eq_right ht, ite_eq_right ht, h0]
  · intro t
    show (if t ≤ p.length then p.toFun t else H 1 (t - p.length)) =
        (if t ≤ p.length then p.toFun t else q'.toFun (t - p.length))
    by_cases ht : t ≤ p.length
    · rw [ite_eq_left ht, ite_eq_left ht]
    · rw [ite_eq_right ht, ite_eq_right ht, h1]
  · intro s t ht
    show (if t ≤ p.length then p.toFun t else H s (t - p.length)) = x
    rw [ite_eq_left (le_trans _ _ _ ht p.length_nonneg)]; exact p.start t ht
  · intro s t ht
    show (if t ≤ p.length then p.toFun t else H s (t - p.length)) = z
    by_cases htp : t ≤ p.length
    · rw [ite_eq_left htp]
      have hL : 0 ≤ L := le_trans _ _ _ q.length_nonneg hqL
      have hL0 : L ≤ 0 := by grind
      have hyz : y = z := (q.start 0 (le_refl 0)).symm.trans
        (q.finish 0 (le_trans _ _ _ hqL hL0))
      have hpt : p.length ≤ t := by grind
      rw [le_antisymm _ _ htp hpt]; exact (p.finish _ (le_refl _)).trans hyz
    · rw [ite_eq_right htp]; exact hfinish s _ (by grind)

/-- 串接對第一個因子同倫相容（經延遲把貼合點對齊）。 -/
theorem concat_congr_left {p p' : Path T x y} (h : PathHomotopic p p') (q : Path T y z) :
    PathHomotopic (p.concat q) (p'.concat q) := by
  obtain ⟨L, H, hcont, h0, h1, hstart, hfinish, hpL, hp'L⟩ := h
  have hL : 0 ≤ L := le_trans _ _ _ p.length_nonneg hpL
  have step1 : PathHomotopic (p.concat q)
      (p.concat (q.delay (a := L - p.length) (by grind))) :=
    concat_congr_right p (delay_homotopic q (by grind))
  have step3 : PathHomotopic (p'.concat (q.delay (a := L - p'.length) (by grind)))
      (p'.concat q) :=
    concat_congr_right p' (delay_homotopic q (by grind)).symm
  have step2 : PathHomotopic (p.concat (q.delay (a := L - p.length) (by grind)))
      (p'.concat (q.delay (a := L - p'.length) (by grind))) := by
    refine ⟨L + q.length, fun s t => if t ≤ L then H s t else q.toFun (t - L),
      ?_, ?_, ?_, ?_, ?_,
      by show p.length + (q.length + (L - p.length)) ≤ L + q.length; grind,
      by show p'.length + (q.length + (L - p'.length)) ≤ L + q.length; grind⟩
    · apply continuous_paste_snd
      · exact hcont
      · exact continuous_comp
          (continuous_add_prod continuous_snd_real (continuous_const_real (-L))) q.cont
      · intro s
        rw [show L - L = 0 by grind, hfinish s L (le_refl L), q.start 0 (le_refl 0)]
    · intro t
      show (if t ≤ L then H 0 t else q.toFun (t - L)) =
        (if t ≤ p.length then p.toFun t else q.toFun (t - p.length - (L - p.length)))
      by_cases ht : t ≤ L
      · rw [ite_eq_left ht, h0]
        by_cases htp : t ≤ p.length
        · rw [ite_eq_left htp]
        · rw [ite_eq_right htp]
          show p.toFun t = q.toFun (t - p.length - (L - p.length))
          rw [p.finish t (le_of_lt (lt_of_not_ge htp)),
            q.start _ (by grind : t - p.length - (L - p.length) ≤ 0)]
      · rw [ite_eq_right ht, ite_eq_right (by grind : ¬ t ≤ p.length)]
        congr 1; grind
    · intro t
      show (if t ≤ L then H 1 t else q.toFun (t - L)) =
        (if t ≤ p'.length then p'.toFun t else q.toFun (t - p'.length - (L - p'.length)))
      by_cases ht : t ≤ L
      · rw [ite_eq_left ht, h1]
        by_cases htp : t ≤ p'.length
        · rw [ite_eq_left htp]
        · rw [ite_eq_right htp]
          show p'.toFun t = q.toFun (t - p'.length - (L - p'.length))
          rw [p'.finish t (le_of_lt (lt_of_not_ge htp)),
            q.start _ (by grind : t - p'.length - (L - p'.length) ≤ 0)]
      · rw [ite_eq_right ht, ite_eq_right (by grind : ¬ t ≤ p'.length)]
        congr 1; grind
    · intro s t ht
      show (if t ≤ L then H s t else q.toFun (t - L)) = x
      rw [ite_eq_left (le_trans _ _ _ ht hL)]; exact hstart s t ht
    · intro s t ht
      show (if t ≤ L then H s t else q.toFun (t - L)) = z
      by_cases htL : t ≤ L
      · rw [ite_eq_left htL]
        have hq0 : q.length ≤ 0 := by grind
        have hyz : y = z := (q.start 0 (le_refl 0)).symm.trans (q.finish 0 hq0)
        have hLt : L ≤ t := by have := q.length_nonneg; grind
        rw [le_antisymm _ _ htL hLt]; exact (hfinish s L (le_refl L)).trans hyz
      · rw [ite_eq_right htL]; exact q.finish _ (by grind)
  exact (step1.trans step2).trans step3

/-- **串接與同倫相容**。 -/
theorem concat_congr {p p' : Path T x y} {q q' : Path T y z}
    (hp : PathHomotopic p p') (hq : PathHomotopic q q') :
    PathHomotopic (p.concat q) (p'.concat q') :=
  (concat_congr_left hp q).trans (concat_congr_right p' hq)


/-- **逆元同倫**：`p` 串接反向道路同倫於常值道路（走一半再折返）。 -/
theorem concat_reverse_homotopic (p : Path T x y) :
    PathHomotopic (p.concat p.reverse) (Path.constPath T x) := by
  have hpl := p.length_nonneg
  refine ⟨2 * p.length,
    fun s t => if t ≤ p.length
      then p.toFun (LinearOrderedField.min t ((1 - clamp01 s) * p.length))
      else p.toFun (LinearOrderedField.min (2 * p.length - t) ((1 - clamp01 s) * p.length)),
    ?_, ?_, ?_, ?_, ?_, by show p.length + p.length ≤ 2 * p.length; grind,
    by show (0 : Real) ≤ 2 * p.length; grind⟩
  · have hφ : Continuous (prodTop (metricTop Real Real) (metricTop Real Real))
        (metricTop Real Real) (fun q : Real × Real => (1 - clamp01 q.1) * p.length) :=
      continuous_mul_prod
        (continuous_add_prod (continuous_const_real 1) (continuous_neg_prod continuous_clamp01_fst))
        (continuous_const_real p.length)
    apply continuous_paste_snd
    · exact continuous_comp (continuous_min_prod continuous_snd_real hφ) p.cont
    · exact continuous_comp
        (continuous_min_prod
          (continuous_add_prod (continuous_const_real (2 * p.length))
            (continuous_neg_prod continuous_snd_real)) hφ) p.cont
    · intro s; congr 2; grind
  · intro t
    show (if t ≤ p.length
        then p.toFun (LinearOrderedField.min t ((1 - clamp01 0) * p.length))
        else p.toFun (LinearOrderedField.min (2 * p.length - t) ((1 - clamp01 0) * p.length))) =
      (if t ≤ p.length then p.toFun t else p.reverse.toFun (t - p.length))
    rw [clamp01_zero]
    by_cases ht : t ≤ p.length
    · rw [ite_eq_left ht, ite_eq_left ht]
      congr 1
      unfold LinearOrderedField.min
      rw [ite_eq_left (by grind : t ≤ (1 - 0) * p.length)]
    · rw [ite_eq_right ht, ite_eq_right ht]
      show p.toFun (LinearOrderedField.min (2 * p.length - t) ((1 - 0) * p.length)) =
        p.toFun (p.length - (t - p.length))
      congr 1
      unfold LinearOrderedField.min
      rw [ite_eq_left (by grind : 2 * p.length - t ≤ (1 - 0) * p.length)]
      grind
  · intro t
    show (if t ≤ p.length
        then p.toFun (LinearOrderedField.min t ((1 - clamp01 1) * p.length))
        else p.toFun (LinearOrderedField.min (2 * p.length - t) ((1 - clamp01 1) * p.length))) =
      (Path.constPath T x).toFun t
    rw [clamp01_one]
    by_cases ht : t ≤ p.length
    · rw [ite_eq_left ht]
      apply p.start
      have := min_le_right t ((1 - 1) * p.length); grind
    · rw [ite_eq_right ht]
      apply p.start
      have := min_le_right (2 * p.length - t) ((1 - 1) * p.length); grind
  · intro s t ht
    show (if t ≤ p.length
        then p.toFun (LinearOrderedField.min t ((1 - clamp01 s) * p.length))
        else p.toFun (LinearOrderedField.min (2 * p.length - t) ((1 - clamp01 s) * p.length))) = x
    rw [ite_eq_left (le_trans _ _ _ ht hpl)]
    exact p.start _ (le_trans _ _ _ (min_le_left t _) ht)
  · intro s t ht
    show (if t ≤ p.length
        then p.toFun (LinearOrderedField.min t ((1 - clamp01 s) * p.length))
        else p.toFun (LinearOrderedField.min (2 * p.length - t) ((1 - clamp01 s) * p.length))) = x
    by_cases htp : t ≤ p.length
    · rw [ite_eq_left htp]
      exact p.start _ (le_trans _ _ _ (min_le_left t _) (by grind : t ≤ 0))
    · rw [ite_eq_right htp]
      exact p.start _ (le_trans _ _ _ (min_le_left _ _) (by grind))

/-- 反向與同倫相容。 -/
theorem reverse_congr {p q : Path T x y} (h : PathHomotopic p q) :
    PathHomotopic p.reverse q.reverse := by
  obtain ⟨L, H, hcont, h0, h1, hstart, hfinish, hpL, hqL⟩ := h
  have hL : 0 ≤ L := le_trans _ _ _ p.length_nonneg hpL
  have step1 : PathHomotopic p.reverse (p.reverse.delay (a := L - p.length) (by grind)) :=
    delay_homotopic _ _
  have step3 : PathHomotopic (q.reverse.delay (a := L - q.length) (by grind)) q.reverse :=
    (delay_homotopic _ _).symm
  have step2 : PathHomotopic (p.reverse.delay (a := L - p.length) (by grind))
      (q.reverse.delay (a := L - q.length) (by grind)) := by
    refine ⟨L, fun s t => H s (L - t), ?_, ?_, ?_, ?_, ?_,
      by show p.length + (L - p.length) ≤ L; grind,
      by show q.length + (L - q.length) ≤ L; grind⟩
    · exact continuous_homotopy_comp hcont continuous_fst_real
        (continuous_add_prod (continuous_const_real L) (continuous_neg_prod continuous_snd_real))
    · intro t
      show H 0 (L - t) = p.toFun (p.length - (t - (L - p.length)))
      rw [h0]; congr 1; grind
    · intro t
      show H 1 (L - t) = q.toFun (q.length - (t - (L - q.length)))
      rw [h1]; congr 1; grind
    · intro s t ht; exact hfinish s _ (by grind)
    · intro s t ht; exact hstart s _ (by grind)
  exact (step1.trans step2).trans step3

/-! ## 基本群 -/

/-- 迴路上的同倫等價關係。 -/
instance loopSetoid (T : TopSpace α) (x : α) : Setoid (Path T x x) where
  r := PathHomotopic
  iseqv := ⟨PathHomotopic.refl, PathHomotopic.symm, PathHomotopic.trans⟩

/-- **基本群** `π₁(T, x)`：基點 `x` 處迴路的同倫類。 -/
def FundamentalGroup (T : TopSpace α) (x : α) : Type :=
  Quotient (loopSetoid T x)

namespace FundamentalGroup

variable {x : α}

/-- 迴路的同倫類。 -/
def mk (p : Path T x x) : FundamentalGroup T x := Quotient.mk _ p

/-- 同倫的迴路給出相同的基本群元素。 -/
theorem mk_eq_of_homotopic {p q : Path T x x} (h : PathHomotopic p q) : mk p = mk q :=
  Quotient.sound h

/-- 基本群的乘法（串接）。 -/
noncomputable def mul (a b : FundamentalGroup T x) : FundamentalGroup T x :=
  Quotient.lift₂ (fun p q => mk (p.concat q))
    (fun _p _q _p' _q' hp hq => mk_eq_of_homotopic (concat_congr hp hq)) a b

/-- 基本群的單位元（常值迴路）。 -/
noncomputable def one (T : TopSpace α) (x : α) : FundamentalGroup T x := mk (Path.constPath T x)

/-- 基本群的逆元（反向迴路）。 -/
noncomputable def inv (a : FundamentalGroup T x) : FundamentalGroup T x :=
  Quotient.lift (fun p => mk p.reverse)
    (fun _p _q h => mk_eq_of_homotopic (reverse_congr h)) a

theorem mk_mul (p q : Path T x x) : mul (mk p) (mk q) = mk (p.concat q) := rfl

theorem mk_inv (p : Path T x x) : inv (mk p) = mk p.reverse := rfl

/-- **基本群是群**。 -/
noncomputable instance group : Group (FundamentalGroup T x) where
  mul := mul
  one := one T x
  inv := inv
  mul_assoc := by
    intro a b c
    induction a using Quotient.inductionOn with | _ p =>
    induction b using Quotient.inductionOn with | _ q =>
    induction c using Quotient.inductionOn with | _ r =>
    show mul (mul (mk p) (mk q)) (mk r) = mul (mk p) (mul (mk q) (mk r))
    rw [mk_mul, mk_mul, mk_mul, mk_mul, Path.concat_assoc]
  one_mul := by
    intro a
    induction a using Quotient.inductionOn with | _ p =>
    show mul (one T x) (mk p) = mk p
    rw [show one T x = mk (Path.constPath T x) from rfl, mk_mul, Path.const_concat]
  mul_one := by
    intro a
    induction a using Quotient.inductionOn with | _ p =>
    show mul (mk p) (one T x) = mk p
    rw [show one T x = mk (Path.constPath T x) from rfl, mk_mul, Path.concat_const]
  mul_left_inv := by
    intro a
    induction a using Quotient.inductionOn with | _ p =>
    show mul (inv (mk p)) (mk p) = one T x
    rw [mk_inv, mk_mul]
    apply mk_eq_of_homotopic
    have h := concat_reverse_homotopic p.reverse
    rwa [Path.reverse_reverse] at h

/-- 右逆元律（由左逆元律導出，亦可直接由逆元同倫得到）。 -/
theorem mul_right_inv' (a : FundamentalGroup T x) : mul a (inv a) = one T x := by
  induction a using Quotient.inductionOn with | _ p =>
  show mul (mk p) (inv (mk p)) = one T x
  rw [mk_inv, mk_mul]
  exact mk_eq_of_homotopic (concat_reverse_homotopic p)

end FundamentalGroup

/-! ## 可縮空間與誘導同態 -/

/-- **可縮**：存在把整個空間連續收縮到基點 `x` 的同倫（基點不動）。 -/
def Contractible (T : TopSpace α) (x : α) : Prop :=
  ∃ F : Real → α → α,
    Continuous (prodTop (metricTop Real Real) T) T (fun p => F p.1 p.2) ∧
    (∀ a, F 0 a = a) ∧ (∀ a, F 1 a = x) ∧ (∀ s, F s x = x)

/-- 可縮空間中每個迴路都同倫於常值迴路。 -/
theorem loop_homotopic_const_of_contractible {x : α} (hT : Contractible T x)
    (p : Path T x x) : PathHomotopic p (Path.constPath T x) := by
  obtain ⟨F, hcont, hF0, hF1, hFx⟩ := hT
  refine ⟨p.length, fun s t => F (clamp01 s) (p.toFun t), ?_, ?_, ?_, ?_, ?_,
    le_refl _, p.length_nonneg⟩
  · exact continuous_comp
      (continuous_pair continuous_clamp01_fst (continuous_comp (continuous_snd _ _) p.cont)) hcont
  · intro t; show F (clamp01 0) (p.toFun t) = p.toFun t; rw [clamp01_zero, hF0]
  · intro t; show F (clamp01 1) (p.toFun t) = x
    rw [clamp01_one, hF1]
  · intro s t ht; show F (clamp01 s) (p.toFun t) = x; rw [p.start t ht, hFx]
  · intro s t ht; show F (clamp01 s) (p.toFun t) = x; rw [p.finish t ht, hFx]

/-- **可縮空間的基本群平凡**。 -/
theorem fundamentalGroup_trivial_of_contractible {x : α} (hT : Contractible T x)
    (a : FundamentalGroup T x) : a = FundamentalGroup.one T x := by
  induction a using Quotient.inductionOn with | _ p =>
  exact FundamentalGroup.mk_eq_of_homotopic (loop_homotopic_const_of_contractible hT p)

/-- **實直線可縮**（直線同倫）。 -/
theorem contractible_real (x₀ : Real) : Contractible (metricTop Real Real) x₀ := by
  refine ⟨fun s a => (1 - clamp01 s) * a + clamp01 s * x₀, ?_, ?_, ?_, ?_⟩
  · exact continuous_add_prod
      (continuous_mul_prod
        (continuous_add_prod (continuous_const_real 1) (continuous_neg_prod continuous_clamp01_fst))
        continuous_snd_real)
      (continuous_mul_prod continuous_clamp01_fst (continuous_const_real x₀))
  · intro a; show (1 - clamp01 0) * a + clamp01 0 * x₀ = a; rw [clamp01_zero]; grind
  · intro a; show (1 - clamp01 1) * a + clamp01 1 * x₀ = x₀; rw [clamp01_one]; grind
  · intro s; show (1 - clamp01 s) * x₀ + clamp01 s * x₀ = x₀; grind

/-- **`π₁(ℝ)` 平凡**。 -/
theorem fundamentalGroup_real_trivial (x₀ : Real) (a : FundamentalGroup (metricTop Real Real) x₀) :
    a = FundamentalGroup.one _ x₀ :=
  fundamentalGroup_trivial_of_contractible (contractible_real x₀) a

/-- 連續映射把道路送到道路。 -/
noncomputable def mapPath {f : α → β} (hf : Continuous T T' f) {x y : α}
    (p : Path T x y) : Path T' (f x) (f y) where
  toFun := fun t => f (p.toFun t)
  length := p.length
  length_nonneg := p.length_nonneg
  cont := continuous_comp p.cont hf
  start := fun t ht => by rw [p.start t ht]
  finish := fun t ht => by rw [p.finish t ht]

/-- 連續映射保持同倫。 -/
theorem mapPath_homotopic {f : α → β} (hf : Continuous T T' f) {x y : α}
    {p q : Path T x y} (h : PathHomotopic p q) :
    PathHomotopic (mapPath hf p) (mapPath hf q) := by
  obtain ⟨L, H, hcont, h0, h1, hstart, hfinish, hpL, hqL⟩ := h
  exact ⟨L, fun s t => f (H s t), continuous_comp hcont hf,
    fun t => by show f (H 0 t) = f (p.toFun t); rw [h0],
    fun t => by show f (H 1 t) = f (q.toFun t); rw [h1],
    fun s t ht => by show f (H s t) = f x; rw [hstart s t ht],
    fun s t ht => by show f (H s t) = f y; rw [hfinish s t ht], hpL, hqL⟩

/-- **誘導同態**：連續映射（保基點）誘導基本群之間的映射。 -/
noncomputable def mapFundamentalGroup {f : α → β} (hf : Continuous T T' f) {x : α} {x' : β}
    (hfx : f x = x') : FundamentalGroup T x → FundamentalGroup T' x' :=
  Quotient.lift (fun p => hfx ▸ FundamentalGroup.mk (mapPath hf p))
    (fun p q h => by
      have := FundamentalGroup.mk_eq_of_homotopic (mapPath_homotopic hf h)
      rw [← this])

/-- 誘導映射保單位元。 -/
theorem mapFundamentalGroup_one {f : α → β} (hf : Continuous T T' f) {x : α} {x' : β}
    (hfx : f x = x') :
    mapFundamentalGroup hf hfx (FundamentalGroup.one T x) = FundamentalGroup.one T' x' := by
  show (hfx ▸ FundamentalGroup.mk (mapPath hf (Path.constPath T x))) =
    FundamentalGroup.mk (Path.constPath T' x')
  cases hfx
  apply FundamentalGroup.mk_eq_of_homotopic
  exact ⟨0, fun _ _ => f x, continuous_const, fun _ => rfl, fun _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl, le_refl 0, le_refl 0⟩


/-- 誘導映射保乘法（故為群同態）。 -/
theorem mapFundamentalGroup_mul {f : α → β} (hf : Continuous T T' f) {x : α} {x' : β}
    (hfx : f x = x') (a b : FundamentalGroup T x) :
    mapFundamentalGroup hf hfx (FundamentalGroup.mul a b) =
      FundamentalGroup.mul (mapFundamentalGroup hf hfx a) (mapFundamentalGroup hf hfx b) := by
  induction a using Quotient.inductionOn with | _ p =>
  induction b using Quotient.inductionOn with | _ q =>
  cases hfx
  show FundamentalGroup.mk (mapPath hf (p.concat q)) =
    FundamentalGroup.mul (FundamentalGroup.mk (mapPath hf p)) (FundamentalGroup.mk (mapPath hf q))
  rw [FundamentalGroup.mk_mul]
  have heq : mapPath hf (p.concat q) = (mapPath hf p).concat (mapPath hf q) := by
    simp only [mapPath, Path.concat, Path.mk.injEq]
    refine ⟨funext fun t => ?_, trivial⟩
    by_cases ht : t ≤ p.length
    · simp only [ht, ite_true]
    · simp only [ht, ite_false]
  rw [heq]
#print axioms FundamentalGroup.group
#print axioms fundamentalGroup_trivial_of_contractible
#print axioms fundamentalGroup_real_trivial
#print axioms mapFundamentalGroup_mul

end TopSp

end Minilib
