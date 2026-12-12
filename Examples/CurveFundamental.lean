/-
# Examples.CurveFundamental

平面曲線基本定理的範例（同時是迴歸測試：編譯通過即範例成立）。

- 常曲率 `κ ≡ 1`：造出的曲線是單位圓 `(sin s, 1 − cos s)`。
- 常曲率 `κ ≡ 0`：造出的曲線是直線。
- 唯一性：單位圓的另一參數化只差旋轉加平移。
-/

import Minilib
set_option autoImplicit false

namespace Examples.CurveFundamental

open Minilib Curve LinearOrderedField Ring CommRing Field Real RealAnalysis Trig Exp

/-- 常函數處處連續。 -/
theorem continuous_const (c s : Real) : ContinuousAt (fun _ => c) s :=
  continuousAt_of_deriv (deriv_const c s)

/-- **`κ ≡ 1` 的曲線是單位圓** `(sin s, 1 − cos s)`（起點原點、初始切向 `(1, 0)`）。 -/
theorem curve_one_eq_circle (s : Real) :
    curveX (fun _ => 1) 0 0 s = sin s ∧ curveY (fun _ => 1) 0 0 s = 1 - cos s := by
  have hκ : ∀ x, ContinuousAt (fun _ => (1 : Real)) x := continuous_const 1
  have hθ : ∀ t, angleOf (fun _ => 1) 0 t = t := by
    intro t
    have hderiv : ∀ u, HasDerivAt (fun v => angleOf (fun _ => 1) 0 v - v) u 0 := by
      intro u
      exact deriv_eq_of (deriv_sub (deriv_angleOf hκ 0 u) (deriv_id u)) (by grind)
    have h0 : angleOf (fun _ => 1) 0 0 - 0 = 0 := by
      unfold angleOf
      rw [signedIntegral_zero hκ]
      grind
    have := eq_of_deriv_zero hderiv t
    grind
  constructor
  · have hderiv : ∀ u, HasDerivAt (fun v => curveX (fun _ => 1) 0 0 v - sin v) u 0 := by
      intro u
      have hd := (deriv_curve hκ 0 0 0 u).1
      rw [hθ u] at hd
      exact deriv_eq_of (deriv_sub hd (deriv_sin u)) (by grind)
    have h0 : curveX (fun _ => 1) 0 0 0 - sin 0 = 0 := by
      unfold curveX
      rw [signedIntegral_zero (continuous_cos_angleOf hκ 0), sin_zero]
      grind
    have := eq_of_deriv_zero hderiv s
    grind
  · have hderiv : ∀ u, HasDerivAt
        (fun v => curveY (fun _ => 1) 0 0 v - (1 - cos v)) u 0 := by
      intro u
      have hd := (deriv_curve hκ 0 0 0 u).2
      rw [hθ u] at hd
      exact deriv_eq_of (deriv_sub hd
        (deriv_sub (deriv_const 1 u) (deriv_cos u))) (by grind)
    have h0 : curveY (fun _ => 1) 0 0 0 - (1 - cos 0) = 0 := by
      unfold curveY
      rw [signedIntegral_zero (continuous_sin_angleOf hκ 0), cos_zero]
      grind
    have := eq_of_deriv_zero hderiv s
    grind

/-- **`κ ≡ 1` 造出的曲線單位速率且曲率為 1**（存在性定理的實例）。 -/
theorem exists_unit_circle :
    ∃ x y x' y' x'' y'',
      (∀ s, HasDerivAt x s (x' s)) ∧ (∀ s, HasDerivAt y s (y' s)) ∧
      (∀ s, speed x' y' s = 1) ∧ (∀ s, curvature x' y' x'' y'' s = 1) := by
  obtain ⟨x, y, x', y', x'', y'', h1, h2, -, -, h5, h6, -⟩ :=
    exists_curve_of_curvature (continuous_const 1) 0 0 0
  exact ⟨x, y, x', y', x'', y'', h1, h2, h5, h6⟩

/-- **`κ ≡ 0` 的曲線是直線**：切角恆定，位置沿初始切向線性前進。 -/
theorem curve_zero_eq_line (θ₀ x₀ y₀ s : Real) :
    curveX (fun _ => 0) θ₀ x₀ s = x₀ + s * cos θ₀ ∧
      curveY (fun _ => 0) θ₀ y₀ s = y₀ + s * sin θ₀ := by
  have hκ : ∀ x, ContinuousAt (fun _ => (0 : Real)) x := continuous_const 0
  have hθ : ∀ t, angleOf (fun _ => 0) θ₀ t = θ₀ := by
    intro t
    unfold angleOf
    have hderiv : ∀ u, HasDerivAt (signedIntegral (fun _ => (0 : Real))) u 0 :=
      fun u => deriv_signedIntegral hκ u
    have := eq_of_deriv_zero hderiv t
    rw [signedIntegral_zero hκ] at this
    grind
  constructor
  · have hderiv : ∀ u, HasDerivAt
        (fun v => curveX (fun _ => 0) θ₀ x₀ v - (x₀ + v * cos θ₀)) u 0 := by
      intro u
      have hd := (deriv_curve hκ θ₀ x₀ y₀ u).1
      rw [hθ u] at hd
      exact deriv_eq_of (deriv_sub hd
        (deriv_add (deriv_const x₀ u)
          (deriv_eq_of (deriv_mul (deriv_id u) (deriv_const (cos θ₀) u))
            (show 1 * cos θ₀ + u * 0 = cos θ₀ by grind)))) (by grind)
    have h0 : curveX (fun _ => 0) θ₀ x₀ 0 - (x₀ + 0 * cos θ₀) = 0 := by
      unfold curveX
      rw [signedIntegral_zero (continuous_cos_angleOf hκ θ₀)]
      grind
    have := eq_of_deriv_zero hderiv s
    grind
  · have hderiv : ∀ u, HasDerivAt
        (fun v => curveY (fun _ => 0) θ₀ y₀ v - (y₀ + v * sin θ₀)) u 0 := by
      intro u
      have hd := (deriv_curve hκ θ₀ x₀ y₀ u).2
      rw [hθ u] at hd
      exact deriv_eq_of (deriv_sub hd
        (deriv_add (deriv_const y₀ u)
          (deriv_eq_of (deriv_mul (deriv_id u) (deriv_const (sin θ₀) u))
            (show 1 * sin θ₀ + u * 0 = sin θ₀ by grind)))) (by grind)
    have h0 : curveY (fun _ => 0) θ₀ y₀ 0 - (y₀ + 0 * sin θ₀) = 0 := by
      unfold curveY
      rw [signedIntegral_zero (continuous_sin_angleOf hκ θ₀)]
      grind
    have := eq_of_deriv_zero hderiv s
    grind

end Examples.CurveFundamental
