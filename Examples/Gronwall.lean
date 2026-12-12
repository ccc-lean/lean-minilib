/-
# Examples.Gronwall

Grönwall 不等式與 ODE 唯一性/連續依賴的範例
（同時是迴歸測試：編譯通過即範例成立）。

- 微分型：`exp' = exp` ⇒ `exp t ≤ exp 0 · exp t`（等號成立的邊界情形）。
- 唯一性：`y' = y`、初值 `y(0) = 1` 的解在 `[0, 1]` 上唯一，等於 `exp`。
- 連續依賴：初值差 `δ` 的兩解在 `[0, 1]` 上差至多 `δ·exp 1`。
-/

import Minilib
set_option autoImplicit false

namespace Examples.Gronwall

open Minilib Gronwall LinearOrderedField Ring CommRing Field Real RealAnalysis
  Integral FTC Series Exp

/-- **`exp` 滿足微分型 Grönwall 的邊界情形**：`exp t ≤ exp 0 * exp (1 * (t - 0))`。 -/
theorem exp_gronwall (t : Real) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    exp t ≤ exp 0 * exp (1 * (t - 0)) :=
  gronwall_differential (a := 0) (b := 1) (L := 1) (by grind) (by grind)
    (fun s => deriv_exp s)
    (fun s => continuousAt_of_deriv (deriv_exp s))
    (fun s _ _ => by grind) t h0 h1

/-- `y(t) = c·exp t` 滿足 `y' = y` 的積分方程（`a = 0`）。 -/
theorem exp_sol (c t : Real) (h0 : 0 ≤ t) (_h1 : t ≤ 1) :
    (fun s => c * exp s) t =
      (fun s => c * exp s) 0 + integral (fun s => (fun s => c * exp s) s) 0 t := by
  have hftc : integral (fun s => c * exp s) 0 t = c * exp t - c * exp 0 := by
    have h := ftc2 (F := fun s => c * exp s) (f := fun s => c * exp s) h0
      (fun s _ _ => continuousAt_const_mul c (continuousAt_of_deriv (deriv_exp s)))
      (fun s _ _ => deriv_const_mul c (deriv_exp s))
      (fun s _ _ => continuousAt_const_mul c (continuousAt_of_deriv (deriv_exp s)))
    exact h
  show c * exp t = c * exp 0 + integral (fun s => c * exp s) 0 t
  rw [hftc]; grind

/-- **`y' = y`、初值 1 的解唯一**：任一滿足積分方程、初值 1 的連續函數
在 `[0, 1]` 上等於 `exp`。 -/
theorem exp_unique {y : Real → Real} (hy : ∀ x, ContinuousAt y x)
    (hyeq : ∀ t, 0 ≤ t → t ≤ 1 → y t = y 0 + integral (fun s => y s) 0 t)
    (hinit : y 0 = 1) :
    ∀ t, 0 ≤ t → t ≤ 1 → y t = exp t := by
  have h := ode_unique_of_lipschitz (f := fun _ y => y) (a := 0) (b := 1) (L := 1)
    (by grind) (by grind)
    (fun t y z => by grind [abs])
    hy (fun x => continuousAt_const_mul 1 (continuousAt_of_deriv (deriv_exp x)))
    hyeq
    (fun t h0 h1 => by
      have := exp_sol 1 t h0 h1
      grind)
    (fun w hw x => hw x)
    (by rw [hinit]; show (1 : Real) = 1 * exp 0; rw [exp_zero]; grind)
  intro t h0 h1
  have := h t h0 h1
  grind

/-- **連續依賴實例**：`y' = y` 的兩解初值差 `δ ≥ 0`，
在 `[0, 1]` 上差至多 `δ·exp t ≤ δ·exp 1`。 -/
theorem exp_continuous_dependence (δ t : Real) (hδ : 0 ≤ δ)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    abs ((1 + δ) * exp t - 1 * exp t) ≤ δ * exp 1 := by
  have h := ode_continuous_dependence (f := fun _ y => y) (a := 0) (b := 1) (L := 1)
    (by grind) (by grind)
    (fun t y z => by grind [abs])
    (fun x => continuousAt_const_mul (1 + δ)
      (continuousAt_of_deriv (deriv_exp x)))
    (fun x => continuousAt_const_mul 1 (continuousAt_of_deriv (deriv_exp x)))
    (fun t h0 h1 => exp_sol (1 + δ) t h0 h1)
    (fun t h0 h1 => exp_sol 1 t h0 h1)
    (fun w hw x => hw x) t h0 h1
  have hinit : abs ((1 + δ) * exp 0 - 1 * exp 0) = δ := by
    rw [exp_zero]; grind [abs]
  rw [hinit] at h
  have hexp : exp (1 * (t - 0)) ≤ exp 1 := by
    apply Log.exp_le_exp
    grind
  exact le_trans _ _ _ h (mul_le_mul_left hexp δ hδ)

end Examples.Gronwall
