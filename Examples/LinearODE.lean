/-
# Examples.LinearODE

二階常係數齊次線性 ODE 解空間的範例
（同時是迴歸測試：編譯通過即範例成立）。

- `y'' − 3y' + 2y = 0`（`D = 1 > 0`）：通解 `A·exp (r t) + B·exp (s t)`，`r ≠ s`。
- `y'' − 2y' + y = 0`（`D = 0`）：通解 `(A + B t)·exp (r t)`。
- `y'' + y = 0`（`D = −4 < 0`，簡諧運動）：通解
  `exp (a t)·(A·cos (b t) + B·sin (b t))`，`b > 0`；且 `cos` 本身是解。
- 任意初值可實現、初值決定解（解空間二維）。
-/

import Minilib
set_option autoImplicit false

namespace Examples.LinearODE

open Minilib LinearODE LinearOrderedField Ring CommRing Field Real Series Trig

/-- `y'' − 3y' + 2y = 0` 的通解形式（相異實根）。 -/
theorem example_disc_pos {y y' : Real → Real}
    (hy : IsSol (-3) 2 y y') :
    ∃ r s A B, r ≠ s ∧ ∀ t, y t = A * exp (r * t) + B * exp (s * t) :=
  sol_form_disc_pos (by grind) hy

/-- `y'' − 2y' + y = 0` 的通解形式（重根）。 -/
theorem example_disc_zero {y y' : Real → Real}
    (hy : IsSol (-2) 1 y y') :
    ∃ r A B, ∀ t, y t = (A + B * t) * exp (r * t) :=
  sol_form_disc_zero (by grind) hy

/-- 簡諧運動 `y'' + y = 0` 的通解形式（共軛複根）。 -/
theorem example_disc_neg {y y' : Real → Real}
    (hy : IsSol 0 1 y y') :
    ∃ a b A B, 0 < b ∧
      ∀ t, y t = exp (a * t) * (A * cos (b * t) + B * sin (b * t)) :=
  sol_form_disc_neg (by grind) hy

/-- `cos` 是簡諧運動的解（`a = 0`、`b = 1` 的振盪解）。 -/
theorem example_cos_sol :
    IsSol 0 1 (fun t => exp (0 * t) * cos (1 * t))
      (fun t => exp (0 * t) * (0 * cos (1 * t) - 1 * sin (1 * t))) :=
  ecos_sol (by grind) (by grind)

/-- 任意初值 `(5, −7)` 對 `y'' + 2y' + 5y = 0` 可實現，且解唯一。 -/
theorem example_init_unique :
    ∃ y y', IsSol 2 5 y y' ∧ y 0 = 5 ∧ y' 0 = -7 ∧
      ∀ z z', IsSol 2 5 z z' → z 0 = 5 → z' 0 = -7 →
        ∀ t, z t = y t := by
  obtain ⟨y, y', hy, h0, h1⟩ := exists_sol_of_init 2 5 5 (-7)
  exact ⟨y, y', hy, h0, h1, fun z z' hz hz0 hz1 t =>
    (sol_unique hz hy (by rw [hz0, h0]) (by rw [hz1, h1]) t).1⟩

end Examples.LinearODE
