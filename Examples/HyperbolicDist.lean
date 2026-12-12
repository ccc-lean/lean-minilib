/-
# Examples.HyperbolicDist

雙曲距離的範例（同時是迴歸測試：編譯通過即範例成立）。
點 `i = (0, 1)`、`1 + i = (1, 1)`、`2i = (0, 2)`。
-/

import Minilib
set_option autoImplicit false

namespace Examples.HyperbolicDist

open Minilib Hyperbolic Log Trig LinearOrderedField Field Real

/-- `cosh (hdist i (1+i)) = 3/2`。 -/
theorem cosh_dist_i_one_add_i :
    cosh (hdist (0, 1) (1, 1)) = 3 * inv 2 := by
  rw [cosh_hdist (by grind) (by grind)]
  unfold coshDist dsq
  have h2 := two_inv_two
  grind

/-- 垂直距離 `hdist i 2i = log 2`。 -/
theorem dist_i_two_i : hdist (0, 1) (0, 2) = log 2 := by
  rw [hdist_vertical (by grind) (by grind)]
  rw [show log (2:Real) - log 1 = log 2 by rw [log_one]; grind]
  exact abs_of_nonneg (by
    have h1 : log 1 ≤ log 2 := le_of_lt (log_lt_log (by grind) (by grind))
    rw [log_one] at h1
    exact h1)

/-- 三角不等式實例。 -/
theorem triangle_example :
    hdist (0, 1) (0, 2) ≤ hdist (0, 1) (1, 1) + hdist (1, 1) (0, 2) :=
  hdist_triangle (by grind) (by grind) (by grind)

/-- 距離為零 iff 兩點相等（實例方向）。 -/
theorem dist_pos_example : hdist (0, 1) (1, 1) ≠ 0 := by
  intro e
  rw [hdist_eq_zero_iff (show (0:Real) < 1 by grind)
    (show (0:Real) < 1 by grind)] at e
  have h := congrArg Prod.fst e
  grind

/-- Möbius 變換 `z ↦ z + 1`（`a=d=1, b=1, c=0`）是等距。 -/
theorem mobius_example :
    hdist (mobius 1 1 0 1 (0, 1)) (mobius 1 1 0 1 (0, 2))
      = hdist (0, 1) (0, 2) :=
  hdist_mobius (by grind) (by grind) (by grind)

end Examples.HyperbolicDist
