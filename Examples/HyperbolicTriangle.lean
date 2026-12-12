/-
# Examples.HyperbolicTriangle

雙曲三角形角和的範例（同時是迴歸測試：編譯通過即範例成立）。
三角形 `A = i = (0, 1)`、`B = 1 + i = (1, 1)`、`C = 2i = (0, 2)`：
`dir A B = (2, 1)`、`dir A C = (0, 3)`，外積 `6 ≠ 0`，非退化。
-/

import Minilib
set_option autoImplicit false

namespace Examples.HyperbolicTriangle

open Minilib Hyperbolic Trig LinearOrderedField Field Real

/-- 切方向計算：`dir A B = (2, 1)`、`dir A C = (0, 3)`。 -/
theorem dir_example :
    dir (0, 1) (1, 1) = (2, 1) ∧ dir (0, 1) (0, 2) = (0, 3) := by
  unfold dir
  constructor <;> exact Prod.ext (by grind) (by grind)

/-- 非退化：外積為 `6`。 -/
theorem cross_example : cross2 (dir (0, 1) (1, 1)) (dir (0, 1) (0, 2)) = 6 := by
  unfold cross2 dir
  grind

theorem ne_AB : ((0, 1) : Real × Real) ≠ (1, 1) :=
  fun e => by have h := congrArg Prod.fst e; grind

theorem ne_AC : ((0, 1) : Real × Real) ≠ (0, 2) :=
  fun e => by have h := congrArg Prod.snd e; grind

theorem ne_BC : ((1, 1) : Real × Real) ≠ (0, 2) :=
  fun e => by have h := congrArg Prod.fst e; grind

theorem cross_ne : cross2 (dir (0, 1) (1, 1)) (dir (0, 1) (0, 2)) ≠ 0 := by
  rw [cross_example]
  exact fun e => (show (0:Real) < 6 by grind).2 e.symm

/-- **角和 `< π`**（具體三角形）。 -/
theorem angle_sum_example :
    angleAt (0, 1) (1, 1) (0, 2) + angleAt (1, 1) (0, 2) (0, 1)
      + angleAt (0, 2) (0, 1) (1, 1) < pi :=
  angle_sum_lt_pi (show (0:Real) < 1 by grind) (show (0:Real) < 1 by grind)
    (show (0:Real) < 2 by grind)
    ne_AB ne_AC ne_BC cross_ne

/-- 虧格為正（具體三角形）。 -/
theorem defect_example :
    (0:Real) < pi - (angleAt (0, 1) (1, 1) (0, 2)
      + angleAt (1, 1) (0, 2) (0, 1) + angleAt (0, 2) (0, 1) (1, 1)) :=
  defect_pos (show (0:Real) < 1 by grind) (show (0:Real) < 1 by grind)
    (show (0:Real) < 2 by grind)
    ne_AB ne_AC ne_BC cross_ne

/-- 頂角 `A` 嚴格介於 `0, π`。 -/
theorem angle_A_pos :
    0 < angleAt (0, 1) (1, 1) (0, 2) ∧ angleAt (0, 1) (1, 1) (0, 2) < pi := by
  have h := angleAt_pos_of_cross (show (0:Real) < 1 by grind)
    (show (0:Real) < 1 by grind) (show (0:Real) < 2 by grind)
    ne_AB ne_AC cross_ne
  exact ⟨h.1, h.2.1⟩

end Examples.HyperbolicTriangle
