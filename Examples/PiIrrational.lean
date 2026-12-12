/-
# Examples.PiIrrational

`π` 是無理數（Niven 證明）的範例（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib
set_option autoImplicit false

namespace Examples.PiIrrational

open Minilib Minilib.PiIrrational Minilib.Trig Minilib.Ring

/-- **主定理**：對任何自然數 `p` 與 `q ≥ 1`，`q·π ≠ p`。 -/
example (p q : Nat) (hq : 0 < q) : natCast q * pi ≠ natCast p :=
  pi_irrational p q hq

/-- `π ≠ 3`。 -/
example : pi ≠ 3 := by
  intro h
  exact pi_irrational 3 1 (by omega) (by rw [Minilib.Real.natCast_one, one_mul]; exact h)

/-- `π ≠ 22/7`（即 `7π ≠ 22`）。 -/
example : natCast 7 * pi ≠ natCast 22 := pi_irrational 22 7 (by omega)

/-- `π ≠ 355/113`（祖沖之近似也不是等式）。 -/
example : natCast 113 * pi ≠ natCast 355 := pi_irrational 355 113 (by omega)

/-- Niven 多項式的求值公式實例：`f(x) = x²(3 − x)² / 2!`（`a = 3, b = 1, n = 2`）。 -/
example (x : Minilib.Real) :
    Minilib.Poly.eval (nivenPoly 3 1 2) x
      = Minilib.Field.inv (natCast (Minilib.NumberTheory.fact 2))
        * (Minilib.npow x 2 * Minilib.npow (natCast 3 - natCast 1 * x) 2) :=
  eval_nivenPoly 3 1 2 x

/-- `f` 的各階導數在 `0` 是整數值（任意 `a b n k`）。 -/
example (a b n k : Nat) : IsInt (Minilib.Poly.eval (dpow k (nivenPoly a b n)) 0) :=
  isInt_eval_dpow_niven_zero a b n k

end Examples.PiIrrational
