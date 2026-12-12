/-
# Examples.FourSquares

Lagrange 四平方和定理的範例（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib
set_option autoImplicit false

namespace Examples.FourSquares

open Minilib.NumberTheory

/-- 具體表示：`7 = 2² + 1² + 1² + 1²`。 -/
example : IsSumFourSquares 7 := ⟨2, 1, 1, 1, by decide⟩

/-- 具體表示：`15 = 3² + 2² + 1² + 1²`。 -/
example : IsSumFourSquares 15 := ⟨3, 2, 1, 1, by decide⟩

/-- 具體表示：`28 = 5² + 1² + 1² + 1²`。 -/
example : IsSumFourSquares 28 := ⟨5, 1, 1, 1, by decide⟩

/-- 邊界情形：`0` 與 `1`。 -/
example : IsSumFourSquares 0 := ⟨0, 0, 0, 0, by decide⟩
example : IsSumFourSquares 1 := ⟨1, 0, 0, 0, by decide⟩

/-- **Lagrange 四平方和定理**直接套用在任意自然數上。 -/
example (n : Nat) : IsSumFourSquares n := four_squares n

example : IsSumFourSquares 100 := four_squares 100
example : IsSumFourSquares 2026 := four_squares 2026

/-- 質數版本：`2` 是質數（`prime_two`），故是四平方和。 -/
example : IsSumFourSquares 2 := prime_four_squares prime_two

/-- Euler 恆等式：四平方和對乘法封閉（整數版）。 -/
example : IsSumFourSquaresInt (7 * 15 : Int) :=
  (show IsSumFourSquaresInt 7 from ⟨2, 1, 1, 1, by decide⟩).mul
    (show IsSumFourSquaresInt 15 from ⟨3, 2, 1, 1, by decide⟩)

end Examples.FourSquares
