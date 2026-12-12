/-
# Examples.QuadReciprocity

二次互反律的範例（同時是迴歸測試：編譯通過即所有範例成立）。

- Legendre 符號值表（`decide` 直接計算 Euler 判準定義）。
- 互反律實例：`(5/7)(7/5) = (−1)^{2·3} = 1`（兩者皆 `−1`）；
  `(3/5)(5/3) = (−1)^{1·2} = 1`；`(3/7)(7/3) = (−1)^{1·3} = −1`。
- 補充定律實例：`(−1/5) = 1`、`(−1/7) = −1`；`(2/7) = 1`、`(2/5) = −1`。
-/

import Minilib
set_option autoImplicit false

namespace Examples.QuadReciprocity

open Minilib.NumberTheory

theorem prime_three : Prime 3 := prime_of_wilson (by omega) (by decide)
theorem prime_five : Prime 5 := prime_of_wilson (by omega) (by decide)
theorem prime_seven : Prime 7 := prime_of_wilson (by omega) (by decide)
theorem prime_eleven : Prime 11 := prime_of_wilson (by omega) (by decide)
theorem prime_thirteen : Prime 13 := prime_of_wilson (by omega) (by decide)

/-- Legendre 符號值表：模 7 的平方剩餘是 `1, 2, 4`；模 5 是 `1, 4`。 -/
theorem legendre_table :
    legendre 7 1 = 1 ∧ legendre 7 2 = 1 ∧ legendre 7 3 = -1 ∧
    legendre 7 4 = 1 ∧ legendre 7 5 = -1 ∧ legendre 7 6 = -1 ∧
    legendre 7 7 = 0 ∧ legendre 5 2 = -1 ∧ legendre 5 3 = -1 ∧
    legendre 5 4 = 1 ∧ legendre 11 5 = 1 ∧ legendre 13 2 = -1 := by decide

/-- 乘法性實例：`(6/7) = (2/7)(3/7)`。 -/
theorem legendre_mul_example : legendre 7 (2 * 3) = legendre 7 2 * legendre 7 3 :=
  legendre_mul prime_seven (by omega)

/-- **互反律實例** `(5/7)(7/5) = (−1)^{2·3}`，且兩邊算出都是 `1`。 -/
theorem reciprocity_five_seven :
    legendre 7 5 * legendre 5 7 = (-1 : Int) ^ (((5 - 1) / 2) * ((7 - 1) / 2)) :=
  quadratic_reciprocity prime_five (by omega) prime_seven (by omega) (by omega)

theorem reciprocity_five_seven_value :
    legendre 7 5 * legendre 5 7 = 1 := by decide

/-- **互反律實例** `(3/7)(7/3) = (−1)^{1·3} = −1`（兩質數皆 `≡ 3 mod 4`）。 -/
theorem reciprocity_three_seven :
    legendre 7 3 * legendre 3 7 = (-1 : Int) ^ (((3 - 1) / 2) * ((7 - 1) / 2)) :=
  quadratic_reciprocity prime_three (by omega) prime_seven (by omega) (by omega)

theorem reciprocity_three_seven_value :
    legendre 7 3 * legendre 3 7 = -1 := by decide

/-- **互反律實例** `(11/13)(13/11) = (−1)^{5·6} = 1`。 -/
theorem reciprocity_eleven_thirteen :
    legendre 13 11 * legendre 11 13
      = (-1 : Int) ^ (((11 - 1) / 2) * ((13 - 1) / 2)) :=
  quadratic_reciprocity prime_eleven (by omega) prime_thirteen (by omega) (by omega)

/-- 第一補充定律實例：`(−1/5) = 1`（`5 ≡ 1 mod 4`），`(−1/7) = −1`。 -/
theorem neg_one_examples :
    legendre 5 (5 - 1) = 1 ∧ legendre 7 (7 - 1) = -1 := by
  constructor
  · rw [legendre_neg_one prime_five (by omega)]; decide
  · rw [legendre_neg_one prime_seven (by omega)]; decide

/-- 第二補充定律實例：`(2/7) = 1`（`7 ≡ −1 mod 8`），`(2/5) = −1`（`5 mod 8`）。 -/
theorem two_examples :
    legendre 7 2 = 1 ∧ legendre 5 2 = -1 ∧ legendre 17 2 = 1 := by
  refine ⟨?_, ?_, by decide⟩
  · rw [legendre_two prime_seven (by omega)]; decide
  · rw [legendre_two prime_five (by omega)]; decide

/-- Gauss 引理實例：`(3/7) = (−1)^μ`，`μ = #{3, 6, 2 中 > 3 者} = 1`。 -/
theorem gauss_example : gaussMu 7 3 = 1 ∧ legendre 7 3 = -1 := by decide

/-- 格點計數實例：`⌊7/5⌋+⌊14/5⌋ + ⌊5/7⌋+⌊10/7⌋+⌊15/7⌋ = 3 + 3 = 2·3`。 -/
theorem lattice_example :
    eisensteinSum 5 7 + eisensteinSum 7 5 = ((5 - 1) / 2) * ((7 - 1) / 2) :=
  lattice_count prime_five (by omega) prime_seven (by omega) (by omega)

end Examples.QuadReciprocity
