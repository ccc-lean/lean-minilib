/-
# Examples.HarmonicPythag

調和數非整數與畢氏三元數分類的範例
（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib
set_option autoImplicit false

namespace Examples.HarmonicPythag

open Minilib.NumberTheory

/-- `H₂ = 3/2`、`H₃ = 11/6`。 -/
example : harmonic 2 = 3 / 2 := by grind [harmonic]
example : harmonic 3 = 11 / 6 := by grind [harmonic]

/-- **`Hₙ`（`n ≥ 2`）不是整數**，例如 `H₂`、`H₁₀₀`。 -/
example : ¬ ∃ m : Nat, harmonic 2 = (m : Rat) :=
  harmonic_not_integer (by decide)
example : ¬ ∃ m : Nat, harmonic 100 = (m : Rat) :=
  harmonic_not_integer (by decide)

/-- `(3, 4, 5)` 是本原畢氏三元數（`m = 2`、`n = 1`）。 -/
example : IsPrimitivePythag 3 4 5 :=
  primitive_pythag_iff.mpr ⟨2, 1, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- `(5, 12, 13)` 是本原畢氏三元數（`m = 3`、`n = 2`）。 -/
example : IsPrimitivePythag 5 12 13 :=
  primitive_pythag_iff.mpr ⟨3, 2, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- 分類的正向：本原三元數必來自某組 `m > n`。 -/
example {a b c : Nat} (h : IsPrimitivePythag a b c) :
    ∃ m n : Nat, n < m ∧ 1 ≤ n ∧ Nat.gcd m n = 1 ∧ m % 2 ≠ n % 2
      ∧ a = m * m - n * n ∧ b = 2 * m * n ∧ c = m * m + n * n :=
  primitive_pythag_iff.mp h

/-- 一般三元數 `(6, 8, 10)` 是本原解 `(3, 4, 5)` 的 2 倍：
分類定理給出 `d`、`m`、`n`。 -/
example : ∃ d m n : Nat, 1 ≤ d ∧ n < m ∧ 1 ≤ n ∧ Nat.gcd m n = 1
    ∧ m % 2 ≠ n % 2
    ∧ ((6 = d * (m * m - n * n) ∧ 8 = d * (2 * m * n))
      ∨ (6 = d * (2 * m * n) ∧ 8 = d * (m * m - n * n)))
    ∧ 10 = d * (m * m + n * n) :=
  pythag_classification (by decide) (by decide) (by decide)

/-- 兩股交換的 `(8, 6, 10)` 同樣被分類涵蓋。 -/
example : ∃ d m n : Nat, 1 ≤ d ∧ n < m ∧ 1 ≤ n ∧ Nat.gcd m n = 1
    ∧ m % 2 ≠ n % 2
    ∧ ((8 = d * (m * m - n * n) ∧ 6 = d * (2 * m * n))
      ∨ (8 = d * (2 * m * n) ∧ 6 = d * (m * m - n * n)))
    ∧ 10 = d * (m * m + n * n) :=
  pythag_classification (by decide) (by decide) (by decide)

end Examples.HarmonicPythag
