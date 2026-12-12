/-
# Examples.CramerVandermonde

一般 Cramer 法則與 Vandermonde 行列式的範例（同時是迴歸測試：編譯通過即所有範例成立）。
以實數上的 2×2 方程組 `2x + y = 5`、`x + 3y = 10`（解 `(1, 3)`，
`det A = 5`）與 Vandermonde 點 `0, 1, 2`（行列式
`(1 − 0)(2 − 0)(2 − 1) = 2`）為例。
-/

import Minilib
set_option autoImplicit false

namespace Examples.CramerVandermonde

open Minilib Matrix

/-- 係數矩陣 `[[2, 1], [1, 3]]`。 -/
noncomputable def A2 : Mat 2 Real :=
  fun i j => if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 1 else 3)

/-- 右端項 `(5, 10)`。 -/
noncomputable def b2 : Fin 2 → Real := fun i => if i = 0 then 5 else 10

/-- 解 `(1, 3)`。 -/
noncomputable def x2 : Fin 2 → Real := fun i => if i = 0 then 1 else 3

/-- `det A = 2·3 − 1·1 = 5`。 -/
theorem det_A2 : det 2 A2 = 5 := by
  rw [det_two]
  show A2 0 0 * A2 1 1 - A2 0 1 * A2 1 0 = 5
  simp only [A2]
  grind

/-- `(1, 3)` 是解：`2·1 + 3 = 5`、`1 + 3·3 = 10`。 -/
theorem sol_x2 : ∀ i, matVec A2 x2 i = b2 i := by
  intro i
  rcases fin2_cases i with rfl | rfl <;>
    · show sumFin 2 (fun j => A2 _ j * x2 j) = _
      rw [sumFin_two]
      simp only [A2, x2, b2]
      grind

/-- **Cramer 法則實例**：解存在唯一，且就是 `(1, 3)`。 -/
theorem cramer_A2 : ∃ x : Fin 2 → Real, (∀ i, matVec A2 x i = b2 i)
    ∧ ∀ y : Fin 2 → Real, (∀ i, matVec A2 y i = b2 i) → y = x :=
  cramer A2 b2 (by rw [det_A2]; grind)

/-- 任何解都等於 `(1, 3)`（唯一性）。 -/
theorem sol_unique {y : Fin 2 → Real} (hy : ∀ i, matVec A2 y i = b2 i) : y = x2 :=
  cramer_A2.choose_spec.2 y hy |>.trans
    (cramer_A2.choose_spec.2 x2 sol_x2).symm

/-- `det(A₀) = det [[5, 1], [10, 3]] = 5`。 -/
theorem det_replaceCol_A2_zero : det 2 (replaceCol A2 0 b2) = 5 := by
  rw [det_two]
  show replaceCol A2 0 b2 0 0 * replaceCol A2 0 b2 1 1
      - replaceCol A2 0 b2 0 1 * replaceCol A2 0 b2 1 0 = 5
  simp only [replaceCol, updateCol, A2, b2]
  grind

/-- **Cramer 公式實例**：`x₀ = det(A₀)/det A = 5/5 = 1`。 -/
theorem cramer_formula_A2_zero :
    x2 0 = det 2 (replaceCol A2 0 b2) * Field.inv (det 2 A2) :=
  cramer_formula A2 b2 (by rw [det_A2]; grind) sol_x2 0

/-- Vandermonde 點 `(0, 1, 2)`。 -/
noncomputable def pts3 : Fin 3 → Real := fun i => if i = 0 then 0 else if i = 1 then 1 else 2

/-- **Vandermonde 行列式實例**：
    `det [[1,0,0],[1,1,1],[1,2,4]] = (1−0)(2−0)(2−1) = 2`。 -/
theorem det_vandermonde_pts3 : det 3 (vandermonde pts3) = 2 := by
  rw [det_vandermonde]
  show vandProd 3 pts3 = 2
  simp only [vandProd, prodFin, pts3]
  grind

end Examples.CramerVandermonde
