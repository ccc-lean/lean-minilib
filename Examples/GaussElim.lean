/-
# Examples.GaussElim

Gauss 消去、秩–零化度的範例（同時是迴歸測試：編譯通過即所有範例成立）。
以實數上的具體 3×3 方程組為例：
`x + y + z = 6`、`x - y + z = 2`、`2x + y - z = 1`，解為 `(1, 2, 3)`。
-/

import Minilib
set_option autoImplicit false

namespace Examples.GaussElim

open Minilib GaussElim

/-- 係數向量 `(a, b, c)`（`Fin 3 → Real`）。 -/
noncomputable def coeff3 (a b c : Real) : Fin 3 → Real :=
  fun j => if j = 0 then a else if j = 1 then b else c

/-- 未知數向量 `(x, y, z)`。 -/
noncomputable def vec3 (x y z : Real) : Fin 3 → Real := coeff3 x y z

/-- 具體方程組：`x+y+z=6`、`x-y+z=2`、`2x+y-z=1`。 -/
noncomputable def sys3 : Sys 3 Real :=
  [(coeff3 1 1 1, 6), (coeff3 1 (-1) 1, 2), (coeff3 2 1 (-1), 1)]

theorem dot_coeff3 (a b c : Real) (y : Fin 3 → Real) :
    dot (coeff3 a b c) y = a * y 0 + b * y 1 + c * y 2 := by
  unfold dot
  rw [Matrix.sumFin_three]
  simp [coeff3]

/-- `(1, 2, 3)` 是解。 -/
theorem sol_123 : Sol sys3 (vec3 1 2 3) := by
  intro row hrow
  simp only [sys3, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl <;> rw [dot_coeff3] <;> simp [vec3, coeff3] <;> grind

/-- 解唯一：任何解都等於 `(1, 2, 3)`（三條方程線性決定三個未知數）。 -/
theorem sol_unique {y : Fin 3 → Real} (hy : Sol sys3 y) :
    y = vec3 1 2 3 := by
  have h1 := hy (coeff3 1 1 1, 6) (by simp [sys3])
  have h2 := hy (coeff3 1 (-1) 1, 2) (by simp [sys3])
  have h3 := hy (coeff3 2 1 (-1), 1) (by simp [sys3])
  rw [dot_coeff3] at h1 h2 h3
  funext j
  induction j using Fin.cases with
  | zero => show y 0 = 1; grind
  | succ j =>
    induction j using Fin.cases with
    | zero => show y 1 = 2; grind
    | succ j =>
      induction j using Fin.cases with
      | zero => show y 2 = 3; grind
      | succ j => exact j.elim0

/-- **Gauss 消去主定理**套用到 `sys3`：存在階梯形、自由變數參數化，
且有解判準成立（`sys3` 確實有解）。 -/
example : ∃ r sys' k, ∃ φ : (Fin k → Real) → (Fin 3 → Real),
    RowEquiv sys3 sys' ∧ Echelon 3 r sys' ∧ k + r = 3
    ∧ Function.Injective φ
    ∧ (∀ x, HomSol sys3 x ↔ ∃ t, x = φ t) := by
  obtain ⟨r, sys', k, φ, hequiv, hechelon, hk, hinj, -, -, hhom, -, -⟩ :=
    gauss_elimination sys3
  exact ⟨r, sys', k, φ, hequiv, hechelon, hk, hinj, hhom⟩

/-- 秩不超過未知數個數；自由變數個數加秩等於 3。 -/
example : rank sys3 ≤ 3 := rank_le sys3

example : ∃ k, ∃ φ : (Fin k → Real) → (Fin 3 → Real),
    k + rank sys3 = 3 ∧ Function.Injective φ
    ∧ (∀ x, HomSol sys3 x ↔ ∃ t, x = φ t) := by
  obtain ⟨k, φ, hk, hinj, -, -, hhom⟩ := rank_nullity sys3
  exact ⟨k, φ, hk, hinj, hhom⟩

/-- 齊次解只有零（由解唯一性：`x` 與 `0` 都是齊次解的平移）。 -/
example {x : Fin 3 → Real} (hx : HomSol sys3 x) : x = vzero := by
  have hsol : Sol sys3 (vadd (vec3 1 2 3) x) := by
    intro row hrow
    rw [dot_vadd, sol_123 row hrow, hx row hrow]; grind
  have h := sol_unique hsol
  funext j
  have hj := congrFun h j
  show x j = 0
  unfold vadd vec3 coeff3 at hj
  induction j using Fin.cases with
  | zero => simp at hj; grind
  | succ j =>
    induction j using Fin.cases with
    | zero => simp at hj; grind
    | succ j =>
      induction j using Fin.cases with
      | zero => simp at hj; grind
      | succ j => exact j.elim0

/-- 奇異方程組 `x + y = 3`、`2x + 2y = 6`：解不唯一，
`(1, 2)` 與 `(3, 0)` 都是解，其差是齊次解（自由變數存在）。 -/
noncomputable def coeff2 (a b : Real) : Fin 2 → Real :=
  fun j => if j = 0 then a else b

noncomputable def sys2 : Sys 2 Real := [(coeff2 1 1, 3), (coeff2 2 2, 6)]

theorem dot_coeff2 (a b : Real) (y : Fin 2 → Real) :
    dot (coeff2 a b) y = a * y 0 + b * y 1 := by
  unfold dot
  rw [Matrix.sumFin_two]
  simp [coeff2]

example : Sol sys2 (coeff2 1 2) ∧ Sol sys2 (coeff2 3 0) := by
  constructor <;> intro row hrow <;>
    simp only [sys2, List.mem_cons, List.not_mem_nil, or_false] at hrow <;>
    rcases hrow with rfl | rfl <;> rw [dot_coeff2] <;> simp [coeff2] <;> grind

/-- 矛盾方程組 `x = 1`、`x = 2` 無解（有解判準的另一面）。 -/
example : ¬ ∃ x : Fin 1 → Real,
    Sol [(coeff2 1 0 ∘ Fin.castSucc, 1), (coeff2 1 0 ∘ Fin.castSucc, 2)] x := by
  rintro ⟨x, hx⟩
  have h1 := hx (coeff2 1 0 ∘ Fin.castSucc, 1) (by simp)
  have h2 := hx (coeff2 1 0 ∘ Fin.castSucc, 2) (by simp)
  unfold dot at h1 h2
  simp [Matrix.sumFin, coeff2] at h1 h2
  grind

end Examples.GaussElim
