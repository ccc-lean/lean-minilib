/-
# Examples.GramSchmidt

Gram–Schmidt 正交化與標準正交基的範例（同時是迴歸測試：編譯通過即範例成立）。
在 `ℝ³` 中對 `v₀ = (1, 1, 0)`、`v₁ = (1, 0, 1)`、`v₂ = (0, 1, 1)` 做正交化，
並驗證標準基展開與單位化。
-/

import Minilib
set_option autoImplicit false

namespace Examples.GramSchmidt

open Minilib GramSchmidt GaussElim Matrix

/-- 三維向量 `(a, b, c)`（`Fin 3 → Real`）。 -/
noncomputable def vec3 (a b c : Real) : Vec 3 :=
  fun j => if j = 0 then a else if j = 1 then b else c

/-- 待正交化的三個向量（其後皆為零向量）。 -/
noncomputable def vs : Nat → Vec 3
  | 0 => vec3 1 1 0
  | 1 => vec3 1 0 1
  | 2 => vec3 0 1 1
  | _ + 3 => vzero

/-- `vec3` 的內積是分量乘積和。 -/
theorem dot_vec3 (a b c x y z : Real) :
    dot (vec3 a b c) (vec3 x y z) = a * x + b * y + c * z := by
  unfold dot
  rw [sumFin_three]
  simp [vec3]

/-- 第一個殘差就是 `v₀` 本身（投影項為空組合），故非零。 -/
theorem residual_zero_ne : gsResidual vs 0 ≠ vzero := by
  intro h
  have h0 := congrFun h 0
  simp only [gsResidual, comb, vs, vec3, vsub, vzero] at h0
  grind

/-- 第一個輸出是單位向量。 -/
theorem gs_zero_unit : dot (gs vs 0) (gs vs 0) = 1 :=
  gs_unit residual_zero_ne

/-- 輸出兩兩正交（前三個）。 -/
theorem gs_orth_examples :
    dot (gs vs 0) (gs vs 1) = 0 ∧ dot (gs vs 0) (gs vs 2) = 0
    ∧ dot (gs vs 1) (gs vs 2) = 0 :=
  ⟨gs_orth vs (by decide), gs_orth vs (by decide), gs_orth vs (by decide)⟩

/-- 張成空間保持：`v₂` 在前三個輸出張成的空間中，
第一個輸出在 `v₀` 張成的空間中。 -/
theorem span_examples :
    InSpan (gs vs) 3 (vs 2) ∧ InSpan vs 1 (gs vs 0)
    ∧ (InSpan vs 3 (vec3 1 2 3) ↔ InSpan (gs vs) 3 (vec3 1 2 3)) :=
  ⟨mem_span_gs vs 2, gs_mem_span vs 0, span_gs_iff vs 3 _⟩

/-- 標準基在 `ℝ³` 中標準正交，座標就是分量。 -/
theorem stdBasis_examples :
    dot (stdBasis (0 : Fin 3)) (stdBasis 1) = 0
    ∧ dot (stdBasis (2 : Fin 3)) (stdBasis 2) = 1
    ∧ dot (vec3 2 3 5) (stdBasis 1) = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dot_stdBasis, ite_eq_right (by decide)]
  · rw [dot_stdBasis, ite_eq_left rfl]
  · rw [dot_stdBasis_right]; simp [vec3]

/-- 標準基展開：`(2, 3, 5) = Σᵢ ⟨x, eᵢ⟩ eᵢ`。 -/
theorem expand_example :
    vec3 2 3 5 = sumVec (fun i => vsmul (dot (vec3 2 3 5) (stdBasis i))
      (stdBasis i)) :=
  expand_stdBasis _

/-- `(3, 4, 0)` 的範數是 5，單位化後是單位向量。 -/
theorem norm_example : norm (vec3 3 4 0) = 5 := by
  unfold norm
  rw [dot_vec3]
  apply Real.sqrt_eq_of (by grind)
  grind

/-- `(3, 4, 0)` 的單位化是單位向量。 -/
theorem normalize_example :
    dot (normalize (vec3 3 4 0)) (normalize (vec3 3 4 0)) = 1 := by
  apply dot_normalize_self
  intro h
  have h0 := congrFun h 0
  simp only [vec3, vzero] at h0
  grind

#print axioms gs_orth
#print axioms gs_unit
#print axioms span_gs_iff
#print axioms expand_stdBasis
#print axioms dot_stdBasis

end Examples.GramSchmidt
