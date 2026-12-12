/-
# Examples.Spectral

譜定理的範例（同時是迴歸測試：編譯通過即範例成立）。
對稱矩陣 `A = [[2, 1], [1, 2]]`：套用 `spectral_theorem` 得到
標準正交特徵基，並具體驗證特徵向量 `(1, 1)`（特徵值 `3`）與
`(1, -1)`（特徵值 `1`）互相正交。
-/

import Minilib
set_option autoImplicit false

namespace Examples.Spectral

open Minilib Spectral GaussElim GramSchmidt Matrix

/-- 對稱矩陣 `[[2, 1], [1, 2]]`。 -/
noncomputable def A2 : Fin 2 → Fin 2 → Real :=
  fun i j => if i = j then 2 else 1

/-- `A2` 對稱。 -/
theorem symm_A2 : Symm A2 := by
  intro i j
  show (if i = j then (2 : Real) else 1) = (if j = i then 2 else 1)
  cases em (i = j) with
  | inl heq => rw [ite_eq_left heq, ite_eq_left heq.symm]
  | inr hne =>
    rw [ite_eq_right hne, ite_eq_right (fun h => hne h.symm)]

/-- **套用譜定理**：`A2` 有標準正交特徵基。 -/
theorem exists_eigenbasis_A2 :
    ∃ e : Fin 2 → Vec 2, ∃ lam : Fin 2 → Real,
      (∀ i j, dot (e i) (e j) = if i = j then 1 else 0) ∧
      ∀ k, mulVec A2 (e k) = vsmul (lam k) (e k) :=
  spectral_theorem symm_A2

/-- 二維向量 `(a, b)`。 -/
noncomputable def vec2 (a b : Real) : Vec 2 :=
  fun j => if j = 0 then a else b

/-- `(1, 1)` 是特徵值 `3` 的特徵向量。 -/
theorem eigen_one_one : mulVec A2 (vec2 1 1) = vsmul 3 (vec2 1 1) := by
  funext i
  show sumFin 2 (fun j => A2 i j * vec2 1 1 j) = 3 * vec2 1 1 i
  rw [sumFin_two]
  have hi : i = 0 ∨ i = 1 := by
    have h := i.isLt
    cases Nat.eq_zero_or_pos i.val with
    | inl h0 => exact Or.inl (Fin.ext h0)
    | inr hpos => exact Or.inr (Fin.ext (by omega))
  cases hi with
  | inl rfl => simp [A2, vec2]; grind
  | inr rfl => simp [A2, vec2]; grind

/-- `(1, -1)` 是特徵值 `1` 的特徵向量。 -/
theorem eigen_one_neg_one :
    mulVec A2 (vec2 1 (-1)) = vsmul 1 (vec2 1 (-1)) := by
  funext i
  show sumFin 2 (fun j => A2 i j * vec2 1 (-1) j) = 1 * vec2 1 (-1) i
  rw [sumFin_two]
  have hi : i = 0 ∨ i = 1 := by
    have h := i.isLt
    cases Nat.eq_zero_or_pos i.val with
    | inl h0 => exact Or.inl (Fin.ext h0)
    | inr hpos => exact Or.inr (Fin.ext (by omega))
  cases hi with
  | inl rfl => simp [A2, vec2]; grind
  | inr rfl => simp [A2, vec2]; grind

/-- 兩個特徵向量互相正交。 -/
theorem orth_eigenvectors : dot (vec2 1 1) (vec2 1 (-1)) = 0 := by
  show sumFin 2 (fun j => vec2 1 1 j * vec2 1 (-1) j) = 0
  rw [sumFin_two]
  simp [vec2]; grind

end Examples.Spectral
