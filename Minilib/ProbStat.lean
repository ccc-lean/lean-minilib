/-
# Minilib.ProbStat

機率空間的最小骨架（有限／離散優先）。

## 公理清單（類別 `ProbSpace` 欄位）
- `P`：機率測度 `Set Ω → Real`。
- `p_nonneg`：`0 ≤ P s`。
- `p_empty`：`P ∅ = 0`。
- `p_full`：`P univ = 1`。
- `p_add`：不相交可加。

`p_compl`（補集公式）為定理。條件機率、Bayes 待補。
-/

import Minilib.Set
import Minilib.Calculus

namespace Minilib

/-- 兩集合不相交。 -/
def Set.Disjoint (s t : Set α) : Prop := ∀ a, ¬ (a ∈ s ∧ a ∈ t)

/-- 有限可加機率空間。 -/
class ProbSpace (Ω : Type) where
  P : Set Ω → Real
  p_nonneg : ∀ s : Set Ω, 0 ≤ P s
  p_empty : P ∅ = 0
  p_full : P univ = 1
  p_add : ∀ s t : Set Ω, Set.Disjoint s t → P s + P t = P (s ∪ t)

namespace ProbSpace

open Ring

variable {Ω : Type} [ProbSpace Ω]

open Set

/-- 補集公式：`P sᶜ = 1 − P s`。 -/
theorem p_compl (s : Set Ω) : P (compl s) = 1 - P s := by
  have hd : Disjoint s (compl s) := by
    intro a hpair
    exact hpair.right hpair.left
  have hK : P s + P (compl s) = 1 := by
    have h1 : P (s ∪ compl s) = 1 := by rw [union_compl, p_full]
    rw [p_add s (compl s) hd]
    exact h1
  calc P (compl s) = 0 + P (compl s) := (zero_add _).symm
    _ = (-(P s) + P s) + P (compl s) := by rw [add_left_neg (P s)]
    _ = -(P s) + (P s + P (compl s)) := add_assoc _ _ _
    _ = -(P s) + 1 := by rw [hK]
    _ = 1 - P s := by rw [sub_eq_add_neg, add_comm]

end ProbSpace

end Minilib
