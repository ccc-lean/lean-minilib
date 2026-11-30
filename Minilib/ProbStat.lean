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

set_option autoImplicit false

namespace Minilib

/-- 兩集合不相交。 -/
def Set.Disjoint {α : Type} (s t : Set α) : Prop := ∀ a, ¬ (a ∈ s ∧ a ∈ t)

/-- 有限可加機率空間。 -/
class ProbSpace (Ω : Type) where
  P : Set Ω → Real
  p_nonneg : ∀ s : Set Ω, 0 ≤ P s
  p_empty : P ∅ = 0
  p_full : P Set.univ = 1
  p_add : ∀ s t : Set Ω, Set.Disjoint s t → P s + P t = P (s ∪ t)

namespace ProbSpace

open Ring LinearOrderedField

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

/-- 單調性：子事件的機率不超過父事件。 -/
theorem p_mono {s t : Set Ω} (hsub : s ⊆ t) : P s ≤ P t := by
  have hsplit : t = s ∪ (t \ s) := Set.eq_union_diff hsub
  have hdisj : Set.Disjoint s (t \ s) := by
    intro a hpair
    have hp : a ∈ t ∧ ¬ a ∈ s := hpair.right
    exact hp.right hpair.left
  have h1 := p_add s (t \ s) hdisj
  rw [← hsplit] at h1
  have h2 : P s ≤ P s + P (t \ s) := le_add_of_nonneg_right (p_nonneg (t \ s))
  rwa [h1] at h2

/-- 容斥公式：`P (s ∪ t) = P s + P t − P (s ∩ t)`。 -/
theorem p_union (s t : Set Ω) : P (s ∪ t) = P s + P t - P (s ∩ t) := by
  have hsplit : s ∪ t = s ∪ (t \ s) := by
    refine Set.ext fun a => ?_
    constructor
    · intro h
      cases h with
      | inl hs => exact Or.inl hs
      | inr ht =>
        cases em (a ∈ s) with
        | inl hs => exact Or.inl hs
        | inr hns => exact Or.inr ⟨ht, hns⟩
    · intro h
      cases h with
      | inl hs => exact Or.inl hs
      | inr hd => exact Or.inr hd.left
  have hdisj1 : Set.Disjoint s (t \ s) := by
    intro a hpair
    have hp : a ∈ t ∧ ¬ a ∈ s := hpair.right
    exact hp.right hpair.left
  have h1 : P (s ∪ t) = P s + P (t \ s) := by
    rw [hsplit]
    exact (p_add s (t \ s) hdisj1).symm
  have hsplit2 : t = (s ∩ t) ∪ (t \ s) := by
    refine Set.ext fun a => ?_
    constructor
    · intro h
      cases em (a ∈ s) with
      | inl hs => exact Or.inl ⟨hs, h⟩
      | inr hns => exact Or.inr ⟨h, hns⟩
    · intro h
      cases h with
      | inl hst => exact hst.right
      | inr hd => exact hd.left
  have hdisj2 : Set.Disjoint (s ∩ t) (t \ s) := by
    intro a hpair
    have hp1 : a ∈ s ∧ a ∈ t := hpair.left
    have hp2 : a ∈ t ∧ ¬ a ∈ s := hpair.right
    exact hp2.right hp1.left
  have h2 : P t = P (s ∩ t) + P (t \ s) := by
    have hp := (p_add (s ∩ t) (t \ s) hdisj2).symm
    rw [← hsplit2] at hp
    exact hp
  have h3 : P (t \ s) = P t - P (s ∩ t) := eq_sub_of_add_eq h2.symm
  rw [h1, h3, sub_eq_add_neg, ← add_assoc, ← sub_eq_add_neg]

/-- 補集的容斥形式。 -/
theorem p_compl_union (s t : Set Ω) :
    P (compl (s ∪ t)) = 1 - (P s + P t - P (s ∩ t)) := by
  rw [p_compl, p_union]

end ProbSpace

/-! ## 均勻分佈：`ProbSpace` 公理的具體模型 -/

section Uniform

open scoped Classical
open LinearOrderedField Ring Field

variable {α : Type}

/-- 依集合過濾列表（用古典可判定性，故 `noncomputable`）。 -/
noncomputable def setFilter (s : Set α) : List α → List α
  | [] => []
  | x :: xs => if s x then x :: setFilter s xs else setFilter s xs

theorem setFilter_cons (s : Set α) (x : α) (xs : List α) :
    setFilter s (x :: xs) = if s x then x :: setFilter s xs else setFilter s xs :=
  rfl

/-- 過濾空集：什麼都留不下。 -/
theorem setFilter_empty (xs : List α) : setFilter ∅ xs = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : (∅ : Set α) x
    · exact absurd h id
    · rw [setFilter_cons, ite_eq_right h, ih]

/-- 過濾全集：原列表不變。 -/
theorem length_setFilter_univ (xs : List α) :
    (setFilter Set.univ xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [setFilter_cons, ite_eq_left (show Set.univ x from trivial)]
    simp only [List.length_cons, ih]

/-- 過濾不相交聯集：計數可加。 -/
theorem length_setFilter_union {s t : Set α} (hd : Set.Disjoint s t) (xs : List α) :
    (setFilter (s ∪ t) xs).length
      = (setFilter s xs).length + (setFilter t xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [setFilter_cons, setFilter_cons, setFilter_cons,
      show (s ∪ t) x = (s x ∨ t x) from rfl]
    by_cases hs : s x
    · have htn : ¬ t x := fun ht => hd x ⟨hs, ht⟩
      rw [ite_eq_left (Or.inl hs), ite_eq_left hs, ite_eq_right htn]
      simp only [List.length_cons, ih]
      omega
    · by_cases ht : t x
      · rw [ite_eq_left (Or.inr ht), ite_eq_right hs, ite_eq_left ht]
        simp only [List.length_cons, ih]
        omega
      · rw [ite_eq_right (fun hst => hst.elim hs ht), ite_eq_right hs, ite_eq_right ht, ih]

/-- 非空列表長度為正。 -/
theorem list_length_pos {xs : List α} (h : xs ≠ []) : 0 < xs.length := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x xs => exact Nat.succ_pos _

/-- 非空列表上的均勻分佈：`P s = #{x ∈ xs | s x} / xs.length`。 -/
noncomputable def uniform (xs : List α) (s : Set α) : Real :=
  natCast (setFilter s xs).length / natCast xs.length

theorem uniform_empty (xs : List α) : uniform xs ∅ = 0 := by
  show natCast (setFilter ∅ xs).length / natCast xs.length = 0
  rw [setFilter_empty]
  show (0 : Real) / natCast xs.length = 0
  rw [Field.div_eq_mul_inv, Ring.zero_mul]

theorem uniform_full (xs : List α) (hne : xs ≠ []) :
    uniform xs Set.univ = 1 := by
  show natCast (setFilter Set.univ xs).length / natCast xs.length = 1
  rw [length_setFilter_univ]
  have hpos : 0 < natCast xs.length := natCast_pos _ (list_length_pos hne)
  exact mul_inv_cancel (natCast xs.length) (Ne.symm hpos.right)

set_option warn.classDefReducibility false in
/-- **`ProbSpace` 公理的具體模型**：非空列表上的均勻分佈。
    這證明五條公理至少是相對一致的。 -/
noncomputable def uniformProbSpace (xs : List α) (hne : xs ≠ []) :
    ProbSpace α where
  P := uniform xs
  p_nonneg := by
    intro s
    refine mul_nonneg (natCast_nonneg _) ?_
    exact le_of_lt (inv_pos (natCast_pos _ (list_length_pos hne)))
  p_empty := uniform_empty xs
  p_full := uniform_full xs hne
  p_add := by
    intro s t hd
    show natCast (setFilter s xs).length * inv (natCast xs.length)
        + natCast (setFilter t xs).length * inv (natCast xs.length)
      = natCast (setFilter (s ∪ t) xs).length * inv (natCast xs.length)
    rw [length_setFilter_union hd, natCast_add, Ring.right_distrib]

end Uniform

/-! ## 有限統計 -/

section Stats

open LinearOrderedField Ring Field

/-- 列表的總和。 -/
noncomputable def listSum : List Real → Real
  | [] => 0
  | x :: xs => x + listSum xs

/-- 全非負的列表，總和非負。 -/
theorem listSum_nonneg {xs : List Real} (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ listSum xs := by
  induction xs with
  | nil => exact le_refl 0
  | cons x xs ih =>
    exact add_nonneg (h x (List.Mem.head xs)) (ih fun y hy => h y (List.Mem.tail _ hy))

/-- 平均數（總和除以長度；空列表定為 0）。 -/
noncomputable def mean (xs : List Real) : Real :=
  listSum xs / natCast xs.length

/-- 非負資料的平均數非負。 -/
theorem mean_nonneg {xs : List Real} (hne : xs ≠ []) (h : ∀ x ∈ xs, 0 ≤ x) :
    0 ≤ mean xs := by
  show 0 ≤ listSum xs * inv (natCast xs.length)
  exact mul_nonneg (listSum_nonneg h)
    (le_of_lt (inv_pos (natCast_pos _ (list_length_pos hne))))

/-- 變異數：偏差平方的平均。 -/
noncomputable def variance (xs : List Real) : Real :=
  mean (xs.map fun x => Ring.sq (x - mean xs))

/-- 變異數非負。 -/
theorem variance_nonneg (xs : List Real) : 0 ≤ variance xs := by
  show 0 ≤ mean (xs.map fun x => Ring.sq (x - mean xs))
  cases xs with
  | nil =>
    have hmap : ([] : List Real).map
        (fun x => Ring.sq (x - mean ([] : List Real))) = [] := rfl
    have h0 : mean ([] : List Real) = 0 := by
      show listSum ([] : List Real) * inv (natCast ([] : List Real).length) = 0
      rw [show listSum ([] : List Real) = (0 : Real) from rfl, Ring.zero_mul]
    rw [hmap, h0]
    exact le_refl 0
  | cons x xs =>
    refine mean_nonneg (by rw [List.map_cons]; exact List.cons_ne_nil _ _) ?_
    intro y hy
    have ⟨z, _hz, hyz⟩ := List.mem_map.mp hy
    rw [← hyz]
    exact sq_nonneg _

end Stats

end Minilib
