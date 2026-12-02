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
import Minilib.Real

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

open Ring LinearOrderedField Field Real

variable {Ω : Type} [ProbSpace Ω]

open Set Real

/-- 全集分解：`P s + P sᶜ = 1`。 -/
theorem p_add_compl (s : Set Ω) : P s + P (compl s) = 1 := by
  have hd : Disjoint s (compl s) := by
    intro a hpair
    exact hpair.right hpair.left
  rw [p_add s (compl s) hd, union_compl, p_full]

/-- 補集公式：`P sᶜ = 1 − P s`。 -/
theorem p_compl (s : Set Ω) : P (compl s) = 1 - P s := by
  calc P (compl s) = 0 + P (compl s) := (zero_add _).symm
    _ = (-(P s) + P s) + P (compl s) := by rw [add_left_neg (P s)]
    _ = -(P s) + (P s + P (compl s)) := add_assoc _ _ _
    _ = -(P s) + 1 := by rw [p_add_compl]
    _ = 1 - P s := by rw [sub_eq_add_neg, add_comm]

/-- 機率不超過一。 -/
theorem p_le_one (s : Set Ω) : P s ≤ 1 := by
  have h1 : P s ≤ P s + P (compl s) := le_add_of_nonneg_right (p_nonneg _)
  rw [p_add_compl] at h1
  exact h1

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

/-- **Boole 不等式（聯集上界）**：`P(s ∪ t) ≤ P s + P t`。 -/
theorem p_union_le (s t : Set Ω) : P (s ∪ t) ≤ P s + P t := by
  rw [p_union]; exact sub_le_self (p_nonneg _)

/-- 補集的容斥形式。 -/
theorem p_compl_union (s t : Set Ω) :
    P (compl (s ∪ t)) = 1 - (P s + P t - P (s ∩ t)) := by
  rw [p_compl, p_union]

/-- 交集機率不超過左事件。 -/
theorem p_inter_le_left (s t : Set Ω) : P (s ∩ t) ≤ P s :=
  p_mono (inter_subset_left s t)

/-- 交集機率不超過右事件。 -/
theorem p_inter_le_right (s t : Set Ω) : P (s ∩ t) ≤ P t :=
  p_mono (inter_subset_right s t)

/-- 差集機率不超過被減事件。 -/
theorem p_diff_le (s t : Set Ω) : P (t \ s) ≤ P t :=
  p_mono (diff_subset t s)

/-! ## 條件機率與 Bayes 定理 -/

/-- 條件機率 `P(s | t) = P (s ∩ t) / P t`（`P t ≠ 0` 時才有意義）。 -/
noncomputable def p_cond (s t : Set Ω) (_ht : P t ≠ 0) : Real :=
  P (s ∩ t) / P t

/-- 條件機率不超過一。 -/
theorem p_cond_le_one (s t : Set Ω) (ht : P t ≠ 0) : p_cond s t ht ≤ 1 := by
  show P (s ∩ t) * inv (P t) ≤ 1
  have hpt : 0 < P t := ⟨p_nonneg t, Ne.symm ht⟩
  have h1 : P (s ∩ t) * inv (P t) ≤ P t * inv (P t) :=
    mul_le_mul_right (p_inter_le_right s t) (le_of_lt (inv_pos hpt))
  rw [mul_inv_cancel (P t) ht] at h1
  exact h1

/-- 自身條件機率為一。 -/
theorem p_cond_self (s : Set Ω) (hs : P s ≠ 0) : p_cond s s hs = 1 := by
  show P (s ∩ s) / P s = 1
  rw [inter_self]
  exact div_self (P s) hs

/-- Bayes 定理：`P(s | t) = P(t | s) · P(s) / P(t)`。 -/
theorem bayes (s t : Set Ω) (hs : P s ≠ 0) (ht : P t ≠ 0) :
    p_cond s t ht = p_cond t s hs * P s / P t := by
  show P (s ∩ t) * inv (P t) = (P (t ∩ s) * inv (P s)) * P s * inv (P t)
  rw [inter_comm s t, Ring.mul_assoc (P (t ∩ s)) (inv (P s)) (P s),
    inv_mul_cancel (P s) hs, Ring.mul_one]

/-- 全機率公式（二分割）：`t₁ ∪ t₂ = univ` 且不相交時
    `P s = P (s ∩ t₁) + P (s ∩ t₂)`。 -/
theorem p_total (s t₁ t₂ : Set Ω) (hcov : t₁ ∪ t₂ = univ) (hdisj : Disjoint t₁ t₂) :
    P s = P (s ∩ t₁) + P (s ∩ t₂) := by
  have hsplit : s = s ∩ t₁ ∪ s ∩ t₂ := by
    rw [← inter_distrib_left, hcov, inter_univ]
  have hd : Disjoint (s ∩ t₁) (s ∩ t₂) := by
    intro a hpair
    have h1 : a ∈ s ∧ a ∈ t₁ := hpair.left
    have h2 : a ∈ s ∧ a ∈ t₂ := hpair.right
    exact hdisj a ⟨h1.right, h2.right⟩
  conv =>
    lhs
    rw [hsplit]
  exact (p_add (s ∩ t₁) (s ∩ t₂) hd).symm

/-- 條件機率的可加性：`s₁ ∩ s₂ = ∅` 時
    `P(s₁∪s₂ | t) = P(s₁|t) + P(s₂|t)`。 -/
theorem p_cond_add (s₁ s₂ t : Set Ω) (h : Disjoint s₁ s₂) (ht : P t ≠ 0) :
    p_cond (s₁ ∪ s₂) t ht = p_cond s₁ t ht + p_cond s₂ t ht := by
  show P ((s₁ ∪ s₂) ∩ t) / P t = P (s₁ ∩ t) / P t + P (s₂ ∩ t) / P t
  rw [← Field.div_add_distrib (P (s₁ ∩ t)) (P (s₂ ∩ t)) (P t)]
  have hsplit : (s₁ ∪ s₂) ∩ t = (s₁ ∩ t) ∪ (s₂ ∩ t) := inter_distrib_right t s₁ s₂
  have hd : Disjoint (s₁ ∩ t) (s₂ ∩ t) := by
    intro a hpair
    have h1 : a ∈ s₁ ∧ a ∈ t := hpair.left
    have h2 : a ∈ s₂ ∧ a ∈ t := hpair.right
    exact h a ⟨h1.left, h2.left⟩
  rw [hsplit, p_add (s₁ ∩ t) (s₂ ∩ t) hd]

/-- 差集公式：`P (s \ t) = P s − P (s ∩ t)`。 -/
theorem p_diff (s t : Set Ω) : P (s \ t) = P s - P (s ∩ t) := by
  have hsplit : s = (s ∩ t) ∪ (s \ t) := by
    refine Set.ext fun a => ?_
    constructor
    · intro h
      cases em (a ∈ t) with
      | inl ht => exact Or.inl ⟨h, ht⟩
      | inr hnt => exact Or.inr ⟨h, hnt⟩
    · intro h
      cases h with
      | inl hst => exact hst.left
      | inr hd => exact hd.left
  have hdisj : Set.Disjoint (s ∩ t) (s \ t) := by
    intro a hpair
    have hp1 : a ∈ s ∧ a ∈ t := hpair.left
    have hp2 : a ∈ s ∧ ¬ a ∈ t := hpair.right
    exact hp2.right hp1.right
  have hp := p_add (s ∩ t) (s \ t) hdisj
  rw [← hsplit] at hp
  exact eq_sub_of_add_eq hp

end ProbSpace

/-! ## 均勻分佈：`ProbSpace` 公理的具體模型 -/

namespace Stats

open scoped Classical
open LinearOrderedField Ring Field Real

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

/-- 支撐引理：`s` 命中列表中的元素，則過濾結果非空。 -/
theorem setFilter_ne_nil_of_mem {s : Set α} {xs : List α}
    (h : ∃ x, x ∈ xs ∧ s x) : setFilter s xs ≠ [] := by
  induction xs with
  | nil =>
    cases h with
    | intro x hx => cases hx.left
  | cons y ys ih =>
    intro hnil
    cases h with
    | intro x hx =>
      cases hx.left with
      | head =>
        rw [setFilter_cons, ite_eq_left hx.right] at hnil
        exact List.cons_ne_nil _ _ hnil
      | tail _ hy' =>
        cases em (s y) with
        | inl hsy =>
          rw [setFilter_cons, ite_eq_left hsy] at hnil
          exact List.cons_ne_nil _ _ hnil
        | inr hnsy =>
          rw [setFilter_cons, ite_eq_right hnsy] at hnil
          exact ih ⟨x, hy', hx.right⟩ hnil

/-- 均勻分佈：事件命中樣本點則機率嚴格為正。 -/
theorem uniform_pos {xs : List α} (hne : xs ≠ []) {s : Set α}
    (h : ∃ x, x ∈ xs ∧ s x) : 0 < uniform xs s := by
  show 0 < natCast (setFilter s xs).length * inv (natCast xs.length)
  have h1 : 0 < natCast (setFilter s xs).length :=
    natCast_pos _ (list_length_pos (setFilter_ne_nil_of_mem h))
  have h2 : 0 < natCast xs.length := natCast_pos _ (list_length_pos hne)
  exact mul_pos h1 (inv_pos h2)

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

end Stats

/-! ## 獨立性 -/

namespace ProbSpace

open Set Ring CommRing Field ProbSpace Real

variable {Ω : Type} [ProbSpace Ω]

/-- 兩事件獨立：`P (s ∩ t) = P s · P t`。 -/
def Independent (s t : Set Ω) : Prop := P (s ∩ t) = P s * P t

/-- 獨立性對稱。 -/
theorem independent_symm {s t : Set Ω} (h : Independent s t) : Independent t s := by
  show P (t ∩ s) = P t * P s
  rw [inter_comm t s, h, mul_comm]

/-- 與補集事件獨立（左側）。 -/
theorem independent_compl_left {s t : Set Ω} (h : Independent s t) :
    Independent (compl s) t := by
  show P (compl s ∩ t) = P (compl s) * P t
  have h1 : compl s ∩ t = t \ s := by
    refine ext fun a => ?_
    constructor
    · intro hh; exact ⟨hh.right, hh.left⟩
    · intro hh; exact ⟨hh.right, hh.left⟩
  rw [h1, p_diff t s, inter_comm t s, h, p_compl s,
    sub_eq_add_neg (1) (P s), right_distrib, one_mul, neg_mul,
    sub_eq_add_neg (P t) (P s * P t)]

/-- 與補集事件獨立（右側）。 -/
theorem independent_compl_right {s t : Set Ω} (h : Independent s t) :
    Independent s (compl t) := by
  show P (s \ t) = P s * P (compl t)
  rw [p_diff s t, h, p_compl t, sub_eq_add_neg (1) (P t), left_distrib, mul_one,
    mul_neg, sub_eq_add_neg (P s) (P s * P t)]

/-- 獨立性與條件機率的等價。 -/
theorem independent_iff_cond (s t : Set Ω) (ht : P t ≠ 0) :
    Independent s t ↔ p_cond s t ht = P s := by
  show P (s ∩ t) = P s * P t ↔ P (s ∩ t) * inv (P t) = P s
  constructor
  · intro h
    rw [h, mul_comm (P s) (P t), mul_assoc (P t) (P s) (inv (P t)),
      mul_comm (P s) (inv (P t)), ← mul_assoc (P t) (inv (P t)) (P s),
      mul_inv_cancel (P t) ht, one_mul]
  · intro h
    have h1 : P (s ∩ t) * inv (P t) * P t = P s * P t := by rw [h]
    rw [mul_assoc, inv_mul_cancel (P t) ht, mul_one] at h1
    exact h1

end ProbSpace

/-! ## 有限統計 -/

namespace Stats

open LinearOrderedField Ring Field Real

/-- 列表的總和。 -/
noncomputable def listSum : List Real → Real
  | [] => 0
  | x :: xs => x + listSum xs

/-- 總和對串接可拆。 -/
theorem listSum_append (xs ys : List Real) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil =>
    show listSum ys = (0 : Real) + listSum ys
    rw [Ring.zero_add]
  | cons x xs ih =>
    rw [List.cons_append, listSum, listSum, ih, add_assoc]

/-- 全非負的列表，總和非負。 -/
theorem listSum_nonneg {xs : List Real} (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ listSum xs := by
  induction xs with
  | nil => exact le_refl 0
  | cons x xs ih =>
    exact add_nonneg (h x (List.Mem.head xs)) (ih fun y hy => h y (List.Mem.tail _ hy))

/-- 恆等映射不變總和。 -/
theorem listSum_map_id (xs : List Real) : listSum (xs.map fun x => x) = listSum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show x + listSum (xs.map fun x => x) = x + listSum xs
    rw [ih]

/-- 逐點相等的函數，總和相等。 -/
theorem listSum_congr {xs : List Real} {f g : Real → Real}
    (h : ∀ x ∈ xs, f x = g x) : listSum (xs.map f) = listSum (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show f x + listSum (xs.map f) = g x + listSum (xs.map g)
    rw [h x (List.Mem.head xs), ih fun y hy => h y (List.Mem.tail _ hy)]

/-- 總和對逐點加法分配。 -/
theorem listSum_add_map (xs : List Real) (f g : Real → Real) :
    listSum (xs.map fun x => f x + g x)
      = listSum (xs.map f) + listSum (xs.map g) := by
  induction xs with
  | nil => show (0 : Real) = (0 : Real) + 0; rw [Ring.add_zero]
  | cons x xs ih =>
    show f x + g x + listSum (xs.map fun x => f x + g x)
        = (f x + listSum (xs.map f)) + (g x + listSum (xs.map g))
    rw [ih, CommRing.add_add_swap]

/-- 逐點右乘常數的總和。 -/
theorem listSum_map_mul_right (xs : List Real) (c : Real) :
    listSum (xs.map fun x => x * c) = listSum xs * c := by
  induction xs with
  | nil => show (0 : Real) = (0 : Real) * c; exact (Ring.zero_mul c).symm
  | cons x xs ih =>
    show x * c + listSum (xs.map fun x => x * c) = (x + listSum xs) * c
    rw [ih, Ring.right_distrib]

/-- 逐點左乘取負的總和。 -/
theorem listSum_map_mul_neg_left (xs : List Real) (c : Real) (f : Real → Real) :
    listSum (xs.map fun x => -(c * f x)) = -(c * listSum (xs.map f)) := by
  induction xs with
  | nil => show (0 : Real) = -(c * (0 : Real)); rw [Ring.mul_zero, Ring.neg_zero]
  | cons x xs ih =>
    show -(c * f x) + listSum (xs.map fun x => -(c * f x))
        = -(c * (f x + listSum (xs.map f)))
    rw [ih, ← Ring.neg_add, ← Ring.left_distrib]

/-- 逐點右乘取負的總和。 -/
theorem listSum_map_mul_neg_right (xs : List Real) (c : Real) (f : Real → Real) :
    listSum (xs.map fun x => -(f x * c)) = -(listSum (xs.map f) * c) := by
  induction xs with
  | nil => show (0 : Real) = -((0 : Real) * c); rw [Ring.zero_mul, Ring.neg_zero]
  | cons x xs ih =>
    show -(f x * c) + listSum (xs.map fun x => -(f x * c))
        = -((f x + listSum (xs.map f)) * c)
    rw [ih, ← Ring.neg_add, ← Ring.right_distrib]

theorem listSum_mono {xs : List Real} {f g : Real → Real}
    (h : ∀ x ∈ xs, f x ≤ g x) : listSum (xs.map f) ≤ listSum (xs.map g) := by
  induction xs with
  | nil => exact le_refl 0
  | cons x xs ih =>
    show f x + listSum (xs.map f) ≤ g x + listSum (xs.map g)
    exact add_le_add (h x (List.Mem.head xs))
      (ih fun y hy => h y (List.Mem.tail _ hy))

/-- 全非負且總和為零，則每項為零。 -/
theorem listSum_eq_zero {xs : List Real} (h : ∀ x ∈ xs, 0 ≤ x)
    (hz : listSum xs = 0) : ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons x xs ih =>
    intro y hy
    have hn : 0 ≤ listSum xs := listSum_nonneg fun z hz' => h z (List.Mem.tail _ hz')
    have heq : x + listSum xs = (0 : Real) := hz
    have hsplit := add_eq_zero_of_nonneg (h x (List.Mem.head xs)) hn heq
    cases hy with
    | head => exact hsplit.left
    | tail _ hm =>
      exact ih (fun z hz2 => h z (List.Mem.tail _ hz2)) hsplit.right y hm


/-- 平均數（總和除以長度；空列表定為 0）。 -/
noncomputable def mean (xs : List Real) : Real :=
  listSum xs / natCast xs.length

/-- 非負資料的平均數非負。 -/
theorem mean_nonneg {xs : List Real} (hne : xs ≠ []) (h : ∀ x ∈ xs, 0 ≤ x) :
    0 ≤ mean xs := by
  show 0 ≤ listSum xs * inv (natCast xs.length)
  exact mul_nonneg (listSum_nonneg h)
    (le_of_lt (inv_pos (natCast_pos _ (list_length_pos hne))))

/-- 逐點不超過則平均數不超過（非空）。 -/
theorem mean_mono {xs : List Real} (hne : xs ≠ []) {f g : Real → Real}
    (h : ∀ x ∈ xs, f x ≤ g x) : mean (xs.map f) ≤ mean (xs.map g) := by
  show listSum (xs.map f) * inv (natCast (xs.map f).length)
      ≤ listSum (xs.map g) * inv (natCast (xs.map g).length)
  rw [List.length_map, List.length_map]
  exact mul_le_mul_right (listSum_mono h)
    (le_of_lt (inv_pos (natCast_pos _ (list_length_pos hne))))

/-- 變異數：偏差平方的平均。 -/
noncomputable def variance (xs : List Real) : Real :=
  mean (xs.map fun x => Ring.sq (x - mean xs))

/-- 常數列表的總和＝長度 × 常數。 -/
theorem listSum_map_const (xs : List Real) (c : Real) :
    listSum (xs.map fun _ => c) = natCast xs.length * c := by
  induction xs with
  | nil => show (0 : Real) = (0 : Real) * c; exact (Ring.zero_mul c).symm
  | cons x xs ih =>
    show c + listSum (xs.map fun _ => c) = natCast (xs.length + 1) * c
    rw [ih, show natCast (xs.length + 1) = natCast xs.length + 1 from rfl,
      Ring.right_distrib, Ring.one_mul, Ring.add_comm]

/-- 非空常數列表的平均數就是該常數。 -/
theorem mean_map_const {xs : List Real} (hne : xs ≠ []) (c : Real) :
    mean (xs.map fun _ => c) = c := by
  have hne0 : natCast xs.length ≠ 0 :=
    Ne.symm (natCast_pos _ (list_length_pos hne)).right
  show listSum (xs.map fun _ => c) * inv (natCast (xs.map fun _ => c).length) = c
  rw [listSum_map_const, List.length_map, Ring.mul_assoc,
    ← CommRing.mul_left_comm c (natCast xs.length) (inv (natCast xs.length)),
    mul_inv_cancel (natCast xs.length) hne0, Ring.mul_one]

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

/-- 逐點相等的函數，平均數相等。 -/
theorem mean_congr {xs : List Real} (_hne : xs ≠ []) {f g : Real → Real}
    (h : ∀ x ∈ xs, f x = g x) : mean (xs.map f) = mean (xs.map g) := by
  show listSum (xs.map f) * inv (natCast (xs.map f).length)
      = listSum (xs.map g) * inv (natCast (xs.map g).length)
  rw [listSum_congr h, List.length_map, List.length_map]

/-- 平均數對逐點加法分配（非空）。 -/
theorem mean_add_map {xs : List Real} (_hne : xs ≠ []) (f g : Real → Real) :
    mean (xs.map fun x => f x + g x) = mean (xs.map f) + mean (xs.map g) := by
  show listSum (xs.map fun x => f x + g x)
      * inv (natCast (xs.map fun x => f x + g x).length)
      = listSum (xs.map f) * inv (natCast (xs.map f).length)
        + listSum (xs.map g) * inv (natCast (xs.map g).length)
  rw [listSum_add_map, List.length_map, List.length_map, List.length_map,
    Ring.right_distrib]

/-- 逐點取負的平均數為平均數取負。 -/
theorem mean_neg_map {xs : List Real} (_hne : xs ≠ []) (f : Real → Real) :
    mean (xs.map fun x => -(f x)) = -(mean (xs.map f)) := by
  show listSum (xs.map fun x => -(f x)) * inv (natCast (xs.map fun x => -(f x)).length)
      = -(listSum (xs.map f) * inv (natCast (xs.map f).length))
  have h1 : listSum (xs.map fun x => -(f x))
      = listSum (xs.map fun x => -(1 * f x)) :=
    listSum_congr fun x _ => by rw [Ring.one_mul]
  rw [h1, listSum_map_mul_neg_left xs 1 f, List.length_map, List.length_map,
    Ring.one_mul, ← Ring.neg_mul]

/-- 變異數的計算公式：`variance xs = mean (map sq xs) − mean xs²`
    （即 E[X²] − E[X]²）。 -/
theorem variance_eq (xs : List Real) (hne : xs ≠ []) :
    variance xs
      = mean (xs.map fun x => Ring.sq x) - Ring.sq (mean xs) := by
  show mean (xs.map fun x => Ring.sq (x - mean xs))
      = mean (xs.map fun x => Ring.sq x) - Ring.sq (mean xs)
  have e1 : mean (xs.map fun x => Ring.sq (x - mean xs))
      = mean (xs.map fun x =>
          Ring.sq x + (-(mean xs * x)) + (-(x * mean xs) + Ring.sq (mean xs))) :=
    mean_congr hne fun x _ => Ring.sq_sub x (mean xs)
  have e2 : mean (xs.map fun x =>
          Ring.sq x + (-(mean xs * x)) + (-(x * mean xs) + Ring.sq (mean xs)))
      = (mean (xs.map Ring.sq) + mean (xs.map fun x => -(mean xs * x)))
        + (mean (xs.map fun x => -(x * mean xs))
          + mean (xs.map fun _ => Ring.sq (mean xs))) := by
    rw [mean_add_map hne (fun x => Ring.sq x + (-(mean xs * x)))
          (fun x => -(x * mean xs) + Ring.sq (mean xs)),
      mean_add_map hne (fun x => Ring.sq x) (fun x => -(mean xs * x)),
      mean_add_map hne (fun x => -(x * mean xs)) (fun x => Ring.sq (mean xs))]
  have e3 : mean (xs.map fun x => -(mean xs * x)) = -(mean xs * mean xs) := by
    show listSum (xs.map fun x => -(mean xs * x))
        * inv (natCast (xs.map fun x => -(mean xs * x)).length)
        = -(mean xs * (listSum xs * inv (natCast xs.length)))
    rw [listSum_map_mul_neg_left xs (mean xs) (fun x => x), List.length_map,
      Ring.neg_mul, listSum_map_id, mul_assoc]
  have e4 : mean (xs.map fun x => -(x * mean xs)) = -(mean xs * mean xs) := by
    show listSum (xs.map fun x => -(x * mean xs))
        * inv (natCast (xs.map fun x => -(x * mean xs)).length)
        = -(mean xs * mean xs)
    rw [listSum_map_mul_neg_right xs (mean xs) (fun x => x), List.length_map,
      Ring.neg_mul, listSum_map_id, CommRing.mul_comm (listSum xs) (mean xs),
      mul_assoc]
    rfl
  have e5 : mean (xs.map fun _ => Ring.sq (mean xs)) = Ring.sq (mean xs) :=
    mean_map_const hne _
  rw [e1, e2, e3, e4, e5]
  simp only [Ring.sq]
  rw [Ring.add_left_neg (mean xs * mean xs), Ring.add_zero]

  rfl

end Stats

/-! ## n-ary 全機率公式 -/

namespace ProbSpace

open Set Ring CommRing Field LinearOrderedField ProbSpace Real Stats

variable {Ω : Type} [ProbSpace Ω]

/-- 事件列表兩兩不相交。 -/
def PairwiseDisjoint : List (Set Ω) → Prop
  | [] => True
  | t :: ts' => (∀ s' ∈ ts', Disjoint t s') ∧ PairwiseDisjoint ts'

/-- 屬於列表聯集則屬於列表中某個集合。 -/
theorem mem_foldr_union {α : Type} (a : α) (ts : List (Set α))
    (h : a ∈ ts.foldr (· ∪ ·) ∅) : ∃ t, t ∈ ts ∧ a ∈ t := by
  induction ts with
  | nil => exact absurd h (not_mem_empty a)
  | cons t ts ih =>
    cases em (a ∈ t) with
    | inl hm => exact ⟨t, List.Mem.head _, hm⟩
    | inr hnm =>
      have h2 : a ∈ ts.foldr (· ∪ ·) ∅ :=
        (mem_union.mp h).resolve_left hnm
      cases ih h2 with
      | intro t' ht' => exact ⟨t', List.Mem.tail _ ht'.left, ht'.right⟩

/-- **n-ary 全機率公式**（相對形式）：事件列表兩兩不相交時，
    交集的機率等於機率的列表總和。 -/
theorem p_total_list (s : Set Ω) (ts : List (Set Ω)) (hdisj : PairwiseDisjoint ts) :
    P (s ∩ ts.foldr (· ∪ ·) ∅) = listSum (ts.map fun t => P (s ∩ t)) := by
  induction ts with
  | nil =>
    show P (s ∩ ∅) = listSum []
    rw [inter_empty, p_empty]
    rfl
  | cons t ts ih =>
    have hdisj2 : (∀ s' ∈ ts, Disjoint t s') ∧ PairwiseDisjoint ts := hdisj
    have hd : Disjoint (s ∩ t) (s ∩ (ts.foldr (· ∪ ·) ∅)) := by
      intro a hpair
      have h1 : a ∈ s ∧ a ∈ t := hpair.left
      have h2 : a ∈ s ∧ a ∈ ts.foldr (· ∪ ·) ∅ := hpair.right
      cases mem_foldr_union a ts h2.right with
      | intro t' ht' =>
        have hd' : Set.Disjoint t t' := hdisj2.left t' ht'.left
        exact hd' a ⟨h1.right, ht'.right⟩
    rw [List.foldr_cons, inter_distrib_left,
      ← p_add (s ∩ t) (s ∩ (ts.foldr (· ∪ ·) ∅)) hd, ih hdisj2.right,
      List.map_cons, listSum]

/-- **n-ary 全機率公式**：事件列表兩兩不相交且聯集為全集時，
    `P s = Σ P (s ∩ tᵢ)`。 -/
theorem p_total_list_univ (s : Set Ω) (ts : List (Set Ω))
    (hdisj : PairwiseDisjoint ts) (hcov : ts.foldr (· ∪ ·) ∅ = univ) :
    P s = listSum (ts.map fun t => P (s ∩ t)) := by
  have h1 : P s = P (s ∩ univ) := by rw [inter_univ]
  rw [h1, ← hcov]
  exact p_total_list s ts hdisj

end ProbSpace

/-! ## 期望值與 Markov 不等式 -/

namespace Stats

open Set Ring CommRing Field LinearOrderedField Real

variable {α : Type}

/-- 逐點不超過則過濾後的總和不超過全部總和（需非負）。 -/
theorem listSum_filter_le (s : Set α) (xs : List α) (f : α → Real)
    (hpos : ∀ x ∈ xs, 0 ≤ f x) :
    listSum ((setFilter s xs).map f) ≤ listSum (xs.map f) := by
  induction xs with
  | nil => exact le_refl _
  | cons y ys ih =>
    cases em (s y) with
    | inl hsy =>
      rw [setFilter_cons, ite_eq_left hsy, List.map_cons, List.map_cons]
      refine add_le_add (le_refl _) ?_
      exact ih fun z hz => hpos z (List.Mem.tail _ hz)
    | inr hnsy =>
      rw [setFilter_cons, ite_eq_right hnsy, List.map_cons]
      have h2 := ih fun z hz => hpos z (List.Mem.tail _ hz)
      refine le_trans _ _ _ h2 ?_
      exact le_add_of_nonneg_left (hpos y (List.Mem.head ys))

/-- 過濾列表中的元素都滿足條件且屬於原列表。 -/
theorem mem_setFilter_iff {s : Set α} {xs : List α} {x : α}
    (h : x ∈ setFilter s xs) : x ∈ xs ∧ s x := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    cases em (s y) with
    | inl hsy =>
      rw [setFilter_cons, ite_eq_left hsy] at h
      cases h with
      | head => exact ⟨List.Mem.head _, hsy⟩
      | tail _ h' =>
        have h2 := ih h'
        exact ⟨List.Mem.tail _ h2.left, h2.right⟩
    | inr hnsy =>
      rw [setFilter_cons, ite_eq_right hnsy] at h
      have h2 := ih h
      exact ⟨List.Mem.tail _ h2.left, h2.right⟩

/-- 列表元素皆 ≥ c 時，總和 ≥ 長度 × c。 -/
theorem listSum_ge_mul_const (c : Real) {ys : List Real}
    (h : ∀ x ∈ ys, c ≤ x) : natCast ys.length * c ≤ listSum ys := by
  induction ys with
  | nil =>
    show (0 : Real) * c ≤ listSum ([] : List Real)
    rw [Ring.zero_mul]
    exact le_refl _
  | cons x ys ih =>
    show natCast (ys.length + 1) * c ≤ x + listSum ys
    rw [natCast_add, natCast_one, Ring.right_distrib, one_mul, Ring.add_comm]
    exact add_le_add (h x (List.Mem.head ys)) (ih fun z hz => h z (List.Mem.tail _ hz))

/-- 除法轉乘法：`a ≤ b / c ↔ a · c ≤ b`（`c > 0`）。 -/
theorem le_div_iff_mul_le {c : Real} (hc : 0 < c) {a b : Real} :
    a ≤ b / c ↔ a * c ≤ b := by
  rw [Field.div_eq_mul_inv]
  constructor
  · intro h
    have h2 : a * c ≤ b * inv c * c := mul_le_mul_right h (le_of_lt hc)
    rw [mul_assoc, inv_mul_cancel c (Ne.symm hc.right), mul_one] at h2
    exact h2
  · intro h
    have h2 : a * c * inv c ≤ b * inv c :=
      mul_le_mul_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc, mul_inv_cancel c (Ne.symm hc.right), mul_one] at h2
    exact h2

/-- 期望值：均勻模型上隨機變數的平均。 -/
noncomputable def expectation (xs : List α) (f : α → Real) : Real :=
  mean (xs.map f)

/-- 和的總和（任意樣本型別）。 -/
theorem listSum_map_add (xs : List α) (f g : α → Real) :
    listSum (xs.map fun x => f x + g x) = listSum (xs.map f) + listSum (xs.map g) := by
  induction xs with
  | nil => show (0 : Real) = 0 + 0; rw [Ring.add_zero]
  | cons x xs ih =>
    show f x + g x + listSum (xs.map fun x => f x + g x)
      = f x + listSum (xs.map f) + (g x + listSum (xs.map g))
    rw [ih]; ring_ac

/-- 常數倍的總和（任意樣本型別）。 -/
theorem listSum_map_const_mul (xs : List α) (c : Real) (f : α → Real) :
    listSum (xs.map fun x => c * f x) = c * listSum (xs.map f) := by
  induction xs with
  | nil => show (0 : Real) = c * 0; rw [Ring.mul_zero]
  | cons x xs ih =>
    show c * f x + listSum (xs.map fun x => c * f x) = c * (f x + listSum (xs.map f))
    rw [ih, Ring.left_distrib]

/-- **期望值的線性性（加法）**：`E[f + g] = E[f] + E[g]`。 -/
theorem expectation_add (xs : List α) (f g : α → Real) :
    expectation xs (fun x => f x + g x) = expectation xs f + expectation xs g := by
  show listSum (xs.map fun x => f x + g x) * inv (natCast (xs.map fun x => f x + g x).length)
    = listSum (xs.map f) * inv (natCast (xs.map f).length)
      + listSum (xs.map g) * inv (natCast (xs.map g).length)
  rw [List.length_map, List.length_map, List.length_map, listSum_map_add, Ring.right_distrib]

/-- **期望值的線性性（常數倍）**：`E[c·f] = c·E[f]`。 -/
theorem expectation_const_mul (xs : List α) (c : Real) (f : α → Real) :
    expectation xs (fun x => c * f x) = c * expectation xs f := by
  show listSum (xs.map fun x => c * f x) * inv (natCast (xs.map fun x => c * f x).length)
    = c * (listSum (xs.map f) * inv (natCast (xs.map f).length))
  rw [List.length_map, List.length_map, listSum_map_const_mul, Ring.mul_assoc]

/-- **Markov 不等式**（均勻模型）：非負隨機變數超過門檻 `c` 的
    樣本點比例不超過 `E[f] / c`。 -/
theorem markov (xs : List α) (hne : xs ≠ []) (f : α → Real)
    (hpos : ∀ x ∈ xs, 0 ≤ f x) (c : Real) (hc : 0 < c) :
    uniform xs (fun x => c ≤ f x) ≤ expectation xs f / c := by
  have hexp : expectation xs f
      = listSum (xs.map f) * inv (natCast xs.length : Real) := by
    show listSum (xs.map f) / natCast (xs.map f).length
        = listSum (xs.map f) * inv (natCast xs.length : Real)
    rw [Field.div_eq_mul_inv, List.length_map]
  rw [le_div_iff_mul_le hc]
  have huniform : uniform xs (fun x => c ≤ f x)
      = natCast (setFilter (fun x => c ≤ f x) xs).length
        * inv (natCast xs.length : Real) := rfl
  have h1 : natCast (setFilter (fun x => c ≤ f x) xs).length
        * inv (natCast xs.length) * c
      = natCast (setFilter (fun x => c ≤ f x) xs).length * c
        * inv (natCast xs.length) := by
    rw [mul_assoc, CommRing.mul_comm (inv (natCast xs.length)) c, ← mul_assoc]
  have hcount : natCast ((setFilter (fun x => c ≤ f x) xs).map f).length * c
      ≤ listSum ((setFilter (fun x => c ≤ f x) xs).map f) := by
    refine listSum_ge_mul_const c fun x hx => ?_
    have hx2 := List.mem_map.mp hx
    cases hx2 with
    | intro z hz =>
      rw [← hz.right]
      exact (mem_setFilter_iff hz.left).right
  rw [List.length_map] at hcount
  have hall : listSum ((setFilter (fun x => c ≤ f x) xs).map f)
      ≤ listSum (xs.map f) :=
    listSum_filter_le (fun x => c ≤ f x) xs f hpos
  rw [huniform, h1]
  refine le_trans _ _ _ (mul_le_mul_right hcount
    (le_of_lt (inv_pos (natCast_pos _ (list_length_pos hne))))) ?_
  refine le_trans _ _ _ (mul_le_mul_right hall
    (le_of_lt (inv_pos (natCast_pos _ (list_length_pos hne))))) ?_
  rw [← hexp.symm]
  exact le_refl (listSum (xs.map f) * inv (natCast xs.length : Real))


/-! ## 平均數平移與 Chebyshev -/

section Chebyshev

open Set Ring CommRing Field LinearOrderedField Real

/-- 平均數平移不變性：`mean (map (·+c) xs) = mean xs + c`。 -/
theorem mean_add_const {xs : List Real} (hne : xs ≠ []) (c : Real) :
    mean (xs.map fun x => x + c) = mean xs + c := by
  have hexp : ∀ ys : List Real, ys ≠ [] →
      mean ys = listSum ys * inv (natCast ys.length : Real) := by
    intro ys _
    show listSum ys / natCast ys.length
        = listSum ys * inv (natCast ys.length : Real)
    rw [Field.div_eq_mul_inv]
  have hne' : (xs.map fun x => x + c) ≠ [] := by
    cases xs with
    | nil => exact absurd rfl hne
    | cons x xs => exact List.cons_ne_nil _ _
  rw [hexp _ hne', hexp xs hne, listSum_add_map, listSum_map_id, listSum_map_const]
  simp only [List.length_map]
  rw [right_distrib, mul_comm (natCast xs.length) c, mul_assoc,
    mul_inv_cancel (natCast xs.length)
      (Ne.symm (natCast_pos _ (list_length_pos hne)).right), mul_one]

/-- **Chebyshev 不等式**（平方形式）：`c > 0` 時，偏離平均平方超過 `c`
    的樣本點比例不超過 `variance xs / c`。 -/
theorem chebyshev (xs : List Real) (hne : xs ≠ []) (c : Real) (hc : 0 < c) :
    uniform xs (fun x => c ≤ Ring.sq (x - mean xs)) ≤ variance xs / c :=
  markov xs hne (fun x => Ring.sq (x - mean xs))
    (fun x (_ : x ∈ xs) => sq_nonneg (x - mean xs)) c hc

/-- 平均數的常數倍：`mean(k·f(x)) = k·mean(f(x))`。 -/
theorem mean_map_mul (xs : List Real) (k : Real) (f : Real → Real) :
    mean (xs.map fun x => k * f x) = k * mean (xs.map f) := by
  show listSum (xs.map fun x => k * f x) * inv (natCast (xs.map fun x => k * f x).length)
    = k * (listSum (xs.map f) * inv (natCast (xs.map f).length))
  rw [List.length_map, List.length_map, listSum_map_const_mul, Ring.mul_assoc]

/-- `mean(c·x) = c·mean(x)`。 -/
theorem mean_const_mul (xs : List Real) (c : Real) :
    mean (xs.map fun x => c * x) = c * mean xs := by
  have h := mean_map_mul xs c (fun x => x)
  rwa [List.map_id'] at h

/-- **變異數平移不變**：`Var(X + c) = Var(X)`。 -/
theorem variance_add_const {xs : List Real} (hne : xs ≠ []) (c : Real) :
    variance (xs.map fun x => x + c) = variance xs := by
  show mean ((xs.map fun x => x + c).map fun y => Ring.sq (y - mean (xs.map fun x => x + c)))
    = mean (xs.map fun x => Ring.sq (x - mean xs))
  rw [mean_add_const hne, List.map_map]
  apply mean_congr hne
  intro x _
  show Ring.sq (x + c - (mean xs + c)) = Ring.sq (x - mean xs)
  congr 1; ring_ac_cancel c

/-- **變異數的縮放**：`Var(cX) = c²·Var(X)`。 -/
theorem variance_const_mul (xs : List Real) (c : Real) :
    variance (xs.map fun x => c * x) = c * c * variance xs := by
  show mean ((xs.map fun x => c * x).map fun y => Ring.sq (y - mean (xs.map fun x => c * x)))
    = c * c * mean (xs.map fun x => Ring.sq (x - mean xs))
  rw [mean_const_mul, List.map_map, ← mean_map_mul]
  congr 1
  apply List.map_congr_left
  intro x _
  show Ring.sq (c * x - c * mean xs) = c * c * Ring.sq (x - mean xs)
  unfold Ring.sq; ring_ac

end Chebyshev

end Stats

end Minilib
