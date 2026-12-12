/-
# Examples.FieldExt

體擴張次數與塔律的範例（同時是迴歸測試：編譯通過即所有範例成立）。
具體實例：**`[ℂ : ℝ] = 2`**，基底 `{1, i}`，其中「ℝ」是 `Complex`
的子域 `{z | z.im = 0}`；並以塔 `ℝ ⊆ ℂ ⊆ ℂ` 驗證塔律
`[ℂ : ℝ] = [ℂ : ℝ] * [ℂ : ℂ] = 2 * 1`，以及基底元素個數唯一。
-/

import Minilib
set_option autoImplicit false

namespace Examples.FieldExt

open Minilib FieldExt Matrix

/-- `Complex` 的實子域 `{z | z.im = 0}`。 -/
def realSubfield : Subfield Complex where
  carrier := fun z => z.im = 0
  zero_mem := rfl
  one_mem := rfl
  add_mem := fun {a b} ha hb => by
    show (a + b).im = 0
    rw [Complex.add_im, ha, hb]
    exact Ring.add_zero 0
  neg_mem := fun {a} ha => by
    show (-a).im = 0
    rw [Complex.neg_im, ha]
    exact Ring.neg_zero
  mul_mem := fun {a b} ha hb => by
    show (a * b).im = 0
    rw [Complex.mul_im, ha, hb]
    grind
  inv_mem := fun {a} ha _ => by
    show (Field.inv a).im = 0
    rw [Complex.inv_im, ha]
    grind

/-- `{1, i}` 是 `ℂ` 在實子域上的基底。 -/
noncomputable def basisComplexReal : Basis realSubfield Set.univ 2 where
  vec := fun i => if i = 0 then 1 else Complex.I
  mem _ := trivial
  indep c hcF hc i := by
    have hcombo : c 0 * 1 + c 1 * Complex.I = 0 := by
      have h := hc
      unfold combo at h
      rw [sumFin_two] at h
      simp only [ite_eq_left, ite_eq_right (show ¬((1 : Fin 2) = 0) by decide)] at h
      exact h
    have hre : (c 0).re = 0 := by
      have h := congrArg Complex.re hcombo
      simp only [Complex.add_re, Complex.mul_re, Complex.one_re,
        Complex.one_im, Complex.I_re, Complex.I_im, Complex.zero_re] at h
      have hc1 : (c 1).im = 0 := hcF 1
      grind
    have him : (c 1).re = 0 := by
      have h := congrArg Complex.im hcombo
      simp only [Complex.add_im, Complex.mul_im, Complex.one_re,
        Complex.one_im, Complex.I_re, Complex.I_im, Complex.zero_im] at h
      have hc0 : (c 0).im = 0 := hcF 0
      grind
    have hc0 : c 0 = 0 := Complex.ext hre (hcF 0)
    have hc1 : c 1 = 0 := Complex.ext him (hcF 1)
    have hi : i = 0 ∨ i = 1 := by
      have hv : i.val = 0 ∨ i.val = 1 := by
        have h := i.isLt
        omega
      cases hv with
      | inl h => exact Or.inl (Fin.ext h)
      | inr h => exact Or.inr (Fin.ext h)
    cases hi with
    | inl h => rw [h]; exact hc0
    | inr h => rw [h]; exact hc1
  spans z _ := by
    refine ⟨fun i => if i = 0 then Complex.ofReal z.re
      else Complex.ofReal z.im, fun i => by
      by_cases hi : i = 0
      · show (if i = 0 then Complex.ofReal z.re
          else Complex.ofReal z.im) ∈ realSubfield
        rw [ite_eq_left hi]
        show (Complex.ofReal z.re).im = 0
        rfl
      · show (if i = 0 then Complex.ofReal z.re
          else Complex.ofReal z.im) ∈ realSubfield
        rw [ite_eq_right hi]
        show (Complex.ofReal z.im).im = 0
        rfl, ?_⟩
    unfold combo
    rw [sumFin_two]
    simp only [ite_eq_left, ite_eq_right (show ¬((1 : Fin 2) = 0) by decide)]
    apply Complex.ext <;>
      simp [Complex.ofReal, Complex.I] <;> grind

/-- **`[ℂ : ℝ] = 2`**。 -/
example : HasDegree realSubfield Set.univ 2 := ⟨basisComplexReal⟩

example : degree realSubfield Set.univ = 2 :=
  degree_spec ⟨basisComplexReal⟩

/-- **基底元素個數唯一**：`ℂ/ℝ` 的任何基底都有 2 個元素。 -/
example {n : Nat} (b : Basis realSubfield Set.univ n) : n = 2 :=
  basis_card_unique b basisComplexReal

/-- **塔律迴歸**：`ℝ ⊆ ℂ ⊆ ℂ`，`[ℂ : ℝ] = 2 * 1`。 -/
example : HasDegree realSubfield Set.univ (2 * 1) :=
  tower_law (F := realSubfield) (K := Subfield.top (L := Complex))
    (fun _ _ => trivial) ⟨basisComplexReal⟩ ⟨basis_one (Subfield.top (L := Complex))⟩

example : degree realSubfield Set.univ
    = degree realSubfield (Subfield.top (L := Complex)).carrier
      * degree (Subfield.top (L := Complex)) Set.univ :=
  degree_tower (F := realSubfield) (K := Subfield.top (L := Complex))
    (fun _ _ => trivial) ⟨basisComplexReal⟩ ⟨basis_one (Subfield.top (L := Complex))⟩

end Examples.FieldExt
