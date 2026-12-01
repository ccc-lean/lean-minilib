/-
# Minilib.Polynomial

交換環 `R` 上的多項式，以**係數串列**（低次在前）表示：
`[a₀, a₁, …, aₙ] ↦ a₀ + a₁x + … + aₙxⁿ`。**本層零公理**，只依賴 `Algebra`。

- 運算：`add`、`smul`（純量乘）、`mul`，以及求值 `eval`（Horner 形式）。
- **求值是環同態**：`eval_add`、`eval_smul`、`eval_mul`。
- **因式定理**：`p(x) = (x − a)·q(x) + p(a)`，`q = divLin p a`（綜合除法），
  且 `q` 的長度少一（次數降一）。

刻意簡化（相對 Mathlib `Polynomial`）：不做正規化（尾端可有 0），
所以「相等」以**函數相等**（`∀ x, eval p x = eval q x`）陳述；
`natDegree` 只是形式次數（長度 − 1），是真次數的上界。
-/

import Minilib.Algebra

set_option autoImplicit false

namespace Minilib

/-- 多項式：係數串列，低次在前。 -/
abbrev Poly (R : Type) := List R

namespace Poly

open Ring CommRing

variable {R : Type} [CommRing R]

/-- 求值（Horner）：`eval (a :: p) x = a + x · eval p x`。 -/
def eval : Poly R → R → R
  | [], _ => 0
  | a :: p, x => a + x * eval p x

@[simp] theorem eval_nil (x : R) : eval ([] : Poly R) x = 0 := rfl
@[simp] theorem eval_cons (a : R) (p : List R) (x : R) :
    eval (a :: p : Poly R) x = a + x * eval p x := rfl

/-- 常數多項式。 -/
def C (a : R) : Poly R := [a]

/-- 不定元 `X`。 -/
def X : Poly R := [0, 1]

/-- 形式次數（長度 − 1；不做尾端 0 正規化，故為真次數的上界）。 -/
def natDegree (p : Poly R) : Nat := List.length (α := R) p - 1

theorem eval_C (a x : R) : eval (C a) x = a := by
  simp only [C, eval_cons, eval_nil, mul_zero, add_zero]

theorem eval_X (x : R) : eval (X : Poly R) x = x := by
  simp only [X, eval_cons, eval_nil, mul_zero, add_zero, mul_one, zero_add]

/-! ## 加法、純量乘、乘法 -/

/-- 逐項相加（短的補 0）。 -/
def add : Poly R → Poly R → Poly R
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add p q

/-- 純量乘。 -/
def smul (c : R) : Poly R → Poly R
  | [] => []
  | a :: p => (c * a) :: smul c p

/-- 乘法：`(a + x·p) · q = a·q + x·(p·q)`。 -/
def mul : Poly R → Poly R → Poly R
  | [], _ => []
  | a :: p, q => add (smul a q) ((0 : R) :: mul p q)

theorem eval_add (p q : Poly R) (x : R) : eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp only [add, eval_nil, zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp only [add, eval_nil, add_zero]
    | cons b q =>
      show eval ((a + b) :: add p q) x = _
      simp only [eval_cons, ih]; ring_ac

theorem eval_smul (c : R) (p : Poly R) (x : R) : eval (smul c p) x = c * eval p x := by
  induction p with
  | nil => simp only [smul, eval_nil, mul_zero]
  | cons a p ih =>
    show eval (c * a :: smul c p) x = _
    simp only [eval_cons, ih]; ring_ac

/-- **求值保乘法**：`(p·q)(x) = p(x)·q(x)`。 -/
theorem eval_mul (p q : Poly R) (x : R) : eval (mul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp only [mul, eval_nil, zero_mul]
  | cons a p ih =>
    show eval (add (smul a q) ((0 : R) :: mul p q)) x = _
    simp only [eval_add, eval_smul, eval_cons, ih]; ring_ac

/-! ## 因式定理 -/

/-- 綜合除法：`p` 除以 `x − a` 的商。 -/
def divLin : Poly R → R → Poly R
  | [], _ => []
  | [_], _ => []
  | _ :: b :: p, a => eval (b :: p : Poly R) a :: divLin (b :: p) a

/-- 商的長度少一：次數降一。 -/
theorem length_divLin (p : Poly R) (a : R) :
    List.length (α := R) (divLin p a) = List.length (α := R) p - 1 := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    cases p with
    | nil => rfl
    | cons b p =>
      show List.length (α := R) (divLin (b :: p) a) + 1 = _
      rw [ih]; simp

/-- **因式定理（餘式形式）**：`p(x) = (x − a)·q(x) + p(a)`。 -/
theorem eval_eq_divLin (p : Poly R) (a x : R) :
    eval p x = (x - a) * eval (divLin p a) x + eval p a := by
  induction p with
  | nil => simp only [eval_nil, divLin, mul_zero, add_zero]
  | cons c p ih =>
    cases p with
    | nil => simp only [divLin, eval_cons, eval_nil, mul_zero, add_zero, zero_add]
    | cons b p =>
      show eval (c :: b :: p : Poly R) x
        = (x - a) * eval (eval (b :: p : Poly R) a :: divLin (b :: p) a) x
          + eval (c :: b :: p : Poly R) a
      generalize hq : divLin (b :: p) a = q at ih
      generalize hr : eval (b :: p : Poly R) a = r at ih
      rw [eval_cons c (b :: p) x, ih, eval_cons, eval_cons c (b :: p) a, hr]
      have h : (x - a) * (r + x * eval q x) + (c + a * r)
          = c + x * ((x - a) * eval q x + r) + (a * r + -(a * r)) := by
        ring_ac
      rw [h, add_right_neg, add_zero]

/-- **因式定理**：`p(a) = 0` 則 `x − a` 整除 `p`。 -/
theorem factor_of_root {p : Poly R} {a : R} (h : eval p a = 0) :
    ∀ x, eval p x = (x - a) * eval (divLin p a) x := by
  intro x
  rw [eval_eq_divLin p a x, h, add_zero]

end Poly

end Minilib
