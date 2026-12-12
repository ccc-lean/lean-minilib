/-
# Examples.Cauchy

Cauchy 定理的範例（同時是迴歸測試：編譯通過即所有範例成立）。

二元素群 `{e, a}`（`a * a = e`）的階是 `2`，被質數 `2` 整除，
Cauchy 定理保證有階恰為 `2` 的元素——它只能是 `a` 本人。
-/

import Minilib
set_option autoImplicit false

namespace Examples.Cauchy

open Minilib

/-- 兩個元素的群。 -/
inductive Two where
  | e | a
deriving DecidableEq

instance : Mul Two := ⟨fun x y =>
  match x, y with
  | .e, y => y
  | .a, .e => .a
  | .a, .a => .e⟩

instance : Monoid Two where
  one := .e
  mul_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  one_mul := by intro x; cases x <;> rfl
  mul_one := by intro x; cases x <;> rfl

instance : Group Two where
  inv x := x
  mul_left_inv := by intro x; cases x <;> rfl

theorem enumTwo : FiniteGroup.IsEnum [Two.e, Two.a] :=
  ⟨by decide, fun g => by cases g <;> simp⟩

/-- **Cauchy 定理**（實例）：`2 ∣ |G|` ⇒ 有階恰為 `2` 的元素。 -/
theorem exists_order_two :
    ∃ x : Two, 0 < 2 ∧ npow x 2 = Monoid.one ∧
      ∀ k, 0 < k → k < 2 → npow x k ≠ Monoid.one :=
  FiniteGroup.cauchy enumTwo NumberTheory.prime_two (by decide)

/-- 那個元素只能是 `a`（階 `2` 的最小性排除單位元）。 -/
theorem order_two_eq_a :
    ∃ x : Two, x = Two.a ∧ npow x 2 = Monoid.one := by
  obtain ⟨x, -, hx2, hmin⟩ := exists_order_two
  refine ⟨x, ?_, hx2⟩
  cases x with
  | e => exact absurd rfl (hmin 1 (by decide) (by decide))
  | a => rfl

/-- McKay 計數的實例：乘積為 `1` 的二元組恰有 `|G|^(2−1) = 2` 個
（`(e, e)` 與 `(a, a)`）。 -/
example : (Cauchy.elemsT [Two.e, Two.a] 2).length = 2 :=
  Cauchy.length_elemsT enumTwo (by decide)

end Examples.Cauchy
