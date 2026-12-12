/-
# Examples.CondExp

條件期望與鞅的範例（同時是迴歸測試：編譯通過即所有範例成立）。

有限模型：樣本點 `{0, 1, 2, 3}`、權重皆為 1（未正規化）、
分割 `c x = x / 2`（格 `{0,1}` 與 `{2,3}`）、隨機變數 `X x = x`。
-/

import Minilib
set_option autoImplicit false

namespace Examples.CondExp

open Minilib Ring Field Real Stats LinearOrderedField

/-- 格 `{0,1}` 上的條件期望是平均 `(0+1)/2 = 1/2`。 -/
example : condExp [0, 1, 2, 3] (fun _ => 1) (fun x => x / 2)
    (fun x => natCast x) 0 = 1 / (1 + 1) := by
  simp only [condExp, cellNum, cellProb, listSum, List.map_cons, List.map_nil,
    show natCast 0 = (0 : Real) from rfl, natCast_one,
    show natCast 2 = (1 + 1 : Real) from by rw [show (2 : Nat) = 1 + 1 from rfl, natCast_add, natCast_one],
    show natCast 3 = (1 + 1 + 1 : Real) from by
      rw [show (3 : Nat) = 2 + 1 from rfl, natCast_add, natCast_one,
        show natCast 2 = (1 + 1 : Real) from by
          rw [show (2 : Nat) = 1 + 1 from rfl, natCast_add, natCast_one]]]
  grind

/-- 格 `{2,3}` 上的條件期望是平均 `(2+3)/2 = 5/2`。 -/
example : condExp [0, 1, 2, 3] (fun _ => 1) (fun x => x / 2)
    (fun x => natCast x) 3 = (1 + 1 + 1 + 1 + 1) / (1 + 1) := by
  simp only [condExp, cellNum, cellProb, listSum, List.map_cons, List.map_nil,
    show natCast 0 = (0 : Real) from rfl, natCast_one,
    show natCast 2 = (1 + 1 : Real) from by rw [show (2 : Nat) = 1 + 1 from rfl, natCast_add, natCast_one],
    show natCast 3 = (1 + 1 + 1 : Real) from by
      rw [show (3 : Nat) = 2 + 1 from rfl, natCast_add, natCast_one,
        show natCast 2 = (1 + 1 : Real) from by
          rw [show (2 : Nat) = 1 + 1 from rfl, natCast_add, natCast_one]]]
  grind

/-- 同格的點條件期望相同。 -/
example : condExp [0, 1, 2, 3] (fun _ => 1) (fun x => x / 2)
    (fun x => natCast x) 0
    = condExp [0, 1, 2, 3] (fun _ => 1) (fun x => x / 2)
      (fun x => natCast x) 1 :=
  condExp_of_cell_eq rfl

/-- 全期望公式的實例：`E[E[X|c]] = E[X]`。 -/
example : wExpect [0, 1, 2, 3] (fun _ => 1)
    (condExp [0, 1, 2, 3] (fun _ => 1) (fun x => x / 2) (fun x => natCast x))
    = wExpect [0, 1, 2, 3] (fun _ => 1) (fun x => natCast x) :=
  expect_condExp (n := 2) (fun x _ => le_of_lt zero_lt_one)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega) _

/-- 條件機率：格 `{0,1}` 中事件 `{x | x = 1}` 的比例是 `1/2`。 -/
example : condProb [0, 1, 2, 3] (fun _ => 1) (fun x => x / 2)
    (fun x => x = 1) 0 = 1 / (1 + 1) := by
  rw [condProb_eq]
  simp only [cellProb, listSum, List.map_cons, List.map_nil,
    show ¬ ((0 : Nat) ∈ fun x => x = 1) from fun h => Nat.zero_ne_one h,
    show ((1 : Nat) ∈ fun x => x = 1) from rfl]
  grind

/-- Doob 鞅的實例：濾過 `c₀ ≡ 0`（平凡分割）、`cₙ₊₁ = id`（完全資訊），
    `Xₙ = E[Y|cₙ]` 是鞅，期望恆定。 -/
example (Y : Nat → Real) :
    wExpect [0, 1, 2, 3] (fun _ => 1)
        (condExp [0, 1, 2, 3] (fun _ => 1) (fun x => x) Y)
      = wExpect [0, 1, 2, 3] (fun _ => 1)
        (condExp [0, 1, 2, 3] (fun _ => 1) (fun _ => 0) Y) := by
  have hM := doob_martingale (xs := [0, 1, 2, 3]) (w := fun _ => 1)
    (c := fun n x => if n = 0 then 0 else x)
    (bnd := fun _ => 4) (φ := fun n j => if n = 0 then 0 else j)
    (fun x _ => le_of_lt zero_lt_one)
    (fun n x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        by_cases hn0 : n = 0 <;>
        simp only [hn0, ite_true, ite_false] <;> omega)
    (fun n y _ => by
      by_cases hn0 : n = 0
      · rw [ite_eq_left hn0, ite_eq_left hn0]
      · rw [ite_eq_right hn0, ite_eq_right hn0,
          ite_eq_right (by omega : ¬ n + 1 = 0)])
    Y
  have h := martingale_expect_const (fun x _ => le_of_lt zero_lt_one) hM 1
  simpa using h

end Examples.CondExp
