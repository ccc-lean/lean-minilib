/-
# Minilib.Geometry

座標化平面幾何：點定義為 `Point := Real × Real`，全部依賴微積分層的
實數公理，本層零公理。

距離以「距離平方」表示（避免引進開方）。
-/

import Minilib.Calculus

set_option autoImplicit false

namespace Minilib

/-- 平面上的點。 -/
def Point := Real × Real

namespace Point

open Ring

/-- 平方。 -/
noncomputable def sq (x : Real) : Real := x * x

/-- 兩點距離的平方。 -/
noncomputable def distSq (p q : Point) : Real :=
  sq (p.1 - q.1) + sq (p.2 - q.2)

/-- 向量（以點表示）：`p - q`。 -/
noncomputable def subP (p q : Point) : Point := (p.1 - q.1, p.2 - q.2)

/-- 內積。 -/
noncomputable def dot (u v : Point) : Real := u.1 * v.1 + u.2 * v.2

/-- 外積（二維純量行列式）。 -/
noncomputable def cross (u v : Point) : Real := u.1 * v.2 - u.2 * v.1

/-- 三點共線：`(q - p) × (r - p) = 0`。 -/
def collinear (p q r : Point) : Prop := cross (subP q p) (subP r p) = 0

/-- 原點向量。 -/
noncomputable def zero : Point := (0, 0)

theorem sq_neg (x : Real) : sq (-x) = sq x := by
  simp only [sq]
  rw [mul_neg, neg_mul, neg_neg]

/-- 距離平方的自反性：`distSq p p = 0`。 -/
theorem distSq_self (p : Point) : distSq p p = 0 := by
  simp only [distSq, sq, sub_self, mul_zero, add_zero]

/-- 距離平方的對稱性。 -/
theorem distSq_comm (p q : Point) : distSq p q = distSq q p := by
  have h1 : sq (q.1 - p.1) = sq (p.1 - q.1) := by rw [sub_swap, sq_neg]
  have h2 : sq (q.2 - p.2) = sq (p.2 - q.2) := by rw [sub_swap, sq_neg]
  simp only [distSq]
  rw [h1, h2]

/-- 零向量與任何向量的外積為零。 -/
theorem cross_zero_left (v : Point) : cross zero v = 0 := by
  simp only [cross, zero]
  rw [zero_mul, zero_mul, sub_self]

/-- 共線的自反退化情形：`(p, p, q)` 共線。 -/
theorem collinear_self (p q : Point) : collinear p p q := by
  have h : subP p p = zero := by
    simp only [subP, sub_self]
    rfl
  simp only [collinear, h]
  exact cross_zero_left (subP q p)

end Point

end Minilib
