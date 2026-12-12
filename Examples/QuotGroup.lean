/-
# Examples.QuotGroup

正規子群、商群、第一同構定理的範例（同時是迴歸測試：編譯通過即所有範例成立）。
以二元素群 `{e, a}`（`a * a = e`）為具體實例。
-/

import Minilib
set_option autoImplicit false

namespace Examples.QuotGroup

open Minilib GroupHom

/-- 兩個元素的型別。 -/
inductive Two where
  | e | a

instance : Mul Two := ⟨fun x y =>
  match x, y with
  | .e, y => y
  | .a, .e => .a
  | .a, .a => .e⟩

/-- 以乘法表接上么半群類別（證明全是窮舉＋計算）。 -/
instance : Monoid Two where
  one := .e
  mul_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  one_mul := by intro x; cases x <;> rfl
  mul_one := by intro x; cases x <;> rfl

/-- 加上反元素即成群（每個元素自己就是自己的反元素）。 -/
instance : Group Two where
  inv x := x
  mul_left_inv := by intro x; cases x <;> rfl

/-- 平凡子群 `{e}` 是正規子群。 -/
theorem trivial_normal : IsNormal (fun x : Two => x = Two.e) := by
  refine ⟨⟨rfl, fun x y hx hy => by rw [hx, hy]; rfl, fun x hx => by rw [hx]; rfl⟩,
    fun g n hn => by rw [hn]; cases g <;> rfl⟩

/-- 全群是正規子群。 -/
theorem univ_normal : IsNormal (fun _ : Two => True) :=
  ⟨⟨trivial, fun _ _ _ _ => trivial, fun _ _ => trivial⟩,
    fun _ _ _ => trivial⟩

/-- **商群投影是同態且滿射**，且 `ker π = N`。 -/
example : IsHom (proj trivial_normal) := proj_hom trivial_normal
example : Function.Surjective (proj trivial_normal) :=
  proj_surjective trivial_normal
example (x : Two) : proj trivial_normal x = Monoid.one ↔ x = Two.e :=
  ker_proj trivial_normal x

/-- 模平凡子群的商群不塌縮：`π a ≠ π e`。 -/
example : proj trivial_normal Two.a ≠ proj trivial_normal Two.e := by
  intro h
  have h' := (proj_eq_iff trivial_normal Two.a Two.e).mp h
  exact Two.noConfusion h'

/-- 模全群的商群是平凡群：所有陪集相同。 -/
example (x y : Two) : proj univ_normal x = proj univ_normal y :=
  (proj_eq_iff univ_normal x y).mpr trivial

/-- 恆等映射是同態。 -/
theorem id_hom : IsHom (fun x : Two => x) := fun _ _ => rfl

/-- **第一同構定理**（恆等映射）：誘導映射 `Two/ker id → Two`
是單射同態，像是全部。 -/
example : IsHom (induced id_hom) ∧ Function.Injective (induced id_hom) ∧
    ∀ b, (∃ x, induced id_hom x = b) ↔ b ∈ range (fun x : Two => x) :=
  first_iso id_hom

/-- 常數映射 `x ↦ e` 是同態，其核是全群（正規子群）。 -/
theorem const_hom : IsHom (fun _ : Two => Two.e) := fun _ _ => rfl
example : IsNormal (ker (fun _ : Two => Two.e)) := ker_normal const_hom

/-- **第一同構定理**（常數映射）：誘導映射仍是單射同態，
像是 `{e}`——商群 `Two/ker` 是平凡群。 -/
example : IsHom (induced const_hom) ∧ Function.Injective (induced const_hom) ∧
    ∀ b, (∃ x, induced const_hom x = b) ↔ b ∈ range (fun _ : Two => Two.e) :=
  first_iso const_hom

end Examples.QuotGroup
