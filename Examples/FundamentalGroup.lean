/-
# Examples.FundamentalGroup

基本群（`Minilib.FundamentalGroup`）的範例（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib
set_option autoImplicit false

namespace Examples.FundamentalGroup

open Minilib TopSp

/-- 實直線在 0 處的基本群是群（實例存在）。 -/
noncomputable instance : Group (FundamentalGroup (metricTop Real Real) 0) :=
  FundamentalGroup.group

/-- `π₁(ℝ)` 平凡：每個元素都是單位元。 -/
theorem pi1_real_trivial (a : FundamentalGroup (metricTop Real Real) 0) :
    a = FundamentalGroup.one _ 0 :=
  fundamentalGroup_real_trivial 0 a

/-- 任意拓樸空間的基本群滿足群公理（結合律以實例欄位陳述）。 -/
theorem mul_assoc_example {α : Type} {T : TopSpace α} {x : α}
    (a b c : FundamentalGroup T x) :
    FundamentalGroup.mul (FundamentalGroup.mul a b) c =
      FundamentalGroup.mul a (FundamentalGroup.mul b c) :=
  Monoid.mul_assoc a b c

/-- 左逆元律。 -/
theorem mul_left_inv_example {α : Type} {T : TopSpace α} {x : α}
    (a : FundamentalGroup T x) :
    FundamentalGroup.mul (FundamentalGroup.inv a) a = FundamentalGroup.one T x :=
  Group.mul_left_inv a

/-- 右逆元律。 -/
theorem mul_right_inv_example {α : Type} {T : TopSpace α} {x : α}
    (a : FundamentalGroup T x) :
    FundamentalGroup.mul a (FundamentalGroup.inv a) = FundamentalGroup.one T x :=
  FundamentalGroup.mul_right_inv' a

/-- 常值迴路的同倫類是單位元，且與自己串接不變。 -/
theorem const_loop_example {α : Type} {T : TopSpace α} {x : α} :
    FundamentalGroup.mul (FundamentalGroup.one T x) (FundamentalGroup.one T x) =
      FundamentalGroup.one T x :=
  by exact Monoid.one_mul (FundamentalGroup.one T x)

/-- 可縮空間的基本群平凡。 -/
theorem contractible_trivial_example {α : Type} {T : TopSpace α} {x : α}
    (hT : Contractible T x) (a : FundamentalGroup T x) :
    a = FundamentalGroup.one T x :=
  fundamentalGroup_trivial_of_contractible hT a

/-- 恆等映射誘導的基本群映射保乘法。 -/
theorem map_id_mul_example {α : Type} {T : TopSpace α} {x : α}
    (a b : FundamentalGroup T x) :
    mapFundamentalGroup (continuous_id T) rfl (FundamentalGroup.mul a b) =
      FundamentalGroup.mul (mapFundamentalGroup (continuous_id T) rfl a)
        (mapFundamentalGroup (continuous_id T) rfl b) :=
  mapFundamentalGroup_mul (continuous_id T) rfl a b

/-- 道路串接結合律逐點成立（Moore 道路）。 -/
theorem concat_assoc_example {α : Type} {T : TopSpace α} {x y z w : α}
    (p : Path T x y) (q : Path T y z) (r : Path T z w) :
    (p.concat q).concat r = p.concat (q.concat r) :=
  Path.concat_assoc p q r

/-- 迴路串接其反向同倫於常值迴路。 -/
theorem loop_reverse_example {α : Type} {T : TopSpace α} {x : α} (p : Path T x x) :
    PathHomotopic (p.concat p.reverse) (Path.constPath T x) :=
  concat_reverse_homotopic p

end Examples.FundamentalGroup
