/-
# Examples.GroupAction

群作用、軌道–穩定子定理、Burnside 引理的範例（同時是迴歸測試：
編譯通過即所有範例成立）。

二元素群 `{e, a}`（`a * a = e`）作用在三點集 `{z, o, t}` 上：
`a` 交換 `z` 與 `o`、固定 `t`。軌道是 `{z, o}` 與 `{t}`（共 2 條）；
`Fix(e)` 有 3 點、`Fix(a)` 有 1 點，Burnside 引理說
`|G| · 軌道數 = 2 · 2 = 3 + 1 = Σ_g |Fix(g)|`。
-/

import Minilib
set_option autoImplicit false

namespace Examples.GroupAction

open Minilib GroupAction

open scoped Classical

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

/-- 三個點。 -/
inductive Three where
  | z | o | t
deriving DecidableEq

/-- 作用：`a` 交換 `z`、`o`，固定 `t`。 -/
def act : Two → Three → Three
  | .e, x => x
  | .a, .z => .o
  | .a, .o => .z
  | .a, .t => .t

theorem isAction : IsAction act :=
  ⟨fun x => by cases x <;> rfl,
   fun g₁ g₂ x => by cases g₁ <;> cases g₂ <;> cases x <;> rfl⟩

theorem enumTwo : FiniteGroup.IsEnum [Two.e, Two.a] :=
  ⟨by decide, fun g => by cases g <;> simp⟩

theorem enumThree : IsEnumOf [Three.z, Three.o, Three.t] :=
  ⟨by decide, fun x => by cases x <;> simp⟩

/-- 穩定子是子群（一般定理的實例）。 -/
example : GroupHom.IsSubgroup (stabilizer act Three.z) :=
  stabilizer_isSubgroup isAction Three.z

/-- `z` 的軌道恰是 `{z, o}`，共 2 點。 -/
theorem count_orbit_z : count [Three.z, Three.o, Three.t] (orbit act Three.z) = 2 := by
  unfold count
  simp only [List.countP_cons, List.countP_nil]
  rw [ite_eq_right (by
        rw [decide_eq_true_eq]
        rintro ⟨g, hg⟩
        cases g
        · exact Three.noConfusion (show Three.z = Three.t from hg)
        · exact Three.noConfusion (show Three.o = Three.t from hg) :
      ¬ decide (orbit act Three.z Three.t) = true),
    ite_eq_left (by rw [decide_eq_true_eq]; exact ⟨Two.a, rfl⟩ :
      decide (orbit act Three.z Three.o) = true),
    ite_eq_left (by rw [decide_eq_true_eq]; exact ⟨Two.e, rfl⟩ :
      decide (orbit act Three.z Three.z) = true)]

/-- `z` 的穩定子恰是 `{e}`，共 1 個元素。 -/
theorem count_stabilizer_z : count [Two.e, Two.a] (stabilizer act Three.z) = 1 := by
  unfold count
  simp only [List.countP_cons, List.countP_nil]
  rw [ite_eq_right (by
        rw [decide_eq_true_eq]
        exact fun hg => Three.noConfusion (show Three.o = Three.z from hg) :
      ¬ decide (stabilizer act Three.z Two.a) = true),
    ite_eq_left (by rw [decide_eq_true_eq]; rfl :
      decide (stabilizer act Three.z Two.e) = true)]

/-- **軌道–穩定子定理**（實例）：`2 · 1 = |G| = 2`。 -/
example : count [Three.z, Three.o, Three.t] (orbit act Three.z)
    * count [Two.e, Two.a] (stabilizer act Three.z) = [Two.e, Two.a].length :=
  orbit_stabilizer isAction enumTwo enumThree Three.z

/-- `t` 被整個群固定：軌道 1 點、穩定子 2 個元素，`1 · 2 = 2`。 -/
example : count [Three.z, Three.o, Three.t] (orbit act Three.t)
    * count [Two.e, Two.a] (stabilizer act Three.t) = [Two.e, Two.a].length :=
  orbit_stabilizer isAction enumTwo enumThree Three.t

/-- 代表元串列 `[z, t]`：每點恰在一條代表軌道中。 -/
theorem isReps : IsReps act [Three.z, Three.t] := by
  refine ⟨by decide, fun x => ?_⟩
  cases x with
  | z =>
    refine ⟨Three.z, by simp, ⟨Two.e, rfl⟩, fun r' hr' hr'x => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    cases hr' with
    | inl h => exact h
    | inr h =>
      subst h
      obtain ⟨g, hg⟩ := hr'x
      cases g
      · exact Three.noConfusion (show Three.t = Three.z from hg)
      · exact Three.noConfusion (show Three.t = Three.z from hg)
  | o =>
    refine ⟨Three.z, by simp, ⟨Two.a, rfl⟩, fun r' hr' hr'x => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    cases hr' with
    | inl h => exact h
    | inr h =>
      subst h
      obtain ⟨g, hg⟩ := hr'x
      cases g
      · exact Three.noConfusion (show Three.t = Three.o from hg)
      · exact Three.noConfusion (show Three.t = Three.o from hg)
  | t =>
    refine ⟨Three.t, by simp, ⟨Two.e, rfl⟩, fun r' hr' hr'x => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    cases hr' with
    | inl h =>
      subst h
      obtain ⟨g, hg⟩ := hr'x
      cases g
      · exact Three.noConfusion (show Three.z = Three.t from hg)
      · exact Three.noConfusion (show Three.o = Three.t from hg)
    | inr h => exact h

/-- **Burnside 引理**（實例）：`|G| · 軌道數 = Σ_g |Fix(g)|`。 -/
example : [Two.e, Two.a].length * [Three.z, Three.t].length
    = sumOver [Two.e, Two.a]
        (fun g => count [Three.z, Three.o, Three.t] (fixed act g)) :=
  burnside isAction enumTwo enumThree isReps

/-- 右邊實際算出來是 `|Fix(e)| + |Fix(a)| = 3 + 1 = 4 = 2 · 2`。 -/
example : sumOver [Two.e, Two.a]
      (fun g => count [Three.z, Three.o, Three.t] (fixed act g)) = 4 := by
  unfold sumOver count
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.countP_cons, List.countP_nil]
  rw [ite_eq_left (by rw [decide_eq_true_eq]; rfl :
        decide (fixed act Two.e Three.t) = true),
    ite_eq_left (by rw [decide_eq_true_eq]; rfl :
        decide (fixed act Two.e Three.o) = true),
    ite_eq_left (by rw [decide_eq_true_eq]; rfl :
        decide (fixed act Two.e Three.z) = true),
    ite_eq_left (by rw [decide_eq_true_eq]; rfl :
        decide (fixed act Two.a Three.t) = true),
    ite_eq_right (by
        rw [decide_eq_true_eq]
        exact fun hg => Three.noConfusion (show Three.z = Three.o from hg) :
      ¬ decide (fixed act Two.a Three.o) = true),
    ite_eq_right (by
        rw [decide_eq_true_eq]
        exact fun hg => Three.noConfusion (show Three.o = Three.z from hg) :
      ¬ decide (fixed act Two.a Three.z) = true)]
  rfl

end Examples.GroupAction
