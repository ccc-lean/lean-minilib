/-
# Examples.SymGroup

對稱群、置換符號、交錯群的範例（同時是迴歸測試：編譯通過即所有範例成立）。

`S₃` 的六個元素：恆等、三個對換（奇）、兩個 3-輪換（偶）。
符號是置換矩陣的行列式，可直接計算驗證。
-/

import Minilib
set_option autoImplicit false

namespace Examples.SymGroup

open Minilib SymGroup Group Monoid

/-- `S₃` 的恆等元符號為 `1`。 -/
example : sign (one : Perm 3) = 1 := sign_one

/-- 三個對換都是奇置換，符號 `-1`（直接計算行列式）。 -/
example : sign (swap (0 : Fin 3) 1) = -1 := by decide
example : sign (swap (0 : Fin 3) 2) = -1 := by decide
example : sign (swap (1 : Fin 3) 2) = -1 := by decide

/-- 兩個 3-輪換都是偶置換，符號 `1`（`(-1)^(3-1) = 1`）。 -/
example : sign (cycleOf [(0 : Fin 3), 1, 2]) = 1 := by decide
example : sign (cycleOf [(0 : Fin 3), 2, 1]) = 1 := by decide

/-- 3-輪換的符號也由一般定理 `sign_cycleOf` 給出。 -/
example : sign (cycleOf [(0 : Fin 3), 1, 2]) = (-1 : Int) ^ (3 - 1) :=
  sign_cycleOf (by decide) (by decide)

/-- 輪換的作用：`0 ↦ 1`。 -/
example : cycleOf [(0 : Fin 3), 1, 2] 0 = 1 :=
  cycleOf_apply_head (by decide)

/-- 對換的作用：交換 `0`、`1`，固定 `2`。 -/
example : swap (0 : Fin 3) 1 0 = 1 := swap_apply_left 0 1
example : swap (0 : Fin 3) 1 1 = 0 := swap_apply_right (by decide)
example : swap (0 : Fin 3) 1 2 = 2 :=
  swap_apply_of_ne (by decide) (by decide)

/-- **符號是乘法性的**（實例）：奇 × 偶 = 奇。 -/
example : sign (swap (0 : Fin 3) 1 * cycleOf [0, 1, 2]) = -1 := by
  rw [sign_mul]
  decide

/-- 兩個對換的乘積是偶置換。 -/
example : IsEven (swap (0 : Fin 3) 1 * swap 0 2) := by
  show sign _ = 1
  rw [sign_mul, sign_swap (by decide : (0 : Fin 3) ≠ 1),
    sign_swap (by decide : (0 : Fin 3) ≠ 2)]
  rfl

/-- 3-輪換在交錯群 `A₃` 裡，對換不在。 -/
example : cycleOf [(0 : Fin 3), 1, 2] ∈ altGroup 3 :=
  (mem_altGroup_iff _).mpr (by decide)
example : swap (0 : Fin 3) 1 ∉ altGroup 3 := by
  rw [mem_altGroup_iff]
  decide

/-- **交錯群是正規子群**（實例）。 -/
example : GroupHom.IsNormal (altGroup 3) := altGroup_normal

/-- 每個置換都是對換的乘積（實例：3-輪換）。 -/
example : ∃ l : List (Perm 3), (∀ τ ∈ l, IsTransposition τ)
    ∧ prodList l = cycleOf [0, 1, 2] :=
  exists_prod_transpositions _

/-- 符號同態是滿射（`n = 3 ≥ 2`）。 -/
example : Function.Surjective (signHom (n := 3)) :=
  signHom_surjective (by decide : (0 : Fin 3) ≠ 1)

end Examples.SymGroup
