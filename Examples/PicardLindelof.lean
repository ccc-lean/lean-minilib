/-
# Examples.PicardLindelof

Picard–Lindelöf 的範例（同時是迴歸測試：編譯通過即範例成立）：
`y' = y`、`y(0) = 1` 在 `[0, 1]` 上存在唯一解，且解就是 `exp`；
Picard 迭代逐點收斂到它。
-/

import Minilib
set_option autoImplicit false

namespace Examples.PicardLindelof

open Minilib Picard LinearOrderedField Ring CommRing Field Real RealAnalysis Integral FTC Series Exp

/-- 右端 `f(t, y) = y` 滿足 Picard–Lindelöf 假設（`L = M = 1`）。 -/
theorem hyps :
    (∀ y x : Real, ContinuousAt (fun _ : Real => y) x) ∧
    (∀ _t y1 y2 : Real, abs (y1 - y2) ≤ 1 * abs (y1 - y2)) ∧
    (∀ _t : Real, 0 ≤ _t → _t ≤ 1 → abs (1 : Real) ≤ 1) := by
  refine ⟨fun y x => continuousAt_const y x, fun _t y1 y2 => by grind,
    fun _t _ _ => by grind [abs]⟩

/-- **`y' = y`、`y(0) = 1` 在 `[0, 1]` 上存在唯一解**。 -/
theorem exists_unique :
    ∃ y, IsSolution (fun _ y => y) 0 1 1 y ∧
      (∀ z, IsSolution (fun _ y => y) 0 1 1 z → ∀ t, 0 ≤ t → t ≤ 1 → z t = y t) ∧
      (∀ t, SeqTendsTo (fun n => pic (fun _ y => y) 0 1 1 n t) (y t)) ∧
      (∀ x, 0 < x → x < 1 → HasDerivAt y x (y x)) := by
  obtain ⟨y, hy, huniq, hlim, hderiv⟩ :=
    picard_lindelof (a := 0) (b := 1) (y0 := 1) (L := 1) (M := 1)
      (by grind) zero_le_one zero_le_one hyps.1 hyps.2.1 hyps.2.2
  exact ⟨y, hy, huniq, hlim, hderiv⟩

/-- `exp` 是 `y' = y`、`y(0) = 1` 的解。 -/
theorem exp_isSolution : IsSolution (fun _ y => y) 0 1 1 exp := by
  refine ⟨fun x => continuousAt_of_deriv (deriv_exp x), exp_zero, fun t hat _ => ?_⟩
  have h := ftc2 (F := exp) (f := exp) hat
    (fun s _ _ => continuousAt_of_deriv (deriv_exp s))
    (fun s _ _ => deriv_exp s)
    (fun s _ _ => continuousAt_of_deriv (deriv_exp s))
  rw [exp_zero] at h
  show exp t = 1 + integral (fun s => exp s) 0 t
  rw [h]; grind

/-- **唯一解就是 `exp`**：Picard 迭代在 `[0, 1]` 上逐點收斂到 `exp`。 -/
theorem pic_tendsTo_exp : ∀ t, 0 ≤ t → t ≤ 1 →
    SeqTendsTo (fun n => pic (fun _ y => y) 0 1 1 n t) (exp t) := by
  obtain ⟨y, hy, huniq, hlim, _⟩ := exists_unique
  intro t hat htb
  have heq : y t = exp t := (huniq exp exp_isSolution t hat htb).symm
  rw [← heq]; exact hlim t

/-- 解在 `(0, 1)` 內滿足 `y' = y`（由 `exp` 的導數直接驗證亦可）。 -/
theorem exp_deriv_eq (x : Real) : HasDerivAt exp x (exp x) := deriv_exp x

end Examples.PicardLindelof
