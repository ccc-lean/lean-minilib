/-
# Examples.Constructible

尺規作圖數的範例（同時是迴歸測試：編譯通過即所有範例成立）。
`√2`、`(1+√2)/2` 可作圖；`∛2`（倍立方）與 `cos(π/9)`（三等分
60° 角）不可作圖；`[ℚ(∛2) : ℚ] = 3`。
-/

import Minilib
set_option autoImplicit false

namespace Examples.Constructible

open Minilib Constructible Trig FieldExt

/-- `√2` 可作圖。 -/
example : Constructible (Real.sqrt 2) :=
  constructible_sqrt (constructible_rat two_mem_rat) (by grind)

/-- `(1 + √2) / 2` 可作圖（封閉性：加、乘、取逆）。 -/
example : Constructible ((1 + Real.sqrt 2) * Field.inv 2) :=
  constructible_mul
    (constructible_add (constructible_rat ratSubfield.one_mem)
      (constructible_sqrt (constructible_rat two_mem_rat) (by grind)))
    (constructible_inv (constructible_rat two_mem_rat) (by grind))

/-- 有理數 `3/2` 可作圖。 -/
example : Constructible (3 * Field.inv 2) :=
  constructible_mul (constructible_rat three_mem_rat)
    (constructible_inv (constructible_rat two_mem_rat) (by grind))

/-- **倍立方不可能**：`∛2` 不可作圖，但 `(∛2)³ = 2`。 -/
example : cbrt2 * cbrt2 * cbrt2 = 2 ∧ ¬ Constructible cbrt2 :=
  ⟨cbrt2_cube, not_constructible_cbrt2⟩

/-- **`[ℚ(∛2) : ℚ] = 3`**。 -/
example : HasDegree ratSubfield
    (cubicExt (α := cbrt2) (s := 0) (t := 2) (by have h := cbrt2_cube; grind)
      ratSubfield.zero_mem two_mem_rat
      (fun r hr h => no_rat_cube_two r hr (by grind))).carrier 3 :=
  cubicExt_degree_three _ _ _ _

/-- **三等分角不可能**：`cos(π/3)` 可作圖，`cos(π/9)` 不可。 -/
example : Constructible (cos (pi * Field.inv 3))
    ∧ ¬ Constructible (cos (pi * Field.inv 9)) :=
  ⟨constructible_cos_pi_div_three, not_constructible_cos_pi_div_nine⟩

/-- 可作圖體次數是 2 的冪（`ℚ(√2)` 的實例由塔律給出）。 -/
example : ∃ m : Nat, HasDegree ratSubfield
    (quadExt ratSubfield two_mem_rat (by grind)).carrier (2 ^ m) :=
  constructibleField_degree
    (ConstructibleField.adjoin ConstructibleField.rat two_mem_rat
      (by grind))

end Examples.Constructible
