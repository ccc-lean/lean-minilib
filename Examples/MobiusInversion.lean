/-
# Examples.MobiusInversion

Euler φ 乘法性、`Σ_{d∣n} φ(d) = n`、Möbius 函數與 Möbius 反演的範例
（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib
set_option autoImplicit false

namespace Examples.MobiusInversion

open Minilib.NumberTheory

/-! ## φ 的具體值 -/

/-- `φ(1) = 1`、`φ(2) = 1`、`φ(3) = 2`、`φ(4) = 2`、`φ(5) = 4`。 -/
theorem totient_values_1 : totient 1 = 1 ∧ totient 2 = 1 ∧ totient 3 = 2 ∧
    totient 4 = 2 ∧ totient 5 = 4 := by decide

/-- `φ(6) = 2`、`φ(7) = 6`、`φ(8) = 4`、`φ(9) = 6`、`φ(10) = 4`、`φ(12) = 4`。 -/
theorem totient_values_2 : totient 6 = 2 ∧ totient 7 = 6 ∧ totient 8 = 4 ∧
    totient 9 = 6 ∧ totient 10 = 4 ∧ totient 12 = 4 := by decide

/-! ## μ 的具體值 -/

/-- `μ(1) = 1`、`μ(2) = μ(3) = μ(5) = μ(7) = -1`（質數）。 -/
theorem mobius_values_1 : mobius 1 = 1 ∧ mobius 2 = -1 ∧ mobius 3 = -1 ∧
    mobius 5 = -1 ∧ mobius 7 = -1 := by decide

/-- `μ(4) = μ(8) = μ(9) = μ(12) = 0`（有平方質因數）。 -/
theorem mobius_values_2 : mobius 4 = 0 ∧ mobius 8 = 0 ∧ mobius 9 = 0 ∧
    mobius 12 = 0 := by decide

/-- `μ(6) = μ(10) = 1`（兩個不同質因數），`μ(30) = -1`（三個）。 -/
theorem mobius_values_3 : mobius 6 = 1 ∧ mobius 10 = 1 ∧ mobius 30 = -1 := by
  decide

/-! ## headline 定理的具體實例 -/

/-- **φ 乘法性**：`φ(15) = φ(3)·φ(5) = 8`，`φ(36) = φ(4)·φ(9) = 12`。 -/
theorem totient_mul_example : totient 15 = totient 3 * totient 5 ∧
    totient 36 = totient 4 * totient 9 :=
  ⟨totient_mul (m := 3) (n := 5) (by decide) (by decide) (by decide),
    totient_mul (m := 4) (n := 9) (by decide) (by decide) (by decide)⟩

/-- **`Σ_{d∣12} φ(d) = 12`**：`φ(1)+φ(2)+φ(3)+φ(4)+φ(6)+φ(12) = 1+1+2+2+2+4`。 -/
theorem sum_totient_example : ((divisors 12).map totient).sum = 12 :=
  sum_totient_divisors (by decide)

/-- **`Σ_{d∣6} μ(d) = 0`**，而 **`Σ_{d∣1} μ(d) = 1`**。 -/
theorem divSum_mobius_example : divSum mobius 6 = 0 ∧ divSum mobius 1 = 1 :=
  ⟨divSum_mobius 6, divSum_mobius 1⟩

/-- **Möbius 反演**（`f(n) = n`、`n = 6`）：
    `Σ_{d∣6} μ(d)·(Σ_{e∣6/d} e) = 6`。 -/
theorem mobius_inversion_example :
    divSum (fun d => mobius d * divSum (fun e => (e : Int)) (6 / d)) 6 = 6 :=
  mobius_inversion (by decide)

/-- **Möbius 反演（反方向）**：若 `g(n) = Σ_{d∣n} μ(d)·f(n/d)`，
    則 `Σ_{d∣n} g(d) = f(n)`；取 `f(n) = n`、`n = 6`。 -/
theorem mobius_inversion'_example :
    divSum (fun n => divSum (fun d => mobius d * ((n / d : Nat) : Int)) n) 6 = 6 :=
  mobius_inversion' (f := fun n => (n : Int)) (fun n => rfl) (by decide)

/-- **`φ(12) = Σ_{d∣12} μ(d)·(12/d) = 4`**。 -/
theorem totient_eq_divSum_mobius_example :
    (totient 12 : Int) = divSum (fun d => mobius d * (12 / d : Nat)) 12 :=
  totient_eq_divSum_mobius (by decide)

end Examples.MobiusInversion
