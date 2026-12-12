/-
# Examples.Bertrand

Bertrand 假設的範例（同時是迴歸測試：編譯通過即所有範例成立）。

`n = 1, 10, 100, 1000` 時 `(n, 2n]` 中都有質數；
`primorial 10 = 2·3·5·7 = 210 < 4¹⁰`；`vp 2 24 = 3`。
-/

import Minilib
set_option autoImplicit false

namespace Examples.Bertrand

open Minilib.NumberTheory

/-- **Bertrand 假設**在 `n = 1` 的實例：質數 `2 ∈ (1, 2]`。 -/
theorem bertrand_one : ∃ p, Prime p ∧ 1 < p ∧ p ≤ 2 * 1 := bertrand (by omega)

/-- **Bertrand 假設**在 `n = 10` 的實例（例如 `p = 11, 13, 17, 19`）。 -/
theorem bertrand_ten : ∃ p, Prime p ∧ 10 < p ∧ p ≤ 2 * 10 := bertrand (by omega)

/-- **Bertrand 假設**在 `n = 100` 的實例。 -/
theorem bertrand_hundred : ∃ p, Prime p ∧ 100 < p ∧ p ≤ 2 * 100 :=
  bertrand (by omega)

/-- **Bertrand 假設**在 `n = 1000` 的實例（走 `n ≥ 200` 的 Erdős 證明）。 -/
theorem bertrand_thousand : ∃ p, Prime p ∧ 1000 < p ∧ p ≤ 2 * 1000 :=
  bertrand (by omega)

/-- `primorial 10 = 2·3·5·7 = 210`。 -/
theorem primorial_ten : primorial 10 = 210 := by decide

/-- **`primorial 10 < 4¹⁰`**（質數乘積界的實例）。 -/
theorem primorial_ten_lt : primorial 10 < 4 ^ 10 := primorial_lt_four_pow 10 (by omega)

/-- `vp 2 24 = 3`（`24 = 2³·3`）。 -/
theorem vp_two_24 : vp 2 24 = 3 := by
  have hle : 3 ≤ vp 2 24 := le_vp_of_pow_dvd (by omega) (by omega) (by decide)
  have hge : vp 2 24 ≤ 3 := by
    apply Minilib.by_contra
    intro hcon
    have hdvd : 2 ^ 4 ∣ 24 :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (vp_spec (by omega) (by omega)).left
    exact (by decide : ¬ 2 ^ 4 ∣ 24) hdvd
  omega

/-- `primeB` 判定：`97` 是質數、`91 = 7·13` 不是。 -/
theorem primeB_examples : primeB 97 = true ∧ primeB 91 = false := by decide

end Examples.Bertrand
