/-
# Examples.PrimitiveRoot

原根存在的範例（同時是迴歸測試：編譯通過即所有範例成立）。

`p = 7` 時 `g = 3` 是原根：`3^1, 3^2, …, 3^6 ≡ 3, 2, 6, 4, 5, 1 (mod 7)`，
階恰為 `6 = p - 1`。
-/

import Minilib
set_option autoImplicit false

namespace Examples.PrimitiveRoot

open Minilib.NumberTheory

/-- `7` 是質數（Wilson 定理的逆：`(6! + 1) % 7 = 0`）。 -/
theorem prime_seven : Prime 7 := prime_of_wilson (by omega) (by decide)

/-- `3` 的冪模 `7`：`3, 2, 6, 4, 5, 1`。 -/
theorem pow_three_mod_seven :
    3 ^ 1 % 7 = 3 ∧ 3 ^ 2 % 7 = 2 ∧ 3 ^ 3 % 7 = 6 ∧
    3 ^ 4 % 7 = 4 ∧ 3 ^ 5 % 7 = 5 ∧ 3 ^ 6 % 7 = 1 := by decide

/-- **`3` 是模 `7` 的原根**：階恰為 `6 = 7 - 1`。 -/
theorem ordMod_seven_three : ordMod 7 3 = 6 := by
  have h37 : ¬ 7 ∣ 3 := by decide
  have hdvd : ordMod 7 3 ∣ 6 :=
    ordMod_dvd_of_pow_eq_one prime_seven h37 (by decide)
  have hpos : 0 < ordMod 7 3 := ordMod_pos prime_seven h37
  have hle : ordMod 7 3 ≤ 6 := Nat.le_of_dvd (by omega) hdvd
  by_cases hlt : ordMod 7 3 < 6
  · exfalso
    have hnone : ∀ e < 6, 0 < e → 3 ^ e % 7 ≠ 1 := by decide
    exact hnone (ordMod 7 3) hlt hpos (pow_ordMod prime_seven h37)
  · omega

/-- 原根存在定理在 `p = 7` 的實例：有 `g < 7` 階為 `6`（上面看到 `g = 3`）。 -/
theorem exists_primitive_root_seven : ∃ g, g < 7 ∧ ordMod 7 g = 7 - 1 :=
  primitive_root_exists prime_seven

end Examples.PrimitiveRoot
