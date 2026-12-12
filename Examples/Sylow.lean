/-
# Examples.Sylow

**Sylow 第一定理**的範例（同時是迴歸測試：編譯通過即所有範例成立）。

二元素群 `{e, a}`（`a * a = e`，見 `Examples.GroupAction`）：
`2^1 ∣ 2`，所以有大小為 `2` 的子群；`2^0 ∣ 2`，有大小為 `1` 的子群；
Sylow 2-子群的階是 `2^1`，且 `2^2 ∤ 2`。
-/

import Minilib
import Examples.GroupAction
set_option autoImplicit false

namespace Examples.Sylow

open Minilib Sylow Examples.GroupAction

/-- 二元素群有大小為 `2^1 = 2` 的子群。 -/
theorem exists_subgroup_two :
    ∃ H : Set Two, GroupHom.IsSubgroup H
      ∧ FiniteGroup.card [Two.e, Two.a] H = 2 ^ 1 :=
  sylow_first enumTwo NumberTheory.prime_two (by decide)

/-- 二元素群有大小為 `2^0 = 1` 的子群。 -/
theorem exists_subgroup_one :
    ∃ H : Set Two, GroupHom.IsSubgroup H
      ∧ FiniteGroup.card [Two.e, Two.a] H = 2 ^ 0 :=
  sylow_first enumTwo NumberTheory.prime_two (by decide)

/-- Sylow 2-子群存在，且其階的指數最大。 -/
theorem exists_sylow_maximal :
    ∃ (b : Nat) (H : Set Two), GroupHom.IsSubgroup H
      ∧ FiniteGroup.card [Two.e, Two.a] H = 2 ^ b
      ∧ ¬ 2 ^ (b + 1) ∣ [Two.e, Two.a].length :=
  sylow_maximal enumTwo NumberTheory.prime_two

#print axioms Minilib.Sylow.sylow_first
#print axioms Minilib.Sylow.sylow_maximal

end Examples.Sylow
