/-
# Examples.DoobMarkov

Doob 極大不等式與 2×2 Markov 鏈的範例
（同時是迴歸測試：編譯通過即所有範例成立）。

- 公平硬幣鞅（`Examples.OptStop` 的 `coinX`，`X₀ = 0`、`Xₙ = ±1`）：
  `λ = 1`、`N = 1` 時 Doob 不等式是等號——
  `P(max_{k≤1} Xₖ ≥ 1) = 1/2`，`E[(X₁)⁺] = 1/2`。
- Markov 鏈 `a = b = 1/2`：`1 − a − b = 0`，一步就到穩態 `(1/2, 1/2)`；
  一般 `a = b = 1/4`（`1 − a − b = 1/2`）時分布收斂到 `(1/2, 1/2)`。
-/

import Minilib
import Examples.OptStop
set_option autoImplicit false

namespace Examples.DoobMarkov

open Minilib Ring Field Real LinearOrderedField Stats
open Examples.OptStop

attribute [local instance] Classical.propDecidable

/-- 權重非負（硬幣模型）。 -/
theorem coin_hw : ∀ x ∈ [true, false], (0 : Real) ≤ 1 / (1 + 1) := by
  intro x _
  have h2 : (0 : Real) < 1 + 1 := by grind
  exact le_of_lt (div_pos zero_lt_one h2)

/-- **Doob 實例**：`1·P(∃ k ≤ 1, 1 ≤ Xₖ) ≤ E[(X₁)⁺]`。 -/
example :
    (1 : Real) * prob [true, false] (fun _ => 1 / (1 + 1))
        (fun x => ∃ k, k ≤ 1 ∧ (1 : Real) ≤ coinX k x)
      ≤ wExpect [true, false] (fun _ => 1 / (1 + 1))
          (fun x => posPart (coinX 1 x)) :=
  doob_maximal coin_hw coin_filtration coin_martingale 1 1

/-- 擊中機率恰為 `1/2`（只有正面擊中）。 -/
example :
    prob [true, false] (fun _ => 1 / (1 + 1))
        (fun x => ∃ k, k ≤ 1 ∧ (1 : Real) ≤ coinX k x)
      = 1 / (1 + 1) := by
  have hA : ∀ x ∈ [true, false],
      indicator (fun x => ∃ k, k ≤ 1 ∧ (1 : Real) ≤ coinX k x) x
        = if x then 1 else 0 := by
    intro x hx
    cases hx with
    | head =>
      show indicator (fun x => ∃ k, k ≤ 1 ∧ (1 : Real) ≤ coinX k x) true = 1
      unfold indicator
      show (if ∃ k, k ≤ 1 ∧ (1 : Real) ≤ coinX k true then 1 else 0) = 1
      rw [ite_eq_left (show (∃ k, k ≤ 1 ∧ (1 : Real) ≤ coinX k true) from
        ⟨1, Nat.le_refl 1, by
          show (1 : Real) ≤ coinX 1 true
          unfold coinX
          rw [ite_eq_right (by omega : ¬ (1 : Nat) = 0), ite_eq_left rfl]
          exact le_refl 1⟩)]
    | tail _ hx' =>
      cases hx' with
      | head =>
        show indicator (fun x => ∃ k, k ≤ 1 ∧ (1 : Real) ≤ coinX k x) false = 0
        unfold indicator
        show (if ∃ k, k ≤ 1 ∧ (1 : Real) ≤ coinX k false then 1 else 0) = 0
        rw [ite_eq_right (show ¬ (∃ k, k ≤ 1 ∧ (1 : Real) ≤ coinX k false) from by
          rintro ⟨k, hk, hhit⟩
          by_cases hk0 : k = 0
          · rw [hk0] at hhit
            have hhit' : (1 : Real) ≤ coinX 0 false := hhit
            unfold coinX at hhit'
            rw [ite_eq_left rfl] at hhit'; grind
          · have hk1 : k = 1 := by omega
            rw [hk1] at hhit
            have hhit' : (1 : Real) ≤ coinX 1 false := hhit
            unfold coinX at hhit'
            rw [ite_eq_right (by omega : ¬ (1 : Nat) = 0),
              ite_eq_right (by decide : ¬ (false = true))] at hhit'
            grind)]
      | tail _ hx'' => cases hx''
  unfold prob
  rw [wExpect_congr_support (fun x hx _ => hA x hx)]
  unfold wExpect listSum
  simp only [List.map_cons, List.map_nil, ite_true, listSum]
  grind

/-- `E[(X₁)⁺]` 恰為 `1/2`，故 Doob 不等式在此例是等號。 -/
example :
    wExpect [true, false] (fun _ => 1 / (1 + 1))
        (fun x => posPart (coinX 1 x))
      = 1 / (1 + 1) := by
  have hP : ∀ x ∈ [true, false], posPart (coinX 1 x) = if x then 1 else 0 := by
    intro x hx
    cases hx with
    | head =>
      show posPart (coinX 1 true) = 1
      unfold posPart coinX
      rw [ite_eq_right (by omega : ¬ (1 : Nat) = 0), ite_eq_left rfl,
        ite_eq_left (show (0 : Real) ≤ 1 by grind)]
    | tail _ hx' =>
      cases hx' with
      | head =>
        show posPart (coinX 1 false) = 0
        unfold posPart coinX
        rw [ite_eq_right (by omega : ¬ (1 : Nat) = 0),
          ite_eq_right (by decide : ¬ (false = true)),
          ite_eq_right (show ¬ (0 : Real) ≤ -1 by grind)]
      | tail _ hx'' => cases hx''
  rw [wExpect_congr_support (fun x hx _ => hP x hx)]
  unfold wExpect listSum
  simp only [List.map_cons, List.map_nil, ite_true, listSum]
  grind

/-- **Markov 實例（一步到穩態）**：`a = b = 1/2`、由 `(1, 0)` 出發，
    一步後恰為穩態分布 `(1/2, 1/2)`。 -/
example :
    markov2Dist (1 / (1 + 1)) (1 / (1 + 1)) (1, 0) 1
      = markov2Stationary (1 / (1 + 1)) (1 / (1 + 1)) := by
  have hs : (1 / (1 + 1) : Real) + 1 / (1 + 1) ≠ 0 := by
    have h2 : (0 : Real) < 1 + 1 := by grind
    have hpos : (0 : Real) < 1 / (1 + 1) := div_pos zero_lt_one h2
    grind
  have h := markov2Dist_explicit hs
    (p := ((1 : Real), (0 : Real))) (by grind) 1
  rw [h]
  apply Prod.ext <;>
    show _ + npow (1 - 1 / (1 + 1) - 1 / (1 + 1)) 1 * _ = _ <;>
    · have hr : (1 : Real) - 1 / (1 + 1) - 1 / (1 + 1) = 0 := by
        have hkey : (1 + 1 : Real) * (1 / (1 + 1)) = 1 := by
          rw [div_eq_mul_inv, one_mul]
          exact mul_inv_cancel _ (by grind)
        grind
      rw [hr]
      show _ + npow (0 : Real) 1 * _ = _
      have h0 : npow (0 : Real) 1 = 0 := by
        rw [show (1 : Nat) = 0 + 1 from rfl, npow_succ, mul_zero]
      rw [h0]; grind

/-- **Markov 收斂實例**：`a = b = 1/4`（寫成 `(1/2)/2`）、由 `(1, 0)` 出發，
    第一分量收斂到穩態 `π₁`。 -/
example :
    SeqTendsTo
      (fun n => (markov2Dist ((1 / (1 + 1)) / (1 + 1))
        ((1 / (1 + 1)) / (1 + 1)) (1, 0) n).1)
      (markov2Stationary ((1 / (1 + 1)) / (1 + 1))
        ((1 / (1 + 1)) / (1 + 1))).1 := by
  have h2 : (0 : Real) < 1 + 1 := by grind
  have hhalf : (0 : Real) < 1 / (1 + 1) := div_pos zero_lt_one h2
  have hquarter : (0 : Real) < (1 / (1 + 1)) / (1 + 1) :=
    div_pos hhalf h2
  have hkey : (1 + 1 : Real) * (1 / (1 + 1)) = 1 := by
    rw [div_eq_mul_inv, one_mul]
    exact mul_inv_cancel _ (by grind)
  have hkey2 : (1 + 1 : Real) * ((1 / (1 + 1)) / (1 + 1)) = 1 / (1 + 1) := by
    have hinv : (1 + 1 : Real) * inv (1 + 1) = 1 :=
      mul_inv_cancel _ (by grind)
    simp only [div_eq_mul_inv]
    grind
  apply markov2Dist_tendsTo_fst
  · grind
  · grind
  · have hr : (1 : Real) - (1 / (1 + 1)) / (1 + 1)
        - (1 / (1 + 1)) / (1 + 1) = 1 / (1 + 1) := by grind
    rw [hr, abs_of_nonneg (le_of_lt hhalf)]
    grind

end Examples.DoobMarkov
