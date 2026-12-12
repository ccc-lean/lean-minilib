/-
# Examples.OptStop

選擇停止定理與賭徒破產的範例（同時是迴歸測試：編譯通過即所有範例成立）。

公平硬幣一步被吸收的情形（`a = b = 1`）：樣本點 `Bool`（正／反面）、
權重各 `1/2`；`X₀ = 0`，`Xₙ = ±1`（`n ≥ 1`）；濾過 `c₀ ≡ 0`（無資訊）、
`cₙ`（`n ≥ 1`）分辨正反面；停時 `τ ≡ 1`。
-/

import Minilib
set_option autoImplicit false

namespace Examples.OptStop

open Minilib Ring Field Real LinearOrderedField Stats

/-- 濾過：`c₀` 平凡，`cₙ`（`n ≥ 1`）分辨正反面。 -/
noncomputable def coinC : Nat → Bool → Nat :=
  fun n x => if n = 0 then 0 else if x then 1 else 0

/-- 鞅：`X₀ = 0`，之後 `±1`。 -/
noncomputable def coinX : Nat → Bool → Real :=
  fun n x => if n = 0 then 0 else if x then 1 else -1

theorem coin_filtration : IsFiltration [true, false] coinC := by
  intro m n hmn
  by_cases hm : m = 0
  · exact ⟨fun _ => 0, fun x _ => by
      show coinC m x = 0
      unfold coinC
      rw [ite_eq_left hm]⟩
  · refine ⟨fun k => k, fun x _ => ?_⟩
    have hn : n ≠ 0 := by omega
    show coinC m x = coinC n x
    unfold coinC
    rw [ite_eq_right hm, ite_eq_right hn]

theorem coin_martingale :
    IsMartingale [true, false] (fun _ => 1 / (1 + 1)) coinC
      (fun _ => 2) coinX := by
  have hw : ∀ x ∈ [true, false], (0 : Real) ≤ 1 / (1 + 1) := by
    intro x _
    have h2 : (0 : Real) < 1 + 1 := by grind
    exact le_of_lt (div_pos zero_lt_one h2)
  refine ⟨?_, ?_, ?_⟩
  · intro n x _
    show coinC n x < 2
    unfold coinC
    by_cases hn : n = 0
    · rw [ite_eq_left hn]; omega
    · rw [ite_eq_right hn]
      cases x <;> decide
  · intro n
    by_cases hn : n = 0
    · exact ⟨fun _ => 0, fun x _ => by
        show coinX n x = 0
        unfold coinX
        rw [ite_eq_left hn]⟩
    · refine ⟨fun k => if k = 1 then 1 else -1, fun x _ => ?_⟩
      show coinX n x = (if coinC n x = 1 then 1 else -1)
      unfold coinX coinC
      rw [ite_eq_right hn, ite_eq_right hn]
      cases x <;> grind
  · intro n x hx _
    by_cases hn : n = 0
    · -- E[X₁|c₀] = (1 + (−1))/2 = 0 = X₀
      subst hn
      show condExp [true, false] (fun _ => 1 / (1 + 1)) (coinC 0) (coinX 1) x
        = coinX 0 x
      have hX0 : coinX 0 x = 0 := by unfold coinX; rw [ite_eq_left rfl]
      rw [hX0]
      simp only [condExp, cellNum, cellProb, coinC, coinX, listSum,
        List.map_cons, List.map_nil, ite_true, ite_false,
        show ¬ ((1 : Nat) = 0) by omega]
      rw [ite_eq_right (by decide : ¬ (false = true)),
        show (1 / (1 + 1) * 1 + (1 / (1 + 1) * -1 + 0) : Real) = 0 by grind,
        div_eq_mul_inv, zero_mul]
    · -- n ≥ 1：Xₙ₊₁ = Xₙ 且適應，條件期望是自己
      have hrep : ∃ h : Nat → Real,
          ∀ y ∈ [true, false], coinX n y = h (coinC n y) := by
        refine ⟨fun k => if k = 1 then 1 else -1, fun y _ => ?_⟩
        show coinX n y = (if coinC n y = 1 then 1 else -1)
        unfold coinX coinC
        rw [ite_eq_right hn, ite_eq_right hn]
        cases y <;> grind
      cases hrep with
      | intro h hh =>
        have hsame : condExp [true, false] (fun _ => 1 / (1 + 1)) (coinC n)
            (coinX (n + 1)) x
            = condExp [true, false] (fun _ => 1 / (1 + 1)) (coinC n)
              (coinX n) x :=
          condExp_congr (fun y _ => by
            show coinX (n + 1) y = coinX n y
            unfold coinX
            rw [ite_eq_right (by omega : ¬ n + 1 = 0), ite_eq_right hn]) x
        rw [hsame]
        exact condExp_adapted hw hh hx (by grind)

/-- **賭徒破產實例**：公平硬幣先到 `+1`（而非 `−1`）的機率是 `1/(1+1)`。 -/
example :
    prob [true, false] (fun _ => 1 / (1 + 1))
        (fun x => stoppedValue coinX (fun _ => 1) x = 1)
      = 1 / (1 + 1) := by
  have hw : ∀ x ∈ [true, false], (0 : Real) ≤ 1 / (1 + 1) := by
    intro x _
    have h2 : (0 : Real) < 1 + 1 := by grind
    exact le_of_lt (div_pos zero_lt_one h2)
  have hprob : wExpect [true, false] (fun _ => 1 / (1 + 1)) (fun _ => 1) = 1 := by
    have key : (1 + 1 : Real) * (1 / (1 + 1)) = 1 := by
      rw [div_eq_mul_inv, one_mul]
      exact mul_inv_cancel _ (by grind)
    unfold wExpect
    simp only [listSum, List.map_cons, List.map_nil]
    grind
  exact gamblers_ruin_symmetric hw hprob coin_filtration
    (isStoppingTime_const _ _ 1) coin_martingale
    (fun x _ => Nat.le_refl 1)
    (fun x _ => by show coinX 0 x = 0; unfold coinX; rw [ite_eq_left rfl])
    (fun x _ => by
      show stoppedValue coinX (fun _ => 1) x = -(1 : Real)
        ∨ stoppedValue coinX (fun _ => 1) x = 1
      show coinX 1 x = -(1 : Real) ∨ coinX 1 x = 1
      unfold coinX
      rw [ite_eq_right (by omega : ¬ (1 : Nat) = 0)]
      cases x
      · exact Or.inl rfl
      · exact Or.inr rfl)
    zero_lt_one zero_lt_one

/-- **選擇停止實例**：`E[X_τ] = E[X₀] = 0`。 -/
example :
    wExpect [true, false] (fun _ => 1 / (1 + 1))
        (stoppedValue coinX (fun _ => 1))
      = wExpect [true, false] (fun _ => 1 / (1 + 1)) (coinX 0) := by
  have hw : ∀ x ∈ [true, false], (0 : Real) ≤ 1 / (1 + 1) := by
    intro x _
    have h2 : (0 : Real) < 1 + 1 := by grind
    exact le_of_lt (div_pos zero_lt_one h2)
  exact optional_stopping hw coin_filtration
    (isStoppingTime_const _ _ 1) coin_martingale
    (fun x _ => Nat.le_refl 1)

end Examples.OptStop
