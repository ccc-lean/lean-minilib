/-
# Examples.Zorn

Zorn 引理、良序定理與超限歸納（`Minilib.Zorn`）的範例
（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib
set_option autoImplicit false

namespace Examples.Zorn

open Minilib

/-- 有限偏序 `Fin 3`（以數值排序）有極大元素，且必為 `2`。 -/
theorem fin3_maximal :
    ∃ m : Fin 3, IsMaximal (fun x y : Fin 3 => x.val ≤ y.val) m ∧ m.val = 2 := by
  obtain ⟨m, hm⟩ := zorn
    (le := fun x y : Fin 3 => x.val ≤ y.val)
    (fun x => Nat.le_refl x.val)
    (fun h₁ h₂ => Nat.le_trans h₁ h₂)
    (fun {x y} h₁ h₂ => Fin.ext (Nat.le_antisymm h₁ h₂))
    (fun C _ => ⟨⟨2, by decide⟩, fun x _ => by
      have hx := x.2
      show x.val ≤ 2
      omega⟩)
  refine ⟨m, hm, ?_⟩
  have h := hm ⟨2, by decide⟩ (by
    have hm2 := m.2
    show m.val ≤ 2
    omega)
  rw [← h]

/-- `Set Nat` 以包含排序：每條鏈的聯集是上界。 -/
theorem setNat_chain_ub (𝒞 : Set (Set Nat))
    (_h𝒞 : IsChain (fun s t : Set Nat => s ⊆ t) 𝒞) :
    ∃ u, IsUB (fun s t : Set Nat => s ⊆ t) 𝒞 u :=
  ⟨fun n => ∃ s ∈ 𝒞, n ∈ s, fun s hs _n hn => ⟨s, hs, hn⟩⟩

/-- `{0}` 之上有極大集合（Zorn 加強版），且極大集合必為全集。 -/
theorem maximal_superset :
    ∃ m : Set Nat, (fun n => n = 0) ⊆ m ∧
      IsMaximal (fun s t : Set Nat => s ⊆ t) m ∧ m = Set.univ := by
  obtain ⟨m, hm0, hmmax⟩ := zorn_above
    (le := fun s t : Set Nat => s ⊆ t)
    (fun s x hx => hx)
    (fun h₁ h₂ x hx => h₂ (h₁ hx))
    (fun {s t} h₁ h₂ => Set.subset_antisymm h₁ h₂)
    setNat_chain_ub
    (fun n => n = 0)
  refine ⟨m, hm0, hmmax, ?_⟩
  have h := hmmax Set.univ (fun x _ => trivial)
  rw [← h]

/-- Hausdorff 極大鏈原理：`Set Nat` 有極大鏈，且全集必在鏈中
    （全集與任何集合可比，極大鏈不能漏掉它）。 -/
theorem maximal_chain_contains_univ :
    ∃ C : Set (Set Nat), IsChain (fun s t : Set Nat => s ⊆ t) C ∧
      Set.univ ∈ C := by
  obtain ⟨C, hC, hmax⟩ := hausdorff_maximal_chain
    (le := fun s t : Set Nat => s ⊆ t)
  refine ⟨C, hC, hmax (fun s => s ∈ C ∨ s = Set.univ) ?_ (fun s hs => Or.inl hs)
    (Or.inr rfl)⟩
  rintro s (hs | rfl) t (ht | rfl)
  · exact hC s hs t ht
  · exact Or.inl (fun x _ => trivial)
  · exact Or.inr (fun x _ => trivial)
  · exact Or.inl (fun x hx => hx)

/-- 良序定理：連 Baire 空間 `Nat → Nat` 都有良序
    （存在性陳述，不可計算——這正是選擇公理的力量）。 -/
theorem baire_well_order :
    ∃ r : (Nat → Nat) → (Nat → Nat) → Prop, IsWellOrder r :=
  well_ordering (Nat → Nat)

/-- 良序的最小元素原理：任一非空函數集合在良序下有最小元素。 -/
theorem baire_minimal (t : Set (Nat → Nat)) (ht : ∃ x, x ∈ t) :
    ∃ r : (Nat → Nat) → (Nat → Nat) → Prop,
      ∃ m ∈ t, ∀ x ∈ t, x ≠ m → r m x := by
  obtain ⟨r, hr⟩ := well_ordering (Nat → Nat)
  exact ⟨r, hr.minimal t ht⟩

/-- 超限歸納用在 `Nat` 的 `<` 上就是強歸納：
    證明每個 `n` 都被某個 `2^k` 界住（歸納步用 `n - 1` 的結果）。 -/
theorem exists_pow_two_ge : ∀ n : Nat, ∃ k, n ≤ 2 ^ k := by
  have hwf : ∀ n : Nat, Acc (fun a b : Nat => a < b) n := by
    intro n
    induction n with
    | zero =>
      exact Acc.intro 0 (fun y hy => absurd hy (Nat.not_lt_zero y))
    | succ n ih =>
      refine Acc.intro _ (fun y hy => ?_)
      cases em (y = n) with
      | inl h => subst h; exact ih
      | inr h =>
        cases ih with
        | intro _ hinv => exact hinv y (by omega)
  refine transfinite_induction
    (r := fun a b : Nat => a < b)
    hwf
    (fun n ih => ?_)
  cases n with
  | zero => exact ⟨0, by decide⟩
  | succ n =>
    obtain ⟨k, hk⟩ := ih n (Nat.lt_succ_self n)
    refine ⟨k + 1, ?_⟩
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]
      omega
    omega

end Examples.Zorn
