/-
# Minilib.SetTheory

集合論的兩個經典結果。**本層零公理**（只用 `Logic` 的排中律與 Lean 標準公理）。

- **Knaster–Tarski 不動點定理**（`lfp_fixed`）：單調映射 `F : Set α → Set α` 的最小不動點
  是所有「`F s ⊆ s`」的集合之交。
- **Schröder–Bernstein 定理**（`schroeder_bernstein`，v0.70）：兩個方向都有單射 ⇒ 有雙射。
-/

import Minilib.Function

set_option autoImplicit false

namespace Minilib

namespace SetTheory

universe u

open Set

variable {α : Type u}

/-! ## Knaster–Tarski 不動點定理 -/

/-- `F` 單調：`s ⊆ t ⇒ F s ⊆ F t`。 -/
def Monotone (F : Set α → Set α) : Prop := ∀ s t, s ⊆ t → F s ⊆ F t

/-- 最小不動點：所有滿足 `F s ⊆ s` 的集合之交。 -/
def lfp (F : Set α → Set α) : Set α := fun a => ∀ s, F s ⊆ s → a ∈ s

/-- `lfp` 包含於任何前不動點：`F s ⊆ s ⇒ lfp F ⊆ s`。 -/
theorem lfp_le {F : Set α → Set α} {s : Set α} (h : F s ⊆ s) : lfp F ⊆ s :=
  fun _ ha => ha s h

/-- `F (lfp F) ⊆ lfp F`。 -/
theorem lfp_prefixed {F : Set α → Set α} (hF : Monotone F) : F (lfp F) ⊆ lfp F :=
  fun _ ha s hs => hs (hF (lfp F) s (lfp_le hs) ha)

/-- **Knaster–Tarski**：單調映射的 `lfp` 是不動點。 -/
theorem lfp_fixed {F : Set α → Set α} (hF : Monotone F) : F (lfp F) = lfp F := by
  apply Set.subset_antisymm (lfp_prefixed hF)
  exact lfp_le (hF _ _ (lfp_prefixed hF))

/-- `lfp` 是**最小**的不動點：任何不動點都包含它。 -/
theorem lfp_least {F : Set α → Set α} {s : Set α} (h : F s = s) : lfp F ⊆ s :=
  lfp_le (by rw [h]; exact Set.subset_refl s)

/-! ## Schröder–Bernstein 定理 -/

section SB

universe v

variable {β : Type v}

attribute [local instance] Classical.propDecidable

/-- 補集反序：`s ⊆ t ⇒ tᶜ ⊆ sᶜ`。 -/
theorem compl_subset_compl {s t : Set α} (h : s ⊆ t) : Set.compl t ⊆ Set.compl s :=
  fun _ ha hs => ha (h hs)

/-- Schröder–Bernstein 用的單調映射 `F(S) = (g((f S)ᶜ))ᶜ`。 -/
def sbMap (f : α → β) (g : β → α) (S : Set α) : Set α :=
  Set.compl (Set.image g (Set.compl (Set.image f S)))

theorem sbMap_mono (f : α → β) (g : β → α) : Monotone (sbMap f g) := fun _ _ h =>
  compl_subset_compl (Set.image_mono (compl_subset_compl (Set.image_mono h)))

/-- **Schröder–Bernstein 定理**：`f : α → β`、`g : β → α` 都是單射 ⇒ 存在雙射 `α → β`。
    取 `sbMap` 的最小不動點 `S`：在 `S` 上用 `f`，在 `Sᶜ = g((f S)ᶜ)` 上用 `g⁻¹`。 -/
theorem schroeder_bernstein {f : α → β} {g : β → α} (hf : Function.Injective f)
    (hg : Function.Injective g) : ∃ h : α → β, Fn.Bijective h := by
  let S := lfp (sbMap f g)
  have hS : sbMap f g S = S := lfp_fixed (sbMap_mono f g)
  -- `a ∉ S` ⇒ `a = g b`，其中 `b ∉ f(S)`
  have hout : ∀ a, ¬ a ∈ S → ∃ b, ¬ b ∈ Set.image f S ∧ g b = a := fun a ha => by
    refine by_contra fun hno => ha ?_
    rw [← hS]
    intro ⟨b, hb, hba⟩
    exact hno ⟨b, hb, hba⟩
  let ginv : α → β := fun a => if h : a ∈ S then f a else Classical.choose (hout a h)
  have hginv_out : ∀ a (h : ¬ a ∈ S), ginv a = Classical.choose (hout a h) := fun a h => by
    show (if h' : a ∈ S then f a else _) = _
    split
    · next h' => exact absurd h' h
    · rfl
  have hginv_in : ∀ a, a ∈ S → ginv a = f a := fun a h => by
    show (if h' : a ∈ S then f a else _) = _
    split
    · rfl
    · next h' => exact absurd h h'
  refine ⟨ginv, fun a a' heq => ?_, fun b => ?_⟩
  · -- 單射
    by_cases ha : a ∈ S <;> by_cases ha' : a' ∈ S
    · rw [hginv_in a ha, hginv_in a' ha'] at heq; exact hf heq
    · exfalso
      rw [hginv_in a ha, hginv_out a' ha'] at heq
      exact (Classical.choose_spec (hout a' ha')).left (heq ▸ ⟨a, ha, rfl⟩)
    · exfalso
      rw [hginv_out a ha, hginv_in a' ha'] at heq
      exact (Classical.choose_spec (hout a ha)).left (heq ▸ ⟨a', ha', rfl⟩)
    · rw [hginv_out a ha, hginv_out a' ha'] at heq
      rw [← (Classical.choose_spec (hout a ha)).right, ← (Classical.choose_spec (hout a' ha')).right,
        heq]
  · -- 滿射
    by_cases hb : b ∈ Set.image f S
    · obtain ⟨a, ha, hab⟩ := hb
      exact ⟨a, by rw [hginv_in a ha, hab]⟩
    · have hgb : ¬ g b ∈ S := by
        rw [← hS]
        intro hc
        exact hc ⟨b, hb, rfl⟩
      refine ⟨g b, ?_⟩
      rw [hginv_out (g b) hgb]
      exact hg (Classical.choose_spec (hout (g b) hgb)).right

end SB

end SetTheory

end Minilib
