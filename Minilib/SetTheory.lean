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

end SetTheory

end Minilib
