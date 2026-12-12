/-
# Minilib.Zorn

集合論：**Zorn 引理**、**良序定理**與超限歸納（v1.192）。

- **Bourbaki–Witt 不動點定理**（`bourbaki_witt`）：膨脹映射 `f`（`x ≤ f x`）
  在「每條鏈都有上確界」的偏序上必有不動點。證明用塔（tower）論證：
  最小塔的每個元素都是「極端點」，故最小塔本身是鏈。
- **Zorn 引理**（`zorn`）：每條鏈都有上界 ⇒ 有極大元素。
  套用 Bourbaki–Witt 於「鏈的集合」（以包含排序，聯集為上確界）。
- **Hausdorff 極大鏈原理**（`hausdorff_maximal_chain`）與
  **Zorn 引理的加強版**（`zorn_above`：任一元素之上都有極大元素）。
- **良序定理**（`well_ordering`）：每個型別都有良序，
  由 Zorn 引理套用於「部分良序」（以尾端擴張排序）。
- **超限歸納**（`transfinite_induction`）：良基關係上的歸納原理。

## 公理清單（本層零新公理）

只用 `Logic` 層的排中律 `em` 與 Lean 標準公理
（`Classical.choice`——選擇公理正是 Zorn 引理的來源——`propext`、`Quot.sound`）。
-/

import Minilib.Set

set_option autoImplicit false

namespace Minilib

universe u

variable {α : Type u}

/-! ## 鏈、上界、上確界、極大元素 -/

/-- 鏈：兩兩可比的集合。 -/
def IsChain (le : α → α → Prop) (C : Set α) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, le x y ∨ le y x

/-- `u` 是 `C` 的上界。 -/
def IsUB (le : α → α → Prop) (C : Set α) (u : α) : Prop :=
  ∀ x ∈ C, le x u

/-- `s` 是 `C` 的上確界（最小上界）。 -/
def IsSup (le : α → α → Prop) (C : Set α) (s : α) : Prop :=
  IsUB le C s ∧ ∀ u, IsUB le C u → le s u

/-- `m` 是極大元素：沒有比它嚴格更大的元素。 -/
def IsMaximal (le : α → α → Prop) (m : α) : Prop :=
  ∀ x, le m x → x = m

/-- 空集是鏈。 -/
theorem isChain_empty (le : α → α → Prop) : IsChain le Set.empty :=
  fun _ hx => False.elim hx

/-! ## Bourbaki–Witt 不動點定理 -/

section BourbakiWitt

variable {le : α → α → Prop} {f : α → α}

/-- **Bourbaki–Witt 不動點定理**：偏序上每條鏈都有上確界時，
    膨脹映射 `f`（處處 `x ≤ f x`）必有不動點。 -/
theorem bourbaki_witt (hrefl : ∀ x, le x x)
    (htrans : ∀ {x y z : α}, le x y → le y z → le x z)
    (hanti : ∀ {x y : α}, le x y → le y x → x = y)
    (hf : ∀ x, le x (f x))
    (hsup : ∀ C : Set α, IsChain le C → ∃ s, IsSup le C s) :
    ∃ x, f x = x := by
  -- 每條鏈選一個上確界
  let supOf : (C : Set α) → IsChain le C → α :=
    fun C hC => Classical.choose (hsup C hC)
  have hsupOf : ∀ (C : Set α) (hC : IsChain le C), IsSup le C (supOf C hC) :=
    fun C hC => Classical.choose_spec (hsup C hC)
  -- 起點 `a₀` = 空鏈的上確界，是最小元素
  let a₀ : α := supOf Set.empty (isChain_empty le)
  have ha₀ : ∀ x, le a₀ x := by
    intro x
    exact (hsupOf Set.empty (isChain_empty le)).2 x (fun y hy => absurd hy (fun h => h))
  -- 塔：含 `a₀`、對 `f` 封閉、對「塔內鏈的上確界」封閉
  let Tower : Set α → Prop := fun T =>
    a₀ ∈ T ∧ (∀ x ∈ T, f x ∈ T) ∧
      ∀ C : Set α, C ⊆ T → ∀ hC : IsChain le C, supOf C hC ∈ T
  -- 最小塔 `T₀` = 所有塔的交
  let T₀ : Set α := fun x => ∀ T, Tower T → x ∈ T
  have hT₀ : Tower T₀ := by
    refine ⟨fun T hT => hT.1, fun x hx T hT => hT.2.1 x (hx T hT), ?_⟩
    intro C hCsub hC T hT
    exact hT.2.2 C (fun x hx => hCsub hx T hT) hC
  have hT₀sub : ∀ T, Tower T → T₀ ⊆ T := fun T hT x hx => hx T hT
  -- 極端點：`y < x`（`y ∈ T₀`）⇒ `f y ≤ x`
  let Extreme : α → Prop := fun x =>
    x ∈ T₀ ∧ ∀ y ∈ T₀, le y x → y ≠ x → le (f y) x
  -- 極端點與 `T₀` 中每個元素可比（關鍵引理）
  have key : ∀ x, Extreme x → ∀ y ∈ T₀, le y x ∨ le (f x) y := by
    intro x hx
    -- `{y ∈ T₀ | y ≤ x ∨ f x ≤ y}` 是塔，故等於 `T₀`
    let T' : Set α := fun y => y ∈ T₀ ∧ (le y x ∨ le (f x) y)
    have hT' : Tower T' := by
      refine ⟨⟨hT₀.1, Or.inl (ha₀ x)⟩, ?_, ?_⟩
      · rintro y ⟨hyT₀, hy⟩
        refine ⟨hT₀.2.1 y hyT₀, ?_⟩
        cases hy with
        | inl hyx =>
          cases em (y = x) with
          | inl h => subst h; exact Or.inr (hrefl _)
          | inr hne => exact Or.inl (hx.2 y hyT₀ hyx hne)
        | inr hfy => exact Or.inr (htrans hfy (hf y))
      · intro C hCsub hC
        refine ⟨hT₀.2.2 C (fun y hy => (hCsub hy).1) hC, ?_⟩
        cases em (∃ y ∈ C, le (f x) y) with
        | inl h =>
          obtain ⟨y, hyC, hfy⟩ := h
          exact Or.inr (htrans hfy ((hsupOf C hC).1 y hyC))
        | inr hnone =>
          refine Or.inl ((hsupOf C hC).2 x ?_)
          intro y hyC
          cases (hCsub hyC).2 with
          | inl hyx => exact hyx
          | inr hfy => exact absurd ⟨y, hyC, hfy⟩ hnone
    intro y hy
    exact (hT₀sub T' hT' hy).2
  -- `a₀` 是極端點
  have ha₀ext : Extreme a₀ := by
    refine ⟨hT₀.1, fun y _ hyx hne => ?_⟩
    exact absurd (hanti hyx (ha₀ y)) hne
  -- 極端點的 `f` 像仍是極端點
  have hfext : ∀ x, Extreme x → Extreme (f x) := by
    intro x hx
    refine ⟨hT₀.2.1 x hx.1, fun y hyT₀ hyfx hne => ?_⟩
    cases key x hx y hyT₀ with
    | inl hyx =>
      cases em (y = x) with
      | inl h => subst h; exact hrefl _
      | inr hne' => exact htrans (hx.2 y hyT₀ hyx hne') (hf x)
    | inr hfy => exact absurd (hanti hyfx hfy) hne
  -- 極端點鏈的上確界仍是極端點
  have hsupext : ∀ (C : Set α), C ⊆ T₀ → ∀ hC : IsChain le C,
      (∀ x ∈ C, Extreme x) → Extreme (supOf C hC) := by
    intro C hCsub hC hCext
    refine ⟨hT₀.2.2 C hCsub hC, fun y hyT₀ hys hne => ?_⟩
    -- 存在 `c ∈ C` 使 `y < c`（否則 `sup C ≤ y`，與 `y < sup C` 矛盾）
    have hex : ∃ c ∈ C, le y c ∧ y ≠ c := by
      refine by_contra fun hnone => ?_
      have hle : ∀ c ∈ C, le c y := by
        intro c hc
        cases key c (hCext c hc) y hyT₀ with
        | inl hyc =>
          cases em (y = c) with
          | inl h => subst h; exact hrefl _
          | inr hne' => exact absurd ⟨c, hc, hyc, hne'⟩ hnone
        | inr hfc => exact htrans (hf c) hfc
      exact hne (hanti hys ((hsupOf C hC).2 y hle))
    obtain ⟨c, hc, hyc, hne'⟩ := hex
    exact htrans ((hCext c hc).2 y hyT₀ hyc hne') ((hsupOf C hC).1 c hc)
  -- 極端點集合是塔，故 `T₀` 中每個元素都是極端點
  have hall : ∀ x ∈ T₀, Extreme x := by
    let E : Set α := fun x => Extreme x
    have hE : Tower E := ⟨ha₀ext, fun x hx => hfext x hx,
      fun C hCsub hC => hsupext C (fun x hx => (hCsub hx).1) hC hCsub⟩
    intro x hx
    exact hT₀sub E hE hx
  -- `T₀` 是鏈：`x, y ∈ T₀` 時 `y ≤ x` 或 `f x ≤ y`（故 `x ≤ y`）
  have hchain : IsChain le T₀ := by
    intro x hx y hy
    cases key x (hall x hx) y hy with
    | inl hyx => exact Or.inr hyx
    | inr hfy => exact Or.inl (htrans (hf x) hfy)
  -- `s = sup T₀ ∈ T₀`，且 `f s ≤ s ≤ f s`，故 `f s = s`
  let s : α := supOf T₀ hchain
  have hsT₀ : s ∈ T₀ := hT₀.2.2 T₀ (fun x hx => hx) hchain
  exact ⟨s, hanti ((hsupOf T₀ hchain).1 (f s) (hT₀.2.1 s hsT₀)) (hf s)⟩

end BourbakiWitt

/-! ## 鏈的集合：聯集是上確界 -/

section Chains

variable {le : α → α → Prop}

/-- `α` 的所有鏈（子型別）。 -/
abbrev ChainSet (le : α → α → Prop) : Type u := {C : Set α // IsChain le C}

/-- 鏈之間的序：包含。 -/
def chainLe (le : α → α → Prop) : ChainSet le → ChainSet le → Prop :=
  fun C D => C.1 ⊆ D.1

/-- 鏈的族的聯集仍是鏈，且是該族在包含序下的上確界。 -/
theorem chainUnion_isSup (𝒞 : Set (ChainSet le)) (h𝒞 : IsChain (chainLe le) 𝒞) :
    ∃ U : ChainSet le, IsSup (chainLe le) 𝒞 U := by
  let U : Set α := fun x => ∃ C ∈ 𝒞, x ∈ C.1
  have hU : IsChain le U := by
    rintro x ⟨C, hC, hxC⟩ y ⟨D, hD, hyD⟩
    cases h𝒞 C hC D hD with
    | inl hCD => exact D.2 x (hCD hxC) y hyD
    | inr hDC => exact C.2 x hxC y (hDC hyD)
  refine ⟨⟨U, hU⟩, fun C hC x hx => ⟨C, hC, hx⟩, ?_⟩
  intro V hV x hx
  obtain ⟨C, hC, hxC⟩ := hx
  exact hV C hC hxC

end Chains

/-! ## Zorn 引理 -/

section Zorn

variable {le : α → α → Prop}

/-- **Zorn 引理**：偏序中每條鏈都有上界，則存在極大元素。 -/
theorem zorn (hrefl : ∀ x, le x x)
    (htrans : ∀ {x y z : α}, le x y → le y z → le x z)
    (hanti : ∀ {x y : α}, le x y → le y x → x = y)
    (hub : ∀ C : Set α, IsChain le C → ∃ u, IsUB le C u) :
    ∃ m, IsMaximal le m := by
  -- 每條鏈選一個上界；每個非極大元素選一個嚴格更大的元素
  let ubOf : (C : Set α) → IsChain le C → α :=
    fun C hC => Classical.choose (hub C hC)
  have hubOf : ∀ (C : Set α) (hC : IsChain le C), IsUB le C (ubOf C hC) :=
    fun C hC => Classical.choose_spec (hub C hC)
  have hex : ∀ x : α, ∃ y, le x y ∧ (y = x → IsMaximal le x) := by
    intro x
    cases em (IsMaximal le x) with
    | inl hmax => exact ⟨x, hrefl x, fun _ => hmax⟩
    | inr hmax =>
      have hgt : ∃ z, le x z ∧ z ≠ x := by
        refine by_contra fun hnone => hmax fun z hz => ?_
        exact by_contra fun hne => hnone ⟨z, hz, hne⟩
      obtain ⟨z, hz, hne⟩ := hgt
      exact ⟨z, hz, fun h => absurd h hne⟩
  let f₀ : α → α := fun x => Classical.choose (hex x)
  have hf₀ : ∀ x, le x (f₀ x) ∧ (f₀ x = x → IsMaximal le x) :=
    fun x => Classical.choose_spec (hex x)
  -- 在鏈的集合上定義膨脹映射 `C ↦ C ∪ {f₀ (ub C)}`
  let F : ChainSet le → ChainSet le := fun C =>
    ⟨fun x => x ∈ C.1 ∨ x = f₀ (ubOf C.1 C.2), by
      rintro x (hx | rfl) y (hy | rfl)
      · exact C.2 x hx y hy
      · exact Or.inl (htrans (hubOf C.1 C.2 x hx) (hf₀ _).1)
      · exact Or.inr (htrans (hubOf C.1 C.2 y hy) (hf₀ _).1)
      · exact Or.inl (hrefl _)⟩
  have hF : ∀ C : ChainSet le, chainLe le C (F C) :=
    fun C x hx => Or.inl hx
  -- Bourbaki–Witt：`F` 有不動點 `C`，則 `ub C` 是極大元素
  obtain ⟨C, hC⟩ := bourbaki_witt
    (le := chainLe le) (f := F)
    (fun C x hx => hx)
    (fun h₁ h₂ x hx => h₂ (h₁ hx))
    (fun {C D} h₁ h₂ => Subtype.ext (Set.subset_antisymm h₁ h₂))
    hF
    (fun 𝒞 h𝒞 => chainUnion_isSup 𝒞 h𝒞)
  have hmem : f₀ (ubOf C.1 C.2) ∈ C.1 := by
    have h : f₀ (ubOf C.1 C.2) ∈ (F C).1 := Or.inr rfl
    rw [hC] at h
    exact h
  have heq : f₀ (ubOf C.1 C.2) = ubOf C.1 C.2 :=
    hanti (hubOf C.1 C.2 _ hmem) (hf₀ _).1
  exact ⟨ubOf C.1 C.2, (hf₀ _).2 heq⟩

/-- **Hausdorff 極大鏈原理**：每個偏序都有極大鏈（不需任何上界假設）。 -/
theorem hausdorff_maximal_chain :
    ∃ C : Set α, IsChain le C ∧
      ∀ D : Set α, IsChain le D → C ⊆ D → D ⊆ C := by
  obtain ⟨⟨C, hC⟩, hmax⟩ := zorn
    (le := chainLe le)
    (fun C x hx => hx)
    (fun h₁ h₂ x hx => h₂ (h₁ hx))
    (fun {C D} h₁ h₂ => Subtype.ext (Set.subset_antisymm h₁ h₂))
    (fun 𝒞 h𝒞 => by
      obtain ⟨U, hU, -⟩ := chainUnion_isSup 𝒞 h𝒞
      exact ⟨U, hU⟩)
  refine ⟨C, hC, fun D hD hCD => ?_⟩
  have h := hmax ⟨D, hD⟩ hCD
  have hDC : D = C := congrArg Subtype.val h
  intro x hx
  rw [hDC] at hx
  exact hx

/-- **Zorn 引理（加強版）**：每條鏈都有上界時，
    任一元素 `a` 之上都有極大元素。 -/
theorem zorn_above (hrefl : ∀ x, le x x)
    (htrans : ∀ {x y z : α}, le x y → le y z → le x z)
    (hanti : ∀ {x y : α}, le x y → le y x → x = y)
    (hub : ∀ C : Set α, IsChain le C → ∃ u, IsUB le C u) (a : α) :
    ∃ m, le a m ∧ IsMaximal le m := by
  -- 套用 Zorn 引理於子偏序 `{x // a ≤ x}`
  obtain ⟨⟨m, ham⟩, hmax⟩ := zorn
    (le := fun x y : {x : α // le a x} => le x.1 y.1)
    (fun x => hrefl x.1)
    (fun h₁ h₂ => htrans h₁ h₂)
    (fun {x y} h₁ h₂ => Subtype.ext (hanti h₁ h₂))
    (by
      intro 𝒞 h𝒞
      cases em (∃ y, y ∈ 𝒞) with
      | inr hempty =>
        exact ⟨⟨a, hrefl a⟩, fun y hy => absurd ⟨y, hy⟩ hempty⟩
      | inl h =>
        obtain ⟨y₀, hy₀⟩ := h
        -- 𝒞 在 `α` 中的像是一條鏈，取其上界
        let C : Set α := fun x => ∃ y ∈ 𝒞, y.1 = x
        have hC : IsChain le C := by
          rintro x ⟨y, hy, rfl⟩ z ⟨w, hw, rfl⟩
          exact h𝒞 y hy w hw
        obtain ⟨u, hu⟩ := hub C hC
        exact ⟨⟨u, htrans y₀.2 (hu y₀.1 ⟨y₀, hy₀, rfl⟩)⟩,
          fun y hy => hu y.1 ⟨y, hy, rfl⟩⟩)
  refine ⟨m, ham, fun z hz => ?_⟩
  have h := hmax ⟨z, htrans ham hz⟩ hz
  exact congrArg Subtype.val h

end Zorn

/-! ## 良序定理 -/

/-- 良序：全序，且每個非空子集都有最小元素。 -/
def IsWellOrder (r : α → α → Prop) : Prop :=
  (∀ x, ¬ r x x) ∧
  (∀ {x y z : α}, r x y → r y z → r x z) ∧
  (∀ x y : α, x ≠ y → r x y ∨ r y x) ∧
  (∀ t : Set α, (∃ x, x ∈ t) → ∃ m ∈ t, ∀ x ∈ t, x ≠ m → r m x)

/-- 部分良序：某個子集上的良序（關係只在該子集內成立）。 -/
structure PartialWO (α : Type u) where
  /-- 承載集合。 -/
  carrier : Set α
  /-- 關係。 -/
  rel : α → α → Prop
  /-- 關係只在承載集合內成立。 -/
  rel_mem : ∀ {x y : α}, rel x y → x ∈ carrier ∧ y ∈ carrier
  /-- 反自反。 -/
  irrefl : ∀ x, ¬ rel x x
  /-- 傳遞。 -/
  trans : ∀ {x y z : α}, rel x y → rel y z → rel x z
  /-- 承載集合上全序。 -/
  total : ∀ x ∈ carrier, ∀ y ∈ carrier, x ≠ y → rel x y ∨ rel y x
  /-- 每個非空子集有最小元素。 -/
  min : ∀ t : Set α, t ⊆ carrier → (∃ x, x ∈ t) →
    ∃ m ∈ t, ∀ x ∈ t, x ≠ m → rel m x

/-- 部分良序之間的序：尾端擴張（舊集合是新集合的初始段，關係不變）。 -/
def PartialWO.le (p q : PartialWO α) : Prop :=
  p.carrier ⊆ q.carrier ∧
  (∀ x ∈ p.carrier, ∀ y ∈ p.carrier, p.rel x y ↔ q.rel x y) ∧
  ∀ x ∈ p.carrier, ∀ y ∈ q.carrier, y ∉ p.carrier → q.rel x y

section WellOrdering

variable {α : Type u}

/-- 部分良序的鏈有上界：承載集合取聯集，關係取聯集。 -/
theorem partialWO_chain_ub (𝒞 : Set (PartialWO α))
    (h𝒞 : IsChain PartialWO.le 𝒞) :
    ∃ u, IsUB PartialWO.le 𝒞 u := by
  let S : Set α := fun x => ∃ p ∈ 𝒞, x ∈ p.carrier
  let R : α → α → Prop := fun x y => ∃ p ∈ 𝒞, p.rel x y
  -- 兩個成員可比時，關係在較小者上一致
  have hagree : ∀ p ∈ 𝒞, ∀ q ∈ 𝒞, ∀ {x y : α},
      x ∈ p.carrier → y ∈ p.carrier → q.rel x y → p.rel x y := by
    intro p hp q hq x y hx hy hxy
    cases h𝒞 p hp q hq with
    | inl hpq => exact ((hpq.2.1 x hx y hy).2 hxy)
    | inr hqp =>
      have ⟨hxq, hyq⟩ := q.rel_mem hxy
      exact ((hqp.2.1 x hxq y hyq).1 hxy)
  have hRmem : ∀ {x y : α}, R x y → x ∈ S ∧ y ∈ S := by
    rintro x y ⟨p, hp, hxy⟩
    have ⟨hx, hy⟩ := p.rel_mem hxy
    exact ⟨⟨p, hp, hx⟩, ⟨p, hp, hy⟩⟩
  let u : PartialWO α := {
    carrier := S
    rel := R
    rel_mem := hRmem
    irrefl := fun x ⟨p, _hp, hxx⟩ => p.irrefl x hxx
    trans := by
      rintro x y z ⟨p, hp, hxy⟩ ⟨q, hq, hyz⟩
      have ⟨hx, hy⟩ := p.rel_mem hxy
      have ⟨hy', hz⟩ := q.rel_mem hyz
      cases h𝒞 p hp q hq with
      | inl hpq =>
        exact ⟨q, hq, q.trans ((hpq.2.1 x hx y hy).1 hxy) hyz⟩
      | inr hqp =>
        exact ⟨p, hp, p.trans hxy ((hqp.2.1 y hy' z hz).1 hyz)⟩
    total := by
      rintro x ⟨p, hp, hx⟩ y ⟨q, hq, hy⟩ hne
      cases h𝒞 p hp q hq with
      | inl hpq =>
        cases q.total x (hpq.1 hx) y hy hne with
        | inl h => exact Or.inl ⟨q, hq, h⟩
        | inr h => exact Or.inr ⟨q, hq, h⟩
      | inr hqp =>
        cases p.total x hx y (hqp.1 hy) hne with
        | inl h => exact Or.inl ⟨p, hp, h⟩
        | inr h => exact Or.inr ⟨p, hp, h⟩
    min := by
      intro t ht ⟨x₀, hx₀⟩
      obtain ⟨p₀, hp₀, hx₀p⟩ := ht hx₀
      -- 先在 `t ∩ p₀.carrier` 中取最小元素，再證明它在整個 `t` 中最小
      obtain ⟨m, ⟨hmt, hmp⟩, hmmin⟩ := p₀.min
        (fun x => x ∈ t ∧ x ∈ p₀.carrier)
        (fun x hx => hx.2) ⟨x₀, hx₀, hx₀p⟩
      refine ⟨m, hmt, fun y hy hne => ?_⟩
      obtain ⟨q, hq, hyq⟩ := ht hy
      cases h𝒞 p₀ hp₀ q hq with
      | inr hqp =>
        exact ⟨p₀, hp₀, hmmin y ⟨hy, hqp.1 hyq⟩ hne⟩
      | inl hpq =>
        cases em (y ∈ p₀.carrier) with
        | inl hyp => exact ⟨p₀, hp₀, hmmin y ⟨hy, hyp⟩ hne⟩
        | inr hyp => exact ⟨q, hq, hpq.2.2 m hmp y hyq hyp⟩
  }
  refine ⟨u, fun p hp => ⟨fun x hx => ⟨p, hp, hx⟩, ?_, ?_⟩⟩
  · intro x hx y hy
    constructor
    · intro hxy; exact ⟨p, hp, hxy⟩
    · rintro ⟨q, hq, hxy⟩; exact hagree p hp q hq hx hy hxy
  · intro x hx y hy hyp
    obtain ⟨q, hq, hyq⟩ := hy
    cases h𝒞 p hp q hq with
    | inl hpq => exact ⟨q, hq, hpq.2.2 x hx y hyq hyp⟩
    | inr hqp => exact (hyp (hqp.1 hyq)).elim

/-- **良序定理**：每個型別都有一個良序。 -/
theorem well_ordering (α : Type u) : ∃ r : α → α → Prop, IsWellOrder r := by
  obtain ⟨p, hpmax⟩ := zorn
    (le := PartialWO.le (α := α))
    (fun p => ⟨fun x hx => hx, fun x _ y _ => Iff.rfl,
      fun x _ y hy hyp => (hyp hy).elim⟩)
    (by
      rintro p q r ⟨hpq, hagree₁, hinit₁⟩ ⟨hqr, hagree₂, hinit₂⟩
      refine ⟨fun x hx => hqr (hpq hx), fun x hx y hy =>
        (hagree₁ x hx y hy).trans (hagree₂ x (hpq hx) y (hpq hy)), ?_⟩
      intro x hx y hy hyp
      cases em (y ∈ q.carrier) with
      | inl hyq =>
        exact (hagree₂ x (hpq hx) y hyq).1 (hinit₁ x hx y hyq hyp)
      | inr hyq => exact hinit₂ x (hpq hx) y hy hyq)
    (by
      intro p q hpq hqp
      have hcarrier : p.carrier = q.carrier :=
        Set.subset_antisymm hpq.1 hqp.1
      have hrel : p.rel = q.rel := by
        funext x y
        apply propext
        constructor
        · intro hxy
          have ⟨hx, hy⟩ := p.rel_mem hxy
          exact (hpq.2.1 x hx y hy).1 hxy
        · intro hxy
          have ⟨hx, hy⟩ := q.rel_mem hxy
          exact (hqp.2.1 x hx y hy).1 hxy
      cases p; cases q
      simp only [PartialWO.mk.injEq]
      exact ⟨hcarrier, hrel⟩)
    (fun 𝒞 h𝒞 => partialWO_chain_ub 𝒞 h𝒞)
  -- 極大部分良序的承載集合必為全集，否則可再在尾端加一個元素
  have hfull : p.carrier = Set.univ := by
    refine by_contra fun hne => ?_
    have hex : ∃ a, a ∉ p.carrier := by
      refine by_contra fun hnone => hne (Set.subset_antisymm
        (fun x _ => trivial) (fun x _ => by_contra fun hx => hnone ⟨x, hx⟩))
    obtain ⟨a, ha⟩ := hex
    let q : PartialWO α := {
      carrier := fun x => x ∈ p.carrier ∨ x = a
      rel := fun x y => p.rel x y ∨ (x ∈ p.carrier ∧ y = a)
      rel_mem := by
        rintro x y (hxy | ⟨hx, rfl⟩)
        · have ⟨hx, hy⟩ := p.rel_mem hxy
          exact ⟨Or.inl hx, Or.inl hy⟩
        · exact ⟨Or.inl hx, Or.inr rfl⟩
      irrefl := by
        rintro x (hxx | ⟨hx, rfl⟩)
        · exact p.irrefl x hxx
        · exact ha hx
      trans := by
        rintro x y z (hxy | ⟨hx, rfl⟩) (hyz | ⟨hy, rfl⟩)
        · exact Or.inl (p.trans hxy hyz)
        · exact Or.inr ⟨(p.rel_mem hxy).1, rfl⟩
        · exact absurd (p.rel_mem hyz).1 ha
        · exact absurd hy ha
      total := by
        rintro x (hx | rfl) y (hy | rfl) hne
        · cases p.total x hx y hy hne with
          | inl h => exact Or.inl (Or.inl h)
          | inr h => exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr ⟨hx, rfl⟩)
        · exact Or.inr (Or.inr ⟨hy, rfl⟩)
        · exact absurd rfl hne
      min := by
        intro t ht ⟨x₀, hx₀⟩
        cases em (∃ x, x ∈ t ∧ x ∈ p.carrier) with
        | inl hne' =>
          obtain ⟨m, ⟨hmt, hmp⟩, hmmin⟩ := p.min
            (fun x => x ∈ t ∧ x ∈ p.carrier) (fun x hx => hx.2) hne'
          refine ⟨m, hmt, fun y hy hne => ?_⟩
          cases ht hy with
          | inl hyp => exact Or.inl (hmmin y ⟨hy, hyp⟩ hne)
          | inr rfl => exact Or.inr ⟨hmp, rfl⟩
        | inr hnone =>
          have hx₀a : x₀ = a := by
            cases ht hx₀ with
            | inl hx => exact absurd ⟨x₀, hx₀, hx⟩ hnone
            | inr h => exact h
          refine ⟨a, hx₀a ▸ hx₀, fun y hy hne => ?_⟩
          cases ht hy with
          | inl hyp => exact absurd ⟨y, hy, hyp⟩ hnone
          | inr h => exact absurd h hne
    }
    have hle : PartialWO.le p q := by
      refine ⟨fun x hx => Or.inl hx, fun x hx y hy => ⟨Or.inl, ?_⟩, ?_⟩
      · rintro (hxy | ⟨-, rfl⟩)
        · exact hxy
        · exact absurd hy ha
      · intro x hx y hy hyp
        cases hy with
        | inl hy => exact absurd hy hyp
        | inr rfl => exact Or.inr ⟨hx, rfl⟩
    have hback := hpmax q hle
    have ha' : a ∈ p.carrier := by
      rw [← hback]
      exact Or.inr rfl
    exact ha ha'
  refine ⟨p.rel, p.irrefl, p.trans, fun x y hne => ?_, fun t ht => ?_⟩
  · exact p.total x (hfull ▸ trivial) y (hfull ▸ trivial) hne
  · exact p.min t (fun x _ => hfull ▸ trivial) ht

end WellOrdering

/-! ## 超限歸納 -/

/-- **超限歸納**：良基關係 `r` 上的歸納原理——
    若每個 `x` 的性質可由所有 `y < x` 的性質推出，則性質處處成立。 -/
theorem transfinite_induction {r : α → α → Prop} (hwf : ∀ x, Acc r x)
    {P : α → Prop} (h : ∀ x, (∀ y, r y x → P y) → P x) : ∀ x, P x :=
  fun x => Acc.rec (motive := fun x _ => P x) (fun x _ ih => h x ih) (hwf x)

/-- 良序的最小元素原理：良序下每個非空集合有最小元素
    （`IsWellOrder` 的第四分量，單獨列出方便引用）。 -/
theorem IsWellOrder.minimal {r : α → α → Prop} (hr : IsWellOrder r)
    (t : Set α) (ht : ∃ x, x ∈ t) :
    ∃ m ∈ t, ∀ x ∈ t, x ≠ m → r m x :=
  hr.2.2.2 t ht

#print axioms bourbaki_witt
#print axioms zorn
#print axioms hausdorff_maximal_chain
#print axioms zorn_above
#print axioms well_ordering
#print axioms transfinite_induction

end Minilib
