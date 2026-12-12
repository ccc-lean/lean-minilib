/-
# Minilib.QuotGroup

**群論：正規子群、商群、第一同構定理**。**本層零公理**，依賴 `GroupHom`。

- `IsNormal N`：子群且對共軛封閉（`g n g⁻¹ ∈ N`）。
- **商群** `QG N hN`（即 `G/N`）：陪集等價關係 `a ~ b ⇔ a⁻¹b ∈ N`（Lean 的
  `Quotient`），乘法與反元素由正規性保證良定義，構成群。
- 投影 `proj : G → G/N` 是同態且滿射，`ker proj = N`（`ker_proj`）；
  **核是正規子群**（`ker_normal`）。
- **第一同構定理**（`first_iso`）：`induced hf ([a]) = f a` 是
  `G/ker f → H` 的良定義**單射**同態，其像恰為 `range f`；
  亦即 `G/ker f` 與 `range f` 同構。
-/

import Minilib.GroupHom

set_option autoImplicit false

namespace Minilib

namespace GroupHom

open Group Monoid

variable {G H : Type} [Group G] [Group H]

/-! ## 正規子群與陪集等價關係 -/

/-- 反元素的乘法公式：`(ab)⁻¹ = b⁻¹a⁻¹`。 -/
theorem inv_mul_rev (a b : G) : inv (a * b) = inv b * inv a := by
  refine inv_unique (mul_left_inv (a * b)) ?_
  rw [mul_assoc, ← mul_assoc b, mul_right_inv, one_mul, mul_right_inv]

/-- **正規子群**：子群，且對共軛封閉（`n ∈ N ⇒ g n g⁻¹ ∈ N`）。 -/
def IsNormal (N : Set G) : Prop :=
  IsSubgroup N ∧ ∀ g n, n ∈ N → g * n * inv g ∈ N

/-- 陪集等價關係 `a ~ b ⇔ a⁻¹b ∈ N`（左陪集相同）。正規性在此只用到
子群性質；乘法的良定義才需要共軛封閉。 -/
def cosetRel (N : Set G) (hN : IsNormal N) : Setoid G where
  r a b := inv a * b ∈ N
  iseqv := ⟨fun a => by show inv a * a ∈ N; rw [mul_left_inv]; exact hN.1.1,
    fun {a b} h => by
      show inv b * a ∈ N
      have h' := hN.1.2.2 _ h
      rwa [inv_mul_rev, inv_inv] at h',
    fun {a b c} h1 h2 => by
      show inv a * c ∈ N
      have h' := hN.1.2.1 _ _ h1 h2
      rwa [mul_assoc, ← mul_assoc b, mul_right_inv, one_mul] at h'⟩

/-- **商群** `G/N`：陪集的集合（`Quotient`），群結構見 `qgGroup`。 -/
def QG (N : Set G) (hN : IsNormal N) : Type := Quotient (cosetRel N hN)

variable {N : Set G}

/-- 乘法良定義：`a ~ a'`、`b ~ b'` ⇒ `ab ~ a'b'`。
關鍵一步是共軛封閉：`b⁻¹(a⁻¹a')b ∈ N`。 -/
theorem mul_wd (hN : IsNormal N) {a a' b b' : G}
    (ha : inv a * a' ∈ N) (hb : inv b * b' ∈ N) :
    inv (a * b) * (a' * b') ∈ N := by
  have c := hN.2 (inv b) _ ha
  rw [inv_inv] at c
  have h' := hN.1.2.1 _ _ c hb
  rw [inv_mul_rev, ← mul_assoc (inv b * inv a) a' b']
  rwa [mul_assoc, mul_assoc, ← mul_assoc b, mul_right_inv, one_mul,
    ← mul_assoc, ← mul_assoc] at h'

/-- 反元素良定義：`a ~ a'` ⇒ `a⁻¹ ~ a'⁻¹`（同樣用到共軛封閉）。 -/
theorem inv_wd (hN : IsNormal N) {a a' : G} (ha : inv a * a' ∈ N) :
    inv (inv a) * inv a' ∈ N := by
  rw [inv_inv]
  have h1 := hN.1.2.2 _ ha
  rw [inv_mul_rev, inv_inv] at h1
  have h' := hN.2 a _ h1
  have heq : a * (inv a' * a) * inv a = a * inv a' := by
    rw [← mul_assoc a (inv a') a, mul_assoc (a * inv a') a (inv a),
      mul_right_inv a, mul_one]
  rwa [heq] at h'

/-- **商群的群結構**：陪集乘法 `[a][b] = [ab]`、單位元 `[1]`、
反元素 `[a]⁻¹ = [a⁻¹]`；良定義由 `mul_wd`、`inv_wd` 保證。 -/
noncomputable instance qgGroup (hN : IsNormal N) : Group (QG N hN) where
  mul := Quotient.lift₂ (fun a b => Quotient.mk (cosetRel N hN) (a * b))
    (fun _a _b _a' _b' ha hb => Quotient.sound (mul_wd hN ha hb))
  one := Quotient.mk (cosetRel N hN) one
  inv := Quotient.lift (fun a => Quotient.mk (cosetRel N hN) (inv a))
    (fun _a _a' ha => Quotient.sound (inv_wd hN ha))
  mul_assoc := by
    intro x y z
    induction x using Quotient.ind
    induction y using Quotient.ind
    induction z using Quotient.ind
    exact congrArg (Quotient.mk _) (mul_assoc _ _ _)
  one_mul := by
    intro x
    induction x using Quotient.ind
    exact congrArg (Quotient.mk _) (one_mul _)
  mul_one := by
    intro x
    induction x using Quotient.ind
    exact congrArg (Quotient.mk _) (mul_one _)
  mul_left_inv := by
    intro x
    induction x using Quotient.ind
    exact congrArg (Quotient.mk _) (mul_left_inv _)

/-! ## 投影 `G → G/N` -/

/-- 投影 `π : G → G/N`，`π a = [a]`。 -/
def proj (hN : IsNormal N) (a : G) : QG N hN := Quotient.mk (cosetRel N hN) a

/-- **投影是同態**：`π(ab) = π(a)π(b)`。 -/
theorem proj_hom (hN : IsNormal N) : IsHom (proj hN) := fun _a _b => rfl

/-- **投影是滿射**：每個陪集都有代表元。 -/
theorem proj_surjective (hN : IsNormal N) : Function.Surjective (proj hN) :=
  fun x => Quotient.inductionOn x (fun a => ⟨a, rfl⟩)

/-- 兩元素投影相同 ⇔ `a⁻¹b ∈ N`（陪集等價關係的刻劃）。 -/
theorem proj_eq_iff (hN : IsNormal N) (a b : G) :
    proj hN a = proj hN b ↔ inv a * b ∈ N :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- **`ker π = N`**：`π a = 1 ⇔ a ∈ N`。 -/
theorem ker_proj (hN : IsNormal N) (a : G) : proj hN a = one ↔ a ∈ N := by
  have h1 : (one : QG N hN) = proj hN one := rfl
  rw [h1, proj_eq_iff, mul_one]
  constructor
  · intro h
    have h' := hN.1.2.2 _ h
    rwa [inv_inv] at h'
  · intro h
    exact hN.1.2.2 _ h

/-! ## 核的正規性與第一同構定理 -/

/-- **核是正規子群**：`f n = 1 ⇒ f(g n g⁻¹) = 1`。 -/
theorem ker_normal {f : G → H} (hf : IsHom f) : IsNormal (ker f) :=
  ⟨ker_isSubgroup hf, fun g n hn => by
    show f (g * n * inv g) = one
    have hn' : f n = one := hn
    rw [hf, hf, hn', mul_one, hom_inv hf, mul_right_inv]⟩

/-- 誘導映射 `G/ker f → H`，`[a] ↦ f a`；良定義是因為
`a⁻¹b ∈ ker f ⇒ f a = f b`。 -/
noncomputable def induced {f : G → H} (hf : IsHom f) :
    QG (ker f) (ker_normal hf) → H :=
  Quotient.lift f (fun a b h => by
    have h' : f (inv a * b) = one := h
    rw [hf, hom_inv hf] at h'
    have h'' := congrArg (fun t => f a * t) h'
    rw [← mul_assoc, mul_right_inv, one_mul, mul_one] at h''
    exact h''.symm)

/-- 誘導映射與投影的合成是原同態：`induced hf (π a) = f a`。 -/
theorem induced_proj {f : G → H} (hf : IsHom f) (a : G) :
    induced hf (proj (ker_normal hf) a) = f a := rfl

/-- **第一同構定理**：誘導映射 `G/ker f → H` 是單射同態，
其像恰為 `range f`（即 `G/ker f ≅ range f`）。 -/
theorem first_iso {f : G → H} (hf : IsHom f) :
    IsHom (induced hf) ∧
    Function.Injective (induced hf) ∧
    ∀ b, (∃ x, induced hf x = b) ↔ b ∈ range f := by
  refine ⟨fun x y => ?_, fun x y h => ?_, fun b => ?_⟩
  · induction x using Quotient.ind
    induction y using Quotient.ind
    exact hf _ _
  · induction x using Quotient.ind
    induction y using Quotient.ind
    rename_i a b
    apply Quotient.sound
    show f (inv a * b) = one
    have h' : f a = f b := h
    rw [hf, hom_inv hf, h', mul_left_inv]
  · constructor
    · rintro ⟨x, hx⟩
      induction x using Quotient.ind
      rename_i a
      exact ⟨a, hx⟩
    · rintro ⟨a, ha⟩
      exact ⟨proj (ker_normal hf) a, ha⟩

end GroupHom

end Minilib
