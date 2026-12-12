/-
# Minilib.QuotRing

**商環、環的第一同構定理、中國剩餘定理（環版）**。**本層零公理**，
依賴 `RingHom` 與 `NumberTheory`（整數版 CRT 用 Bézout），仿 `QuotGroup`。

- 理想 `I` 的陪集等價關係 `a ~ b ⇔ a − b ∈ I`；**商環** `QR I hI`（即 `A/I`）
  的加法、乘法、負元由理想性質保證良定義。
- 本庫的 `Ring` 要求 `0 ≠ 1`（排除平凡環），所以 `QR I hI` 的 `CommRing`
  實例需要真理想假設 `Fact (1 ∉ I)`；運算本身與投影的同態等式
  （`proj_add`、`proj_mul`、`proj_one`）不需要這個假設。
- 投影 `proj : A → A/I` 是環同態且滿射，`ker proj = I`（`ker_proj`）。
- **第一同構定理**（`first_iso`）：`induced hf ([a]) = f a` 是
  `A/ker f → B` 的良定義**單射**環同態，其像恰為 `range f`。
- **中國剩餘定理（環版）**（`crt_ring`）：`I`、`J` 互素（`Comaximal`，
  即 `∃ e ∈ I, f ∈ J, e + f = 1`）⇒ 對角映射
  `A/(I ∩ J) → A/I × A/J` 是雙射環同態。
  整數特例 `crt_int`：`gcd(m, n) = 1` ⇒
  `ℤ/((m) ∩ (n)) ≅ ℤ/(m) × ℤ/(n)`（與 `NumberTheory.crt` 的存在形式互補）。
-/

import Minilib.RingHom
import Minilib.NumberTheory

set_option autoImplicit false

namespace Minilib

namespace RingHom

open Ring CommRing

variable {A B : Type} [CommRing A] [Ring B]

/-- 理想對減法封閉。 -/
theorem ideal_sub {I : Set A} (hI : IsIdeal I) {a b : A} (ha : a ∈ I) (hb : b ∈ I) :
    a - b ∈ I := by
  have h := hI.right.left a (-b) ha (ideal_neg hI hb)
  rwa [sub_eq_add_neg]

/-- 真理想假設（`1 ∉ I`），做成類別以便商環的 `CommRing` 實例自動找到。 -/
class IsProper (I : Set A) : Prop where
  one_not_mem : (1 : A) ∉ I

/-! ## 陪集等價關係與商環 -/

/-- 陪集等價關係 `a ~ b ⇔ a − b ∈ I`。 -/
def cosetRel (I : Set A) (hI : IsIdeal I) : Setoid A where
  r a b := a - b ∈ I
  iseqv := ⟨fun a => by show a - a ∈ I; rw [sub_self]; exact hI.left,
    fun {a b} h => by
      show b - a ∈ I
      have h' := ideal_neg hI h
      rw [neg_sub] at h'
      rw [sub_eq_add_neg, add_comm]
      exact h',
    fun {a b c} h1 h2 => by
      show a - c ∈ I
      have h' := hI.right.left _ _ h1 h2
      rwa [sub_add_sub_cancel] at h'⟩

/-- **商環** `A/I`：陪集的集合（`Quotient`），環結構見 `qrCommRing`。 -/
def QR (I : Set A) (hI : IsIdeal I) : Type := Quotient (cosetRel I hI)

variable {I J : Set A}

/-- 加法良定義：`a ~ a'`、`b ~ b'` ⇒ `a + b ~ a' + b'`。 -/
theorem add_wd (hI : IsIdeal I) {a a' b b' : A}
    (ha : a - a' ∈ I) (hb : b - b' ∈ I) : (a + b) - (a' + b') ∈ I := by
  have h := hI.right.left _ _ ha hb
  have heq : (a - a') + (b - b') = (a + b) - (a' + b') := by ring_ac
  rwa [heq] at h

/-- 乘法良定義：`a ~ a'`、`b ~ b'` ⇒ `ab ~ a'b'`
（`ab − a'b' = a(b − b') + (a − a')b'`，兩項都被理想吸收）。 -/
theorem mul_wd (hI : IsIdeal I) {a a' b b' : A}
    (ha : a - a' ∈ I) (hb : b - b' ∈ I) : a * b - a' * b' ∈ I := by
  have h := hI.right.left _ _
    (hI.right.right a _ hb) (hI.right.right b' _ ha)
  rw [mul_comm b' (a - a')] at h
  have heq : a * (b - b') + (a - a') * b' = a * b - a' * b' := by
    ring_ac_cancel (a * b')
  rwa [heq] at h

/-- 負元良定義：`a ~ a'` ⇒ `−a ~ −a'`。 -/
theorem neg_wd (hI : IsIdeal I) {a a' : A} (ha : a - a' ∈ I) : -a - -a' ∈ I := by
  have h' := ideal_neg hI ha
  rw [neg_sub] at h'
  rw [sub_eq_add_neg, neg_neg]
  exact h'

instance qrAdd (hI : IsIdeal I) : Add (QR I hI) :=
  ⟨Quotient.lift₂ (fun a b => Quotient.mk (cosetRel I hI) (a + b))
    (fun _a _b _a' _b' ha hb => Quotient.sound (add_wd hI ha hb))⟩

instance qrMul (hI : IsIdeal I) : Mul (QR I hI) :=
  ⟨Quotient.lift₂ (fun a b => Quotient.mk (cosetRel I hI) (a * b))
    (fun _a _b _a' _b' ha hb => Quotient.sound (mul_wd hI ha hb))⟩

instance qrZero (hI : IsIdeal I) : Zero (QR I hI) :=
  ⟨Quotient.mk (cosetRel I hI) 0⟩

instance qrOne (hI : IsIdeal I) : One (QR I hI) :=
  ⟨Quotient.mk (cosetRel I hI) 1⟩

instance qrNeg (hI : IsIdeal I) : Neg (QR I hI) :=
  ⟨Quotient.lift (fun a => Quotient.mk (cosetRel I hI) (-a))
    (fun _a _a' ha => Quotient.sound (neg_wd hI ha))⟩

/-- **商環的交換環結構**（需要真理想 `1 ∉ I`，否則 `0 = 1`，
與本庫 `Ring` 的 `zero_ne_one` 衝突）。用法：
`haveI : IsProper I := ⟨hproper⟩` 之後實例自動生效。 -/
noncomputable instance qrCommRing (hI : IsIdeal I) [IsProper I] :
    CommRing (QR I hI) where
  add_assoc := by
    intro x y z
    induction x using Quotient.ind
    induction y using Quotient.ind
    induction z using Quotient.ind
    exact congrArg (Quotient.mk _) (Ring.add_assoc _ _ _)
  add_comm := by
    intro x y
    induction x using Quotient.ind
    induction y using Quotient.ind
    exact congrArg (Quotient.mk _) (Ring.add_comm _ _)
  add_zero := by
    intro x
    induction x using Quotient.ind
    exact congrArg (Quotient.mk _) (Ring.add_zero _)
  add_left_neg := by
    intro x
    induction x using Quotient.ind
    exact congrArg (Quotient.mk _) (Ring.add_left_neg _)
  mul_assoc := by
    intro x y z
    induction x using Quotient.ind
    induction y using Quotient.ind
    induction z using Quotient.ind
    exact congrArg (Quotient.mk _) (Ring.mul_assoc _ _ _)
  one_mul := by
    intro x
    induction x using Quotient.ind
    exact congrArg (Quotient.mk _) (Ring.one_mul _)
  mul_one := by
    intro x
    induction x using Quotient.ind
    exact congrArg (Quotient.mk _) (Ring.mul_one _)
  left_distrib := by
    intro x y z
    induction x using Quotient.ind
    induction y using Quotient.ind
    induction z using Quotient.ind
    exact congrArg (Quotient.mk _) (Ring.left_distrib _ _ _)
  right_distrib := by
    intro x y z
    induction x using Quotient.ind
    induction y using Quotient.ind
    induction z using Quotient.ind
    exact congrArg (Quotient.mk _) (Ring.right_distrib _ _ _)
  zero_ne_one := by
    intro h
    have h' : (0 : A) - 1 ∈ I := Quotient.exact h
    rw [sub_eq_add_neg, zero_add] at h'
    exact IsProper.one_not_mem (I := I) (by
      have h'' := ideal_neg hI h'
      rwa [neg_neg] at h'')
  mul_comm := by
    intro x y
    induction x using Quotient.ind
    induction y using Quotient.ind
    exact congrArg (Quotient.mk _) (CommRing.mul_comm _ _)

/-! ## 投影 `A → A/I` -/

/-- 投影 `π : A → A/I`，`π a = [a]`。 -/
def proj (hI : IsIdeal I) (a : A) : QR I hI := Quotient.mk (cosetRel I hI) a

theorem proj_add (hI : IsIdeal I) (a b : A) : proj hI (a + b) = proj hI a + proj hI b := rfl

theorem proj_mul (hI : IsIdeal I) (a b : A) : proj hI (a * b) = proj hI a * proj hI b := rfl

theorem proj_one (hI : IsIdeal I) : proj hI 1 = 1 := rfl

theorem proj_zero (hI : IsIdeal I) : proj hI 0 = 0 := rfl

theorem proj_neg (hI : IsIdeal I) (a : A) : proj hI (-a) = -proj hI a := rfl

/-- **投影是環同態**（真理想時商環有 `CommRing` 實例）。 -/
theorem proj_isRingHom (hI : IsIdeal I) [IsProper I] :
    IsRingHom (proj hI) :=
  ⟨proj_add hI, proj_mul hI, proj_one hI⟩

/-- **投影是滿射**：每個陪集都有代表元。 -/
theorem proj_surjective (hI : IsIdeal I) : Function.Surjective (proj hI) :=
  fun x => Quotient.inductionOn x (fun a => ⟨a, rfl⟩)

/-- 兩元素投影相同 ⇔ `a − b ∈ I`（陪集等價關係的刻劃）。 -/
theorem proj_eq_iff (hI : IsIdeal I) (a b : A) :
    proj hI a = proj hI b ↔ a - b ∈ I :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- **`ker π = I`**：`π a = 0 ⇔ a ∈ I`。 -/
theorem ker_proj (hI : IsIdeal I) (a : A) : proj hI a = 0 ↔ a ∈ I := by
  have h0 : (0 : QR I hI) = proj hI 0 := rfl
  rw [h0, proj_eq_iff, sub_zero]

/-! ## 第一同構定理 -/

/-- 環同態的核是真理想：`f 1 = 1 ≠ 0`，所以 `1 ∉ ker f`。 -/
theorem ker_one_not_mem {f : A → B} (hf : IsRingHom f) : (1 : A) ∉ ker f := by
  intro h
  have h' : f 1 = 0 := h
  rw [hf.right.right] at h'
  exact Ring.zero_ne_one h'.symm

/-- 像：`range f = {f a}`。 -/
def range (f : A → B) : Set B := fun b => ∃ a, f a = b

/-- 誘導映射 `A/ker f → B`，`[a] ↦ f a`；良定義是因為
`a − b ∈ ker f ⇒ f a = f b`。 -/
noncomputable def induced {f : A → B} (hf : IsRingHom f) :
    QR (ker f) (ker_isIdeal hf) → B :=
  Quotient.lift f (fun a b h => by
    have h' : f (a - b) = 0 := h
    rw [hom_sub hf] at h'
    exact sub_eq_zero h')

/-- 誘導映射與投影的合成是原同態：`induced hf (π a) = f a`。 -/
theorem induced_proj {f : A → B} (hf : IsRingHom f) (a : A) :
    induced hf (proj (ker_isIdeal hf) a) = f a := rfl

/-- **第一同構定理**：誘導映射 `A/ker f → B` 是單射環同態，
其像恰為 `range f`（即 `A/ker f ≅ range f`）。
真理想假設由 `ker_one_not_mem hf` 以 `IsProper` 形式提供。 -/
theorem first_iso {f : A → B} (hf : IsRingHom f) [IsProper (ker f)] :
    IsRingHom (induced hf) ∧
    Function.Injective (induced hf) ∧
    ∀ b, (∃ x, induced hf x = b) ↔ b ∈ range f := by
  refine ⟨⟨fun x y => ?_, fun x y => ?_, ?_⟩, fun x y h => ?_, fun b => ?_⟩
  · induction x using Quotient.ind
    induction y using Quotient.ind
    exact hf.left _ _
  · induction x using Quotient.ind
    induction y using Quotient.ind
    exact hf.right.left _ _
  · exact hf.right.right
  · induction x using Quotient.ind
    induction y using Quotient.ind
    rename_i a b
    apply Quotient.sound
    show f (a - b) = 0
    have h' : f a = f b := h
    rw [hom_sub hf, h', sub_self]
  · constructor
    · rintro ⟨x, hx⟩
      induction x using Quotient.ind
      rename_i a
      exact ⟨a, hx⟩
    · rintro ⟨a, ha⟩
      exact ⟨proj (ker_isIdeal hf) a, ha⟩

/-! ## 中國剩餘定理（環版） -/

instance prodAdd {C D : Type} [Add C] [Add D] : Add (C × D) :=
  ⟨fun x y => (x.1 + y.1, x.2 + y.2)⟩

instance prodMul {C D : Type} [Mul C] [Mul D] : Mul (C × D) :=
  ⟨fun x y => (x.1 * y.1, x.2 * y.2)⟩

instance prodZero {C D : Type} [Zero C] [Zero D] : Zero (C × D) := ⟨(0, 0)⟩

instance prodOne {C D : Type} [One C] [One D] : One (C × D) := ⟨(1, 1)⟩

instance prodNeg {C D : Type} [Neg C] [Neg D] : Neg (C × D) :=
  ⟨fun x => (-x.1, -x.2)⟩

@[simp] theorem prod_add_fst {C D : Type} [Add C] [Add D] (x y : C × D) :
    (x + y).1 = x.1 + y.1 := rfl

@[simp] theorem prod_add_snd {C D : Type} [Add C] [Add D] (x y : C × D) :
    (x + y).2 = x.2 + y.2 := rfl

@[simp] theorem prod_mul_fst {C D : Type} [Mul C] [Mul D] (x y : C × D) :
    (x * y).1 = x.1 * y.1 := rfl

@[simp] theorem prod_mul_snd {C D : Type} [Mul C] [Mul D] (x y : C × D) :
    (x * y).2 = x.2 * y.2 := rfl

@[simp] theorem prod_zero_fst {C D : Type} [Zero C] [Zero D] : (0 : C × D).1 = 0 := rfl

@[simp] theorem prod_zero_snd {C D : Type} [Zero C] [Zero D] : (0 : C × D).2 = 0 := rfl

@[simp] theorem prod_one_fst {C D : Type} [One C] [One D] : (1 : C × D).1 = 1 := rfl

@[simp] theorem prod_one_snd {C D : Type} [One C] [One D] : (1 : C × D).2 = 1 := rfl

@[simp] theorem prod_neg_fst {C D : Type} [Neg C] [Neg D] (x : C × D) :
    (-x).1 = -x.1 := rfl

@[simp] theorem prod_neg_snd {C D : Type} [Neg C] [Neg D] (x : C × D) :
    (-x).2 = -x.2 := rfl

/-- 乘積環的交換環結構（逐分量運算）。 -/
instance prodCommRing {C D : Type} [CommRing C] [CommRing D] : CommRing (C × D) where
  add_assoc := by intro x y z; apply Prod.ext <;> simp [Ring.add_assoc]
  add_comm := by intro x y; apply Prod.ext <;> simp [Ring.add_comm]
  add_zero := by intro x; apply Prod.ext <;> simp
  add_left_neg := by intro x; apply Prod.ext <;> simp [Ring.add_left_neg]
  mul_assoc := by intro x y z; apply Prod.ext <;> simp [Ring.mul_assoc]
  one_mul := by intro x; apply Prod.ext <;> simp
  mul_one := by intro x; apply Prod.ext <;> simp
  left_distrib := by intro x y z; apply Prod.ext <;> simp [Ring.left_distrib]
  right_distrib := by intro x y z; apply Prod.ext <;> simp [Ring.right_distrib]
  zero_ne_one := by
    intro h
    have h' := congrArg Prod.fst h
    simp at h'
    exact Ring.zero_ne_one h'
  mul_comm := by intro x y; apply Prod.ext <;> simp [CommRing.mul_comm]

/-- 兩個理想**互素**（comaximal）：存在 `e ∈ I`、`f ∈ J` 使 `e + f = 1`
（即 `1 ∈ I + J`）。 -/
def Comaximal (I J : Set A) : Prop := ∃ e f, e ∈ I ∧ f ∈ J ∧ e + f = 1

/-- 對角映射 `A/(I ∩ J) → A/I × A/J`，`[a] ↦ ([a], [a])`。 -/
noncomputable def crtMap (hI : IsIdeal I) (hJ : IsIdeal J) :
    QR (I ∩ J) (isIdeal_inter hI hJ) → QR I hI × QR J hJ :=
  Quotient.lift (fun a => (proj hI a, proj hJ a))
    (fun _a _b h => Prod.ext (Quotient.sound h.left) (Quotient.sound h.right))

/-- 對角映射在投影上的值。 -/
theorem crtMap_proj (hI : IsIdeal I) (hJ : IsIdeal J) (a : A) :
    crtMap hI hJ (proj (isIdeal_inter hI hJ) a) = (proj hI a, proj hJ a) := rfl

/-- **中國剩餘定理（環版）**：`I`、`J` 互素 ⇒ 對角映射
`A/(I ∩ J) → A/I × A/J` 是雙射環同態（即 `A/(I ∩ J) ≅ A/I × A/J`）。
滿射的關鍵：`e ∈ I`、`f ∈ J`、`e + f = 1` 時 `x = af + be`
滿足 `x ≡ a (mod I)`、`x ≡ b (mod J)`。 -/
theorem crt_ring (hI : IsIdeal I) (hJ : IsIdeal J) (hco : Comaximal I J) :
    (∀ x y, crtMap hI hJ (x + y) = crtMap hI hJ x + crtMap hI hJ y) ∧
      (∀ x y, crtMap hI hJ (x * y) = crtMap hI hJ x * crtMap hI hJ y) ∧
      crtMap hI hJ 1 = 1 ∧ Function.Injective (crtMap hI hJ) ∧
      Function.Surjective (crtMap hI hJ) := by
  obtain ⟨e, f, he, hf, hef⟩ := hco
  refine ⟨fun x y => ?_, fun x y => ?_, ?_, fun x y h => ?_, fun p => ?_⟩
  · induction x using Quotient.ind
    induction y using Quotient.ind
    rfl
  · induction x using Quotient.ind
    induction y using Quotient.ind
    rfl
  · rfl
  · induction x using Quotient.ind
    induction y using Quotient.ind
    rename_i a b
    apply Quotient.sound
    have h1 : proj hI a = proj hI b := congrArg Prod.fst h
    have h2 : proj hJ a = proj hJ b := congrArg Prod.snd h
    exact ⟨(proj_eq_iff hI a b).mp h1, (proj_eq_iff hJ a b).mp h2⟩
  · obtain ⟨x, y⟩ := p
    induction x using Quotient.ind
    induction y using Quotient.ind
    rename_i a b
    refine ⟨proj (isIdeal_inter hI hJ) (a * f + b * e), ?_⟩
    rw [crtMap_proj]
    apply Prod.ext
    · apply (proj_eq_iff hI _ _).mpr
      have hf1 : f = 1 - e := eq_sub_of_add_eq hef
      have heq : a * f + b * e - a = (b - a) * e := by
        rw [hf1]; ring_ac_cancel a
      rw [heq]
      exact hI.right.right _ _ he
    · apply (proj_eq_iff hJ _ _).mpr
      have he1 : e = 1 - f := by
        have h := eq_sub_of_add_eq (a := f) (b := e) (c := 1) (by rw [add_comm]; exact hef)
        exact h
      have heq : a * f + b * e - b = (a - b) * f := by
        rw [he1]; ring_ac_cancel b
      rw [heq]
      exact hJ.right.right _ _ hf

/-- **中國剩餘定理（整數版）**：`gcd(m, n) = 1` ⇒
`ℤ/((m) ∩ (n)) ≅ ℤ/(m) × ℤ/(n)`，其中 `(m)` 是主理想 `span (m : ℤ)`。
互素性由 Bézout 恆等式 `u·m + v·n = 1` 給出。 -/
theorem crt_int {m n : Nat} (h : Nat.gcd m n = 1) :
    (∀ x y, crtMap (span_isIdeal (m : Int)).left (span_isIdeal (n : Int)).left (x + y)
        = crtMap (span_isIdeal (m : Int)).left (span_isIdeal (n : Int)).left x
          + crtMap (span_isIdeal (m : Int)).left (span_isIdeal (n : Int)).left y) ∧
      (∀ x y, crtMap (span_isIdeal (m : Int)).left (span_isIdeal (n : Int)).left (x * y)
        = crtMap (span_isIdeal (m : Int)).left (span_isIdeal (n : Int)).left x
          * crtMap (span_isIdeal (m : Int)).left (span_isIdeal (n : Int)).left y) ∧
      crtMap (span_isIdeal (m : Int)).left (span_isIdeal (n : Int)).left 1 = 1 ∧
      Function.Injective (crtMap (span_isIdeal (m : Int)).left (span_isIdeal (n : Int)).left) ∧
      Function.Surjective (crtMap (span_isIdeal (m : Int)).left (span_isIdeal (n : Int)).left) := by
  obtain ⟨u, v, huv⟩ := NumberTheory.bezout m n
  rw [h] at huv
  have hco : Comaximal (span (m : Int)) (span (n : Int)) :=
    ⟨u * m, v * n, ⟨u, rfl⟩, ⟨v, rfl⟩, by
      have h1 : u * (m : Int) + v * (n : Int) = 1 := by exact_mod_cast huv
      exact h1⟩
  exact crt_ring _ _ hco

/-- **中國剩餘定理（環同態版）**：真理想時對角映射是環同態，
且雙射（`crt_ring` 的同態等式包裝成 `IsRingHom`）。 -/
theorem crt_ring_isRingHom (hI : IsIdeal I) (hJ : IsIdeal J) (hco : Comaximal I J)
    [IsProper I] [IsProper J] [IsProper (I ∩ J)] :
    IsRingHom (crtMap hI hJ) ∧ Function.Injective (crtMap hI hJ) ∧
      Function.Surjective (crtMap hI hJ) := by
  obtain ⟨hadd, hmul, hone, hinj, hsurj⟩ := crt_ring hI hJ hco
  exact ⟨⟨hadd, hmul, hone⟩, hinj, hsurj⟩

end RingHom

end Minilib
