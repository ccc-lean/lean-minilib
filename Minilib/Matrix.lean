/-
# Minilib.Matrix

任意交換環 `R` 上的 **n×n 矩陣** `Mat n R := Fin n → Fin n → R`。**本層零公理**，只依賴 `Algebra`。

- 對 `Fin n` 的有限和 `sumFin`（由 core 的 `Fin.castSucc`／`Fin.last` 遞迴）：
  線性、可交換求和順序（`sumFin_comm`）、指示和（`sumFin_ite`）。
- 矩陣加法、乘法、單位矩陣、純量倍、轉置；
  **乘法結合律**、分配律、`IA = AI = A`、`(AB)ᵀ = BᵀAᵀ`。
- 行列式只做小維度的明確公式（`det2`、`det3`，v0.53）；
  一般 `n` 的行列式需要排列與交錯多線性理論，暫不做（見 `doc/roadmap.md`）。
-/

import Minilib.Algebra

set_option autoImplicit false

namespace Minilib

namespace Matrix

open Ring CommRing

variable {R : Type} [CommRing R]

/-! ## 對 `Fin n` 的有限和 -/

/-- `Σ_{i : Fin n} f i`。 -/
def sumFin : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

theorem sumFin_add (n : Nat) (f g : Fin n → R) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => show (0 : R) = 0 + 0; rw [add_zero]
  | succ n ih =>
    show sumFin n (fun i => f i.castSucc + g i.castSucc) + (f (Fin.last n) + g (Fin.last n))
      = sumFin n (fun i => f i.castSucc) + f (Fin.last n)
        + (sumFin n (fun i => g i.castSucc) + g (Fin.last n))
    rw [ih]; ring_ac

theorem mul_sumFin (n : Nat) (c : R) (f : Fin n → R) :
    c * sumFin n f = sumFin n (fun i => c * f i) := by
  induction n with
  | zero => show c * 0 = 0; exact mul_zero c
  | succ n ih =>
    show c * (sumFin n (fun i => f i.castSucc) + f (Fin.last n))
      = sumFin n (fun i => c * f i.castSucc) + c * f (Fin.last n)
    rw [left_distrib, ih]

theorem sumFin_mul (n : Nat) (c : R) (f : Fin n → R) :
    sumFin n f * c = sumFin n (fun i => f i * c) := by
  rw [mul_comm, mul_sumFin]
  congr 1; funext i; exact mul_comm c (f i)

theorem sumFin_congr (n : Nat) {f g : Fin n → R} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  have : f = g := funext h
  rw [this]

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumFin n (fun _ => (0 : R)) + 0 = 0
    rw [ih, add_zero]

/-- **交換求和順序**：`Σᵢ Σⱼ f i j = Σⱼ Σᵢ f i j`。 -/
theorem sumFin_comm (m n : Nat) (f : Fin m → Fin n → R) :
    sumFin m (fun i => sumFin n (fun j => f i j)) = sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    show (0 : R) = sumFin n (fun _ => (0 : R))
    rw [sumFin_zero]
  | succ m ih =>
    show sumFin m (fun i => sumFin n (fun j => f i.castSucc j)) + sumFin n (fun j => f (Fin.last m) j)
      = sumFin n (fun j => sumFin m (fun i => f i.castSucc j) + f (Fin.last m) j)
    rw [ih (fun i j => f i.castSucc j), sumFin_add]

/-- **指示和**：`Σ_k (if i = k then x k else 0) = x i`。 -/
theorem sumFin_ite (n : Nat) (i : Fin n) (x : Fin n → R) :
    sumFin n (fun k => if i = k then x k else 0) = x i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    show sumFin n (fun k => if i = k.castSucc then x k.castSucc else 0)
      + (if i = Fin.last n then x (Fin.last n) else 0) = x i
    cases Nat.lt_or_ge i.val n with
    | inl hlt =>
      -- `i = castSucc i'`
      have hi : i = (⟨i.val, hlt⟩ : Fin n).castSucc := Fin.ext rfl
      have hne : i ≠ Fin.last n := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      rw [ite_eq_right hne, add_zero]
      have hfun : (fun k : Fin n => if i = k.castSucc then x k.castSucc else 0)
          = (fun k : Fin n => if (⟨i.val, hlt⟩ : Fin n) = k then x k.castSucc else 0) := by
        funext k
        have hiff : (i = k.castSucc) ↔ ((⟨i.val, hlt⟩ : Fin n) = k) := by
          constructor
          · intro h; apply Fin.ext; have := congrArg Fin.val h; simpa using this
          · intro h; apply Fin.ext; rw [← h]; rfl
        by_cases h : i = k.castSucc
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
      rw [hfun, ih ⟨i.val, hlt⟩ (fun k => x k.castSucc), ← hi]
    | inr hge =>
      have hi : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
      rw [ite_eq_left hi, ← hi]
      have hz : (fun k : Fin n => if i = k.castSucc then x k.castSucc else 0) = fun _ => 0 := by
        funext k
        have hne : i ≠ k.castSucc := fun h => by
          have := congrArg Fin.val h; simp at this; have := k.isLt; omega
        rw [ite_eq_right hne]
      rw [hz, sumFin_zero, zero_add]

/-! ## 矩陣與其運算 -/

/-- `n×n` 矩陣：`A i j` 是第 `i` 列第 `j` 行。 -/
def Mat (n : Nat) (R : Type) := Fin n → Fin n → R

variable {n : Nat}

omit [CommRing R] in
/-- 外延性：所有元素相等則矩陣相等。 -/
theorem ext {A B : Mat n R} (h : ∀ i j, A i j = B i j) : A = B :=
  funext fun i => funext fun j => h i j

/-- 加法。 -/
def add (A B : Mat n R) : Mat n R := fun i j => A i j + B i j

/-- 乘法：`(AB)ᵢⱼ = Σₖ Aᵢₖ Bₖⱼ`。 -/
def mul (A B : Mat n R) : Mat n R := fun i j => sumFin n (fun k => A i k * B k j)

/-- 單位矩陣。 -/
def one : Mat n R := fun i j => if i = j then 1 else 0

/-- 純量倍。 -/
def smul (c : R) (A : Mat n R) : Mat n R := fun i j => c * A i j

/-- 轉置。 -/
def transpose (A : Mat n R) : Mat n R := fun i j => A j i

instance : Add (Mat n R) := ⟨add⟩
instance : Mul (Mat n R) := ⟨mul⟩

theorem add_apply (A B : Mat n R) (i j : Fin n) : (A + B) i j = A i j + B i j := rfl
theorem mul_apply (A B : Mat n R) (i j : Fin n) :
    (A * B) i j = sumFin n (fun k => A i k * B k j) := rfl

/-! ## 矩陣代數的定律 -/

/-- **乘法結合律** `(AB)C = A(BC)`（關鍵是交換求和順序）。 -/
theorem mul_assoc (A B C : Mat n R) : A * B * C = A * (B * C) := by
  apply ext; intro i j
  rw [mul_apply, mul_apply]
  calc sumFin n (fun l => (A * B) i l * C l j)
      = sumFin n (fun l => sumFin n (fun k => A i k * B k l * C l j)) := by
        apply sumFin_congr; intro l; rw [mul_apply, sumFin_mul]
    _ = sumFin n (fun k => sumFin n (fun l => A i k * B k l * C l j)) := sumFin_comm _ _ _
    _ = sumFin n (fun k => A i k * (B * C) k j) := by
        apply sumFin_congr; intro k; rw [mul_apply, mul_sumFin]
        apply sumFin_congr; intro l; exact Ring.mul_assoc _ _ _

/-- 左分配律 `A(B + C) = AB + AC`。 -/
theorem mul_add (A B C : Mat n R) : A * (B + C) = A * B + A * C := by
  apply ext; intro i j
  rw [mul_apply, add_apply, mul_apply, mul_apply, ← sumFin_add]
  apply sumFin_congr; intro k; rw [add_apply, left_distrib]

/-- 右分配律 `(A + B)C = AC + BC`。 -/
theorem add_mul (A B C : Mat n R) : (A + B) * C = A * C + B * C := by
  apply ext; intro i j
  rw [mul_apply, add_apply, mul_apply, mul_apply, ← sumFin_add]
  apply sumFin_congr; intro k; rw [add_apply, right_distrib]

/-- 加法交換律。 -/
theorem add_comm (A B : Mat n R) : A + B = B + A :=
  ext fun i j => Ring.add_comm (A i j) (B i j)

/-- **`IA = A`**。 -/
theorem one_mul (A : Mat n R) : one * A = A := by
  apply ext; intro i j
  rw [mul_apply]
  have h : (fun k => one i k * A k j) = (fun k => if i = k then A k j else 0) := by
    funext k
    show (if i = k then 1 else 0) * A k j = _
    by_cases hik : i = k
    · rw [ite_eq_left hik, ite_eq_left hik, Ring.one_mul]
    · rw [ite_eq_right hik, ite_eq_right hik, zero_mul]
  rw [h, sumFin_ite]

/-- **`AI = A`**。 -/
theorem mul_one (A : Mat n R) : A * one = A := by
  apply ext; intro i j
  rw [mul_apply]
  have h : (fun k => A i k * one k j) = (fun k => if j = k then A i k else 0) := by
    funext k
    show A i k * (if k = j then 1 else 0) = _
    by_cases hkj : k = j
    · rw [ite_eq_left hkj, ite_eq_left hkj.symm, Ring.mul_one]
    · rw [ite_eq_right hkj, ite_eq_right (fun h => hkj h.symm), mul_zero]
  rw [h, sumFin_ite]

omit [CommRing R] in
/-- 轉置兩次回到原矩陣。 -/
theorem transpose_transpose (A : Mat n R) : transpose (transpose A) = A := rfl

/-- **`(AB)ᵀ = BᵀAᵀ`**。 -/
theorem transpose_mul (A B : Mat n R) : transpose (A * B) = transpose B * transpose A := by
  apply ext; intro i j
  show sumFin n (fun k => A j k * B k i) = sumFin n (fun k => B k i * A j k)
  apply sumFin_congr; intro k; exact mul_comm _ _

/-- 純量倍與乘法交換：`(cA)B = c(AB)`。 -/
theorem smul_mul (c : R) (A B : Mat n R) : smul c A * B = smul c (A * B) := by
  apply ext; intro i j
  show sumFin n (fun k => c * A i k * B k j) = c * sumFin n (fun k => A i k * B k j)
  rw [mul_sumFin]
  apply sumFin_congr; intro k; exact Ring.mul_assoc _ _ _

end Matrix

end Minilib
