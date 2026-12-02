/-
# Minilib.Det

一般 `n×n` 行列式（任意交換環）。**本層零公理**。

- 定義（`det`）：沿第一列的 **Laplace 展開** `det A = Σⱼ (−1)ʲ A₀ⱼ det(M₀ⱼ)`，
  子式 `M₀ⱼ` 刪去第 0 列與第 `j` 行（`skip` 跳過第 `j` 行）。
- **每一列都線性**（`det_update_row`）：把第 `r` 列換成 `c·u + v`，行列式是 `c·det(…u…) + det(…v…)`；
  推論：有一列為零 ⇒ 行列式為零。
- **下三角矩陣的行列式是對角線乘積**（`det_lower_triangular`），因此 `det I = 1`。
- 第一行為零 ⇒ 0（`det_first_col_zero`）、**上三角矩陣**同樣是對角線乘積（`det_upper_triangular`）、
  某列乘 `c` ⇒ 行列式乘 `c`（`det_scale_row`）。
- 暫未完成：兩列相同 ⇒ 0（交錯性）與 `det(AB) = det A · det B`（一般 `n`；2×2、3×3 已在 `Matrix`）。
- 與小維度公式一致：`det 2 A = det2 A`、`det 3 A = det3 A`。
-/

import Minilib.Matrix

set_option autoImplicit false

namespace Minilib

namespace Matrix

open Ring CommRing

variable {R : Type} [CommRing R]

/-! ## 由第一項拆開的和與積 -/

/-- 由第一項拆開：`Σ_{j : Fin (n+1)} f j = f 0 + Σ_{j : Fin n} f (j + 1)`。 -/
theorem sumFin_succ (n : Nat) (f : Fin (n + 1) → R) :
    sumFin (n + 1) f = f 0 + sumFin n (fun j => f j.succ) := by
  induction n with
  | zero => show (0 : R) + f _ = f 0 + 0; rw [zero_add, add_zero]; rfl
  | succ n ih =>
    show sumFin (n + 1) (fun i => f i.castSucc) + f (Fin.last (n + 1))
      = f 0 + (sumFin n (fun j => f j.succ.castSucc) + f (Fin.last n).succ)
    rw [ih (fun i => f i.castSucc)]
    rw [add_assoc]; rfl

/-- `Π_{i : Fin n} f i`（由第一項遞迴）。 -/
def prodFin : (n : Nat) → (Fin n → R) → R
  | 0, _ => 1
  | n + 1, f => f 0 * prodFin n (fun i => f i.succ)

/-! ## 定義 -/

/-- 跳過第 `j` 行的編號：`k < j` 時是 `k`，否則是 `k + 1`（Mathlib 的 `Fin.succAbove`）。 -/
def skip {n : Nat} (j : Fin (n + 1)) (k : Fin n) : Fin (n + 1) :=
  if k.val < j.val then k.castSucc else k.succ

/-- 刪去第 0 列與第 `j` 行的子式。 -/
def minor {n : Nat} (A : Mat (n + 1) R) (j : Fin (n + 1)) : Mat n R :=
  fun i k => A i.succ (skip j k)

/-- **行列式**：沿第一列 Laplace 展開。 -/
def det : (n : Nat) → Mat n R → R
  | 0, _ => 1
  | n + 1, A => sumFin (n + 1) (fun j => npow (-1 : R) j.val * (A 0 j * det n (minor A j)))

/-- 把第 `r` 列換成 `u`。 -/
def updateRow {n : Nat} (A : Mat n R) (r : Fin n) (u : Fin n → R) : Mat n R :=
  fun i => if i = r then u else A i

/-! ## 每一列都線性 -/

/-- **行列式對每一列線性**：`det(…, c·u + v, …) = c·det(…, u, …) + det(…, v, …)`。 -/
theorem det_update_row : ∀ (n : Nat) (A : Mat n R) (r : Fin n) (c : R) (u v : Fin n → R),
    det n (updateRow A r (fun k => c * u k + v k))
      = c * det n (updateRow A r u) + det n (updateRow A r v)
  | 0, _, r, _, _, _ => r.elim0
  | n + 1, A, r, c, u, v => by
    show sumFin (n + 1) _ = c * sumFin (n + 1) _ + sumFin (n + 1) _
    rw [mul_sumFin, ← sumFin_add]
    apply sumFin_congr
    intro j
    cases r using Fin.cases with
    | zero =>
      -- 改第 0 列：子式不變
      have hm : ∀ w : Fin (n + 1) → R, minor (updateRow A 0 w) j = minor A j := fun w => by
        funext i k
        show (if i.succ = 0 then w else A i.succ) (skip j k) = A i.succ (skip j k)
        rw [ite_eq_right (Fin.succ_ne_zero i)]
      show npow (-1 : R) j.val * ((if (0 : Fin (n + 1)) = 0 then _ else A 0) j * det n (minor _ j))
        = c * (npow (-1 : R) j.val * ((if (0 : Fin (n + 1)) = 0 then u else A 0) j * det n (minor _ j)))
          + npow (-1 : R) j.val * ((if (0 : Fin (n + 1)) = 0 then v else A 0) j * det n (minor _ j))
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, hm, hm, hm]
      generalize det n (minor A j) = M
      generalize npow (-1 : R) j.val = s
      ring_ac
    | succ r =>
      -- 改第 `r + 1` 列：第 0 列不變，子式改第 `r` 列
      have h0 : ∀ w : Fin (n + 1) → R, updateRow A r.succ w 0 = A 0 := fun w => by
        show (if (0 : Fin (n + 1)) = r.succ then w else A 0) = A 0
        rw [ite_eq_right (Fin.succ_ne_zero r).symm]
      have hm : ∀ w : Fin (n + 1) → R,
          minor (updateRow A r.succ w) j = updateRow (minor A j) r (fun k => w (skip j k)) := by
        intro w; funext i k
        show (if i.succ = r.succ then w else A i.succ) (skip j k)
          = (if i = r then fun k => w (skip j k) else fun k => A i.succ (skip j k)) k
        by_cases h : i = r
        · rw [ite_eq_left (by rw [h]), ite_eq_left h]
        · rw [ite_eq_right (fun h' => h (Fin.succ_inj.mp h')), ite_eq_right h]
      show npow (-1 : R) j.val * (updateRow A r.succ _ 0 j * det n (minor (updateRow A r.succ _) j))
        = c * (npow (-1 : R) j.val * (updateRow A r.succ u 0 j * det n (minor (updateRow A r.succ u) j)))
          + npow (-1 : R) j.val * (updateRow A r.succ v 0 j * det n (minor (updateRow A r.succ v) j))
      rw [h0, h0, h0, hm, hm, hm,
        det_update_row n (minor A j) r c (fun k => u (skip j k)) (fun k => v (skip j k))]
      generalize det n (updateRow (minor A j) r fun k => u (skip j k)) = X
      generalize det n (updateRow (minor A j) r fun k => v (skip j k)) = Y
      generalize npow (-1 : R) j.val = s
      ring_ac

/-- **有一列為零 ⇒ 行列式為零**。 -/
theorem det_zero_row (n : Nat) (A : Mat n R) (r : Fin n) : det n (updateRow A r (fun _ => 0)) = 0 := by
  have h := det_update_row n A r 1 (fun _ => 0) (fun _ => 0)
  have e : (fun k : Fin n => (1 : R) * (fun _ => (0 : R)) k + (fun _ => (0 : R)) k) = fun _ => 0 := by
    funext k; show (1 : R) * 0 + 0 = 0; rw [mul_zero, add_zero]
  rw [e, Ring.one_mul] at h
  have := congrArg (· + -det n (updateRow A r fun _ => 0)) h
  simp only at this
  rwa [add_right_neg, add_assoc, add_right_neg, add_zero, eq_comm] at this

/-! ## 三角矩陣 -/

/-- **下三角矩陣的行列式是對角線的乘積**。 -/
theorem det_lower_triangular : ∀ (n : Nat) (A : Mat n R),
    (∀ i j : Fin n, i.val < j.val → A i j = 0) → det n A = prodFin n (fun i => A i i)
  | 0, _, _ => rfl
  | n + 1, A, h => by
    show sumFin (n + 1) _ = A 0 0 * prodFin n (fun i => A i.succ i.succ)
    rw [sumFin_succ]
    have hz : sumFin n (fun j => npow (-1 : R) j.succ.val * (A 0 j.succ * det n (minor A j.succ))) = 0 := by
      rw [← sumFin_zero n]
      apply sumFin_congr
      intro j
      rw [h 0 j.succ (Nat.succ_pos _), zero_mul, mul_zero]
    rw [hz, add_zero]
    show (1 : R) * (A 0 0 * det n (minor A 0)) = _
    rw [Ring.one_mul]
    -- 子式 `M₀₀` 是右下角，仍是下三角
    have hm : minor A 0 = fun i k => A i.succ k.succ := by
      funext i k
      show A i.succ (skip 0 k) = A i.succ k.succ
      unfold skip
      rw [ite_eq_right (show ¬ (k.val < (0 : Fin (n + 1)).val) from Nat.not_lt_zero _)]
    rw [hm, det_lower_triangular n _ (fun i j hij => h i.succ j.succ (Nat.succ_lt_succ hij))]

theorem prodFin_one (n : Nat) : prodFin n (fun _ => (1 : R)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => show (1 : R) * prodFin n (fun _ => 1) = 1; rw [ih, Ring.one_mul]

/-- **`det I = 1`**。 -/
theorem det_one (n : Nat) : det n (one : Mat n R) = 1 := by
  rw [det_lower_triangular n one (fun i j hij => ite_eq_right (fun h => by
    rw [h] at hij; exact Nat.lt_irrefl _ hij))]
  rw [← prodFin_one n]
  congr 1; funext i; exact ite_eq_left rfl

/-! ## 與小維度公式一致 -/

theorem det_two (A : Mat 2 R) : det 2 A = det2 A := by
  show sumFin 2 _ = A 0 0 * A 1 1 - A 0 1 * A 1 0
  rw [sumFin_two]
  show npow (-1 : R) 0 * (A 0 0 * (0 + npow (-1 : R) 0 * (A 1 (skip 0 0) * 1)))
    + npow (-1 : R) 1 * (A 0 1 * (0 + npow (-1 : R) 0 * (A 1 (skip 1 0) * 1))) = _
  have h1 : skip (0 : Fin 2) 0 = 1 := rfl
  have h2 : skip (1 : Fin 2) 0 = 0 := rfl
  rw [h1, h2]
  show One.one * (A 0 0 * (0 + One.one * (A 1 1 * 1)))
    + One.one * (-1) * (A 0 1 * (0 + One.one * (A 1 0 * 1))) = _
  generalize A 0 0 = a; generalize A 0 1 = b; generalize A 1 0 = c; generalize A 1 1 = d
  show (1 : R) * (a * (0 + 1 * (d * 1))) + 1 * (-1) * (b * (0 + 1 * (c * 1))) = a * d - b * c
  ring_ac

/-! ## 第一行為零、上三角、列的縮放 -/

/-- **第一行（第 0 行）全為零 ⇒ 行列式為零**。 -/
theorem det_first_col_zero : ∀ (n : Nat) (A : Mat (n + 1) R), (∀ i, A i 0 = 0) → det (n + 1) A = 0
  | 0, A, h => by
    show (0 : R) + npow (-1 : R) 0 * (A 0 0 * 1) = 0
    rw [h 0, zero_mul, mul_zero, add_zero]
  | n + 1, A, h => by
    show sumFin (n + 2) _ = 0
    rw [sumFin_succ, h 0, zero_mul, mul_zero, zero_add, ← sumFin_zero (n + 1)]
    apply sumFin_congr
    intro j
    -- 子式 `M₀,ⱼ₊₁` 的第一行仍是 `A` 的第一行（去掉第 0 列），全為零
    rw [det_first_col_zero n (minor A j.succ) (fun i => by
      show A i.succ (skip j.succ 0) = 0
      unfold skip
      rw [ite_eq_left (show (0 : Fin (n + 1)).val < j.succ.val from Nat.succ_pos _)]
      exact h _), mul_zero, mul_zero]

/-- **上三角矩陣的行列式是對角線的乘積**。 -/
theorem det_upper_triangular : ∀ (n : Nat) (A : Mat n R),
    (∀ i j : Fin n, j.val < i.val → A i j = 0) → det n A = prodFin n (fun i => A i i)
  | 0, _, _ => rfl
  | n + 1, A, h => by
    show sumFin (n + 1) _ = A 0 0 * prodFin n (fun i => A i.succ i.succ)
    rw [sumFin_succ]
    have hm : minor A 0 = fun i k => A i.succ k.succ := by
      funext i k
      show A i.succ (skip 0 k) = A i.succ k.succ
      unfold skip
      rw [ite_eq_right (show ¬ (k.val < (0 : Fin (n + 1)).val) from Nat.not_lt_zero _)]
    have hz : sumFin n (fun j => npow (-1 : R) j.succ.val * (A 0 j.succ * det n (minor A j.succ))) = 0 := by
      cases n with
      | zero => rfl
      | succ m =>
        rw [← sumFin_zero (m + 1)]
        apply sumFin_congr
        intro j
        rw [det_first_col_zero m (minor A j.succ) (fun i => by
          show A i.succ (skip j.succ 0) = 0
          unfold skip
          rw [ite_eq_left (show (0 : Fin (m + 1)).val < j.succ.val from Nat.succ_pos _)]
          exact h i.succ _ (Nat.succ_pos _)), mul_zero, mul_zero]
    rw [hz, add_zero]
    show (1 : R) * (A 0 0 * det n (minor A 0)) = _
    rw [Ring.one_mul, hm, det_upper_triangular n _ (fun i j hij => h i.succ j.succ (Nat.succ_lt_succ hij))]

/-- **某一列乘上 `c`，行列式也乘上 `c`**。 -/
theorem det_scale_row (n : Nat) (A : Mat n R) (r : Fin n) (c : R) (u : Fin n → R) :
    det n (updateRow A r (fun k => c * u k)) = c * det n (updateRow A r u) := by
  have h := det_update_row n A r c u (fun _ => 0)
  rw [det_zero_row, add_zero] at h
  rw [← h]
  congr 2; funext k; exact (add_zero _).symm

theorem det_three (A : Mat 3 R) : det 3 A = det3 A := by
  have n0 : npow (-1 : R) 0 = 1 := rfl
  have n1 : npow (-1 : R) 1 = -1 := by show One.one * (-1) = -1; exact Ring.one_mul _
  have n2 : npow (-1 : R) 2 = 1 := by
    show One.one * (-1) * (-1) = (1 : R)
    rw [show (One.one : R) = 1 from rfl, Ring.one_mul, neg_mul, Ring.one_mul, neg_neg]
  show ((0 + npow (-1 : R) 0 * (A 0 0 * ((0 + npow (-1 : R) 0 * (A 1 1 * (0 + npow (-1 : R) 0 * (A 2 2 * 1))))
        + npow (-1 : R) 1 * (A 1 2 * (0 + npow (-1 : R) 0 * (A 2 1 * 1))))))
      + npow (-1 : R) 1 * (A 0 1 * ((0 + npow (-1 : R) 0 * (A 1 0 * (0 + npow (-1 : R) 0 * (A 2 2 * 1))))
        + npow (-1 : R) 1 * (A 1 2 * (0 + npow (-1 : R) 0 * (A 2 0 * 1))))))
      + npow (-1 : R) 2 * (A 0 2 * ((0 + npow (-1 : R) 0 * (A 1 0 * (0 + npow (-1 : R) 0 * (A 2 1 * 1))))
        + npow (-1 : R) 1 * (A 1 1 * (0 + npow (-1 : R) 0 * (A 2 0 * 1)))))
    = det3 A
  rw [n0, n1, n2]
  unfold det3
  generalize A 0 0 = a; generalize A 0 1 = b; generalize A 0 2 = c
  generalize A 1 0 = d; generalize A 1 1 = e; generalize A 1 2 = f
  generalize A 2 0 = g; generalize A 2 1 = h; generalize A 2 2 = i
  ring_ac
end Matrix

end Minilib
