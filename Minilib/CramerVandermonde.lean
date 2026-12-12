/-
# Minilib.CramerVandermonde

一般 **Cramer 法則**與 **Vandermonde 行列式**（任意交換環；Cramer 在域上）。
**本層零公理**，只依賴 `Transpose`（伴隨矩陣、沿行展開、行列式乘法性）。

- **Cramer 法則**（`cramer`）：`det A ≠ 0`（域上）⇒ 方程組 `A x = b` 有**唯一解**，
  且 `xⱼ = det(Aⱼ) / det A`，其中 `Aⱼ` 是把 `A` 的第 `j` 行換成 `b` 的矩陣
  （`replaceCol A j b`）。關鍵恆等式 `det(Aⱼ) = Σᵢ (adj A)ⱼᵢ bᵢ`
  （`det_replaceCol_adj`，沿第 `j` 行展開）；解就是 `(det A)⁻¹ adj A · b`，
  唯一性由 `adj A · A = det A · I` 得到。2×2 的特例是 `Matrix.cramer2`。
- **Vandermonde 行列式**（`det_vandermonde`）：
  `det (xᵢʲ)ᵢⱼ = Π_{i<j} (xⱼ − xᵢ)`，右邊寫成遞迴的 `vandProd`
  （先提出 `Π_{j>0} (xⱼ − x₀)`，再對 `x₁, …, xₙ` 歸納）。
  證明：右乘上三角矩陣 `T`（對角線全 1、`T_{j−1,j} = −x₀`），
  `det T = 1`，而 `V·T` 的第 0 列是 `(1, 0, …, 0)`、
  其餘元素是 `xᵢ^{j−1}(xᵢ − x₀)`；沿第 0 列展開，
  子式每列提出 `(xᵢ − x₀)` 後正是較小的 Vandermonde 矩陣。
-/

import Minilib.Transpose

set_option autoImplicit false

namespace Minilib

namespace Matrix

open Ring CommRing

variable {R : Type} [CommRing R]

/-! ## 矩陣乘向量 -/

/-- 矩陣乘向量：`(A x)ᵢ = Σⱼ Aᵢⱼ xⱼ`。 -/
def matVec {n : Nat} (A : Mat n R) (x : Fin n → R) : Fin n → R :=
  fun i => sumFin n (fun j => A i j * x j)

/-- **`A (B x) = (A B) x`**（交換求和順序）。 -/
theorem matVec_mul {n : Nat} (A B : Mat n R) (x : Fin n → R) :
    matVec A (matVec B x) = matVec (A * B) x := by
  funext i
  show sumFin n (fun j => A i j * sumFin n (fun k => B j k * x k))
      = sumFin n (fun j => (A * B) i j * x j)
  calc sumFin n (fun j => A i j * sumFin n (fun k => B j k * x k))
      = sumFin n (fun j => sumFin n (fun k => A i j * (B j k * x k))) := by
        apply sumFin_congr; intro j; rw [mul_sumFin]
    _ = sumFin n (fun k => sumFin n (fun j => A i j * (B j k * x k))) := sumFin_comm _ _ _
    _ = sumFin n (fun k => (A * B) i k * x k) := by
        apply sumFin_congr; intro k
        rw [mul_apply, sumFin_mul]
        apply sumFin_congr; intro j; grind

/-- `I x = x`。 -/
theorem matVec_one {n : Nat} (x : Fin n → R) : matVec (one : Mat n R) x = x := by
  funext i
  show sumFin n (fun j => (if i = j then (1 : R) else 0) * x j) = x i
  rw [← sumFin_ite n i x]
  apply sumFin_congr; intro j; split <;> grind

/-! ## Cramer 法則 -/

/-- 把 `A` 的第 `j` 行換成 `b`（Cramer 法則的 `Aⱼ`）。 -/
def replaceCol {n : Nat} (A : Mat n R) (j : Fin n) (b : Fin n → R) : Mat n R :=
  updateCol A j b

/-- **`det(Aⱼ) = Σᵢ (adj A)ⱼᵢ bᵢ`**：沿第 `j` 行的 Laplace 展開，
    餘因子正是伴隨矩陣的第 `j` 列。 -/
theorem det_replaceCol_adj {n : Nat} (A : Mat (n + 1) R) (b : Fin (n + 1) → R)
    (j : Fin (n + 1)) :
    det (n + 1) (replaceCol A j b) = sumFin (n + 1) (fun i => adj A j i * b i) := by
  show det (n + 1) (updateCol A j b) = _
  rw [det_laplace_col]
  apply sumFin_congr; intro i
  show npow (-1 : R) i.val * npow (-1 : R) j.val
      * ((updateCol A j b) i j * det n (minorRC (updateCol A j b) i j)) = adj A j i * b i
  have h1 : (updateCol A j b) i j = b i := by unfold updateCol; simp
  have h2 : minorRC (updateCol A j b) i j = minorRC A i j := by
    funext r c
    show updateCol A j b (skip i r) (skip j c) = A (skip i r) (skip j c)
    unfold updateCol; rw [ite_eq_right (skip_ne j c)]
  rw [h1, h2]
  show _ * (b i * _) = (npow (-1 : R) i.val * npow (-1 : R) j.val * _) * b i
  grind

/-- Cramer 解的第 `j` 個分量就是 `det(Aⱼ)/det A`：
    `((det A)⁻¹ adj A · b)ⱼ = det(Aⱼ) · (det A)⁻¹`。 -/
theorem matVec_inv_adj {F : Type} [Field F] {n : Nat} (A : Mat (n + 1) F)
    (b : Fin (n + 1) → F) (j : Fin (n + 1)) :
    matVec (smul (Field.inv (det (n + 1) A)) (adj A)) b j
      = det (n + 1) (replaceCol A j b) * Field.inv (det (n + 1) A) := by
  show sumFin (n + 1) (fun i => Field.inv (det (n + 1) A) * adj A j i * b i) = _
  rw [det_replaceCol_adj, sumFin_mul]
  apply sumFin_congr; intro i; grind

/-- `(det A)⁻¹ adj A · b` 是 `A x = b` 的解。 -/
theorem cramer_solution {F : Type} [Field F] {n : Nat} (A : Mat (n + 1) F)
    (b : Fin (n + 1) → F) (h : det (n + 1) A ≠ 0) (i : Fin (n + 1)) :
    matVec A (matVec (smul (Field.inv (det (n + 1) A)) (adj A)) b) i = b i := by
  have e : matVec A (matVec (smul (Field.inv (det (n + 1) A)) (adj A)) b)
      = matVec (A * smul (Field.inv (det (n + 1) A)) (adj A)) b := matVec_mul _ _ _
  rw [mul_inv A h, matVec_one] at e
  exact congrFun e i

/-- **Cramer 法則**：域上 `det A ≠ 0` ⇒ `A x = b` 有唯一解，
    且解的第 `j` 個分量是 `det(Aⱼ) / det A`。 -/
theorem cramer {F : Type} [Field F] {n : Nat} (A : Mat (n + 1) F) (b : Fin (n + 1) → F)
    (h : det (n + 1) A ≠ 0) :
    ∃ x : Fin (n + 1) → F, (∀ i, matVec A x i = b i)
      ∧ ∀ y : Fin (n + 1) → F, (∀ i, matVec A y i = b i) → y = x := by
  refine ⟨matVec (smul (Field.inv (det (n + 1) A)) (adj A)) b, ?_, ?_⟩
  · exact cramer_solution A b h
  · intro y hy
    have hleft : smul (Field.inv (det (n + 1) A)) (adj A) * A = one :=
      mul_eq_one_comm (mul_inv A h)
    have e : matVec (smul (Field.inv (det (n + 1) A)) (adj A)) (matVec A y)
        = matVec (smul (Field.inv (det (n + 1) A)) (adj A) * A) y := matVec_mul _ _ _
    rw [hleft, matVec_one] at e
    rw [← e]
    congr 1; funext i; exact hy i

/-- **Cramer 公式**：任何解 `x` 都滿足 `xⱼ = det(Aⱼ) / det A`。 -/
theorem cramer_formula {F : Type} [Field F] {n : Nat} (A : Mat (n + 1) F)
    (b : Fin (n + 1) → F) (h : det (n + 1) A ≠ 0)
    {x : Fin (n + 1) → F} (hx : ∀ i, matVec A x i = b i) (j : Fin (n + 1)) :
    x j = det (n + 1) (replaceCol A j b) * Field.inv (det (n + 1) A) := by
  have huniq := (cramer A b h).choose_spec.2 x hx
  have huniq2 := (cramer A b h).choose_spec.2 _ (cramer_solution A b h)
  rw [huniq.trans huniq2.symm]
  exact matVec_inv_adj A b j

/-- 解的乘法形式：`det A · xⱼ = det(Aⱼ)`（任意交換環上也成立的敘述方式）。 -/
theorem det_mul_solution {F : Type} [Field F] {n : Nat} (A : Mat (n + 1) F)
    (b : Fin (n + 1) → F) (h : det (n + 1) A ≠ 0)
    {x : Fin (n + 1) → F} (hx : ∀ i, matVec A x i = b i) (j : Fin (n + 1)) :
    det (n + 1) A * x j = det (n + 1) (replaceCol A j b) := by
  rw [cramer_formula A b h hx j,
    show det (n + 1) A * (det (n + 1) (replaceCol A j b) * Field.inv (det (n + 1) A))
        = det (n + 1) (replaceCol A j b) * (det (n + 1) A * Field.inv (det (n + 1) A)) by grind,
    Field.mul_inv_cancel _ h, Ring.mul_one]

/-! ## Vandermonde 行列式 -/

/-- Vandermonde 矩陣：第 `i` 列是 `1, xᵢ, xᵢ², …, xᵢ^{n−1}`。 -/
def vandermonde {n : Nat} (x : Fin n → R) : Mat n R :=
  fun i j => npow (x i) j.val

/-- `Π_{i<j} (xⱼ − xᵢ)`，依較小的指標分組遞迴：
    先提出 `Π_{j>0} (xⱼ − x₀)`，再對 `x₁, …, xₙ` 遞迴。 -/
def vandProd : (n : Nat) → (Fin n → R) → R
  | 0, _ => 1
  | n + 1, x => prodFin n (fun i => x i.succ - x 0) * vandProd n (fun i => x i.succ)

/-- 變換矩陣 `T`：上三角、對角線全 1、`T_{j−1,j} = −x₀`（其餘為 0）。
    右乘它相當於每行減去 `x₀` 倍的前一行。 -/
def vandTransform {n : Nat} (x : Fin (n + 1) → R) : Mat (n + 1) R :=
  fun i j => if j = i then 1 else if j.val = i.val + 1 then -x 0 else 0

/-- `det T = 1`：上三角且對角線全 1。 -/
theorem det_vandTransform {n : Nat} (x : Fin (n + 1) → R) :
    det (n + 1) (vandTransform x) = 1 := by
  rw [det_upper_triangular _ _ (fun i j hij => by
    unfold vandTransform
    rw [ite_eq_right (fun e => by rw [e] at hij; exact Nat.lt_irrefl _ hij),
      ite_eq_right (by omega)])]
  rw [← prodFin_one (n + 1)]
  congr 1; funext i
  unfold vandTransform; simp

/-- `V·T` 的元素：第 0 行全 1；第 `j + 1` 行是 `xᵢʲ (xᵢ − x₀)`。 -/
theorem vandermonde_mul_transform {n : Nat} (x : Fin (n + 1) → R)
    (i : Fin (n + 1)) : ∀ j : Fin (n + 1),
    (vandermonde x * vandTransform x) i j
      = if j = 0 then 1 else npow (x i) (j.val - 1) * (x i - x 0) := by
  intro j
  rw [mul_apply]
  -- 和裡只有第 `j` 項（`T` 對角線）與第 `j − 1` 項（`T` 上對角線）非零
  have hterm : ∀ k : Fin (n + 1), vandermonde x i k * vandTransform x k j
      = (if j = k then npow (x i) j.val else 0)
        + (if j.val = k.val + 1 then npow (x i) k.val * (-x 0) else 0) := by
    intro k
    show npow (x i) k.val * (if j = k then (1 : R) else if j.val = k.val + 1 then -x 0 else 0)
        = _
    by_cases h1 : j = k
    · subst h1; simp
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : j.val = k.val + 1
      · rw [ite_eq_left h2, ite_eq_left h2]; grind
      · rw [ite_eq_right h2, ite_eq_right h2]; grind
  rw [sumFin_congr _ hterm, sumFin_add, sumFin_ite]
  by_cases hj : j = 0
  · subst hj
    rw [ite_eq_left rfl]
    have hz : sumFin (n + 1) (fun k => if (0 : Fin (n + 1)).val = k.val + 1
        then npow (x i) k.val * (-x 0) else 0) = 0 := by
      have : (fun k : Fin (n + 1) => if (0 : Fin (n + 1)).val = k.val + 1
          then npow (x i) k.val * (-x 0) else (0 : R)) = fun _ => 0 := by
        funext k; rw [ite_eq_right (by simp)]
      rw [this, sumFin_zero]
    rw [hz]
    show (1 : R) + 0 = 1
    grind
  · rw [ite_eq_right hj]
    -- 第二個和只剩 `k = j − 1` 一項
    obtain ⟨j', rfl⟩ : ∃ j', j = j'.succ := ⟨j.pred hj, (Fin.succ_pred j hj).symm⟩
    have h2 : sumFin (n + 1) (fun k => if j'.succ.val = k.val + 1
        then npow (x i) k.val * (-x 0) else 0) = npow (x i) j'.val * (-x 0) := by
      show sumFin (n + 1) (fun k => if j'.succ.val = k.val + 1
          then npow (x i) k.val * (-x 0) else 0)
        = npow (x i) j'.castSucc.val * (-x 0)
      rw [← sumFin_ite (n + 1) j'.castSucc (fun k => npow (x i) k.val * (-x 0))]
      apply sumFin_congr; intro k
      by_cases hk : j'.castSucc = k
      · subst hk
        rw [ite_eq_left rfl, ite_eq_left (by simp)]
      · rw [ite_eq_right hk]
        by_cases h2 : j'.succ.val = k.val + 1
        · exfalso; apply hk; apply Fin.ext; show j'.val = k.val; simp only [Fin.val_succ] at h2; omega
        · rw [ite_eq_right h2]
    rw [h2]
    show npow (x i) j'.succ.val + npow (x i) j'.val * (-x 0)
        = npow (x i) (j'.succ.val - 1) * (x i - x 0)
    simp only [Fin.val_succ, Nat.add_sub_cancel]
    show npow (x i) j'.val * x i + npow (x i) j'.val * (-x 0) = _
    grind

/-- 對角矩陣 `diag(d)`。 -/
def diagMat {n : Nat} (d : Fin n → R) : Mat n R :=
  fun i j => if i = j then d i else 0

/-- `det (diag d) = Πᵢ dᵢ`。 -/
theorem det_diagMat {n : Nat} (d : Fin n → R) :
    det n (diagMat d) = prodFin n d := by
  rw [det_lower_triangular _ _ (fun i j hij => by
    show (if i = j then d i else (0 : R)) = 0
    exact ite_eq_right (fun e => by rw [e] at hij; exact Nat.lt_irrefl _ hij))]
  congr 1; funext i
  show (if i = i then d i else (0 : R)) = d i
  simp

/-- **Vandermonde 行列式**：`det (xᵢʲ) = Π_{i<j} (xⱼ − xᵢ)`。 -/
theorem det_vandermonde : ∀ (n : Nat) (x : Fin n → R),
    det n (vandermonde x) = vandProd n x
  | 0, _ => rfl
  | n + 1, x => by
    -- 右乘 `T` 不改變行列式
    have hdet : det (n + 1) (vandermonde x * vandTransform x) = det (n + 1) (vandermonde x) := by
      rw [det_mul, det_vandTransform]; grind
    rw [← hdet]
    -- 沿第 0 列展開：只有第 0 項非零
    show sumFin (n + 1) (fun j => npow (-1 : R) j.val
        * ((vandermonde x * vandTransform x) 0 j
          * det n (minor (vandermonde x * vandTransform x) j))) = _
    rw [sumFin_succ]
    have hz : sumFin n (fun j => npow (-1 : R) j.succ.val
        * ((vandermonde x * vandTransform x) 0 j.succ
          * det n (minor (vandermonde x * vandTransform x) j.succ))) = 0 := by
      rw [← sumFin_zero n]
      apply sumFin_congr; intro j
      rw [vandermonde_mul_transform x 0 j.succ, ite_eq_right (Fin.succ_ne_zero j)]
      grind
    rw [hz, add_zero, vandermonde_mul_transform x 0 0, ite_eq_left rfl]
    show npow (-1 : R) (0 : Fin (n + 1)).val * (1 * det n (minor (vandermonde x * vandTransform x) 0))
        = prodFin n (fun i => x i.succ - x 0) * vandProd n (fun i => x i.succ)
    -- 子式 = 對角矩陣 `diag(xᵢ₊₁ − x₀)` 乘上較小的 Vandermonde 矩陣
    have hminor : minor (vandermonde x * vandTransform x) 0
        = diagMat (fun i => x i.succ - x 0) * vandermonde (fun i => x i.succ) := by
      apply ext; intro i j
      show (vandermonde x * vandTransform x) i.succ (skip 0 j) = _
      have hskip : skip (0 : Fin (n + 1)) j = j.succ := by
        apply Fin.ext; rw [skip_val]; simp
      rw [hskip, vandermonde_mul_transform x i.succ j.succ, ite_eq_right (Fin.succ_ne_zero j),
        mul_apply]
      show npow (x i.succ) (j.succ.val - 1) * (x i.succ - x 0)
          = sumFin n (fun k => (if i = k then x i.succ - x 0 else 0) * npow (x k.succ) j.val)
      simp only [Fin.val_succ, Nat.add_sub_cancel]
      rw [mul_comm, ← sumFin_ite n i (fun k => (x k.succ - x 0) * npow (x k.succ) j.val)]
      apply sumFin_congr; intro k
      by_cases hk : i = k
      · rw [ite_eq_left hk, ite_eq_left hk, hk]
      · rw [ite_eq_right hk, ite_eq_right hk]; grind
    rw [hminor, det_mul, det_vandermonde n (fun i => x i.succ), det_diagMat]
    show npow (-1 : R) 0 * (1 * (_ * _)) = _ * _
    rw [npow_zero, show (One.one : R) = 1 from rfl]; grind

#print axioms cramer
#print axioms cramer_formula
#print axioms det_vandermonde

end Matrix

end Minilib
