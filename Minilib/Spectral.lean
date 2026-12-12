/-
# Minilib.Spectral

**實對稱矩陣的譜定理：存在標準正交特徵基**（線性代數）。
依賴 `SpectralPrep`（`ℝⁿ` 序列緊緻、Rayleigh 商最大值存在）；
公理不超出既有白名單（實數公理、完備性、排中律）。

證明路線（變分法 + 貪婪歸納）：
- `rayleigh_max`（Prep）給出單位球面 ∩ 已選特徵向量正交補上的
  Rayleigh 商最大值點 `u`；
- **最大值點是特徵向量**（`exists_eigenvector_orth`）：對與 `u` 及
  已選向量都正交的 `w`，沿 `u + t·w` 的二次型不等式
  `2tc ≤ t²K`（`∀ t`）迫使 `c = ⟨w, Au⟩ = 0`
  （`eq_zero_of_forall_le`）；取 `w = Au − λu` 得 `Au = λu`；
- 對已選個數 `m ≤ n` 歸納，逐個添加特徵向量
  （`exists_orthonormal_eigenfamily`），`m = n` 即主定理
  **`spectral_theorem`**。

注意：陳述是「`n` 個兩兩正交的單位特徵向量存在」；
未另外證明它們張成整個 `ℝⁿ`（維度論證），也未給對角化矩陣形式。
-/

import Minilib.SpectralPrep

set_option autoImplicit false

namespace Minilib

namespace Spectral

open Ring CommRing Field LinearOrderedField Matrix GaussElim GramSchmidt

variable {n : Nat} {A : Fin n → Fin n → Real}

/-- 二次型的齊次性：`⟨cx, A(cx)⟩ = c²⟨x, Ax⟩`。 -/
theorem quad_vsmul (c : Real) (x : Vec n) :
    quad A (vsmul c x) = c * c * quad A x := by
  unfold quad
  rw [mulVec_vsmul, dot_smul_left, dot_vsmul]; grind

/-- 沿 `u + t·w` 的二次型展開（`A` 對稱）。 -/
theorem quad_vadd_vsmul (hA : Symm A) (u w : Vec n) (t : Real) :
    quad A (vadd u (vsmul t w))
      = quad A u + 2 * t * dot w (mulVec A u) + t * t * quad A w := by
  have hsymm : dot u (mulVec A w) = dot w (mulVec A u) :=
    dot_mulVec_symm hA u w
  unfold quad
  rw [mulVec_vadd, mulVec_vsmul, dot_add_left, dot_vadd, dot_vadd,
    dot_smul_left, dot_vsmul, dot_smul_left, dot_vsmul, hsymm]
  grind

/-- 沿 `u + t·w` 的範數平方展開（`u` 單位、`w ⊥ u`）。 -/
theorem dot_vadd_vsmul_self {u w : Vec n} (hu : dot u u = 1)
    (horth : dot w u = 0) (t : Real) :
    dot (vadd u (vsmul t w)) (vadd u (vsmul t w))
      = 1 + t * t * dot w w := by
  have hcomm : dot u w = 0 := by rw [dot_comm]; exact horth
  rw [dot_add_left, dot_vadd, dot_vadd, dot_smul_left, dot_vsmul,
    dot_smul_left, dot_vsmul, hu, horth, hcomm]
  grind

/-- **變分引理**：`∀ t, 2tc ≤ t²K` 迫使 `c = 0`
（取 `t = c/(|K|+1)`）。 -/
theorem eq_zero_of_forall_le {c K : Real}
    (h : ∀ t : Real, 2 * t * c ≤ t * t * K) : c = 0 := by
  cases em (c = 0) with
  | inl h0 => exact h0
  | inr hc =>
    exfalso
    obtain ⟨D, hD⟩ : ∃ D : Real, D = abs K + 1 := ⟨_, rfl⟩
    have hDpos : 0 < D := by
      rw [hD]; have := abs_nonneg K; grind
    have h1 := h (c * inv D)
    have h2 := mul_le_mul_right h1
      (le_of_lt (mul_pos hDpos hDpos))
    have e : inv D * D = 1 := inv_mul_cancel D (Ne.symm hDpos.right)
    have hLHS : (2 * (c * inv D) * c) * (D * D) = 2 * c * c * D := by grind
    have hRHS : ((c * inv D) * (c * inv D) * K) * (D * D) = c * c * K := by
      grind
    rw [hLHS, hRHS] at h2
    have hcc : 0 < c * c := by
      cases em (0 < c) with
      | inl hpos => exact mul_pos hpos hpos
      | inr hpos =>
        have hneg : c < 0 := by
          cases em (c < 0) with
          | inl hlt => exact hlt
          | inr hlt =>
            exfalso; apply hc
            exact le_antisymm _ _ (le_of_not_lt hpos) (le_of_not_lt hlt)
        exact mul_pos_of_neg hneg hneg
    have h3 : 2 * D ≤ K := by
      cases em (2 * D ≤ K) with
      | inl hle => exact hle
      | inr hle =>
        exfalso
        have hlt : K < 2 * D := lt_of_not_ge hle
        have hmul := mul_lt_mul_left hlt hcc
        grind
    have hK : K ≤ abs K := le_abs_self K
    rw [hD] at h3
    have := abs_nonneg K
    grind

/-- **最大值點是特徵向量**：在已選特徵向量 `f 0, …, f (m-1)`
（`m < n`）的正交補中，存在單位特徵向量且與它們都正交。 -/
theorem exists_eigenvector_orth (hA : Symm A) {m : Nat} (hmn : m < n)
    (f : Nat → Vec n) (lamf : Nat → Real)
    (hf : ∀ i, i < m → mulVec A (f i) = vsmul (lamf i) (f i)) :
    ∃ u : Vec n, ∃ lam : Real, dot u u = 1 ∧
      (∀ i, i < m → dot u (f i) = 0) ∧ mulVec A u = vsmul lam u := by
  obtain ⟨u, hu, horth, hmax⟩ := rayleigh_max A hmn f
  refine ⟨u, quad A u, hu, horth, ?_⟩
  -- 縮放形式的最大性：正交於 `f` 的任意 `y` 滿足 `⟨y,Ay⟩ ≤ λ⟨y,y⟩`
  have hscaled : ∀ y : Vec n, (∀ i, i < m → dot y (f i) = 0) →
      quad A y ≤ quad A u * dot y y := by
    intro y hy
    cases em (y = vzero) with
    | inl hy0 =>
      subst hy0
      unfold quad
      rw [mulVec_vzero, dot_vzero]; grind
    | inr hy0 =>
      have hnorm : norm y ≠ 0 := Ne.symm (norm_pos hy0).right
      have h1 := hmax (normalize y) (dot_normalize_self hy0) (fun i hi => by
        unfold normalize
        rw [dot_smul_left, hy i hi]; grind)
      rw [show normalize y = vsmul (inv (norm y)) y from rfl,
        quad_vsmul] at h1
      have h2 := mul_le_mul_right h1
        (le_of_lt (mul_pos (norm_pos hy0) (norm_pos hy0)))
      have e : inv (norm y) * norm y = 1 := inv_mul_cancel _ hnorm
      have hLHS : (inv (norm y) * inv (norm y) * quad A y)
          * (norm y * norm y) = quad A y := by grind
      have hRHS : quad A u * (norm y * norm y) = quad A u * dot y y := by
        rw [norm_mul_self]
      rw [hLHS, hRHS] at h2
      exact h2
  -- 變分條件：`w ⊥ u` 且 `w ⊥ f i` ⇒ `⟨w, Au⟩ = 0`
  have hvar : ∀ w : Vec n, dot w u = 0 →
      (∀ i, i < m → dot w (f i) = 0) → dot w (mulVec A u) = 0 := by
    intro w hwu hwf
    apply eq_zero_of_forall_le (K := quad A u * dot w w - quad A w)
    intro t
    have hle := hscaled (vadd u (vsmul t w)) (fun i hi => by
      rw [dot_add_left, dot_smul_left, horth i hi, hwf i hi]; grind)
    rw [quad_vadd_vsmul hA, dot_vadd_vsmul_self hu hwu] at hle
    grind
  -- 取 `w = Au − λu`，證 `w = 0`
  let w : Vec n := vsub (mulVec A u) (vsmul (quad A u) u)
  have hwu : dot w u = 0 := by
    show dot (vsub (mulVec A u) (vsmul (quad A u) u)) u = 0
    rw [dot_sub_left, dot_smul_left, hu]
    unfold quad
    rw [dot_comm u (mulVec A u)]; grind
  have hwf : ∀ i, i < m → dot w (f i) = 0 := by
    intro i hi
    show dot (vsub (mulVec A u) (vsmul (quad A u) u)) (f i) = 0
    rw [dot_sub_left, dot_smul_left, horth i hi]
    have h1 : dot (mulVec A u) (f i) = dot u (mulVec A (f i)) := by
      rw [dot_comm (mulVec A u) (f i), dot_mulVec_symm hA (f i) u]
    rw [h1, hf i hi, dot_vsmul, horth i hi]; grind
  have hwdot : dot w w = 0 := by
    have h1 := hvar w hwu hwf
    have h2 : mulVec A u = vadd w (vsmul (quad A u) u) := by
      funext j
      show mulVec A u j = w j + quad A u * u j
      show mulVec A u j
          = (mulVec A u j - quad A u * u j) + quad A u * u j
      grind
    rw [h2, dot_vadd, dot_vsmul, hwu] at h1
    grind
  have hw0 : w = vzero := eq_zero_of_dot_self_eq_zero hwdot
  funext j
  have hj := congrFun hw0 j
  show mulVec A u j = quad A u * u j
  have hj' : mulVec A u j - quad A u * u j = 0 := hj
  grind

/-- **貪婪歸納**：`m ≤ n` 時存在 `m` 個兩兩正交的單位特徵向量。 -/
theorem exists_orthonormal_eigenfamily (hA : Symm A) :
    ∀ m : Nat, m ≤ n → ∃ f : Nat → Vec n, ∃ lam : Nat → Real,
      (∀ i, i < m → dot (f i) (f i) = 1) ∧
      (∀ i j, i < m → j < m → i ≠ j → dot (f i) (f j) = 0) ∧
      (∀ i, i < m → mulVec A (f i) = vsmul (lam i) (f i))
  | 0, _ => ⟨fun _ => vzero, fun _ => 0,
      fun i hi => absurd hi (Nat.not_lt_zero i),
      fun i _ hi => absurd hi (Nat.not_lt_zero i),
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | m + 1, hm => by
    obtain ⟨f, lam, hunit, horth, heig⟩ :=
      exists_orthonormal_eigenfamily hA m (by omega)
    obtain ⟨u, mu, hu, huorth, hueig⟩ :=
      exists_eigenvector_orth hA (by omega) f lam heig
    refine ⟨fun i => if i = m then u else f i,
      fun i => if i = m then mu else lam i, ?_, ?_, ?_⟩
    · intro i hi
      show dot (if i = m then u else f i) (if i = m then u else f i) = 1
      cases em (i = m) with
      | inl rfl => rw [ite_eq_left rfl]; exact hu
      | inr hne =>
        rw [ite_eq_right hne]
        exact hunit i (by omega)
    · intro i j hi hj hij
      show dot (if i = m then u else f i) (if j = m then u else f j) = 0
      cases em (i = m) with
      | inl heq =>
        rw [ite_eq_left heq,
          ite_eq_right (fun h => hij (heq.trans h.symm))]
        exact huorth j (by omega)
      | inr hi' =>
        cases em (j = m) with
        | inl rfl =>
          rw [ite_eq_right hi', ite_eq_left rfl, dot_comm]
          exact huorth i (by omega)
        | inr hj' =>
          rw [ite_eq_right hi', ite_eq_right hj']
          exact horth i j (by omega) (by omega) hij
    · intro i hi
      show mulVec A (if i = m then u else f i)
          = vsmul (if i = m then mu else lam i) (if i = m then u else f i)
      cases em (i = m) with
      | inl heq =>
        rw [ite_eq_left heq, ite_eq_left heq]; exact hueig
      | inr hne =>
        rw [ite_eq_right hne, ite_eq_right hne]
        exact heig i (by omega)

/-- **譜定理**：實對稱矩陣有標準正交特徵基——
存在 `e : Fin n → Vec n` 與特徵值 `lam`，使 `e` 標準正交且
每個 `e k` 是特徵值 `lam k` 的特徵向量。 -/
theorem spectral_theorem (hA : Symm A) :
    ∃ e : Fin n → Vec n, ∃ lam : Fin n → Real,
      (∀ i j, dot (e i) (e j) = if i = j then 1 else 0) ∧
      ∀ k, mulVec A (e k) = vsmul (lam k) (e k) := by
  obtain ⟨f, lam, hunit, horth, heig⟩ :=
    exists_orthonormal_eigenfamily hA n (Nat.le_refl n)
  refine ⟨fun k => f k.val, fun k => lam k.val, fun i j => ?_,
    fun k => heig k.val k.isLt⟩
  show dot (f i.val) (f j.val) = if i = j then 1 else 0
  cases em (i = j) with
  | inl heq => subst heq; rw [ite_eq_left rfl]; exact hunit i.val i.isLt
  | inr hne =>
    rw [ite_eq_right hne]
    exact horth i.val j.val i.isLt j.isLt
      (fun h => hne (Fin.ext h))

#print axioms rayleigh_max
#print axioms exists_eigenvector_orth
#print axioms spectral_theorem

end Spectral

end Minilib
