/-
# Minilib.HyperbolicTriangle

**雙曲三角形角和 `< π`**（非歐幾何 (3)，Poincaré 上半平面）。
依賴 `HyperbolicDist`（距離公式與三角不等式）；公理不超出既有白名單。

- `dir p q`：測地線 `p q` 在 `p` 處的切方向（半圓／垂直線統一公式）；
  `angleAt p q r ∈ [0, π]` 是兩切方向的夾角（模型共形，雙曲角 = 歐氏角）。
- **雙曲餘弦定律**：`cos A = (cosh b cosh c − cosh a)/(sinh b sinh c)`，
  `sin A = S/(sinh b sinh c)`，其中
  `S² = 1 + 2 cosh a cosh b cosh c − cosh²a − cosh²b − cosh²c`（`heronS`）。
- **角和 `< π`**（`angle_sum_lt_pi`）：非退化三角形（`cross2 (dir A B) (dir A C) ≠ 0`）
  三內角和嚴格小於 `π`，即虧格 `π − (A + B + C) > 0`。
  證明：`cos(A+B) + cos C = (cosh c − 1) S²/(sinh a sinh b sinh² c) > 0`
  與 `cos` 在 `[0, π]` 嚴格遞減。
-/

import Minilib.HyperbolicDist

set_option autoImplicit false

namespace Minilib

namespace Hyperbolic

open LinearOrderedField Ring CommRing Field Real RealAnalysis Trig Series Exp Log

/-- 測地線 `p q` 在 `p` 處的切方向（半圓與垂直線的統一公式，指向 `q`）。 -/
noncomputable def dir (p q : Real × Real) : Real × Real :=
  (2 * p.2 * (q.1 - p.1), (q.1 - p.1) * (q.1 - p.1) + q.2 * q.2 - p.2 * p.2)

noncomputable def dot2 (u v : Real × Real) : Real := u.1 * v.1 + u.2 * v.2

noncomputable def cross2 (u v : Real × Real) : Real := u.1 * v.2 - u.2 * v.1

noncomputable def normSq2 (u : Real × Real) : Real := u.1 * u.1 + u.2 * u.2

theorem dir_ne_zero {p q : Real × Real} (hp : 0 < p.2) (hq : 0 < q.2)
    (h : p ≠ q) : dir p q ≠ (0, 0) := by
  intro e
  unfold dir at e
  have e1 : 2 * p.2 * (q.1 - p.1) = 0 := congrArg Prod.fst e
  have e2 : (q.1 - p.1) * (q.1 - p.1) + q.2 * q.2 - p.2 * p.2 = 0 :=
    congrArg Prod.snd e
  have hdx : q.1 - p.1 = 0 := by
    cases mul_eq_zero _ _ e1 with
    | inl e' => grind
    | inr e' => exact e'
  apply h
  have hdy : q.2 = p.2 := by
    have hsq : q.2 * q.2 = p.2 * p.2 := by grind
    cases em (q.2 = p.2) with
    | inl e' => exact e'
    | inr e' =>
      exfalso
      have : (q.2 - p.2) * (q.2 + p.2) = 0 := by grind
      cases mul_eq_zero _ _ this with
      | inl e'' => grind
      | inr e'' => grind
  exact Prod.ext (by grind) (by grind)

theorem normSq2_pos {u : Real × Real} (h : u ≠ (0, 0)) : 0 < normSq2 u := by
  unfold normSq2
  have h1 := sq_nonneg u.1
  have h2 := sq_nonneg u.2
  refine ⟨by grind, fun e => h ?_⟩
  have e1 : u.1 = 0 := by
    cases em (u.1 = 0) with
    | inl e' => exact e'
    | inr e' =>
      exfalso
      have : 0 < u.1 * u.1 := by
        cases em (0 < u.1) with
        | inl hg => exact mul_pos hg hg
        | inr hl => exact mul_pos_of_neg (by grind) (by grind)
      grind
  have e2 : u.2 = 0 := by
    cases em (u.2 = 0) with
    | inl e' => exact e'
    | inr e' =>
      exfalso
      have : 0 < u.2 * u.2 := by
        cases em (0 < u.2) with
        | inl hg => exact mul_pos hg hg
        | inr hl => exact mul_pos_of_neg (by grind) (by grind)
      grind
  exact Prod.ext e1 e2

/-- `[0, π]` 上 `cos` 取遍 `[-1, 1]`（IVT）。 -/
theorem exists_cos_eq {t : Real} (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    ∃ θ, 0 ≤ θ ∧ θ ≤ pi ∧ cos θ = t := by
  obtain ⟨θ, h0, hπ, hc⟩ := IVT (f := fun x => -cos x) (c := -t)
    (le_of_lt pi_pos)
    (fun x _ _ => continuousAt_neg (continuousAt_of_deriv (deriv_cos x)))
    (by show -cos 0 ≤ -t; rw [cos_zero]; grind)
    (by show -t ≤ -cos pi; rw [cos_pi]; grind)
  exact ⟨θ, h0, hπ, by grind⟩

open scoped Classical in
/-- 反餘弦：`[-1, 1]` 上取 `[0, π]` 中的原像（區間外為 `0`）。 -/
noncomputable def arccos (t : Real) : Real :=
  if h : (-1 : Real) ≤ t ∧ t ≤ 1 then Classical.choose (exists_cos_eq h.1 h.2) else 0

theorem arccos_spec {t : Real} (h1 : (-1 : Real) ≤ t) (h2 : t ≤ 1) :
    0 ≤ arccos t ∧ arccos t ≤ pi ∧ cos (arccos t) = t := by
  unfold arccos
  rw [dite_eq_left ⟨h1, h2⟩]
  exact Classical.choose_spec (exists_cos_eq h1 h2)

/-- `(0, π)` 上 `sin > 0`。 -/
theorem sin_pos_of_lt_pi {x : Real} (h0 : 0 < x) (hx : x < pi) : 0 < sin x := by
  have hnn := sin_nonneg_of_le_pi (le_of_lt h0) (le_of_lt hx)
  refine ⟨hnn, fun e => ?_⟩
  -- `sin x = 0 ⇒ cos²x = 1`；但 `cos` 在 `(0, π)` 內嚴格介於 `-1, 1`
  have hss := sin_sq_add_cos_sq x
  rw [← e] at hss
  have hcos : cos x * cos x = 1 := by grind
  have hmono := sin_strictMono (X := halfPi)
    (fun t ht h => cos_pos_of_lt_halfPi (le_of_lt ht) h)
  cases em (x ≤ halfPi) with
  | inl hle =>
    have h1 : sin 0 < sin x := hmono 0 x (le_refl 0) ⟨le_of_lt h0, by grind⟩ hle
    rw [sin_zero] at h1
    grind
  | inr hle =>
    have hu : sin x = cos (x - halfPi) := by
      rw [show x = halfPi + (x - halfPi) by grind, (sin_add_cos_add halfPi _).1,
        sin_halfPi, cos_halfPi]
      grind
    have hlt : x - halfPi < halfPi := by unfold pi at hx; grind
    have hpos := cos_pos_of_lt_halfPi (by grind : (0:Real) ≤ x - halfPi) hlt
    grind

/-- **`cos` 在 `[0, π]` 上嚴格遞減**。 -/
theorem cos_strictAnti {x y : Real} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ pi) :
    cos y < cos x := by
  obtain ⟨c, hc1, hc2, hc⟩ := mvt_sub (f := cos) (f' := fun t => -sin t)
    (continuousOn_cos 0 pi) (fun t _ _ => deriv_cos t) hx hxy hy
  have hs : 0 < sin c := sin_pos_of_lt_pi (by grind) (by grind)
  have hpos : (0:Real) < sin c * (y - x) := mul_pos hs (by grind)
  grind

/-- 頂點 `p` 處的雙曲角：測地線 `pq`、`pr` 切方向的夾角（模型共形）。 -/
noncomputable def angleAt (p q r : Real × Real) : Real :=
  arccos (dot2 (dir p q) (dir p r)
    * inv (sqrt (normSq2 (dir p q)) * sqrt (normSq2 (dir p r))))

theorem dot2_sq_le (u v : Real × Real) :
    dot2 u v * dot2 u v ≤ normSq2 u * normSq2 v := by
  unfold dot2 normSq2
  have h := lagrange u.1 u.2 v.1 v.2
  have hnn := sq_nonneg (u.1 * v.2 - u.2 * v.1)
  grind

theorem angleAt_spec {p q r : Real × Real} (hp : 0 < p.2) (hq : 0 < q.2)
    (hr : 0 < r.2) (hpq : p ≠ q) (hpr : p ≠ r) :
    0 ≤ angleAt p q r ∧ angleAt p q r ≤ pi ∧
    cos (angleAt p q r) = dot2 (dir p q) (dir p r)
      * inv (sqrt (normSq2 (dir p q)) * sqrt (normSq2 (dir p r))) := by
  have h1 : 0 < normSq2 (dir p q) := normSq2_pos (dir_ne_zero hp hq hpq)
  have h2 : 0 < normSq2 (dir p r) := normSq2_pos (dir_ne_zero hp hr hpr)
  have hden : (0:Real) < sqrt (normSq2 (dir p q)) * sqrt (normSq2 (dir p r)) := by
    apply mul_pos
    · exact ⟨sqrt_nonneg _, fun e => by
        have := mul_self_sqrt (le_of_lt h1)
        rw [← e] at this; grind⟩
    · exact ⟨sqrt_nonneg _, fun e => by
        have := mul_self_sqrt (le_of_lt h2)
        rw [← e] at this; grind⟩
  have hcs := dot2_sq_le (dir p q) (dir p r)
  have hsq : (dot2 (dir p q) (dir p r)
      * inv (sqrt (normSq2 (dir p q)) * sqrt (normSq2 (dir p r))))
      * (dot2 (dir p q) (dir p r)
      * inv (sqrt (normSq2 (dir p q)) * sqrt (normSq2 (dir p r)))) ≤ 1 := by
    have hi : (sqrt (normSq2 (dir p q)) * sqrt (normSq2 (dir p r)))
        * inv (sqrt (normSq2 (dir p q)) * sqrt (normSq2 (dir p r))) = 1 :=
      mul_inv_cancel _ (Ne.symm hden.2)
    have hs1 : sqrt (normSq2 (dir p q)) * sqrt (normSq2 (dir p q))
        = normSq2 (dir p q) := mul_self_sqrt (le_of_lt h1)
    have hs2 : sqrt (normSq2 (dir p r)) * sqrt (normSq2 (dir p r))
        = normSq2 (dir p r) := mul_self_sqrt (le_of_lt h2)
    generalize dot2 (dir p q) (dir p r) = D at hcs
    generalize normSq2 (dir p q) = A at hcs hs1 h1 hi
    generalize normSq2 (dir p r) = B at hcs hs2 h2 hi
    generalize sqrt A = a at hi hs1
    generalize sqrt B = b at hi hs2
    generalize inv (a * b) = w at hi
    have key : (1 - (D * w) * (D * w)) * (A * B) ≥ 0 := by
      have e1 : (D * w) * (D * w) * (A * B) = D * D := by
        calc (D * w) * (D * w) * (A * B)
            = (D * D) * ((a * b) * w) * ((a * b) * w) := by
              rw [← hs1, ← hs2]; grind
          _ = D * D := by rw [hi]; grind
      grind
    cases em ((D * w) * (D * w) ≤ 1) with
    | inl e => exact e
    | inr e =>
      exfalso
      have := mul_pos (show (0:Real) < (D * w) * (D * w) - 1 by grind)
        (show (0:Real) < A * B from mul_pos h1 h2)
      grind
  have habs : (-1 : Real) ≤ dot2 (dir p q) (dir p r)
        * inv (sqrt (normSq2 (dir p q)) * sqrt (normSq2 (dir p r)))
      ∧ dot2 (dir p q) (dir p r)
        * inv (sqrt (normSq2 (dir p q)) * sqrt (normSq2 (dir p r))) ≤ 1 := by
    constructor
    · cases em ((-1 : Real) ≤ dot2 (dir p q) (dir p r)
          * inv (sqrt (normSq2 (dir p q)) * sqrt (normSq2 (dir p r)))) with
      | inl e => exact e
      | inr e =>
        exfalso
        have hpos : (0:Real) < (-(dot2 (dir p q) (dir p r)
            * inv (sqrt (normSq2 (dir p q)) * sqrt (normSq2 (dir p r))))) - 1 := by
          grind
        have hprod := mul_pos hpos (show (0:Real) <
            (-(dot2 (dir p q) (dir p r)
            * inv (sqrt (normSq2 (dir p q)) * sqrt (normSq2 (dir p r))))) + 1 by grind)
        grind
    · cases em (dot2 (dir p q) (dir p r)
          * inv (sqrt (normSq2 (dir p q)) * sqrt (normSq2 (dir p r))) ≤ 1) with
      | inl e => exact e
      | inr e =>
        exfalso
        have hprod := mul_pos (show (0:Real) < dot2 (dir p q) (dir p r)
            * inv (sqrt (normSq2 (dir p q)) * sqrt (normSq2 (dir p r))) - 1 by grind)
          (show (0:Real) < dot2 (dir p q) (dir p r)
            * inv (sqrt (normSq2 (dir p q)) * sqrt (normSq2 (dir p r))) + 1 by grind)
        grind
  unfold angleAt
  exact arccos_spec habs.1 habs.2

theorem sinhDist_pos_of_ne {z w : Real × Real} (hz : 0 < z.2) (hw : 0 < w.2)
    (h : z ≠ w) : 0 < sinhDist z w := by
  have h1 := one_lt_coshDist hz hw h
  have h2 : (0:Real) < coshDist z w * coshDist z w - 1 := by
    have h3 : (1:Real) * coshDist z w < coshDist z w * coshDist z w :=
      mul_lt_mul_right h1 (by grind)
    grind
  unfold sinhDist
  exact ⟨sqrt_nonneg _, fun e => by
    have h4 := mul_self_sqrt (le_of_lt h2)
    rw [← e] at h4
    grind⟩

/-- `|dir A B|² = |A − B|² · |A − B̄|²`（`B̄` 為共軛反射）。 -/
theorem normSq2_dir (A B : Real × Real) :
    normSq2 (dir A B)
      = dsq A B * ((B.1 - A.1) * (B.1 - A.1) + (B.2 + A.2) * (B.2 + A.2)) := by
  unfold normSq2 dir dsq
  grind

/-- **`|dir A B| = 2 Im A · Im B · sinh (hdist A B)`**。 -/
theorem sqrt_normSq2_dir {A B : Real × Real} (hA : 0 < A.2) (hB : 0 < B.2) :
    sqrt (normSq2 (dir A B)) = 2 * A.2 * B.2 * sinhDist A B := by
  apply sqrt_eq_of (mul_nonneg
    (le_of_lt (mul_pos (mul_pos (show (0:Real) < 2 by grind) hA) hB))
    (sinhDist_nonneg A B))
  rw [normSq2_dir]
  have hs := sinhDist_sq hA hB
  unfold coshDist at hs
  unfold dsq at hs ⊢
  have hi : (2 * A.2 * B.2) * inv (2 * A.2 * B.2) = 1 :=
    mul_inv_cancel _ (Ne.symm (by have := mul_pos hA hB; grind : (0:Real) < 2 * A.2 * B.2).2)
  generalize A.1 = a at hs ⊢; generalize A.2 = b at hi hs hA
  generalize B.1 = c at hs ⊢; generalize B.2 = d at hi hs hB
  generalize inv (2 * b * d) = u at hi hs
  generalize sinhDist A B = s at hs ⊢
  have key : ((2 * b * d * s) * (2 * b * d * s)
      - ((a - c) * (a - c) + (b - d) * (b - d))
        * ((c - a) * (c - a) + (d + b) * (d + b))) = 0 := by
    have e1 : (2 * b * d) * (2 * b * d) * (s * s)
        = ((a - c) * (a - c) + (b - d) * (b - d))
          * ((c - a) * (c - a) + (d + b) * (d + b)) := by
      calc (2 * b * d) * (2 * b * d) * (s * s)
          = (2 * b * d) * (2 * b * d)
            * ((1 + ((a - c) * (a - c) + (b - d) * (b - d)) * u)
              * (1 + ((a - c) * (a - c) + (b - d) * (b - d)) * u) - 1) := by
            rw [hs]
        _ = ((a - c) * (a - c) + (b - d) * (b - d))
            * ((c - a) * (c - a) + (d + b) * (d + b)) := by
            have e2 : ((a - c) * (a - c) + (b - d) * (b - d)) * u * (2 * b * d)
                = (a - c) * (a - c) + (b - d) * (b - d) := by
              calc ((a - c) * (a - c) + (b - d) * (b - d)) * u * (2 * b * d)
                  = ((a - c) * (a - c) + (b - d) * (b - d)) * ((2 * b * d) * u) := by
                    grind
                _ = (a - c) * (a - c) + (b - d) * (b - d) := by rw [hi]; grind
            grind
    grind
  grind

/-- **切方向內積恆等式**（餘弦定律的分子）。 -/
theorem dot2_dir {A B C : Real × Real} (hA : 0 < A.2) (hB : 0 < B.2)
    (hC : 0 < C.2) :
    dot2 (dir A B) (dir A C)
      = 4 * A.2 * A.2 * B.2 * C.2
        * (coshDist A B * coshDist A C - coshDist B C) := by
  have hpoly : dot2 (dir A B) (dir A C)
      = 2 * A.2 * C.2 * dsq A B + 2 * A.2 * B.2 * dsq A C
        + dsq A B * dsq A C - 2 * A.2 * A.2 * dsq B C := by
    unfold dot2 dir dsq
    grind
  rw [hpoly]
  unfold coshDist dsq
  have hi1 : (2 * A.2 * B.2) * inv (2 * A.2 * B.2) = 1 :=
    mul_inv_cancel _ (Ne.symm (by have := mul_pos hA hB; grind : (0:Real) < 2 * A.2 * B.2).2)
  have hi2 : (2 * A.2 * C.2) * inv (2 * A.2 * C.2) = 1 :=
    mul_inv_cancel _ (Ne.symm (by have := mul_pos hA hC; grind : (0:Real) < 2 * A.2 * C.2).2)
  have hi3 : (2 * B.2 * C.2) * inv (2 * B.2 * C.2) = 1 :=
    mul_inv_cancel _ (Ne.symm (by have := mul_pos hB hC; grind : (0:Real) < 2 * B.2 * C.2).2)
  generalize A.1 = a; generalize A.2 = b at hi1 hi2 hA
  generalize B.1 = c; generalize B.2 = d at hi1 hi3 hB
  generalize C.1 = e; generalize C.2 = f at hi2 hi3 hC
  generalize inv (2 * b * d) = u at hi1
  generalize inv (2 * b * f) = v at hi2
  generalize inv (2 * d * f) = w at hi3
  have key : (2 * b * f * ((a - c) * (a - c) + (b - d) * (b - d))
      + 2 * b * d * ((a - e) * (a - e) + (b - f) * (b - f))
      + ((a - c) * (a - c) + (b - d) * (b - d))
        * ((a - e) * (a - e) + (b - f) * (b - f))
      - 2 * b * b * ((c - e) * (c - e) + (d - f) * (d - f))
      - 4 * b * b * d * f
        * ((1 + ((a - c) * (a - c) + (b - d) * (b - d)) * u)
          * (1 + ((a - e) * (a - e) + (b - f) * (b - f)) * v)
          - (1 + ((c - e) * (c - e) + (d - f) * (d - f)) * w))) = 0 := by
    have e1 : ((a - c) * (a - c) + (b - d) * (b - d)) * u * (2 * b * d)
        = (a - c) * (a - c) + (b - d) * (b - d) := by
      calc ((a - c) * (a - c) + (b - d) * (b - d)) * u * (2 * b * d)
          = ((a - c) * (a - c) + (b - d) * (b - d)) * ((2 * b * d) * u) := by grind
        _ = (a - c) * (a - c) + (b - d) * (b - d) := by rw [hi1]; grind
    have e2 : ((a - e) * (a - e) + (b - f) * (b - f)) * v * (2 * b * f)
        = (a - e) * (a - e) + (b - f) * (b - f) := by
      calc ((a - e) * (a - e) + (b - f) * (b - f)) * v * (2 * b * f)
          = ((a - e) * (a - e) + (b - f) * (b - f)) * ((2 * b * f) * v) := by grind
        _ = (a - e) * (a - e) + (b - f) * (b - f) := by rw [hi2]; grind
    have e3 : ((c - e) * (c - e) + (d - f) * (d - f)) * w * (2 * d * f)
        = (c - e) * (c - e) + (d - f) * (d - f) := by
      calc ((c - e) * (c - e) + (d - f) * (d - f)) * w * (2 * d * f)
          = ((c - e) * (c - e) + (d - f) * (d - f)) * ((2 * d * f) * w) := by grind
        _ = (c - e) * (c - e) + (d - f) * (d - f) := by rw [hi3]; grind
    have f1 : 4 * b * b * d * f
        * (((a - c) * (a - c) + (b - d) * (b - d)) * u)
        = 2 * b * f * ((a - c) * (a - c) + (b - d) * (b - d)) := by
      calc 4 * b * b * d * f * (((a - c) * (a - c) + (b - d) * (b - d)) * u)
          = (2 * b * f) * (((a - c) * (a - c) + (b - d) * (b - d)) * u * (2 * b * d)) := by
            grind
        _ = 2 * b * f * ((a - c) * (a - c) + (b - d) * (b - d)) := by rw [e1]
    have f2 : 4 * b * b * d * f
        * (((a - e) * (a - e) + (b - f) * (b - f)) * v)
        = 2 * b * d * ((a - e) * (a - e) + (b - f) * (b - f)) := by
      calc 4 * b * b * d * f * (((a - e) * (a - e) + (b - f) * (b - f)) * v)
          = (2 * b * d) * (((a - e) * (a - e) + (b - f) * (b - f)) * v * (2 * b * f)) := by
            grind
        _ = 2 * b * d * ((a - e) * (a - e) + (b - f) * (b - f)) := by rw [e2]
    have f3 : 4 * b * b * d * f
        * (((a - c) * (a - c) + (b - d) * (b - d)) * u
          * (((a - e) * (a - e) + (b - f) * (b - f)) * v))
        = ((a - c) * (a - c) + (b - d) * (b - d))
          * ((a - e) * (a - e) + (b - f) * (b - f)) := by
      calc 4 * b * b * d * f
            * (((a - c) * (a - c) + (b - d) * (b - d)) * u
              * (((a - e) * (a - e) + (b - f) * (b - f)) * v))
          = (((a - c) * (a - c) + (b - d) * (b - d)) * u * (2 * b * d))
            * (((a - e) * (a - e) + (b - f) * (b - f)) * v * (2 * b * f)) := by grind
        _ = ((a - c) * (a - c) + (b - d) * (b - d))
            * ((a - e) * (a - e) + (b - f) * (b - f)) := by rw [e1, e2]
    have f4 : 4 * b * b * d * f
        * (((c - e) * (c - e) + (d - f) * (d - f)) * w)
        = 2 * b * b * ((c - e) * (c - e) + (d - f) * (d - f)) := by
      calc 4 * b * b * d * f * (((c - e) * (c - e) + (d - f) * (d - f)) * w)
          = (2 * b * b) * (((c - e) * (c - e) + (d - f) * (d - f)) * w * (2 * d * f)) := by
            grind
        _ = 2 * b * b * ((c - e) * (c - e) + (d - f) * (d - f)) := by rw [e3]
    grind
  grind

/-- **雙曲餘弦定律**：
`cos A = (cosh b cosh c − cosh a)/(sinh b sinh c)`（`a = BC, b = CA, c = AB`）。 -/
theorem cos_angleAt {A B C : Real × Real} (hA : 0 < A.2) (hB : 0 < B.2)
    (hC : 0 < C.2) (hAB : A ≠ B) (hAC : A ≠ C) :
    cos (angleAt A B C)
      = (coshDist A B * coshDist A C - coshDist B C)
        * inv (sinhDist A B * sinhDist A C) := by
  have hspec := (angleAt_spec hA hB hC hAB hAC).2.2
  rw [hspec, dot2_dir hA hB hC, sqrt_normSq2_dir hA hB, sqrt_normSq2_dir hA hC]
  have hs1 : 0 < sinhDist A B := sinhDist_pos_of_ne hA hB hAB
  have hs2 : 0 < sinhDist A C := sinhDist_pos_of_ne hA hC hAC
  have hk : (0:Real) < 4 * A.2 * A.2 * B.2 * C.2 :=
    mul_pos (mul_pos (mul_pos (mul_pos (show (0:Real) < 4 by grind) hA) hA) hB) hC
  rw [show 2 * A.2 * B.2 * sinhDist A B * (2 * A.2 * C.2 * sinhDist A C)
      = (4 * A.2 * A.2 * B.2 * C.2) * (sinhDist A B * sinhDist A C) by
    generalize sinhDist A B = s
    generalize sinhDist A C = t
    generalize A.2 = b
    generalize B.2 = d
    generalize C.2 = f
    grind]
  -- 通用消去：`k·N·inv(k·(s·t)) = N·inv(s·t)`
  have hi1 : (sinhDist A B * sinhDist A C) * inv (sinhDist A B * sinhDist A C) = 1 :=
    mul_inv_cancel _ (Ne.symm (mul_pos hs1 hs2).2)
  have hi2 : ((4 * A.2 * A.2 * B.2 * C.2) * (sinhDist A B * sinhDist A C))
      * inv ((4 * A.2 * A.2 * B.2 * C.2) * (sinhDist A B * sinhDist A C)) = 1 :=
    mul_inv_cancel _ (Ne.symm (mul_pos hk (mul_pos hs1 hs2)).2)
  generalize coshDist A B * coshDist A C - coshDist B C = N
  generalize sinhDist A B * sinhDist A C = m at hi1 hi2
  generalize 4 * A.2 * A.2 * B.2 * C.2 = k at hi2 hk
  generalize inv (k * m) = w at hi2
  generalize inv m = w' at hi1
  have key : (k * N * w - N * w') * m = 0 := by
    calc (k * N * w - N * w') * m
        = N * ((k * m) * w) - N * (m * w') := by grind
      _ = 0 := by rw [hi2, hi1]; grind
  cases mul_eq_zero _ _ key with
  | inl e => grind
  | inr e => grind

/-- Heron 量 `S = √(1 + 2 cosh a cosh b cosh c − cosh²a − cosh²b − cosh²c)`。 -/
noncomputable def heronS (A B C : Real × Real) : Real :=
  sqrt (1 + 2 * coshDist B C * coshDist C A * coshDist A B
    - coshDist B C * coshDist B C - coshDist C A * coshDist C A
    - coshDist A B * coshDist A B)

theorem heronS_nonneg (A B C : Real × Real) : 0 ≤ heronS A B C := sqrt_nonneg _

/-- **正弦定律（Heron 形式）**：`sin A = S/(sinh b sinh c)`。 -/
theorem sin_angleAt {A B C : Real × Real} (hA : 0 < A.2) (hB : 0 < B.2)
    (hC : 0 < C.2) (hAB : A ≠ B) (hAC : A ≠ C) :
    sin (angleAt A B C)
      = heronS A B C * inv (sinhDist A B * sinhDist A C) := by
  have hspec := angleAt_spec hA hB hC hAB hAC
  have hcos := cos_angleAt hA hB hC hAB hAC
  have hs1 : 0 < sinhDist A B := sinhDist_pos_of_ne hA hB hAB
  have hs2 : 0 < sinhDist A C := sinhDist_pos_of_ne hA hC hAC
  have hsin_nonneg : 0 ≤ sin (angleAt A B C) :=
    sin_nonneg_of_le_pi hspec.1 hspec.2.1
  -- `(sin A · sinh b sinh c)² = S²` 的右邊表達式
  have hkey : (sin (angleAt A B C) * (sinhDist A B * sinhDist A C))
        * (sin (angleAt A B C) * (sinhDist A B * sinhDist A C))
      = 1 + 2 * coshDist B C * coshDist C A * coshDist A B
        - coshDist B C * coshDist B C - coshDist C A * coshDist C A
        - coshDist A B * coshDist A B := by
    have hss := sin_sq_add_cos_sq (angleAt A B C)
    rw [hcos] at hss
    have hsb := sinhDist_sq hA hB
    have hsc := sinhDist_sq hA hC
    have hv : coshDist C A = coshDist A C := coshDist_comm C A
    have hi : (sinhDist A B * sinhDist A C)
        * inv (sinhDist A B * sinhDist A C) = 1 :=
      mul_inv_cancel _ (Ne.symm (mul_pos hs1 hs2).2)
    generalize sin (angleAt A B C) = σ at hss
    generalize coshDist A B = w at hss hsb
    generalize coshDist A C = v at hss hsc hv
    generalize coshDist B C = u at hss ⊢
    generalize sinhDist A B = sw at hsb hi hs1 hss
    generalize sinhDist A C = sv at hsc hi hs2 hss
    generalize inv (sw * sv) = t at hi hss
    rw [hv]
    have e1 : (σ * (sw * sv)) * (σ * (sw * sv))
        = (sw * sw) * (sv * sv) - (w * v - u) * (w * v - u) := by
      have e2 : ((w * v - u) * t) * ((w * v - u) * t) * ((sw * sv) * (sw * sv))
          = (w * v - u) * (w * v - u) := by
        calc ((w * v - u) * t) * ((w * v - u) * t) * ((sw * sv) * (sw * sv))
            = ((w * v - u) * (w * v - u)) * (((sw * sv) * t) * ((sw * sv) * t)) := by
              grind
          _ = (w * v - u) * (w * v - u) := by rw [hi]; grind
      have e3 : (σ * (sw * sv)) * (σ * (sw * sv))
          + ((w * v - u) * t) * ((w * v - u) * t) * ((sw * sv) * (sw * sv))
          = (sw * sv) * (sw * sv) := by
        calc (σ * (sw * sv)) * (σ * (sw * sv))
              + ((w * v - u) * t) * ((w * v - u) * t) * ((sw * sv) * (sw * sv))
            = (σ * σ + ((w * v - u) * t) * ((w * v - u) * t))
              * ((sw * sv) * (sw * sv)) := by grind
          _ = (sw * sv) * (sw * sv) := by rw [show σ * σ + (w * v - u) * t * ((w * v - u) * t) = 1 from hss]; grind
      grind
    rw [e1, hsb, hsc]
    grind
  have hexpr_nonneg : (0:Real) ≤ 1 + 2 * coshDist B C * coshDist C A * coshDist A B
      - coshDist B C * coshDist B C - coshDist C A * coshDist C A
      - coshDist A B * coshDist A B := by
    rw [← hkey]
    exact sq_nonneg _
  have hS_sq : heronS A B C * heronS A B C
      = 1 + 2 * coshDist B C * coshDist C A * coshDist A B
        - coshDist B C * coshDist B C - coshDist C A * coshDist C A
        - coshDist A B * coshDist A B := by
    unfold heronS
    exact mul_self_sqrt hexpr_nonneg
  have heq : sin (angleAt A B C) * (sinhDist A B * sinhDist A C)
      = heronS A B C := by
    apply eq_of_mul_self_eq
    · exact mul_nonneg hsin_nonneg (le_of_lt (mul_pos hs1 hs2))
    · exact heronS_nonneg A B C
    · rw [hkey, hS_sq]
  have hi : (sinhDist A B * sinhDist A C)
      * inv (sinhDist A B * sinhDist A C) = 1 :=
    mul_inv_cancel _ (Ne.symm (mul_pos hs1 hs2).2)
  have key : (sin (angleAt A B C)
      - heronS A B C * inv (sinhDist A B * sinhDist A C))
      * (sinhDist A B * sinhDist A C) = 0 := by
    calc (sin (angleAt A B C)
          - heronS A B C * inv (sinhDist A B * sinhDist A C))
          * (sinhDist A B * sinhDist A C)
        = sin (angleAt A B C) * (sinhDist A B * sinhDist A C)
          - heronS A B C * ((sinhDist A B * sinhDist A C)
            * inv (sinhDist A B * sinhDist A C)) := by grind
      _ = 0 := by rw [hi, heq]; grind
  cases mul_eq_zero _ _ key with
  | inl e => grind
  | inr e =>
    exfalso
    have := mul_pos hs1 hs2
    grind

/-- 非退化（切方向不平行）⇒ 頂角嚴格介於 `0, π`，且 `S > 0`。 -/
theorem angleAt_pos_of_cross {A B C : Real × Real} (hA : 0 < A.2) (hB : 0 < B.2)
    (hC : 0 < C.2) (hAB : A ≠ B) (hAC : A ≠ C)
    (hcross : cross2 (dir A B) (dir A C) ≠ 0) :
    0 < angleAt A B C ∧ angleAt A B C < pi ∧ 0 < heronS A B C := by
  have hspec := angleAt_spec hA hB hC hAB hAC
  have hsin := sin_angleAt hA hB hC hAB hAC
  -- `sin A > 0`：由 Lagrange 恆等式 `dot² + cross² = |u|²|v|²` 與 `cross ≠ 0`
  have hsin_pos : 0 < sin (angleAt A B C) := by
    have hss := sin_sq_add_cos_sq (angleAt A B C)
    rw [hspec.2.2] at hss
    have hlag : dot2 (dir A B) (dir A C) * dot2 (dir A B) (dir A C)
        + cross2 (dir A B) (dir A C) * cross2 (dir A B) (dir A C)
        = normSq2 (dir A B) * normSq2 (dir A C) := by
      unfold dot2 cross2 normSq2
      grind
    have h1 : 0 < normSq2 (dir A B) := normSq2_pos (dir_ne_zero hA hB hAB)
    have h2 : 0 < normSq2 (dir A C) := normSq2_pos (dir_ne_zero hA hC hAC)
    have hcross_sq : 0 < cross2 (dir A B) (dir A C)
        * cross2 (dir A B) (dir A C) := by
      cases em (0 < cross2 (dir A B) (dir A C)) with
      | inl hg => exact mul_pos hg hg
      | inr hl => exact mul_pos_of_neg (by grind) (by grind)
    have hnn := sin_nonneg_of_le_pi hspec.1 hspec.2.1
    refine ⟨hnn, fun e => ?_⟩
    -- `sin A = 0 ⇒ cos²A = 1 ⇒ cross = 0`，矛盾
    have hi : (sqrt (normSq2 (dir A B)) * sqrt (normSq2 (dir A C)))
        * inv (sqrt (normSq2 (dir A B)) * sqrt (normSq2 (dir A C))) = 1 := by
      apply mul_inv_cancel
      have hp1 : (0:Real) < sqrt (normSq2 (dir A B)) :=
        ⟨sqrt_nonneg _, fun e' => by
          have h4 := mul_self_sqrt (le_of_lt h1)
          rw [← e'] at h4; grind⟩
      have hp2 : (0:Real) < sqrt (normSq2 (dir A C)) :=
        ⟨sqrt_nonneg _, fun e' => by
          have h4 := mul_self_sqrt (le_of_lt h2)
          rw [← e'] at h4; grind⟩
      exact Ne.symm (mul_pos hp1 hp2).2
    have hs1 : sqrt (normSq2 (dir A B)) * sqrt (normSq2 (dir A B))
        = normSq2 (dir A B) := mul_self_sqrt (le_of_lt h1)
    have hs2 : sqrt (normSq2 (dir A C)) * sqrt (normSq2 (dir A C))
        = normSq2 (dir A C) := mul_self_sqrt (le_of_lt h2)
    generalize dot2 (dir A B) (dir A C) = D at hss hlag
    generalize cross2 (dir A B) (dir A C) = X at hlag hcross_sq
    generalize normSq2 (dir A B) = P at hlag hs1 h1 hi hss
    generalize normSq2 (dir A C) = Q at hlag hs2 h2 hi hss
    generalize sqrt P = a at hi hs1 hss
    generalize sqrt Q = b at hi hs2 hss
    generalize inv (a * b) = w at hi hss hss
    rw [← e] at hss
    have e1 : (D * w) * (D * w) * (P * Q) = D * D := by
      calc (D * w) * (D * w) * (P * Q)
          = (D * D) * (((a * b) * w) * ((a * b) * w)) := by
            rw [← hs1, ← hs2]; grind
        _ = D * D := by rw [hi]; grind
    have e3 : D * D = P * Q := by
      calc D * D = (D * w) * (D * w) * (P * Q) := e1.symm
        _ = P * Q := by
            rw [show (D * w) * (D * w) = 1 from by
              calc (D * w) * (D * w) = 0 * 0 + D * w * (D * w) := by grind
                _ = 1 := hss]
            grind
    grind
  have hS_pos : 0 < heronS A B C := by
    rw [hsin] at hsin_pos
    have hs1 : 0 < sinhDist A B := sinhDist_pos_of_ne hA hB hAB
    have hs2 : 0 < sinhDist A C := sinhDist_pos_of_ne hA hC hAC
    have hinv : (0:Real) < inv (sinhDist A B * sinhDist A C) :=
      inv_pos (mul_pos hs1 hs2)
    cases em (0 < heronS A B C) with
    | inl e => exact e
    | inr e =>
      exfalso
      have hnn := heronS_nonneg A B C
      have hS0 : heronS A B C = 0 := by grind
      rw [hS0] at hsin_pos
      grind
  refine ⟨⟨hspec.1, fun e => ?_⟩, ⟨hspec.2.1, fun e => ?_⟩, hS_pos⟩
  · rw [← e, sin_zero] at hsin_pos
    grind
  · have : angleAt A B C = pi := by grind
    rw [this, sin_pi] at hsin_pos
    grind

theorem cos_pi_sub (x : Real) : cos (pi - x) = -cos x := by
  rw [show pi - x = -x + pi by grind, cos_add_pi, (cos_neg_sin_neg x).1]

/-- `cos` 嚴格遞減的逆否形式：`[0, π]` 內 `cos y < cos x ⇒ x < y`。 -/
theorem lt_of_cos_lt {x y : Real} (_hx0 : 0 ≤ x) (hxπ : x ≤ pi)
    (hy0 : 0 ≤ y) (_hyπ : y ≤ pi) (h : cos y < cos x) : x < y := by
  cases em (x < y) with
  | inl e => exact e
  | inr e =>
    exfalso
    cases em (y = x) with
    | inl e' => rw [e'] at h; grind
    | inr e' =>
      have h1 : cos x < cos y := cos_strictAnti hy0 (by grind) hxπ
      grind

theorem heronS_sq_of_pos {A B C : Real × Real} (hS : 0 < heronS A B C) :
    heronS A B C * heronS A B C
      = 1 + 2 * coshDist B C * coshDist C A * coshDist A B
        - coshDist B C * coshDist B C - coshDist C A * coshDist C A
        - coshDist A B * coshDist A B := by
  unfold heronS at hS ⊢
  cases em ((0:Real) ≤ 1 + 2 * coshDist B C * coshDist C A * coshDist A B
      - coshDist B C * coshDist B C - coshDist C A * coshDist C A
      - coshDist A B * coshDist A B) with
  | inl e => exact mul_self_sqrt e
  | inr e =>
    exfalso
    unfold sqrt at hS
    rw [dite_eq_right e] at hS
    grind

/-- `sin (α + β) > 0`（`S = heronS A B C > 0` 時）：分子化簡為
`S·(cosh c − 1)(cosh a + cosh b)` 除以正的分母。 -/
private theorem sin_add_angles_pos {A B C : Real × Real} (hA : 0 < A.2)
    (hB : 0 < B.2) (hC : 0 < C.2) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hS : 0 < heronS A B C) :
    (0:Real) < sin (angleAt A B C + angleAt B C A) := by
  have hCA : C ≠ A := fun e => hAC e.symm
  have hBA : B ≠ A := fun e => hAB e.symm
  have hcosα := cos_angleAt hA hB hC hAB hAC
  have hcosβ := cos_angleAt hB hC hA hBC hBA
  have hsinα := sin_angleAt hA hB hC hAB hAC
  have hsinβ' := sin_angleAt hB hC hA hBC hBA
  have hSβ : heronS B C A = heronS A B C := by
    unfold heronS; congr 1; grind
  rw [hSβ] at hsinβ'
  have hw1 : 1 < coshDist A B := one_lt_coshDist hA hB hAB
  have hsu : 0 < sinhDist B C := sinhDist_pos_of_ne hB hC hBC
  have hsv : 0 < sinhDist C A := sinhDist_pos_of_ne hC hA hCA
  have hsw : 0 < sinhDist A B := sinhDist_pos_of_ne hA hB hAB
  rw [coshDist_comm A C, sinhDist_comm A C] at hcosα
  rw [sinhDist_comm A C] at hsinα
  rw [coshDist_comm B A, sinhDist_comm B A] at hcosβ
  rw [sinhDist_comm B A] at hsinβ'
  rw [(sin_add_cos_add _ _).1, hsinα, hcosβ, hcosα, hsinβ']
  have hi1 : (sinhDist A B * sinhDist C A)
      * inv (sinhDist A B * sinhDist C A) = 1 :=
    mul_inv_cancel _ (Ne.symm (mul_pos hsw hsv).2)
  have hi2 : (sinhDist B C * sinhDist A B)
      * inv (sinhDist B C * sinhDist A B) = 1 :=
    mul_inv_cancel _ (Ne.symm (mul_pos hsu hsw).2)
  have hu1 : 1 ≤ coshDist B C := one_le_coshDist hB hC
  have hv1 : 1 ≤ coshDist C A := one_le_coshDist hC hA
  generalize coshDist B C = u at hu1
  generalize coshDist C A = v at hv1
  generalize coshDist A B = w at hw1
  generalize sinhDist B C = su at hi2 hsu
  generalize sinhDist C A = sv at hi1 hsv
  generalize sinhDist A B = sw at hi1 hi2 hsw
  generalize heronS A B C = S at hS
  generalize inv (sw * sv) = p at hi1
  generalize inv (su * sw) = q at hi2
  have hkey : (S * p * ((u * w - v) * q) + (w * v - u) * p * (S * q))
      * (su * sv * sw * sw) = S * (w - 1) * (u + v) := by
    have e1 : S * p * ((u * w - v) * q) * (su * sv * sw * sw)
        = S * (u * w - v) := by
      calc S * p * ((u * w - v) * q) * (su * sv * sw * sw)
          = (S * (u * w - v)) * (((sw * sv) * p) * ((su * sw) * q)) := by grind
        _ = S * (u * w - v) := by rw [hi1, hi2]; grind
    have e2 : (w * v - u) * p * (S * q) * (su * sv * sw * sw)
        = S * (w * v - u) := by
      calc (w * v - u) * p * (S * q) * (su * sv * sw * sw)
          = (S * (w * v - u)) * (((sw * sv) * p) * ((su * sw) * q)) := by grind
        _ = S * (w * v - u) := by rw [hi1, hi2]; grind
    grind
  have hpos : (0:Real) < S * (w - 1) * (u + v) :=
    mul_pos (mul_pos hS (by grind)) (by grind)
  have hden : (0:Real) < su * sv * sw * sw :=
    mul_pos (mul_pos (mul_pos hsu hsv) hsw) hsw
  cases em ((0:Real) < S * p * ((u * w - v) * q) + (w * v - u) * p * (S * q)) with
  | inl e => exact e
  | inr e =>
    exfalso
    have hle : (S * p * ((u * w - v) * q) + (w * v - u) * p * (S * q))
        * (su * sv * sw * sw) ≤ 0 := by
      have hnn := mul_nonneg (show (0:Real) ≤ -(S * p * ((u * w - v) * q)
          + (w * v - u) * p * (S * q)) by grind) (le_of_lt hden)
      grind
    grind

/-- `cos (α + β) + cos γ > 0`（`S = heronS A B C > 0` 時）：分子化簡為
`(cosh c − 1)·S²` 除以正的分母。 -/
private theorem cos_add_angles_add_cos_pos {A B C : Real × Real} (hA : 0 < A.2)
    (hB : 0 < B.2) (hC : 0 < C.2) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hS : 0 < heronS A B C) :
    -- `cos (α + β) + cos γ > 0`
(0:Real) < cos (angleAt A B C + angleAt B C A)
      + cos (angleAt C A B) := by
  have hBA : B ≠ A := fun e => hAB e.symm
  have hCA : C ≠ A := fun e => hAC e.symm
  have hCB : C ≠ B := fun e => hBC e.symm
  have hcosα := cos_angleAt hA hB hC hAB hAC
  have hcosβ := cos_angleAt hB hC hA hBC hBA
  have hcosγ := cos_angleAt hC hA hB hCA hCB
  have hsinα := sin_angleAt hA hB hC hAB hAC
  have hsinβ' := sin_angleAt hB hC hA hBC hBA
  have hSβ : heronS B C A = heronS A B C := by
    unfold heronS; congr 1; grind
  rw [hSβ] at hsinβ'
  have hw1 : 1 < coshDist A B := one_lt_coshDist hA hB hAB
  have hSsq := heronS_sq_of_pos hS
  have hsu : 0 < sinhDist B C := sinhDist_pos_of_ne hB hC hBC
  have hsv : 0 < sinhDist C A := sinhDist_pos_of_ne hC hA hCA
  have hsw : 0 < sinhDist A B := sinhDist_pos_of_ne hA hB hAB
  rw [coshDist_comm A C, sinhDist_comm A C] at hcosα
  rw [sinhDist_comm A C] at hsinα
  rw [coshDist_comm B A, sinhDist_comm B A] at hcosβ
  rw [sinhDist_comm B A] at hsinβ'
  rw [coshDist_comm C B, sinhDist_comm C B] at hcosγ
  rw [(sin_add_cos_add _ _).2, hcosα, hcosβ, hcosγ, hsinα, hsinβ']
  have hi1 : (sinhDist A B * sinhDist C A)
      * inv (sinhDist A B * sinhDist C A) = 1 :=
    mul_inv_cancel _ (Ne.symm (mul_pos hsw hsv).2)
  have hi2 : (sinhDist B C * sinhDist A B)
      * inv (sinhDist B C * sinhDist A B) = 1 :=
    mul_inv_cancel _ (Ne.symm (mul_pos hsu hsw).2)
  have hi3 : (sinhDist C A * sinhDist B C)
      * inv (sinhDist C A * sinhDist B C) = 1 :=
    mul_inv_cancel _ (Ne.symm (mul_pos hsv hsu).2)
  have hswsq := sinhDist_sq hA hB
  generalize coshDist B C = u at hSsq
  generalize coshDist C A = v at hSsq
  generalize coshDist A B = w at hSsq hw1 hswsq
  generalize sinhDist B C = su at hi2 hi3 hsu
  generalize sinhDist C A = sv at hi1 hi3 hsv
  generalize sinhDist A B = sw at hi1 hi2 hsw hswsq
  generalize heronS A B C = S at hSsq hS
  generalize inv (sw * sv) = p at hi1
  generalize inv (su * sw) = q at hi2
  generalize inv (sv * su) = r at hi3
  have hkey : ((w * v - u) * p * ((u * w - v) * q)
      - S * p * (S * q) + (v * u - w) * r) * (su * sv * sw * sw)
      = (w - 1) * (S * S) := by
    have e1 : (w * v - u) * p * ((u * w - v) * q) * (su * sv * sw * sw)
        = (w * v - u) * (u * w - v) := by
      calc (w * v - u) * p * ((u * w - v) * q) * (su * sv * sw * sw)
          = ((w * v - u) * (u * w - v)) * (((sw * sv) * p) * ((su * sw) * q)) := by
            grind
        _ = (w * v - u) * (u * w - v) := by rw [hi1, hi2]; grind
    have e2 : S * p * (S * q) * (su * sv * sw * sw) = S * S := by
      calc S * p * (S * q) * (su * sv * sw * sw)
          = (S * S) * (((sw * sv) * p) * ((su * sw) * q)) := by grind
        _ = S * S := by rw [hi1, hi2]; grind
    have e3 : (v * u - w) * r * (su * sv * sw * sw)
        = (v * u - w) * (sw * sw) := by
      calc (v * u - w) * r * (su * sv * sw * sw)
          = ((v * u - w) * (sw * sw)) * ((sv * su) * r) := by grind
        _ = (v * u - w) * (sw * sw) := by rw [hi3]; grind
    grind
  have hpos : (0:Real) < (w - 1) * (S * S) :=
    mul_pos (by grind) (mul_pos hS hS)
  have hden : (0:Real) < su * sv * sw * sw :=
    mul_pos (mul_pos (mul_pos hsu hsv) hsw) hsw
  cases em ((0:Real) < (w * v - u) * p * ((u * w - v) * q)
      - S * p * (S * q) + (v * u - w) * r) with
  | inl e => exact e
  | inr e =>
    exfalso
    have hle : ((w * v - u) * p * ((u * w - v) * q)
        - S * p * (S * q) + (v * u - w) * r) * (su * sv * sw * sw) ≤ 0 := by
      have hnn := mul_nonneg (show (0:Real) ≤ -((w * v - u) * p * ((u * w - v) * q)
          - S * p * (S * q) + (v * u - w) * r) by grind) (le_of_lt hden)
      grind
    grind

/-- **雙曲三角形角和 `< π`**：非退化三角形三內角和嚴格小於 `π`（虧格為正）。 -/
theorem angle_sum_lt_pi {A B C : Real × Real} (hA : 0 < A.2) (hB : 0 < B.2)
    (hC : 0 < C.2) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hcross : cross2 (dir A B) (dir A C) ≠ 0) :
    angleAt A B C + angleAt B C A + angleAt C A B < pi := by
  have hBA : B ≠ A := fun e => hAB e.symm
  have hCA : C ≠ A := fun e => hAC e.symm
  have hCB : C ≠ B := fun e => hBC e.symm
  obtain ⟨hα0, hαπ, hS⟩ := angleAt_pos_of_cross hA hB hC hAB hAC hcross
  have hβspec := angleAt_spec hB hC hA hBC hBA
  have hγspec := angleAt_spec hC hA hB hCA hCB
  -- `heronS` 對頂點置換不變
  have hSβ : heronS B C A = heronS A B C := by
    unfold heronS
    congr 1
    grind
  have hSγ : heronS C A B = heronS A B C := by
    unfold heronS
    congr 1
    grind
  have hsinβ : 0 < sin (angleAt B C A) := by
    rw [sin_angleAt hB hC hA hBC hBA, hSβ]
    exact mul_pos hS (inv_pos (mul_pos (sinhDist_pos_of_ne hB hC hBC)
      (sinhDist_pos_of_ne hB hA hBA)))
  have hsinγ : 0 < sin (angleAt C A B) := by
    rw [sin_angleAt hC hA hB hCA hCB, hSγ]
    exact mul_pos hS (inv_pos (mul_pos (sinhDist_pos_of_ne hC hA hCA)
      (sinhDist_pos_of_ne hC hB hCB)))
  have hβ0 : 0 < angleAt B C A := by
    refine ⟨hβspec.1, fun e => ?_⟩
    rw [← e, sin_zero] at hsinβ
    grind
  have hβπ : angleAt B C A < pi := by
    refine ⟨hβspec.2.1, fun e => ?_⟩
    have he : angleAt B C A = pi := by grind
    rw [he, sin_pi] at hsinβ
    grind
  have hγ0 : 0 < angleAt C A B := by
    refine ⟨hγspec.1, fun e => ?_⟩
    rw [← e, sin_zero] at hsinγ
    grind
  have hγπ : angleAt C A B < pi := by
    refine ⟨hγspec.2.1, fun e => ?_⟩
    have he : angleAt C A B = pi := by grind
    rw [he, sin_pi] at hsinγ
    grind
  -- 邊的 cosh / sinh 與角的 cos / sin 公式
  have hcosα := cos_angleAt hA hB hC hAB hAC
  have hcosβ := cos_angleAt hB hC hA hBC hBA
  have hcosγ := cos_angleAt hC hA hB hCA hCB
  have hsinα := sin_angleAt hA hB hC hAB hAC
  have hsinβ' := sin_angleAt hB hC hA hBC hBA
  have hsinγ' := sin_angleAt hC hA hB hCA hCB
  rw [hSβ] at hsinβ'
  rw [hSγ] at hsinγ'
  have hw1 : 1 < coshDist A B := one_lt_coshDist hA hB hAB
  have hSsq := heronS_sq_of_pos hS
  have hsu : 0 < sinhDist B C := sinhDist_pos_of_ne hB hC hBC
  have hsv : 0 < sinhDist C A := sinhDist_pos_of_ne hC hA hCA
  have hsw : 0 < sinhDist A B := sinhDist_pos_of_ne hA hB hAB
  -- 化簡公式中的對稱項
  rw [coshDist_comm A C, sinhDist_comm A C] at hcosα
  rw [sinhDist_comm A C] at hsinα
  rw [coshDist_comm B A, sinhDist_comm B A] at hcosβ
  rw [sinhDist_comm B A] at hsinβ'
  rw [coshDist_comm C B, sinhDist_comm C B] at hcosγ
  rw [sinhDist_comm C B] at hsinγ'
  have hsinsum := sin_add_angles_pos hA hB hC hAB hAC hBC hS
  have hαβ : angleAt A B C + angleAt B C A < pi := by
    cases em (angleAt A B C + angleAt B C A < pi) with
    | inl e => exact e
    | inr e =>
      exfalso
      have hsin_eq : sin (angleAt A B C + angleAt B C A)
          = -sin (angleAt A B C + angleAt B C A - pi) := by
        calc sin (angleAt A B C + angleAt B C A)
            = sin ((angleAt A B C + angleAt B C A - pi) + pi) := by
              congr 1; grind
          _ = -sin (angleAt A B C + angleAt B C A - pi) := sin_add_pi _
      have hnn : 0 ≤ sin (angleAt A B C + angleAt B C A - pi) :=
        sin_nonneg_of_le_pi (by grind) (by
          have h1 := hαπ
          have h2 := hβπ
          have h3 := pi_pos
          grind)
      grind
  have hsum2 := cos_add_angles_add_cos_pos hA hB hC hAB hAC hBC hS
  have hαβγ : angleAt A B C + angleAt B C A < pi - angleAt C A B := by
    apply lt_of_cos_lt (by grind) (le_of_lt hαβ) (by grind) (by grind)
    rw [cos_pi_sub]
    grind
  grind

/-- **虧格為正**：`π − (A + B + C) > 0`。 -/
theorem defect_pos {A B C : Real × Real} (hA : 0 < A.2) (hB : 0 < B.2)
    (hC : 0 < C.2) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hcross : cross2 (dir A B) (dir A C) ≠ 0) :
    (0:Real) < pi - (angleAt A B C + angleAt B C A + angleAt C A B) := by
  have h := angle_sum_lt_pi hA hB hC hAB hAC hBC hcross
  grind

end Hyperbolic

end Minilib

#print axioms Minilib.Hyperbolic.angle_sum_lt_pi
#print axioms Minilib.Hyperbolic.cos_angleAt
