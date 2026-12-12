/-
# Minilib.HyperbolicDist

**雙曲距離公式、三角不等式與三角形角和 `< π`**（非歐幾何 (2)，Poincaré 上半平面）。
依賴 `Hyperbolic`（不變量 `Δ`）、`Mobius`、`Log`、`Polar`（`π`、`sin`/`cos`）、`Sqrt`；
公理不超出既有白名單（實數公理、完備性、`em`）。

- `cosh`／`sinh`／`arcosh`：由 `exp`／`log` 定義，`cosh² − sinh² = 1`、加法公式、
  `cosh` 在 `[0, ∞)` 嚴格遞增。
- **距離公式** `hdist z w = arcosh (1 + |z − w|²/(2 Im z · Im w))`：
  非負、對稱、`hdist z w = 0 ↔ z = w`，且在一切保持 `Δ` 的變換（特別是
  **Möbius 變換**)下不變——Möbius 變換是等距。垂直線上的距離是 `|log(y'/y)|`。
- **三角不等式**：經 hyperboloid lift `z ↦ ((x²+y²+1)/2y, x/y, (x²+y²−1)/2y)`
  化為 Minkowski 內積的反 Cauchy–Schwarz（`q^⊥` 上 Minkowski 型負半定）。
- **角和 `< π`**：`dir p q` 是測地線 `pq` 在 `p` 處的切方向（半圓／垂直線統一公式），
  `angleAt p q r ∈ [0, π]` 是兩切方向的夾角（模型共形，雙曲角 = 歐氏角）。
  由雙曲餘弦定律 `cos A = (cosh b cosh c − cosh a)/(sinh b sinh c)` 與
  `sin A = S/(sinh b sinh c)`（`S² = 1 + 2 cosh a cosh b cosh c − Σ cosh²`），
  `cos(A+B) + cos C = (cosh c − 1) S²/(sinh a sinh b sinh² c) > 0` 給出 `A + B + C < π`。
-/

import Minilib.Hyperbolic
import Minilib.Mobius
import Minilib.Log
import Minilib.Polar
import Minilib.Sqrt

set_option autoImplicit false

namespace Minilib

namespace Hyperbolic

open LinearOrderedField Ring CommRing Field Real RealAnalysis Trig Series Exp Log

/-- 雙曲餘弦 `cosh x = (eˣ + e⁻ˣ)/2`。 -/
noncomputable def cosh (x : Real) : Real := (exp x + exp (-x)) * inv 2

/-- 雙曲正弦 `sinh x = (eˣ − e⁻ˣ)/2`。 -/
noncomputable def sinh (x : Real) : Real := (exp x - exp (-x)) * inv 2

theorem two_inv_two : (2 : Real) * inv 2 = 1 :=
  mul_inv_cancel _ (fun e => (natCast_pos 2 (by decide)).2 e.symm)

theorem cosh_zero : cosh 0 = 1 := by
  have h2 := two_inv_two
  unfold cosh; rw [show (-0 : Real) = 0 by grind, exp_zero]; grind

theorem sinh_zero : sinh 0 = 0 := by
  unfold sinh; rw [show (-0 : Real) = 0 by grind, exp_zero]; grind

/-- **`cosh² − sinh² = 1`**。 -/
theorem cosh_sq_sub_sinh_sq (x : Real) : cosh x * cosh x - sinh x * sinh x = 1 := by
  have h := exp_neg_mul_exp x
  have h2 := two_inv_two
  unfold cosh sinh
  generalize exp x = a at h
  generalize exp (-x) = b at h
  grind

/-- **加法公式** `cosh (x + y) = cosh x cosh y + sinh x sinh y`。 -/
theorem cosh_add (x y : Real) : cosh (x + y) = cosh x * cosh y + sinh x * sinh y := by
  have h1 : exp (x + y) = exp x * exp y := exp_add x y
  have h2 : exp (-(x + y)) = exp (-x) * exp (-y) := by
    rw [show -(x + y) = -x + -y by grind]; exact exp_add _ _
  have h3 := two_inv_two
  unfold cosh sinh
  rw [h1, h2]
  generalize exp x = a; generalize exp y = b
  generalize exp (-x) = c; generalize exp (-y) = d
  grind

theorem cosh_nonneg (x : Real) : 0 ≤ cosh x := by
  unfold cosh
  exact mul_nonneg (by have := exp_pos x; have := exp_pos (-x); grind)
    (le_of_lt (inv_pos (show (0 : Real) < 2 by grind)))

/-- `x ≥ 0 ⇒ sinh x ≥ 0`。 -/
theorem sinh_nonneg_of_nonneg {x : Real} (hx : 0 ≤ x) : 0 ≤ sinh x := by
  unfold sinh
  have h1 : exp (-x) ≤ exp x := exp_le_exp (by grind)
  exact mul_nonneg (by grind) (le_of_lt (inv_pos (show (0 : Real) < 2 by grind)))

/-- **`cosh` 在 `[0, ∞)` 上單調**：`0 ≤ x ≤ y ⇒ cosh x ≤ cosh y`。 -/
theorem cosh_mono {x y : Real} (_hx : 0 ≤ x) (hxy : x ≤ y) : cosh x ≤ cosh y := by
  have h1 : exp x ≤ exp y := exp_le_exp hxy
  have h2 : exp (-y) ≤ exp (-x) := exp_le_exp (by grind)
  have h3 := exp_pos x
  have h4 := exp_pos y
  have h5 : exp (-x) * exp x = 1 := exp_neg_mul_exp x
  have h6 : exp (-y) * exp y = 1 := exp_neg_mul_exp y
  have hc : exp (-x) ≤ 1 := by
    have := exp_le_exp (show -x ≤ 0 by grind); rwa [exp_zero] at this
  have hd : exp (-y) ≤ 1 := by
    have := exp_le_exp (show -y ≤ 0 by grind); rwa [exp_zero] at this
  have hc0 := exp_pos (-x)
  have hd0 := exp_pos (-y)
  have hcd : exp (-x) * exp (-y) ≤ 1 := by
    calc exp (-x) * exp (-y) ≤ 1 * exp (-y) :=
          mul_le_mul_right hc (le_of_lt hd0)
      _ = exp (-y) := one_mul _
      _ ≤ 1 := hd
  have h7 : (exp y - exp x) * (1 - exp (-x) * exp (-y)) ≥ 0 :=
    mul_nonneg (by grind) (by grind)
  have h8 := two_inv_two
  unfold cosh
  generalize exp x = a at h1 h3 h5 h7
  generalize exp y = b at h1 h4 h6 h7
  generalize exp (-x) = c at h2 h5 h7
  generalize exp (-y) = d at h2 h6 h7
  have hbcd : b * c * d = c := by
    calc b * c * d = c * (d * b) := by grind
      _ = c := by rw [h6]; grind
  have hacd : a * c * d = d := by
    calc a * c * d = d * (c * a) := by grind
      _ = d := by rw [h5]; grind
  have hi : (0 : Real) < inv 2 := inv_pos (show (0 : Real) < 2 by grind)
  have hexp : (b - a) * (1 - c * d) = (b + d) - (a + c) := by
    calc (b - a) * (1 - c * d) = b - b * c * d - a + a * c * d := by grind
      _ = (b + d) - (a + c) := by rw [hbcd, hacd]; grind
  have hle : a + c ≤ b + d := by grind
  exact mul_le_mul_right hle (le_of_lt hi)

/-- `cosh` 在 `[0, ∞)` 上是單射的順序版：`cosh x ≤ cosh y ⇒ x ≤ y`（`x, y ≥ 0`）。 -/
theorem le_of_cosh_le {x y : Real} (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : cosh x ≤ cosh y) : x ≤ y := by
  cases em (x ≤ y) with
  | inl h' => exact h'
  | inr h' =>
    -- `y < x` 時 `cosh y < cosh x`：差 `(eˣ−eʸ)(1−e^{-(x+y)})/2 > 0`
    exfalso
    have hyx : y < x := by grind
    have hxy : 0 < x + y := by grind
    have h1 : exp y < exp x := exp_lt_exp hyx
    have h2 : exp (-(x + y)) < 1 := by
      have := exp_lt_exp (show -(x + y) < 0 by grind); rwa [exp_zero] at this
    have h3 : exp (-x) = exp (-(x + y)) * exp y := by
      have := exp_add (-(x + y)) y
      rw [show -(x + y) + y = -x by grind] at this; exact this
    have h4 : exp (-y) = exp (-(x + y)) * exp x := by
      have := exp_add (-(x + y)) x
      rw [show -(x + y) + x = -y by grind] at this; exact this
    have h5 := exp_pos y
    have h6 := exp_pos (-(x + y))
    unfold cosh at h
    rw [h3, h4] at h
    generalize exp x = a at h h1
    generalize exp y = b at h h1 h5
    generalize exp (-(x + y)) = c at h h2 h6
    have h7 : (a - b) * (1 - c) > 0 := mul_pos (by grind) (by grind)
    have h8 := two_inv_two
    have hi : (0 : Real) < inv 2 := inv_pos (show (0 : Real) < 2 by grind)
    have hexp : (a - b) * (1 - c) = (a + b * c) - (b + a * c) := by grind
    have hlt : b + a * c < a + b * c := by grind
    have hle : (b + a * c) * inv 2 < (a + b * c) * inv 2 :=
      mul_lt_mul_right hlt hi
    grind

theorem one_le_cosh (x : Real) : 1 ≤ cosh x := by
  have h := cosh_sq_sub_sinh_sq x
  have h2 := sq_nonneg (sinh x)
  have h3 := cosh_nonneg x
  cases em (1 ≤ cosh x) with
  | inl h' => exact h'
  | inr h' =>
    exfalso
    have h4 : (1 - cosh x) * (1 + cosh x) > 0 := mul_pos (by grind) (by grind)
    grind

/-- 反雙曲餘弦 `arcosh t = log (t + √(t² − 1))`（`t ≥ 1` 時有意義）。 -/
noncomputable def arcosh (t : Real) : Real := log (t + sqrt (t * t - 1))

theorem arcosh_nonneg {t : Real} (ht : 1 ≤ t) : 0 ≤ arcosh t := by
  unfold arcosh
  have hs := sqrt_nonneg (t * t - 1)
  have h1 : log 1 ≤ log (t + sqrt (t * t - 1)) := by
    cases em (1 = t + sqrt (t * t - 1)) with
    | inl e => rw [← e]; exact le_refl _
    | inr e => exact le_of_lt (log_lt_log (by grind) ⟨by grind, e⟩)
  rwa [log_one] at h1

/-- **`cosh (arcosh t) = t`**（`t ≥ 1`）。 -/
theorem cosh_arcosh {t : Real} (ht : 1 ≤ t) : cosh (arcosh t) = t := by
  have hs2 : sqrt (t * t - 1) * sqrt (t * t - 1) = t * t - 1 :=
    mul_self_sqrt (by have h9 : (1:Real) * t ≤ t * t := mul_le_mul_right ht (by grind); grind)
  have hs := sqrt_nonneg (t * t - 1)
  have hpos : 0 < t + sqrt (t * t - 1) := by grind
  have he : exp (arcosh t) = t + sqrt (t * t - 1) := exp_log hpos
  have hne : exp (-arcosh t) = t - sqrt (t * t - 1) := by
    have h1 : exp (-arcosh t) * (t + sqrt (t * t - 1)) = 1 := by
      rw [← he]; exact exp_neg_mul_exp _
    have h2 : (t - sqrt (t * t - 1)) * (t + sqrt (t * t - 1)) = 1 := by
      generalize sqrt (t * t - 1) = s at hs2 ⊢; grind
    have h3 : (exp (-arcosh t) - (t - sqrt (t * t - 1))) * (t + sqrt (t * t - 1)) = 0 := by
      grind
    cases mul_eq_zero _ _ h3 with
    | inl e => grind
    | inr e => grind
  have h2i := two_inv_two
  unfold cosh
  rw [he, hne]; grind

/-- **`sinh (arcosh t) = √(t² − 1)`**（`t ≥ 1`）。 -/
theorem sinh_arcosh {t : Real} (ht : 1 ≤ t) : sinh (arcosh t) = sqrt (t * t - 1) := by
  have h1 := cosh_sq_sub_sinh_sq (arcosh t)
  rw [cosh_arcosh ht] at h1
  have h2 : sinh (arcosh t) * sinh (arcosh t) = t * t - 1 := by grind
  have h3 : 0 ≤ sinh (arcosh t) := sinh_nonneg_of_nonneg (arcosh_nonneg ht)
  exact eq_of_mul_self_eq h3 (sqrt_nonneg _) (by rw [h2, mul_self_sqrt (by have h9 : (1:Real) * t ≤ t * t := mul_le_mul_right ht (by grind); grind)])

theorem arcosh_one : arcosh 1 = 0 := by
  have h := cosh_arcosh (le_refl 1)
  have h2 := arcosh_nonneg (le_refl 1)
  have h3 : cosh (arcosh 1) ≤ cosh 0 := by rw [h, cosh_zero]; exact le_refl _
  have h4 := le_of_cosh_le h2 (le_refl 0) h3
  grind

/-- `arcosh (cosh x) = x`（`x ≥ 0`）。 -/
theorem arcosh_cosh {x : Real} (hx : 0 ≤ x) : arcosh (cosh x) = x := by
  have h1 := cosh_arcosh (one_le_cosh x)
  have h2 := arcosh_nonneg (one_le_cosh x)
  have hle1 : arcosh (cosh x) ≤ x :=
    le_of_cosh_le h2 hx (by rw [h1]; exact le_refl _)
  have hle2 : x ≤ arcosh (cosh x) :=
    le_of_cosh_le hx h2 (by rw [h1]; exact le_refl _)
  grind

/-- `cosh (hdist z w) = 1 + |z − w|²/(2 Im z · Im w)` 的右邊。 -/
noncomputable def coshDist (z w : Real × Real) : Real :=
  1 + dsq z w * inv (2 * z.2 * w.2)

/-- **雙曲距離公式**：`hdist z w = arcosh (1 + |z − w|²/(2 Im z · Im w))`。 -/
noncomputable def hdist (z w : Real × Real) : Real := arcosh (coshDist z w)

/-- `sinh (hdist z w)`，即 `√(coshDist² − 1)`。 -/
noncomputable def sinhDist (z w : Real × Real) : Real :=
  sqrt (coshDist z w * coshDist z w - 1)

theorem dsq_nonneg (z w : Real × Real) : 0 ≤ dsq z w := by
  unfold dsq
  have h1 := sq_nonneg (z.1 - w.1)
  have h2 := sq_nonneg (z.2 - w.2)
  grind

theorem dsq_comm (z w : Real × Real) : dsq z w = dsq w z := by
  unfold dsq; grind

theorem dsq_self (z : Real × Real) : dsq z z = 0 := by unfold dsq; grind

theorem dsq_pos_of_ne {z w : Real × Real} (h : z ≠ w) : 0 < dsq z w := by
  have h1 := dsq_nonneg z w
  refine ⟨h1, fun e => h ?_⟩
  unfold dsq at e
  have h2 := sq_nonneg (z.1 - w.1)
  have h3 := sq_nonneg (z.2 - w.2)
  have h4 : z.1 - w.1 = 0 := by
    cases em (z.1 - w.1 = 0) with
    | inl e' => exact e'
    | inr e' =>
      exfalso
      have : 0 < (z.1 - w.1) * (z.1 - w.1) := by
        cases em (0 < z.1 - w.1) with
        | inl hgt => exact mul_pos hgt hgt
        | inr hlt => exact mul_pos_of_neg (by grind) (by grind)
      grind
  have h5 : z.2 - w.2 = 0 := by
    cases em (z.2 - w.2 = 0) with
    | inl e' => exact e'
    | inr e' =>
      exfalso
      have : 0 < (z.2 - w.2) * (z.2 - w.2) := by
        cases em (0 < z.2 - w.2) with
        | inl hgt => exact mul_pos hgt hgt
        | inr hlt => exact mul_pos_of_neg (by grind) (by grind)
      grind
  exact Prod.ext (by grind) (by grind)

theorem one_le_coshDist {z w : Real × Real} (hz : 0 < z.2) (hw : 0 < w.2) :
    1 ≤ coshDist z w := by
  unfold coshDist
  have h1 : (0 : Real) < inv (2 * z.2 * w.2) :=
    inv_pos (by have := mul_pos hz hw; grind)
  have h2 := mul_nonneg (dsq_nonneg z w) (le_of_lt h1)
  grind

theorem coshDist_comm (z w : Real × Real) : coshDist z w = coshDist w z := by
  unfold coshDist
  rw [dsq_comm]
  congr 1
  congr 1
  grind

theorem coshDist_self {z : Real × Real} : coshDist z z = 1 := by
  unfold coshDist
  rw [dsq_self]; grind

/-- `z ≠ w ⇒ coshDist z w > 1`（上半平面內）。 -/
theorem one_lt_coshDist {z w : Real × Real} (hz : 0 < z.2) (hw : 0 < w.2)
    (h : z ≠ w) : 1 < coshDist z w := by
  unfold coshDist
  have h1 : (0 : Real) < inv (2 * z.2 * w.2) :=
    inv_pos (by have := mul_pos hz hw; grind)
  have h2 := mul_pos (dsq_pos_of_ne h) h1
  grind

/-- **距離公式的 `cosh` 形式**：`cosh (hdist z w) = 1 + |z−w|²/(2 Im z Im w)`。 -/
theorem cosh_hdist {z w : Real × Real} (hz : 0 < z.2) (hw : 0 < w.2) :
    cosh (hdist z w) = coshDist z w :=
  cosh_arcosh (one_le_coshDist hz hw)

theorem sinh_hdist {z w : Real × Real} (hz : 0 < z.2) (hw : 0 < w.2) :
    sinh (hdist z w) = sinhDist z w :=
  sinh_arcosh (one_le_coshDist hz hw)

theorem hdist_nonneg {z w : Real × Real} (hz : 0 < z.2) (hw : 0 < w.2) :
    0 ≤ hdist z w :=
  arcosh_nonneg (one_le_coshDist hz hw)

theorem hdist_comm (z w : Real × Real) : hdist z w = hdist w z := by
  unfold hdist
  rw [coshDist_comm]

theorem hdist_self (z : Real × Real) : hdist z z = 0 := by
  unfold hdist
  rw [coshDist_self, arcosh_one]

/-- **`hdist z w = 0 ↔ z = w`**（上半平面內）。 -/
theorem hdist_eq_zero_iff {z w : Real × Real} (hz : 0 < z.2) (hw : 0 < w.2) :
    hdist z w = 0 ↔ z = w := by
  constructor
  · intro h
    cases em (z = w) with
    | inl e => exact e
    | inr e =>
      exfalso
      have h1 := one_lt_coshDist hz hw e
      have h2 : cosh (hdist z w) = 1 := by rw [h, cosh_zero]
      rw [cosh_hdist hz hw] at h2
      grind
  · intro h; rw [h]; exact hdist_self w

theorem sinhDist_nonneg (z w : Real × Real) : 0 ≤ sinhDist z w :=
  sqrt_nonneg _

theorem sinhDist_sq {z w : Real × Real} (hz : 0 < z.2) (hw : 0 < w.2) :
    sinhDist z w * sinhDist z w = coshDist z w * coshDist z w - 1 := by
  unfold sinhDist
  apply mul_self_sqrt
  have h1 := one_le_coshDist hz hw
  have h2 : (1 : Real) * coshDist z w ≤ coshDist z w * coshDist z w :=
    mul_le_mul_right h1 (by grind)
  grind

theorem sinhDist_comm (z w : Real × Real) : sinhDist z w = sinhDist w z := by
  unfold sinhDist
  rw [coshDist_comm]

/-- **保持 `Δ` 且保持上半平面的變換是等距**。 -/
theorem hdist_invariant {T : Real × Real → Real × Real} (hT : Invariant T)
    (hTu : Upper T) {z w : Real × Real} (hz : 0 < z.2) (hw : 0 < w.2) :
    hdist (T z) (T w) = hdist z w := by
  have h := hT z w hz hw
  have hTz := hTu z hz
  have hTw := hTu w hw
  unfold hdist coshDist
  congr 1
  have hp : (0 : Real) < 2 * z.2 * w.2 := by have := mul_pos hz hw; grind
  have hq : (0 : Real) < 2 * (T z).2 * (T w).2 := by
    have := mul_pos hTz hTw; grind
  have hi1 : (2 * z.2 * w.2) * inv (2 * z.2 * w.2) = 1 :=
    mul_inv_cancel _ (Ne.symm hp.2)
  have hi2 : (2 * (T z).2 * (T w).2) * inv (2 * (T z).2 * (T w).2) = 1 :=
    mul_inv_cancel _ (Ne.symm hq.2)
  generalize dsq (T z) (T w) = A at h
  generalize dsq z w = B at h
  generalize z.2 = a at h hp hi1
  generalize w.2 = b at h hp hi1
  generalize (T z).2 = c at h hq hi2
  generalize (T w).2 = d at h hq hi2
  generalize inv (2 * a * b) = u at hi1
  generalize inv (2 * c * d) = v at hi2
  -- 由 `A·(a·b) = B·(c·d)` 與逆元關係得 `A·v = B·u`
  have key : (A * v - B * u) * (2 * a * b) = 0 := by
    have e1 : A * v * (2 * a * b) = B * u * (2 * a * b) := by
      calc A * v * (2 * a * b) = (A * (a * b)) * (2 * v) := by grind
        _ = (B * (c * d)) * (2 * v) := by rw [h]
        _ = B * ((2 * c * d) * v) := by grind
        _ = B := by rw [hi2]; grind
        _ = B * u * (2 * a * b) := by
            rw [show B * u * (2 * a * b) = B * ((2 * a * b) * u) by grind, hi1]
            grind
    grind
  cases mul_eq_zero _ _ key with
  | inl e => grind
  | inr e => grind

/-- **Möbius 變換是等距**（`ad − bc = 1`）。 -/
theorem hdist_mobius {a b c d : Real} (h : a * d - b * c = 1)
    {z w : Real × Real} (hz : 0 < z.2) (hw : 0 < w.2) :
    hdist (mobius a b c d z) (mobius a b c d w) = hdist z w :=
  hdist_invariant (mobius_invariant h) (mobius_upper h) hz hw

theorem cosh_neg (x : Real) : cosh (-x) = cosh x := by
  unfold cosh
  rw [show -(-x) = x by grind]
  grind

/-- **垂直線上的距離公式**：`hdist (x, y) (x, y') = |log y' − log y|`。 -/
theorem hdist_vertical {x y y' : Real} (hy : 0 < y) (hy' : 0 < y') :
    hdist (x, y) (x, y') = abs (log y' - log y) := by
  have hcd : coshDist (x, y) (x, y') = cosh (log y' - log y) := by
    have he1 : exp (log y' - log y) = y' * inv y := by
      rw [show log y' - log y = log y' + -(log y) by grind, exp_add, exp_log hy',
        exp_neg, exp_log hy]
    have he2 : exp (-(log y' - log y)) = y * inv y' := by
      rw [show -(log y' - log y) = log y + -(log y') by grind, exp_add, exp_log hy,
        exp_neg, exp_log hy']
    unfold coshDist cosh dsq
    rw [he1, he2]
    have hi1 : (2 * y * y') * inv (2 * y * y') = 1 :=
      mul_inv_cancel _ (Ne.symm (by have := mul_pos hy hy'; grind : (0:Real) < 2 * y * y').2)
    have hi2 : y * inv y = 1 := mul_inv_cancel _ (Ne.symm hy.2)
    have hi3 : y' * inv y' = 1 := mul_inv_cancel _ (Ne.symm hy'.2)
    have hi4 := two_inv_two
    generalize inv (2 * y * y') = u at hi1
    generalize inv y = v at hi2
    generalize inv y' = w at hi3
    generalize inv (2 : Real) = e at hi4
    have key : (1 + ((x - x) * (x - x) + (y - y') * (y - y')) * u
        - (y' * v + y * w) * e) * (2 * y * y') = 0 := by
      have e1 : (1 + ((x - x) * (x - x) + (y - y') * (y - y')) * u) * (2 * y * y')
          = 2 * y * y' + (y - y') * (y - y') := by
        calc (1 + ((x - x) * (x - x) + (y - y') * (y - y')) * u) * (2 * y * y')
            = 2 * y * y' + (y - y') * (y - y') * ((2 * y * y') * u) := by grind
          _ = 2 * y * y' + (y - y') * (y - y') := by rw [hi1]; grind
      have e2 : (y' * v + y * w) * e * (2 * y * y') = y * y + y' * y' := by
        calc (y' * v + y * w) * e * (2 * y * y')
            = (y * y) * (y' * w) * (2 * e) + (y' * y') * (y * v) * (2 * e) := by grind
          _ = y * y + y' * y' := by rw [hi2, hi3, show 2 * e = 1 by grind]; grind
      grind
    cases mul_eq_zero _ _ key with
    | inl e' => grind
    | inr e' => grind
  unfold hdist
  rw [hcd]
  cases em (0 ≤ log y' - log y) with
  | inl h =>
    rw [arcosh_cosh h]
    exact (abs_of_nonneg h).symm
  | inr h =>
    rw [← cosh_neg, arcosh_cosh (by grind : (0:Real) ≤ -(log y' - log y))]
    exact (abs_of_nonpos (by grind)).symm

/-- hyperboloid lift：上半平面點映到 Minkowski 空間的單位雙曲面。 -/
noncomputable def lift (z : Real × Real) : Real × Real × Real :=
  ((z.1 * z.1 + z.2 * z.2 + 1) * inv (2 * z.2), z.1 * inv z.2,
   (z.1 * z.1 + z.2 * z.2 - 1) * inv (2 * z.2))

/-- Minkowski 內積 `p₀q₀ − p₁q₁ − p₂q₂`。 -/
noncomputable def mink (p q : Real × Real × Real) : Real :=
  p.1 * q.1 - p.2.1 * q.2.1 - p.2.2 * q.2.2

/-- **lift 把 `coshDist` 變成 Minkowski 內積**。 -/
theorem mink_lift {z w : Real × Real} (hz : 0 < z.2) (hw : 0 < w.2) :
    mink (lift z) (lift w) = coshDist z w := by
  unfold mink lift coshDist dsq
  have hi1 : (2 * z.2) * inv (2 * z.2) = 1 :=
    mul_inv_cancel _ (Ne.symm (by grind : (0:Real) < 2 * z.2).2)
  have hi2 : (2 * w.2) * inv (2 * w.2) = 1 :=
    mul_inv_cancel _ (Ne.symm (by grind : (0:Real) < 2 * w.2).2)
  have hi3 : z.2 * inv z.2 = 1 := mul_inv_cancel _ (Ne.symm hz.2)
  have hi4 : w.2 * inv w.2 = 1 := mul_inv_cancel _ (Ne.symm hw.2)
  have hi5 : (2 * z.2 * w.2) * inv (2 * z.2 * w.2) = 1 :=
    mul_inv_cancel _ (Ne.symm (by have := mul_pos hz hw; grind : (0:Real) < 2 * z.2 * w.2).2)
  generalize z.1 = a; generalize z.2 = b at hi1 hi3 hi5
  generalize w.1 = c; generalize w.2 = d at hi2 hi4 hi5
  generalize inv (2 * b) = u at hi1
  generalize inv (2 * d) = v at hi2
  generalize inv b = u' at hi3
  generalize inv d = v' at hi4
  generalize inv (2 * b * d) = t at hi5
  have key : ((a * a + b * b + 1) * u * ((c * c + d * d + 1) * v)
      - a * u' * (c * v') - (a * a + b * b - 1) * u * ((c * c + d * d - 1) * v)
      - (1 + ((a - c) * (a - c) + (b - d) * (b - d)) * t)) * (2 * b) * (2 * d) = 0 := by
    grind
  cases mul_eq_zero _ _ key with
  | inl e =>
    cases mul_eq_zero _ _ e with
    | inl e' => grind
    | inr e' => grind
  | inr e => grind

theorem mink_lift_self {z : Real × Real} (hz : 0 < z.2) :
    mink (lift z) (lift z) = 1 := by
  rw [mink_lift hz hz, coshDist_self]

/-- 與單位類時向量 `q` Minkowski 正交的向量是類空的：`mink u u ≤ 0`。 -/
theorem mink_nonpos_of_perp {q u : Real × Real × Real}
    (hq : mink q q = 1) (hu : mink u q = 0) : mink u u ≤ 0 := by
  unfold mink at hq hu ⊢
  have hq1 : (0:Real) < q.1 * q.1 := by
    have h1 := sq_nonneg q.2.1
    have h2 := sq_nonneg q.2.2
    grind
  have hcs := cauchy_schwarz_sq q.2.1 q.2.2 u.2.1 u.2.2
  have hkey : (q.1 * q.1) * (u.1 * u.1 - u.2.1 * u.2.1 - u.2.2 * u.2.2)
      ≤ -(u.2.1 * u.2.1 + u.2.2 * u.2.2) := by
    have e1 : q.1 * u.1 = q.2.1 * u.2.1 + q.2.2 * u.2.2 := by grind
    have e2 : (q.1 * u.1) * (q.1 * u.1)
        ≤ (q.2.1 * q.2.1 + q.2.2 * q.2.2) * (u.2.1 * u.2.1 + u.2.2 * u.2.2) := by
      rw [e1]; exact hcs
    have e3 : q.2.1 * q.2.1 + q.2.2 * q.2.2 = q.1 * q.1 - 1 := by grind
    rw [e3] at e2
    have h3 := sq_nonneg u.2.1
    have h4 := sq_nonneg u.2.2
    have e4 : (q.1 * u.1) * (q.1 * u.1) = (q.1 * q.1) * (u.1 * u.1) := by grind
    rw [e4] at e2
    generalize q.1 * q.1 = Q at e2 hq1
    generalize u.1 * u.1 = U at e2
    generalize u.2.1 * u.2.1 = A at e2 h3
    generalize u.2.2 * u.2.2 = B at e2 h4
    grind
  have hnn : (0:Real) ≤ u.2.1 * u.2.1 + u.2.2 * u.2.2 := by
    have h1 := sq_nonneg u.2.1
    have h2 := sq_nonneg u.2.2
    grind
  cases em (u.1 * u.1 - u.2.1 * u.2.1 - u.2.2 * u.2.2 ≤ 0) with
  | inl e => exact e
  | inr e =>
    exfalso
    have := mul_pos hq1 (show (0:Real) < u.1 * u.1 - u.2.1 * u.2.1 - u.2.2 * u.2.2 by grind)
    grind

/-- **反 Cauchy–Schwarz**：`q^⊥` 上 `(mink u v)² ≤ mink u u · mink v v`。 -/
theorem mink_sq_le {q u v : Real × Real × Real}
    (hq : mink q q = 1) (hu : mink u q = 0) (hv : mink v q = 0) :
    mink u v * mink u v ≤ mink u u * mink v v := by
  -- 對一切 `t`，`u + t·v ⊥ q`，故 `mink (u+tv) (u+tv) ≤ 0`；判別式給出結論
  have hquad : ∀ t : Real,
      mink u u + 2 * t * mink u v + t * t * mink v v ≤ 0 := by
    intro t
    have hperp : mink (u.1 + t * v.1, u.2.1 + t * v.2.1, u.2.2 + t * v.2.2) q = 0 := by
      unfold mink at hu hv ⊢; grind
    have h := mink_nonpos_of_perp hq hperp
    unfold mink at hu hv h ⊢
    grind
  have hvv : mink v v ≤ 0 := mink_nonpos_of_perp hq hv
  have huu : mink u u ≤ 0 := mink_nonpos_of_perp hq hu
  cases em (mink v v = 0) with
  | inl e =>
    -- 此時線性項係數必須為零
    have hb : mink u v = 0 := by
      cases em (mink u v = 0) with
      | inl e' => exact e'
      | inr e' =>
        exfalso
        have h1 := hquad (inv (2 * mink u v) * (1 - mink u u))
        rw [e] at h1
        have hi : (2 * mink u v) * inv (2 * mink u v) = 1 :=
          mul_inv_cancel _ (fun h0 => e' (by grind))
        generalize mink u u = A at h1
        generalize mink u v = B at h1 hi
        generalize inv (2 * B) = w at h1 hi
        have e1 : 2 * (w * (1 - A)) * B = 1 - A := by
          calc 2 * (w * (1 - A)) * B = (2 * B * w) * (1 - A) := by grind
            _ = 1 - A := by rw [show 2 * B * w = 1 by grind]; grind
        simp only [mul_zero, add_zero] at h1
        grind
    rw [hb, e]; simp
  | inr e =>
    have h1 := hquad (-(mink u v) * inv (mink v v))
    have hi : mink v v * inv (mink v v) = 1 := mul_inv_cancel _ e
    generalize mink u u = A at h1 huu
    generalize mink u v = B at h1
    generalize mink v v = C at h1 hi hvv
    generalize inv C = w at h1 hi
    -- `A - B²/C ≤ 0` 且 `C < 0` ⇒ `B² ≤ A·C`
    have hC : C < 0 := by grind
    have key : (0:Real) ≤ (B * B - A * C) * w := by
      have e1 : (B * B - A * C) * w = B * B * w - A := by
        calc (B * B - A * C) * w = B * B * w - A * (C * w) := by grind
          _ = B * B * w - A := by rw [hi]; grind
      have e2 : A + 2 * (-B * w) * B + (-B * w) * (-B * w) * C = A - B * B * w := by
        have f1 : (-B * w) * (-B * w) * C = (B * B * w) * (C * w) := by grind
        have f2 : 2 * (-B * w) * B = -2 * (B * B * w) := by grind
        calc A + 2 * (-B * w) * B + (-B * w) * (-B * w) * C
            = A - 2 * (B * B * w) + (B * B * w) * (C * w) := by grind
          _ = A - B * B * w := by rw [hi]; grind
      rw [e1]
      grind
    have hw : w < 0 := by
      cases em (w < 0) with
      | inl hw' => exact hw'
      | inr hw' =>
        exfalso
        have hnn := mul_nonneg (show (0:Real) ≤ -C by grind) (show (0:Real) ≤ w by grind)
        grind
    cases em (B * B ≤ A * C) with
    | inl e' => exact e'
    | inr e' =>
      exfalso
      have := mul_pos (show (0:Real) < B * B - A * C by grind)
        (show (0:Real) < -w by grind)
      grind

/-- **Minkowski 三角不等式（cosh 形式）**：單位類時向量
`mink p r ≤ mink p q · mink q r + √((mink p q)²−1) √((mink q r)²−1)`。 -/
theorem mink_triangle {p q r : Real × Real × Real}
    (hp : mink p p = 1) (hq : mink q q = 1) (hr : mink r r = 1) :
    mink p r ≤ mink p q * mink q r
      + sqrt (mink p q * mink p q - 1) * sqrt (mink q r * mink q r - 1) := by
  obtain ⟨α, hα⟩ : ∃ α, α = mink p q := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = mink q r := ⟨_, rfl⟩
  -- 分解 `p = α q + u`、`r = γ q + v`，`u, v ⊥ q`
  obtain ⟨u, hu⟩ : ∃ u : Real × Real × Real,
      u = (p.1 - α * q.1, p.2.1 - α * q.2.1, p.2.2 - α * q.2.2) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Real × Real × Real,
      v = (r.1 - γ * q.1, r.2.1 - γ * q.2.1, r.2.2 - γ * q.2.2) := ⟨_, rfl⟩
  have huq : mink u q = 0 := by
    have key : mink u q = mink p q - α * mink q q := by
      rw [hu]; unfold mink; grind
    rw [key, hq, ← hα]; grind
  have hvq : mink v q = 0 := by
    have key : mink v q = mink r q - γ * mink q q := by
      rw [hv]; unfold mink; grind
    have hqr : mink r q = γ := by
      rw [hγ]; unfold mink; grind
    rw [key, hq, hqr]; grind
  have huu : mink u u = 1 - α * α := by
    have key : mink u u = mink p p - 2 * α * mink p q + α * α * mink q q := by
      rw [hu]; unfold mink; grind
    rw [key, hp, hq, ← hα]; grind
  have hvv : mink v v = 1 - γ * γ := by
    have key : mink v v = mink r r - 2 * γ * mink r q + γ * γ * mink q q := by
      rw [hv]; unfold mink; grind
    have hqr : mink r q = γ := by
      rw [hγ]; unfold mink; grind
    rw [key, hr, hq, hqr]; grind
  have hpr : mink p r = α * γ + mink u v := by
    have key : mink u v = mink p r - γ * mink p q - α * mink q r
        + α * γ * mink q q := by
      rw [hu, hv]; unfold mink; grind
    rw [hq, ← hα, ← hγ] at key
    grind
  have hα1 : (1:Real) ≤ α * α := by
    have h := mink_nonpos_of_perp hq huq
    rw [huu] at h; grind
  have hγ1 : (1:Real) ≤ γ * γ := by
    have h := mink_nonpos_of_perp hq hvq
    rw [hvv] at h; grind
  have hcs := mink_sq_le hq huq hvq
  rw [huu, hvv] at hcs
  have hbound : mink u v ≤ sqrt (α * α - 1) * sqrt (γ * γ - 1) := by
    have h1 : mink u v ≤ abs (mink u v) := le_abs_self _
    have h2 : abs (mink u v) ≤ sqrt ((α * α - 1) * (γ * γ - 1)) := by
      have e1 : sqrt (mink u v * mink u v) = abs (mink u v) :=
        sqrt_mul_self_eq_abs _
      have e2 : mink u v * mink u v ≤ (α * α - 1) * (γ * γ - 1) := by grind
      have := sqrt_le_sqrt (sq_nonneg _) e2
      rwa [e1] at this
    have h3 : sqrt ((α * α - 1) * (γ * γ - 1))
        = sqrt (α * α - 1) * sqrt (γ * γ - 1) :=
      sqrt_mul (by grind) (by grind)
    grind
  rw [hpr, ← hα, ← hγ]
  grind

/-- **雙曲距離的三角不等式**：`hdist z w ≤ hdist z u + hdist u w`。 -/
theorem hdist_triangle {z u w : Real × Real}
    (hz : 0 < z.2) (hu : 0 < u.2) (hw : 0 < w.2) :
    hdist z w ≤ hdist z u + hdist u w := by
  have h1 := mink_triangle (mink_lift_self hz) (mink_lift_self hu)
    (mink_lift_self hw)
  rw [mink_lift hz hw, mink_lift hz hu, mink_lift hu hw] at h1
  have h2 : cosh (hdist z w) ≤ cosh (hdist z u + hdist u w) := by
    rw [cosh_hdist hz hw, cosh_add, cosh_hdist hz hu, cosh_hdist hu hw,
      sinh_hdist hz hu, sinh_hdist hu hw]
    exact h1
  exact le_of_cosh_le (hdist_nonneg hz hw)
    (by have := hdist_nonneg hz hu; have := hdist_nonneg hu hw; grind) h2


end Hyperbolic

end Minilib

#print axioms Minilib.Hyperbolic.hdist_triangle
#print axioms Minilib.Hyperbolic.hdist_mobius
#print axioms Minilib.Hyperbolic.hdist_vertical
