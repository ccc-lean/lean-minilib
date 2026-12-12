/-
# Minilib.LinearODE

**二階常係數齊次線性 ODE `y'' + p·y' + q·y = 0` 的解空間**：
解由初值 `(y 0, y' 0)` 唯一決定（能量法 + Grönwall），任意初值都可實現，
且依判別式 `D = p² − 4q` 的符號有顯式通解：

- `D > 0`：`y = A·exp(r t) + B·exp(s t)`（相異實根 `r ≠ s`）；
- `D = 0`：`y = (A + B t)·exp(r t)`（重根）；
- `D < 0`：`y = exp(a t)·(A·cos(b t) + B·sin(b t))`（共軛複根 `a ± b i`）。

即解空間是二維的：`y ↦ (y 0, y' 0)` 是解集合到 `ℝ²` 的雙射。
**本層零新公理**（用到既有 `Real`/完備性/`em`，經 `Gronwall`/`Trig`/`Sqrt`）。

限制：常係數、齊次、全域（`t ∈ ℝ`）解；解以 `(y, y')` 二元組呈現
（`IsSol`），不另建函數空間/向量空間抽象。
-/

import Minilib.Gronwall
import Minilib.Trig
import Minilib.Sqrt

set_option autoImplicit false

namespace Minilib

namespace LinearODE

open LinearOrderedField Ring CommRing Field Real RealAnalysis Series Exp Trig Gronwall

/-- `y` 是 `y'' + p·y' + q·y = 0` 的解，`y'` 為其導函數。 -/
def IsSol (p q : Real) (y y' : Real → Real) : Prop :=
  (∀ t, HasDerivAt y t (y' t)) ∧
  ∀ t, HasDerivAt y' t (-p * y' t - q * y t)

/-- 零函數是解。 -/
theorem sol_zero (p q : Real) : IsSol p q (fun _ => 0) (fun _ => 0) :=
  ⟨fun t => deriv_const 0 t, fun t => by
    simpa using deriv_const (0 : Real) t⟩

/-- 解對加法封閉。 -/
theorem sol_add {p q : Real} {y y' z z' : Real → Real}
    (hy : IsSol p q y y') (hz : IsSol p q z z') :
    IsSol p q (fun t => y t + z t) (fun t => y' t + z' t) :=
  ⟨fun t => deriv_add (hy.1 t) (hz.1 t), fun t => by
    have h := deriv_add (hy.2 t) (hz.2 t)
    apply deriv_eq_of h
    grind⟩

/-- 解對常數倍封閉。 -/
theorem sol_const_mul {p q c : Real} {y y' : Real → Real}
    (hy : IsSol p q y y') :
    IsSol p q (fun t => c * y t) (fun t => c * y' t) :=
  ⟨fun t => deriv_const_mul c (hy.1 t), fun t => by
    have h := deriv_const_mul c (hy.2 t)
    apply deriv_eq_of h
    grind⟩

/-- 解對減法封閉。 -/
theorem sol_sub {p q : Real} {y y' z z' : Real → Real}
    (hy : IsSol p q y y') (hz : IsSol p q z z') :
    IsSol p q (fun t => y t - z t) (fun t => y' t - z' t) :=
  ⟨fun t => deriv_sub (hy.1 t) (hz.1 t), fun t => by
    have h := deriv_sub (hy.2 t) (hz.2 t)
    apply deriv_eq_of h
    grind⟩

/-! ## 唯一性：能量法 -/

/-- 能量 `E = w² + w'²` 的導數界：`E' ≤ K·E`，`K = 1 + |q| + 2|p|`。 -/
private theorem energy_bound {p q : Real} {w w' : Real → Real}
    (_hw : IsSol p q w w') (t : Real) :
    2 * w t * w' t + 2 * w' t * (-p * w' t - q * w t) ≤
      (1 + abs q + 2 * abs p) * (w t * w t + w' t * w' t) := by
  have h1 : 0 ≤ (w t - w' t) * (w t - w' t) := sq_nonneg _
  have h2 : 0 ≤ (w t + w' t) * (w t + w' t) := sq_nonneg _
  have hw'2 : 0 ≤ w' t * w' t := sq_nonneg _
  have hw2 : 0 ≤ w t * w t := sq_nonneg _
  -- `|2·w·w'| ≤ w² + w'²`
  have habs : abs (2 * w t * w' t) ≤ w t * w t + w' t * w' t := by
    rw [abs_le]; constructor <;> grind
  -- `-2q·w·w' ≤ |q|·(w² + w'²)`
  have hcross : -(q * (2 * w t * w' t)) ≤
      abs q * (w t * w t + w' t * w' t) := by
    have hle : -(q * (2 * w t * w' t)) ≤ abs (q * (2 * w t * w' t)) :=
      neg_le_abs_self _
    rw [abs_mul] at hle
    exact le_trans _ _ _ hle
      (mul_le_mul_left habs (abs q) (abs_nonneg q))
  -- `-2p·w'² ≤ 2|p|·(w² + w'²)`
  have hdiag : -(2 * p) * (w' t * w' t) ≤
      2 * abs p * (w t * w t + w' t * w' t) := by
    have hp : -(2 * p) ≤ 2 * abs p := by
      have := neg_le_abs_self p; grind
    have h' : -(2 * p) * (w' t * w' t) ≤ 2 * abs p * (w' t * w' t) :=
      mul_le_mul_right hp hw'2
    have hnn : 0 ≤ 2 * abs p * (w t * w t) :=
      mul_nonneg (by have := abs_nonneg p; grind) hw2
    grind
  grind

/-- 初值為零的解在 `t ≥ 0` 處為零（能量 + Grönwall 微分型）。 -/
private theorem sol_eq_zero_nonneg {p q : Real} {w w' : Real → Real}
    (hw : IsSol p q w w') (h0 : w 0 = 0) (h0' : w' 0 = 0)
    {t : Real} (ht : 0 ≤ t) : w t = 0 ∧ w' t = 0 := by
  have hderiv : ∀ s, HasDerivAt (fun s => w s * w s + w' s * w' s) s
      (2 * w s * w' s + 2 * w' s * (-p * w' s - q * w s)) := by
    intro s
    have h := deriv_add (deriv_mul (hw.1 s) (hw.1 s))
      (deriv_mul (hw.2 s) (hw.2 s))
    apply deriv_eq_of h
    grind
  have hcont : ∀ s, ContinuousAt
      (fun s => 2 * w s * w' s + 2 * w' s * (-p * w' s - q * w s)) s := by
    intro s
    have hc : ContinuousAt w s := continuousAt_of_deriv (hw.1 s)
    have hc' : ContinuousAt w' s := continuousAt_of_deriv (hw.2 s)
    apply continuousAt_add
    · exact continuousAt_mul (continuousAt_const_mul 2 hc) hc'
    · apply continuousAt_mul (continuousAt_const_mul 2 hc')
      apply continuousAt_sub
      · exact continuousAt_const_mul (-p) hc'
      · exact continuousAt_const_mul q hc
  have hK : (0 : Real) ≤ 1 + abs q + 2 * abs p := by
    have h1 := abs_nonneg q
    have h2 := abs_nonneg p
    grind
  have hbound := gronwall_differential ht hK hderiv hcont
    (fun s _ _ => energy_bound hw s) t ht (le_refl t)
  have hEt : w t * w t + w' t * w' t ≤ 0 := by
    have h0E : w 0 * w 0 + w' 0 * w' 0 = 0 := by rw [h0, h0']; grind
    rw [h0E] at hbound
    simpa using hbound
  have hw2 : 0 ≤ w t * w t := sq_nonneg _
  have hw'2 : 0 ≤ w' t * w' t := sq_nonneg _
  have heq1 : w t * w t = 0 := by grind
  have heq2 : w' t * w' t = 0 := by grind
  constructor <;> grind [mul_eq_zero]

/-- **唯一性**：初值 `(y 0, y' 0)` 決定整個解。
`t < 0` 由反射 `ŵ(s) = w(−s)`（滿足 `p ↦ −p` 的方程）化約。 -/
theorem sol_unique {p q : Real} {y y' z z' : Real → Real}
    (hy : IsSol p q y y') (hz : IsSol p q z z')
    (h0 : y 0 = z 0) (h0' : y' 0 = z' 0) :
    ∀ t, y t = z t ∧ y' t = z' t := by
  have hw : IsSol p q (fun t => y t - z t) (fun t => y' t - z' t) :=
    sol_sub hy hz
  have hw0 : (fun t => y t - z t) 0 = 0 := by show y 0 - z 0 = 0; grind
  have hw0' : (fun t => y' t - z' t) 0 = 0 := by show y' 0 - z' 0 = 0; grind
  intro t
  by_cases ht : 0 ≤ t
  · have h := sol_eq_zero_nonneg hw hw0 hw0' ht
    constructor <;> grind
  · -- 反射解
    have hneg : IsSol (-p) q (fun s => y (-s) - z (-s))
        (fun s => -(y' (-s) - z' (-s))) := by
      constructor
      · intro s
        have h1 : HasDerivAt (fun s => -s) s (-1) := by
          have h := deriv_neg (deriv_id s)
          apply deriv_eq_of h; grind
        have h2 := deriv_comp h1 (hw.1 (-s))
        apply deriv_eq_of h2; grind
      · intro s
        have h1 : HasDerivAt (fun s => -s) s (-1) := by
          have h := deriv_neg (deriv_id s)
          apply deriv_eq_of h; grind
        have h2 := deriv_neg (deriv_comp h1 (hw.2 (-s)))
        apply deriv_eq_of h2; grind
    have h := sol_eq_zero_nonneg hneg (by rw [show (-(0 : Real)) = 0 from by grind]; grind) (by rw [show (-(0 : Real)) = 0 from by grind]; grind)
      (show (0 : Real) ≤ -t by grind)
    constructor <;> grind

/-! ## 基本解 -/

/-- `(exp (r t))' = r·exp (r t)`。 -/
theorem deriv_exp_mul (r t : Real) :
    HasDerivAt (fun t => exp (r * t)) t (r * exp (r * t)) := by
  have h := deriv_comp (deriv_const_mul r (deriv_id t)) (deriv_exp (r * t))
  apply deriv_eq_of h; grind

/-- `(cos (b t))' = −b·sin (b t)`。 -/
theorem deriv_cos_mul (b t : Real) :
    HasDerivAt (fun t => cos (b * t)) t (-b * sin (b * t)) := by
  have h := deriv_comp (deriv_const_mul b (deriv_id t)) (deriv_cos (b * t))
  apply deriv_eq_of h; grind

/-- `(sin (b t))' = b·cos (b t)`。 -/
theorem deriv_sin_mul (b t : Real) :
    HasDerivAt (fun t => sin (b * t)) t (b * cos (b * t)) := by
  have h := deriv_comp (deriv_const_mul b (deriv_id t)) (deriv_sin (b * t))
  apply deriv_eq_of h; grind

/-- **指數解**：`r` 是特徵方程 `r² + p r + q = 0` 的根 ⇒ `exp (r t)` 是解。 -/
theorem exp_sol {p q r : Real} (hr : r * r + p * r + q = 0) :
    IsSol p q (fun t => exp (r * t)) (fun t => r * exp (r * t)) :=
  ⟨fun t => deriv_exp_mul r t, fun t => by
    have h := deriv_const_mul r (deriv_exp_mul r t)
    apply deriv_eq_of h
    have hcoef : r * r = -p * r - q := by grind
    grind⟩

/-- **重根解**：`r` 是重根（`2r + p = 0` 且滿足特徵方程）⇒ `t·exp (r t)` 是解。 -/
theorem texp_sol {p q r : Real} (hr : r * r + p * r + q = 0)
    (hp : 2 * r + p = 0) :
    IsSol p q (fun t => t * exp (r * t))
      (fun t => (1 + r * t) * exp (r * t)) :=
  ⟨fun t => by
    have h := deriv_mul (deriv_id t) (deriv_exp_mul r t)
    apply deriv_eq_of h; grind,
   fun t => by
    have h1 : HasDerivAt (fun t => 1 + r * t) t r := by
      have h := deriv_add (deriv_const 1 t)
        (deriv_const_mul r (deriv_id t))
      apply deriv_eq_of h; grind
    have h := deriv_mul h1 (deriv_exp_mul r t)
    apply deriv_eq_of h
    have hcoef : r * r = -p * r - q := by grind
    grind⟩

/-- **振盪解（cos）**：`2a + p = 0`、`a² + b² = q`（共軛複根 `a ± b i`）
⇒ `exp (a t)·cos (b t)` 是解。 -/
theorem ecos_sol {p q a b : Real} (h1 : 2 * a + p = 0)
    (h2 : a * a + b * b = q) :
    IsSol p q (fun t => exp (a * t) * cos (b * t))
      (fun t => exp (a * t) * (a * cos (b * t) - b * sin (b * t))) :=
  ⟨fun t => by
    have h := deriv_mul (deriv_exp_mul a t) (deriv_cos_mul b t)
    apply deriv_eq_of h; grind,
   fun t => by
    have h1' : HasDerivAt (fun t => a * cos (b * t) - b * sin (b * t)) t
        (a * (-b * sin (b * t)) - b * (b * cos (b * t))) :=
      deriv_sub (deriv_const_mul a (deriv_cos_mul b t))
        (deriv_const_mul b (deriv_sin_mul b t))
    have h := deriv_mul (deriv_exp_mul a t) h1'
    apply deriv_eq_of h
    grind⟩

/-- **振盪解（sin）**：同上，`exp (a t)·sin (b t)` 是解。 -/
theorem esin_sol {p q a b : Real} (h1 : 2 * a + p = 0)
    (h2 : a * a + b * b = q) :
    IsSol p q (fun t => exp (a * t) * sin (b * t))
      (fun t => exp (a * t) * (a * sin (b * t) + b * cos (b * t))) :=
  ⟨fun t => by
    have h := deriv_mul (deriv_exp_mul a t) (deriv_sin_mul b t)
    apply deriv_eq_of h; grind,
   fun t => by
    have h1' : HasDerivAt (fun t => a * sin (b * t) + b * cos (b * t)) t
        (a * (b * cos (b * t)) + b * (-b * sin (b * t))) :=
      deriv_add (deriv_const_mul a (deriv_sin_mul b t))
        (deriv_const_mul b (deriv_cos_mul b t))
    have h := deriv_mul (deriv_exp_mul a t) h1'
    apply deriv_eq_of h
    grind⟩

/-! ## 通解形式與存在性 -/

/-- 相異實根：任意初值有 `A·exp (r t) + B·exp (s t)` 形式的解實現。 -/
theorem exists_sol_exp_exp {p q r s : Real}
    (hr : r * r + p * r + q = 0) (hs : s * s + p * s + q = 0)
    (hrs : r ≠ s) (y0 y1 : Real) :
    ∃ A B y y', IsSol p q y y' ∧ y 0 = y0 ∧ y' 0 = y1 ∧
      ∀ t, y t = A * exp (r * t) + B * exp (s * t) := by
  refine ⟨(y1 - s * y0) / (r - s), (r * y0 - y1) / (r - s), _, _,
    sol_add (sol_const_mul (exp_sol hr)) (sol_const_mul (exp_sol hs)),
    ?_, ?_, fun t => rfl⟩
  · show (y1 - s * y0) / (r - s) * exp (r * 0) +
        (r * y0 - y1) / (r - s) * exp (s * 0) = y0
    rw [show r * (0 : Real) = 0 by grind, show s * (0 : Real) = 0 by grind,
      exp_zero]
    have hinv : inv (r - s) * (r - s) = 1 :=
      inv_mul_cancel _ (by grind)
    grind [div_eq_mul_inv]
  · show (y1 - s * y0) / (r - s) * (r * exp (r * 0)) +
        (r * y0 - y1) / (r - s) * (s * exp (s * 0)) = y1
    rw [show r * (0 : Real) = 0 by grind, show s * (0 : Real) = 0 by grind,
      exp_zero]
    have hinv : inv (r - s) * (r - s) = 1 :=
      inv_mul_cancel _ (by grind)
    grind [div_eq_mul_inv]

/-- **通解（相異實根）**：每個解都是 `A·exp (r t) + B·exp (s t)`。 -/
theorem sol_form_exp_exp {p q r s : Real}
    (hr : r * r + p * r + q = 0) (hs : s * s + p * s + q = 0)
    (hrs : r ≠ s) {y y' : Real → Real} (hy : IsSol p q y y') :
    ∃ A B, ∀ t, y t = A * exp (r * t) + B * exp (s * t) := by
  obtain ⟨A, B, z, z', hz, hz0, hz1, hzform⟩ :=
    exists_sol_exp_exp hr hs hrs (y 0) (y' 0)
  exact ⟨A, B, fun t => by
    rw [(sol_unique hy hz hz0.symm hz1.symm t).1, hzform t]⟩

/-- 重根：任意初值有 `(A + B t)·exp (r t)` 形式的解實現。 -/
theorem exists_sol_texp {p q r : Real}
    (hr : r * r + p * r + q = 0) (hp : 2 * r + p = 0) (y0 y1 : Real) :
    ∃ A B y y', IsSol p q y y' ∧ y 0 = y0 ∧ y' 0 = y1 ∧
      ∀ t, y t = (A + B * t) * exp (r * t) := by
  refine ⟨y0, y1 - r * y0,
    fun t => y0 * exp (r * t) + (y1 - r * y0) * (t * exp (r * t)),
    fun t => y0 * (r * exp (r * t)) +
      (y1 - r * y0) * ((1 + r * t) * exp (r * t)),
    sol_add (sol_const_mul (exp_sol hr)) (sol_const_mul (texp_sol hr hp)),
    ?_, ?_, fun t => by grind⟩
  · show y0 * exp (r * 0) + (y1 - r * y0) * (0 * exp (r * 0)) = y0
    rw [show r * (0 : Real) = 0 by grind, exp_zero]; grind
  · show y0 * (r * exp (r * 0)) +
        (y1 - r * y0) * ((1 + r * 0) * exp (r * 0)) = y1
    rw [show r * (0 : Real) = 0 by grind, exp_zero]; grind

/-- **通解（重根）**：每個解都是 `(A + B t)·exp (r t)`。 -/
theorem sol_form_texp {p q r : Real}
    (hr : r * r + p * r + q = 0) (hp : 2 * r + p = 0)
    {y y' : Real → Real} (hy : IsSol p q y y') :
    ∃ A B, ∀ t, y t = (A + B * t) * exp (r * t) := by
  obtain ⟨A, B, z, z', hz, hz0, hz1, hzform⟩ :=
    exists_sol_texp hr hp (y 0) (y' 0)
  exact ⟨A, B, fun t => by
    rw [(sol_unique hy hz hz0.symm hz1.symm t).1, hzform t]⟩

/-- 共軛複根：任意初值有 `exp (a t)·(A·cos (b t) + B·sin (b t))` 形式的解實現。 -/
theorem exists_sol_ecos_esin {p q a b : Real}
    (h1 : 2 * a + p = 0) (h2 : a * a + b * b = q) (hb : b ≠ 0)
    (y0 y1 : Real) :
    ∃ A B y y', IsSol p q y y' ∧ y 0 = y0 ∧ y' 0 = y1 ∧
      ∀ t, y t = exp (a * t) * (A * cos (b * t) + B * sin (b * t)) := by
  refine ⟨y0, (y1 - a * y0) / b,
    fun t => y0 * (exp (a * t) * cos (b * t)) +
      (y1 - a * y0) / b * (exp (a * t) * sin (b * t)),
    fun t => y0 * (exp (a * t) * (a * cos (b * t) - b * sin (b * t))) +
      (y1 - a * y0) / b *
        (exp (a * t) * (a * sin (b * t) + b * cos (b * t))),
    sol_add (sol_const_mul (ecos_sol h1 h2))
      (sol_const_mul (esin_sol h1 h2)), ?_, ?_, fun t => by grind⟩
  · show y0 * (exp (a * 0) * cos (b * 0)) +
        (y1 - a * y0) / b * (exp (a * 0) * sin (b * 0)) = y0
    rw [show a * (0 : Real) = 0 by grind, show b * (0 : Real) = 0 by grind,
      exp_zero, cos_zero, sin_zero]
    grind
  · show y0 * (exp (a * 0) * (a * cos (b * 0) - b * sin (b * 0))) +
        (y1 - a * y0) / b *
          (exp (a * 0) * (a * sin (b * 0) + b * cos (b * 0))) = y1
    rw [show a * (0 : Real) = 0 by grind, show b * (0 : Real) = 0 by grind,
      exp_zero, cos_zero, sin_zero]
    have hinv : inv b * b = 1 := inv_mul_cancel _ hb
    grind [div_eq_mul_inv]

/-- **通解（共軛複根）**：每個解都是
`exp (a t)·(A·cos (b t) + B·sin (b t))`。 -/
theorem sol_form_ecos_esin {p q a b : Real}
    (h1 : 2 * a + p = 0) (h2 : a * a + b * b = q) (hb : b ≠ 0)
    {y y' : Real → Real} (hy : IsSol p q y y') :
    ∃ A B, ∀ t, y t = exp (a * t) * (A * cos (b * t) + B * sin (b * t)) := by
  obtain ⟨A, B, z, z', hz, hz0, hz1, hzform⟩ :=
    exists_sol_ecos_esin h1 h2 hb (y 0) (y' 0)
  exact ⟨A, B, fun t => by
    rw [(sol_unique hy hz hz0.symm hz1.symm t).1, hzform t]⟩

/-- 判別式根公式：`d² = p² − 4q` ⇒ `(−p ± d)/2` 滿足特徵方程。 -/
private theorem disc_roots {p q d : Real} (hd : d * d = p * p - 4 * q) :
    ((-p + d) / 2) * ((-p + d) / 2) + p * ((-p + d) / 2) + q = 0 ∧
    ((-p - d) / 2) * ((-p - d) / 2) + p * ((-p - d) / 2) + q = 0 := by
  have hinv : inv (2 : Real) * 2 = 1 := inv_mul_cancel _ (Ne.symm two_pos.2)
  have h2 : inv (2 : Real) + inv 2 = 1 := by grind
  have h4 : inv (2 : Real) * inv 2 * 4 = 1 := by grind
  constructor <;> simp only [div_eq_mul_inv] <;> grind

/-- 重根公式：`p² − 4q = 0` ⇒ `r = −p/2` 滿足特徵方程且 `2r + p = 0`。 -/
private theorem disc_zero_root {p q : Real} (hD : p * p - 4 * q = 0) :
    (-p / 2) * (-p / 2) + p * (-p / 2) + q = 0 ∧ 2 * (-p / 2) + p = 0 := by
  have hinv : inv (2 : Real) * 2 = 1 := inv_mul_cancel _ (Ne.symm two_pos.2)
  have h2 : inv (2 : Real) + inv 2 = 1 := by grind
  have h4 : inv (2 : Real) * inv 2 * 4 = 1 := by grind
  constructor <;> simp only [div_eq_mul_inv] <;> grind

/-- 共軛複根公式：`d² = −(p² − 4q)` ⇒ `a = −p/2`、`b = d/2` 滿足
`2a + p = 0`、`a² + b² = q`。 -/
private theorem disc_neg_roots {p q d : Real}
    (hd : d * d = -(p * p - 4 * q)) :
    2 * (-p / 2) + p = 0 ∧ (-p / 2) * (-p / 2) + (d / 2) * (d / 2) = q := by
  have hinv : inv (2 : Real) * 2 = 1 := inv_mul_cancel _ (Ne.symm two_pos.2)
  have h2 : inv (2 : Real) + inv 2 = 1 := by grind
  have h4 : inv (2 : Real) * inv 2 * 4 = 1 := by grind
  constructor <;> simp only [div_eq_mul_inv] <;> grind

/-- **判別式 `D > 0`**：存在相異實根 `r ≠ s`，通解為
`A·exp (r t) + B·exp (s t)`。 -/
theorem sol_form_disc_pos {p q : Real} (hD : 0 < p * p - 4 * q)
    {y y' : Real → Real} (hy : IsSol p q y y') :
    ∃ r s A B, r ≠ s ∧ ∀ t, y t = A * exp (r * t) + B * exp (s * t) := by
  obtain ⟨d, hd0, hd2⟩ := exists_sqrt (le_of_lt hD)
  have hdpos : 0 < d := by
    by_cases hne : d = 0
    · grind
    · grind [abs_nonneg d]
  refine ⟨(-p + d) / 2, (-p - d) / 2, ?_⟩
  have hroots := disc_roots hd2
  obtain ⟨A, B, hform⟩ := sol_form_exp_exp (p := p) (q := q)
    (r := (-p + d) / 2) (s := (-p - d) / 2) hroots.1 hroots.2
    (by have hinv : inv (2 : Real) * 2 = 1 :=
          inv_mul_cancel _ (Ne.symm two_pos.2)
        simp only [div_eq_mul_inv]; grind) hy
  exact ⟨A, B, by
    have hinv : inv (2 : Real) * 2 = 1 := inv_mul_cancel _ (Ne.symm two_pos.2)
    simp only [div_eq_mul_inv]; grind, hform⟩

/-- **判別式 `D = 0`**：通解為 `(A + B t)·exp (r t)`，`r = −p/2`。 -/
theorem sol_form_disc_zero {p q : Real} (hD : p * p - 4 * q = 0)
    {y y' : Real → Real} (hy : IsSol p q y y') :
    ∃ r A B, ∀ t, y t = (A + B * t) * exp (r * t) := by
  have hroot := disc_zero_root hD
  obtain ⟨A, B, hform⟩ := sol_form_texp (p := p) (q := q) (r := -p / 2)
    hroot.1 hroot.2 hy
  exact ⟨-p / 2, A, B, hform⟩

/-- **判別式 `D < 0`**：通解為 `exp (a t)·(A·cos (b t) + B·sin (b t))`，
`a = −p/2`、`b > 0`。 -/
theorem sol_form_disc_neg {p q : Real} (hD : p * p - 4 * q < 0)
    {y y' : Real → Real} (hy : IsSol p q y y') :
    ∃ a b A B, 0 < b ∧
      ∀ t, y t = exp (a * t) * (A * cos (b * t) + B * sin (b * t)) := by
  obtain ⟨d, hd0, hd2⟩ := exists_sqrt (show (0 : Real) ≤ -(p * p - 4 * q) by grind)
  have hdpos : 0 < d := by
    by_cases hne : d = 0
    · grind
    · grind [abs_nonneg d]
  have hroots := disc_neg_roots hd2
  obtain ⟨A, B, hform⟩ := sol_form_ecos_esin (p := p) (q := q)
    (a := -p / 2) (b := d / 2) hroots.1 hroots.2
    (by have hinv : inv (2 : Real) * 2 = 1 :=
          inv_mul_cancel _ (Ne.symm two_pos.2)
        simp only [div_eq_mul_inv]; grind) hy
  exact ⟨-p / 2, d / 2, A, B, by
    have hpos2 : (0 : Real) < inv 2 := inv_pos two_pos
    rw [div_eq_mul_inv]; grind [mul_pos hdpos hpos2], hform⟩

/-- **存在性**：任意初值 `(y0, y1)` 都有解實現。
與 `sol_unique` 合起來：解空間由初值雙射到 `ℝ²`，是二維的。 -/
theorem exists_sol_of_init (p q y0 y1 : Real) :
    ∃ y y', IsSol p q y y' ∧ y 0 = y0 ∧ y' 0 = y1 := by
  by_cases hD : 0 < p * p - 4 * q
  · obtain ⟨d, hd0, hd2⟩ := exists_sqrt (le_of_lt hD)
    have hdpos : 0 < d := by
      by_cases hne : d = 0
      · grind
      · grind [abs_nonneg d]
    have hroots := disc_roots hd2
    obtain ⟨_, _, y, y', hy, h0, h1, _⟩ := exists_sol_exp_exp
      (p := p) (q := q) (r := (-p + d) / 2) (s := (-p - d) / 2)
      hroots.1 hroots.2
      (by have hinv : inv (2 : Real) * 2 = 1 :=
            inv_mul_cancel _ (Ne.symm two_pos.2)
          simp only [div_eq_mul_inv]; grind) y0 y1
    exact ⟨y, y', hy, h0, h1⟩
  · by_cases hD0 : p * p - 4 * q = 0
    · have hroot := disc_zero_root hD0
      obtain ⟨_, _, y, y', hy, h0, h1, _⟩ := exists_sol_texp
        (p := p) (q := q) (r := -p / 2) hroot.1 hroot.2 y0 y1
      exact ⟨y, y', hy, h0, h1⟩
    · have hDneg : p * p - 4 * q < 0 := by grind
      obtain ⟨d, hd0, hd2⟩ :=
        exists_sqrt (show (0 : Real) ≤ -(p * p - 4 * q) by grind)
      have hdpos : 0 < d := by
        by_cases hne : d = 0
        · grind
        · grind [abs_nonneg d]
      have hroots := disc_neg_roots hd2
      obtain ⟨_, _, y, y', hy, h0, h1, _⟩ := exists_sol_ecos_esin
        (p := p) (q := q) (a := -p / 2) (b := d / 2)
        hroots.1 hroots.2
        (by have hinv : inv (2 : Real) * 2 = 1 :=
              inv_mul_cancel _ (Ne.symm two_pos.2)
            rw [div_eq_mul_inv]; grind) y0 y1
      exact ⟨y, y', hy, h0, h1⟩

#print axioms sol_unique
#print axioms exists_sol_of_init
#print axioms sol_form_disc_pos
#print axioms sol_form_disc_zero
#print axioms sol_form_disc_neg

end LinearODE

end Minilib
