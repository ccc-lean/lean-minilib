/-
# Minilib.CurveFundamental

**平面曲線基本定理**：曲率決定單位速率曲線，至剛體運動。**本層零公理**
（用到完備性：積分、平方根），依賴 `CurveRigid`、`FTC`、`Exp`。

- **存在性**（`exists_curve_of_curvature`）：任一處處連續的曲率函數 `κ`，
  取切角 `θ(s) = θ₀ + ∫₀ˢ κ`、曲線 `γ(s) = γ₀ + ∫₀ˢ (cos θ, sin θ)`，
  則 `γ` 單位速率且曲率恰為 `κ`，初值 `γ(0) = γ₀`、`γ'(0) = (cos θ₀, sin θ₀)`。
- **唯一性**（`curve_unique_up_to_rigid`）：兩條單位速率、同曲率的曲線
  只差一個旋轉加平移。證明走 Frenet 方程 `T' = κN`：兩切向量的內積與
  外積導數皆為零，故旋轉角恆定，再積分回曲線本身。
- 中間工具：帶號積分 `signedIntegral f s = ∫₀ˢ f`（`s < 0` 時取負），
  連續函數的全域原函數（`deriv_signedIntegral`）。
-/

import Minilib.CurveRigid
import Minilib.FTC
import Minilib.Exp

set_option autoImplicit false

namespace Minilib

namespace Curve

open LinearOrderedField Ring CommRing Field Real RealAnalysis Trig Integral FTC Exp

/-! ## 帶號積分：連續函數的全域原函數 -/

open scoped Classical in
/-- **帶號積分** `∫₀ˢ f`：`s ≥ 0` 時為 `∫₀ˢ f`，`s < 0` 時為 `−∫ₛ⁰ f`。 -/
noncomputable def signedIntegral (f : Real → Real) (s : Real) : Real :=
  if 0 ≤ s then integral f 0 s else -integral f s 0

/-- 導數是局部性質：兩函數在 `a` 附近相等，導數相同。 -/
theorem deriv_congr {f g : Real → Real} {a d : Real}
    (h : ∃ δ, 0 < δ ∧ ∀ x, abs (x - a) < δ → f x = g x)
    (hf : HasDerivAt f a d) : HasDerivAt g a d := by
  obtain ⟨δ₀, hδ₀, hfg⟩ := h
  intro ε hε
  obtain ⟨δ, hδ, hlim⟩ := hf ε hε
  refine ⟨min δ δ₀, lt_min hδ hδ₀, fun x hx hd => ?_⟩
  rw [dist_eq_abs] at hd
  have h1 : abs (x - a) < δ := lt_of_lt_of_le hd (min_le_left _ _)
  have h2 : abs (x - a) < δ₀ := lt_of_lt_of_le hd (min_le_right _ _)
  have haa : abs (a - a) < δ₀ := by
    have : abs (a - a) = 0 := by grind [abs]
    rw [this]; exact hδ₀
  have hlim' : abs ((f x - f a) / (x - a) - d) < ε :=
    hlim x hx (by rw [dist_eq_abs]; exact h1)
  rw [hfg x h2, hfg a haa] at hlim'
  exact hlim'

/-- 帶號積分求導的輔助版：任取 `a < 0`、`a ≤ s − 1`，
在 `s` 附近帶號積分等於 `∫ₐˢ f − ∫ₐ⁰ f`，再用 FTC 第一定理。 -/
theorem deriv_signedIntegral_aux {f : Real → Real} (hf : ∀ x, ContinuousAt f x)
    {s a : Real} (ha0 : a < 0) (ha1 : a ≤ s - 1) :
    HasDerivAt (signedIntegral f) s (f s) := by
  have has : a < s := lt_of_le_of_lt ha1 (by grind)
  have hloc : ∀ t, abs (t - s) < 1 →
      (fun u => integral f a u - integral f a 0) t = signedIntegral f t := by
    intro t ht
    have ht1 : s - 1 < t := by grind [abs]
    have hat : a ≤ t := le_of_lt (lt_of_le_of_lt ha1 ht1)
    by_cases ht0 : 0 ≤ t
    · have hadd := integral_add_interval (le_of_lt ha0) ht0 (fun x _ _ => hf x)
      unfold signedIntegral
      simp only [ht0, ↓reduceIte]
      grind
    · have ht0' : t ≤ 0 := le_of_lt (by grind : t < 0)
      have hadd := integral_add_interval hat ht0' (fun x _ _ => hf x)
      unfold signedIntegral
      simp only [ht0, ↓reduceIte]
      grind
  have hderiv : HasDerivAt (fun u => integral f a u - integral f a 0) s (f s) :=
    deriv_eq_of (deriv_sub (ftc1 (b := s + 1) (fun x _ _ => hf x) has (by grind))
      (deriv_const (integral f a 0) s)) (sub_zero _)
  exact deriv_congr ⟨1, by grind, hloc⟩ hderiv

/-- **帶號積分是原函數**：`f` 處處連續 ⇒ `(∫₀ˢ f)' = f(s)`（所有 `s`，含負的）。 -/
theorem deriv_signedIntegral {f : Real → Real} (hf : ∀ x, ContinuousAt f x) (s : Real) :
    HasDerivAt (signedIntegral f) s (f s) := by
  have habs : -abs s ≤ s := by grind [abs]
  have hnonneg := abs_nonneg s
  exact deriv_signedIntegral_aux hf (a := -(abs s) - 1) (by grind) (by grind)

/-- 帶號積分在 0 處為 0。 -/
theorem signedIntegral_zero {f : Real → Real} (hf : ∀ x, ContinuousAt f x) :
    signedIntegral f 0 = 0 := by
  unfold signedIntegral
  simp only [le_refl (0 : Real), ↓reduceIte]
  have hadd := integral_add_interval (le_refl 0) (le_refl 0) (fun x _ _ => hf x)
  grind

/-! ## 存在性：由曲率積分出曲線 -/

/-- 切角 `θ(s) = θ₀ + ∫₀ˢ κ`。 -/
noncomputable def angleOf (κ : Real → Real) (θ₀ s : Real) : Real :=
  θ₀ + signedIntegral κ s

/-- **切角的導數是曲率** `θ' = κ`。 -/
theorem deriv_angleOf {κ : Real → Real} (hκ : ∀ x, ContinuousAt κ x) (θ₀ s : Real) :
    HasDerivAt (angleOf κ θ₀) s (κ s) :=
  deriv_eq_of (deriv_add (deriv_const θ₀ s) (deriv_signedIntegral hκ s)) (zero_add _)

/-- 由曲率造出的曲線的 x 分量 `x₀ + ∫₀ˢ cos θ`。 -/
noncomputable def curveX (κ : Real → Real) (θ₀ x₀ s : Real) : Real :=
  x₀ + signedIntegral (fun t => cos (angleOf κ θ₀ t)) s

/-- 由曲率造出的曲線的 y 分量 `y₀ + ∫₀ˢ sin θ`。 -/
noncomputable def curveY (κ : Real → Real) (θ₀ y₀ s : Real) : Real :=
  y₀ + signedIntegral (fun t => sin (angleOf κ θ₀ t)) s

/-- `cos θ`、`sin θ` 處處連續（θ 可微、cos/sin 可微）。 -/
theorem continuous_cos_angleOf {κ : Real → Real} (hκ : ∀ x, ContinuousAt κ x)
    (θ₀ s : Real) : ContinuousAt (fun t => cos (angleOf κ θ₀ t)) s :=
  continuousAt_comp (continuousAt_of_deriv (deriv_angleOf hκ θ₀ s))
    (continuousAt_of_deriv (deriv_cos _))

/-- `sin θ` 處處連續。 -/
theorem continuous_sin_angleOf {κ : Real → Real} (hκ : ∀ x, ContinuousAt κ x)
    (θ₀ s : Real) : ContinuousAt (fun t => sin (angleOf κ θ₀ t)) s :=
  continuousAt_comp (continuousAt_of_deriv (deriv_angleOf hκ θ₀ s))
    (continuousAt_of_deriv (deriv_sin _))

/-- **曲線的一階導數是單位切向量** `(cos θ, sin θ)`。 -/
theorem deriv_curve {κ : Real → Real} (hκ : ∀ x, ContinuousAt κ x) (θ₀ x₀ y₀ s : Real) :
    HasDerivAt (curveX κ θ₀ x₀) s (cos (angleOf κ θ₀ s)) ∧
      HasDerivAt (curveY κ θ₀ y₀) s (sin (angleOf κ θ₀ s)) :=
  ⟨deriv_eq_of (deriv_add (deriv_const x₀ s)
      (deriv_signedIntegral (continuous_cos_angleOf hκ θ₀) s)) (zero_add _),
   deriv_eq_of (deriv_add (deriv_const y₀ s)
      (deriv_signedIntegral (continuous_sin_angleOf hκ θ₀) s)) (zero_add _)⟩

/-- **曲線的二階導數** `(−κ sin θ, κ cos θ)`。 -/
theorem deriv_curve' {κ : Real → Real} (hκ : ∀ x, ContinuousAt κ x) (θ₀ s : Real) :
    HasDerivAt (fun t => cos (angleOf κ θ₀ t)) s (-(κ s * sin (angleOf κ θ₀ s))) ∧
      HasDerivAt (fun t => sin (angleOf κ θ₀ t)) s (κ s * cos (angleOf κ θ₀ s)) :=
  ⟨deriv_eq_of (deriv_comp (deriv_angleOf hκ θ₀ s) (deriv_cos _)) (by grind),
   deriv_eq_of (deriv_comp (deriv_angleOf hκ θ₀ s) (deriv_sin _)) (by grind)⟩

/-- **存在性**：任一處處連續的 `κ` 都是某條單位速率曲線的曲率，
且可指定起點與初始切角。 -/
theorem exists_curve_of_curvature {κ : Real → Real} (hκ : ∀ x, ContinuousAt κ x)
    (θ₀ x₀ y₀ : Real) :
    ∃ x y x' y' x'' y'',
      (∀ s, HasDerivAt x s (x' s)) ∧ (∀ s, HasDerivAt y s (y' s)) ∧
      (∀ s, HasDerivAt x' s (x'' s)) ∧ (∀ s, HasDerivAt y' s (y'' s)) ∧
      (∀ s, speed x' y' s = 1) ∧ (∀ s, curvature x' y' x'' y'' s = κ s) ∧
      x 0 = x₀ ∧ y 0 = y₀ ∧ x' 0 = cos θ₀ ∧ y' 0 = sin θ₀ := by
  refine ⟨curveX κ θ₀ x₀, curveY κ θ₀ y₀,
    fun s => cos (angleOf κ θ₀ s), fun s => sin (angleOf κ θ₀ s),
    fun s => -(κ s * sin (angleOf κ θ₀ s)), fun s => κ s * cos (angleOf κ θ₀ s),
    fun s => (deriv_curve hκ θ₀ x₀ y₀ s).1, fun s => (deriv_curve hκ θ₀ x₀ y₀ s).2,
    fun s => (deriv_curve' hκ θ₀ s).1, fun s => (deriv_curve' hκ θ₀ s).2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    unfold speed speedSq
    have h := sin_sq_add_cos_sq (angleOf κ θ₀ s)
    rw [show cos (angleOf κ θ₀ s) * cos (angleOf κ θ₀ s)
        + sin (angleOf κ θ₀ s) * sin (angleOf κ θ₀ s) = 1 by grind]
    exact Real.sqrt_one
  · intro s
    unfold curvature speed speedSq curvNum
    have h := sin_sq_add_cos_sq (angleOf κ θ₀ s)
    rw [show cos (angleOf κ θ₀ s) * cos (angleOf κ θ₀ s)
        + sin (angleOf κ θ₀ s) * sin (angleOf κ θ₀ s) = 1 by grind, Real.sqrt_one]
    have hinv : inv (1 : Real) = 1 := inv_one
    grind
  · unfold curveX
    rw [signedIntegral_zero (continuous_cos_angleOf hκ θ₀), add_zero]
  · unfold curveY
    rw [signedIntegral_zero (continuous_sin_angleOf hκ θ₀), add_zero]
  · show cos (θ₀ + signedIntegral κ 0) = cos θ₀
    rw [signedIntegral_zero hκ, add_zero]
  · show sin (θ₀ + signedIntegral κ 0) = sin θ₀
    rw [signedIntegral_zero hκ, add_zero]

/-! ## 唯一性：同曲率單位速率曲線只差剛體運動 -/

/-- 單位速率時曲率分子就是曲率。 -/
theorem curvNum_of_curvature {x' y' x'' y'' κ : Real → Real} {s : Real}
    (hunit : speedSq x' y' s = 1) (hcurv : curvature x' y' x'' y'' s = κ s) :
    curvNum x' y' x'' y'' s = κ s := by
  unfold curvature speed at hcurv
  rw [hunit, Real.sqrt_one] at hcurv
  have hinv : inv (1 : Real) = 1 := inv_one
  grind

/-- **Frenet 方程**：單位速率曲線的加速度是 `κ` 倍法向量，
`x'' = −κy'`、`y'' = κx'`。由 `x'² + y'² = 1` 微分得 `x'x'' + y'y'' = 0`，
與曲率分子 `x'y'' − y'x'' = κ` 聯立解出。 -/
theorem frenet {x' y' x'' y'' κ : Real → Real}
    (hx' : ∀ s, HasDerivAt x' s (x'' s)) (hy' : ∀ s, HasDerivAt y' s (y'' s))
    (hunit : ∀ s, speedSq x' y' s = 1)
    (hcurv : ∀ s, curvature x' y' x'' y'' s = κ s) (s : Real) :
    x'' s = -(κ s * y' s) ∧ y'' s = κ s * x' s := by
  have hfun : (fun t => x' t * x' t + y' t * y' t) = fun _ => 1 :=
    funext fun t => hunit t
  have hderiv : HasDerivAt (fun t => x' t * x' t + y' t * y' t) s
      (x'' s * x' s + x' s * x'' s + (y'' s * y' s + y' s * y'' s)) :=
    deriv_add (deriv_mul (hx' s) (hx' s)) (deriv_mul (hy' s) (hy' s))
  rw [hfun] at hderiv
  have hzero : x'' s * x' s + x' s * x'' s + (y'' s * y' s + y' s * y'' s) = 0 :=
    lim_unique hderiv (deriv_const 1 s)
  have e1 : x' s * x'' s + y' s * y'' s = 0 := by
    have h2 : (2 : Real) * (x' s * x'' s + y' s * y'' s) = 0 := by grind
    have h2ne : (2 : Real) ≠ 0 := by grind
    calc x' s * x'' s + y' s * y'' s
        = inv 2 * (2 * (x' s * x'' s + y' s * y'' s)) := by
          rw [← mul_assoc, inv_mul_cancel 2 h2ne, one_mul]
      _ = 0 := by rw [h2, mul_zero]
  have hnum := curvNum_of_curvature (hunit s) (hcurv s)
  have hsq : x' s * x' s + y' s * y' s = 1 := hunit s
  unfold curvNum at hnum
  constructor <;> grind

/-- **唯一性**：兩條單位速率、同曲率 `κ` 的曲線只差旋轉加平移。
兩切向量的內積 `u` 與外積 `v` 由 Frenet 方程知導數為零，故為常數
`c, s`（`c² + s² = 1`），且第二條的切向量處處是第一條的旋轉；
再積分回位置。 -/
theorem curve_unique_up_to_rigid
    {κ x₁ y₁ x₁' y₁' x₁'' y₁'' x₂ y₂ x₂' y₂' x₂'' y₂'' : Real → Real}
    (hx₁ : ∀ s, HasDerivAt x₁ s (x₁' s)) (hy₁ : ∀ s, HasDerivAt y₁ s (y₁' s))
    (hx₁' : ∀ s, HasDerivAt x₁' s (x₁'' s)) (hy₁' : ∀ s, HasDerivAt y₁' s (y₁'' s))
    (hx₂ : ∀ s, HasDerivAt x₂ s (x₂' s)) (hy₂ : ∀ s, HasDerivAt y₂ s (y₂' s))
    (hx₂' : ∀ s, HasDerivAt x₂' s (x₂'' s)) (hy₂' : ∀ s, HasDerivAt y₂' s (y₂'' s))
    (hunit₁ : ∀ s, speedSq x₁' y₁' s = 1) (hunit₂ : ∀ s, speedSq x₂' y₂' s = 1)
    (hcurv₁ : ∀ s, curvature x₁' y₁' x₁'' y₁'' s = κ s)
    (hcurv₂ : ∀ s, curvature x₂' y₂' x₂'' y₂'' s = κ s) :
    ∃ c s p q, c * c + s * s = 1 ∧
      (∀ t, x₂ t = c * x₁ t - s * y₁ t + p) ∧
      (∀ t, y₂ t = s * x₁ t + c * y₁ t + q) := by
  -- 內積與外積
  have hu : ∀ t, HasDerivAt (fun u => x₁' u * x₂' u + y₁' u * y₂' u) t 0 := by
    intro t
    have hf₁ := frenet hx₁' hy₁' hunit₁ hcurv₁ t
    have hf₂ := frenet hx₂' hy₂' hunit₂ hcurv₂ t
    exact deriv_eq_of (deriv_add (deriv_mul (hx₁' t) (hx₂' t))
      (deriv_mul (hy₁' t) (hy₂' t))) (by grind)
  have hv : ∀ t, HasDerivAt (fun u => x₁' u * y₂' u - y₁' u * x₂' u) t 0 := by
    intro t
    have hf₁ := frenet hx₁' hy₁' hunit₁ hcurv₁ t
    have hf₂ := frenet hx₂' hy₂' hunit₂ hcurv₂ t
    exact deriv_eq_of (deriv_sub (deriv_mul (hx₁' t) (hy₂' t))
      (deriv_mul (hy₁' t) (hx₂' t))) (by grind)
  -- c, s 為 t = 0 處的內積/外積，處處恆定
  refine ⟨x₁' 0 * x₂' 0 + y₁' 0 * y₂' 0, x₁' 0 * y₂' 0 - y₁' 0 * x₂' 0,
    x₂ 0 - ((x₁' 0 * x₂' 0 + y₁' 0 * y₂' 0) * x₁ 0
      - (x₁' 0 * y₂' 0 - y₁' 0 * x₂' 0) * y₁ 0),
    y₂ 0 - ((x₁' 0 * y₂' 0 - y₁' 0 * x₂' 0) * x₁ 0
      + (x₁' 0 * x₂' 0 + y₁' 0 * y₂' 0) * y₁ 0), ?_, ?_, ?_⟩
  · have h₁ : x₁' 0 * x₁' 0 + y₁' 0 * y₁' 0 = 1 := hunit₁ 0
    have h₂ : x₂' 0 * x₂' 0 + y₂' 0 * y₂' 0 = 1 := hunit₂ 0
    grind
  · -- 切向量旋轉關係，再積分
    have htan : ∀ t, x₂' t = (x₁' 0 * x₂' 0 + y₁' 0 * y₂' 0) * x₁' t
        - (x₁' 0 * y₂' 0 - y₁' 0 * x₂' 0) * y₁' t := by
      intro t
      have hcu := eq_of_deriv_zero hu t
      have hcv := eq_of_deriv_zero hv t
      have h₁ : x₁' t * x₁' t + y₁' t * y₁' t = 1 := hunit₁ t
      grind
    have hderiv : ∀ t, HasDerivAt
        (fun u => x₂ u - ((x₁' 0 * x₂' 0 + y₁' 0 * y₂' 0) * x₁ u
          - (x₁' 0 * y₂' 0 - y₁' 0 * x₂' 0) * y₁ u)) t 0 := by
      intro t
      exact deriv_eq_of (deriv_sub (hx₂ t)
        (deriv_sub (deriv_const_mul _ (hx₁ t)) (deriv_const_mul _ (hy₁ t))))
        (by rw [htan t]; grind)
    intro t
    have := eq_of_deriv_zero hderiv t
    grind
  · have htan : ∀ t, y₂' t = (x₁' 0 * y₂' 0 - y₁' 0 * x₂' 0) * x₁' t
        + (x₁' 0 * x₂' 0 + y₁' 0 * y₂' 0) * y₁' t := by
      intro t
      have hcu := eq_of_deriv_zero hu t
      have hcv := eq_of_deriv_zero hv t
      have h₁ : x₁' t * x₁' t + y₁' t * y₁' t = 1 := hunit₁ t
      grind
    have hderiv : ∀ t, HasDerivAt
        (fun u => y₂ u - ((x₁' 0 * y₂' 0 - y₁' 0 * x₂' 0) * x₁ u
          + (x₁' 0 * x₂' 0 + y₁' 0 * y₂' 0) * y₁ u)) t 0 := by
      intro t
      exact deriv_eq_of (deriv_sub (hy₂ t)
        (deriv_add (deriv_const_mul _ (hx₁ t)) (deriv_const_mul _ (hy₁ t))))
        (by rw [htan t]; grind)
    intro t
    have := eq_of_deriv_zero hderiv t
    grind

/-- **平面曲線基本定理**（存在 + 唯一）：處處連續的 `κ` 恰是一條
單位速率曲線的曲率，且任何兩條這樣的曲線只差剛體運動。 -/
theorem plane_curve_fundamental {κ : Real → Real} (hκ : ∀ x, ContinuousAt κ x) :
    (∃ x y x' y' x'' y'',
      (∀ s, HasDerivAt x s (x' s)) ∧ (∀ s, HasDerivAt y s (y' s)) ∧
      (∀ s, HasDerivAt x' s (x'' s)) ∧ (∀ s, HasDerivAt y' s (y'' s)) ∧
      (∀ s, speed x' y' s = 1) ∧ (∀ s, curvature x' y' x'' y'' s = κ s)) ∧
    ∀ x₁ y₁ x₁' y₁' x₁'' y₁'' x₂ y₂ x₂' y₂' x₂'' y₂'',
      (∀ s, HasDerivAt x₁ s (x₁' s)) → (∀ s, HasDerivAt y₁ s (y₁' s)) →
      (∀ s, HasDerivAt x₁' s (x₁'' s)) → (∀ s, HasDerivAt y₁' s (y₁'' s)) →
      (∀ s, HasDerivAt x₂ s (x₂' s)) → (∀ s, HasDerivAt y₂ s (y₂' s)) →
      (∀ s, HasDerivAt x₂' s (x₂'' s)) → (∀ s, HasDerivAt y₂' s (y₂'' s)) →
      (∀ s, speedSq x₁' y₁' s = 1) → (∀ s, speedSq x₂' y₂' s = 1) →
      (∀ s, curvature x₁' y₁' x₁'' y₁'' s = κ s) →
      (∀ s, curvature x₂' y₂' x₂'' y₂'' s = κ s) →
      ∃ c s p q, c * c + s * s = 1 ∧
        (∀ t, x₂ t = c * x₁ t - s * y₁ t + p) ∧
        (∀ t, y₂ t = s * x₁ t + c * y₁ t + q) := by
  obtain ⟨x, y, x', y', x'', y'', h1, h2, h3, h4, h5, h6, -⟩ :=
    exists_curve_of_curvature hκ 0 0 0
  exact ⟨⟨x, y, x', y', x'', y'', h1, h2, h3, h4, h5, h6⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => curve_unique_up_to_rigid⟩

#print axioms exists_curve_of_curvature
#print axioms curve_unique_up_to_rigid
#print axioms plane_curve_fundamental

end Curve

end Minilib
