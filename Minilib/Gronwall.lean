/-
# Minilib.Gronwall

**Grönwall 不等式**與其 ODE 推論：**解的唯一性**、**對初值的連續依賴**。
**本層零新公理**（用到既有 `Real`/完備性/`em`），依賴 `FTC`、`Exp`，
不依賴 Picard 迭代模組（獨立交付）。

- **積分型**（`gronwall_integral`）：`u` 處處連續、`L ≥ 0`，且
  `u(t) ≤ A + L·∫ₐᵗ u` 於 `[a, b]`，則 `u(t) ≤ A·exp(L(t−a))`。
  證明：積分因子——`V(t) = A + L·∫ₐᵗ u`，則
  `(V(t)·exp(−L(t−a)))' = L(u(t) − V(t))·exp(−L(t−a)) ≤ 0`，
  故 `V(t)·exp(−L(t−a)) ≤ V(a) = A`。
- **微分型**（`gronwall_differential`）：`u' ≤ L·u` 於 `[a, b]`（`u` 處處可微）
  ⇒ `u(t) ≤ u(a)·exp(L(t−a))`，由積分型化約（`u(t) = u(a) + ∫ₐᵗ u'`）。
- **唯一性**（`ode_unique_of_lipschitz`）：右端對 `y` 全域 Lipschitz 的 ODE
  `y' = f(t, y)`，同初值的兩解在 `[a, b]` 上相等。對 `|y − z|` 用積分型。
- **連續依賴**（`ode_continuous_dependence`）：`|y(t) − z(t)| ≤
  |y(a) − z(a)|·exp(L(t−a))`；初值差 → 0 時解一致地 → 0（`ε` 形式
  `ode_continuous_dependence_eps`）。

限制：純量 ODE、全域 Lipschitz；連續/可微假設取「處處」形式
（避開端點單側導數），結論只陳述於 `[a, b]`。
-/

import Minilib.FTC
import Minilib.Exp
import Minilib.IntegralAbs
import Minilib.Log

set_option autoImplicit false

namespace Minilib

namespace Gronwall

open LinearOrderedField Ring CommRing Field Real RealAnalysis Integral FTC Series Exp Log

/-- 連續函數在子區間上連續（`ContinuousOn` 的限制）。 -/
theorem contOn_sub {u : Real → Real} {a b x y : Real} (h : ContinuousOn u a b)
    (hax : a ≤ x) (hyb : y ≤ b) : ContinuousOn u x y :=
  fun t hxt hty => h t (le_trans _ _ _ hax hxt) (le_trans _ _ _ hty hyb)

/-- 處處連續 ⇒ 任一區間上 `ContinuousOn`。 -/
theorem contOn_of_cont {u : Real → Real} (h : ∀ x, ContinuousAt u x) (a b : Real) :
    ContinuousOn u a b :=
  fun t _ _ => h t

/-- **退化區間積分為零**：`∫ₐᵃ u = 0`（由區間可加性消去）。 -/
theorem integral_self {u : Real → Real} {a b : Real} (hab : a ≤ b)
    (hu : ContinuousOn u a b) : integral u a a = 0 := by
  have h := integral_add_interval (le_refl a) hab hu
  grind

/-- **積分上限函數的導數**：`u` 處處連續、`a ≤ t ≤ b` ⇒
`(∫_{a-1}^t u)' = u(t)`（下限平移使 `t` 落在開區間內，用 FTC 第一部分）。 -/
theorem deriv_integral {u : Real → Real} (hu : ∀ x, ContinuousAt u x)
    {a b t : Real} (hat : a ≤ t) (htb : t ≤ b) :
    HasDerivAt (fun s => integral u (a - 1) s) t (u t) :=
  ftc1 (contOn_of_cont hu (a - 1) (b + 1)) (by grind) (by grind)

/-- `|w|` 處處連續（`w` 處處連續時）。 -/
theorem continuousAt_abs_of_cont {w : Real → Real} (hw : ∀ x, ContinuousAt w x)
    (x : Real) : ContinuousAt (fun s => abs (w s)) x :=
  continuousOn_abs (contOn_of_cont hw (x - 1) (x + 1)) x (by grind) (by grind)

/-- **Grönwall 不等式（積分型）**：`u` 處處連續、`0 ≤ L`，且
`u(t) ≤ A + L·∫ₐᵗ u(s) ds` 於 `[a, b]`，則 `u(t) ≤ A·exp(L(t−a))`。 -/
theorem gronwall_integral {u : Real → Real} {a b A L : Real} (_hab : a ≤ b)
    (hL : 0 ≤ L) (hu : ∀ x, ContinuousAt u x)
    (h : ∀ t, a ≤ t → t ≤ b → u t ≤ A + L * integral u a t) :
    ∀ t, a ≤ t → t ≤ b → u t ≤ A * exp (L * (t - a)) := by
  -- `V(t) = A + L·∫ₐᵗ u`，`W(t) = V(t)·exp(−L(t−a))`
  let V : Real → Real := fun t => A + L * (integral u (a - 1) t - integral u (a - 1) a) 
  let W : Real → Real := fun t => V t * exp (-L * (t - a)) 
  have hVeq : ∀ t, a ≤ t → t ≤ b → V t = A + L * integral u a t := by
    intro t hat htb
    show A + L * (integral u (a - 1) t - integral u (a - 1) a) = _
    rw [integral_add_interval (show a - 1 ≤ a by grind) hat (contOn_of_cont hu _ _)]
    grind
  have hVderiv : ∀ t, a ≤ t → t ≤ b → HasDerivAt V t (L * u t) := fun t hat htb =>
    deriv_eq_of (deriv_add (deriv_const A t)
      (deriv_const_mul L (deriv_sub (deriv_integral hu hat htb)
        (deriv_const _ t)))) (by grind)
  have hWderiv : ∀ t, a ≤ t → t ≤ b → HasDerivAt W t ((L * u t - L * V t) * exp (-L * (t - a))) := by
    intro t hat htb
    have hexp : HasDerivAt (fun s => exp (-L * (s - a))) t
        (-L * exp (-L * (t - a))) := by
      have h1 : HasDerivAt (fun s => -L * (s - a)) t (-L) :=
        deriv_eq_of (deriv_const_mul (-L)
          (deriv_sub (deriv_id t) (deriv_const a t))) (by grind)
      exact deriv_eq_of (deriv_comp h1 (deriv_exp _)) (by grind)
    exact deriv_eq_of (deriv_mul (hVderiv t hat htb) hexp) (by grind)
  have hWcont : ContinuousOn W a b :=
    fun t h1 h2 => continuousAt_of_deriv (hWderiv t h1 h2)
  -- `W' ≤ 0` 於 `(a, b)`：`u ≤ V` 且指數為正
  have hWanti : ∀ x y, a ≤ x → x ≤ y → y ≤ b → W y ≤ W x := by
    intro x y hax hxy hyb
    have hmono := monotone_of_deriv_nonneg (f := fun t => -W t)
      (f' := fun t => -((L * u t - L * V t) * exp (-L * (t - a))))
      (fun t h1 h2 => continuousAt_neg (hWcont t h1 h2))
      (fun t h1 h2 => deriv_neg (hWderiv t (le_of_lt h1) (le_of_lt h2)))
      (fun t hat htb => by
        have hle : u t ≤ V t := by rw [hVeq t (le_of_lt hat) (le_of_lt htb)]; exact h t (le_of_lt hat) (le_of_lt htb)
        have hpos : 0 < exp (-L * (t - a)) := exp_pos _
        have : L * u t - L * V t ≤ 0 := by
          have := mul_le_mul_left hle L hL
          grind
        have := mul_nonpos_left this (le_of_lt hpos)
        grind)
    have := hmono x y hax hxy hyb
    grind
  intro t hat htb
  have hWa : W a = A := by
    show V a * exp (-L * (a - a)) = A
    rw [show a - a = (0 : Real) by grind, mul_zero, exp_zero, mul_one]
    show A + L * (integral u (a - 1) a - integral u (a - 1) a) = A
    grind
  have hWt : W t ≤ A := by
    have := hWanti a t (le_refl a) hat htb
    rw [hWa] at this
    exact this
  -- `V t ≤ A·exp(L(t−a))`：兩邊乘 `exp(L(t−a)) > 0`
  have hpos : 0 < exp (L * (t - a)) := exp_pos _
  have hVt : V t ≤ A * exp (L * (t - a)) := by
    have hmul := mul_le_mul_right hWt (le_of_lt hpos)
    have he : exp (-L * (t - a)) * exp (L * (t - a)) = 1 := by
      rw [← exp_add]
      have : -L * (t - a) + L * (t - a) = 0 := by grind
      rw [this, exp_zero]
    have : W t * exp (L * (t - a)) = V t := by
      show V t * exp (-L * (t - a)) * exp (L * (t - a)) = V t
      rw [mul_assoc, he, mul_one]
    rw [this] at hmul
    exact hmul
  rw [hVeq t hat htb] at hVt
  exact le_trans _ _ _ (h t hat htb) hVt

/-- **Grönwall 不等式（微分型）**：`u` 處處可微、`u'(t) ≤ L·u(t)` 於 `[a, b]`、
`0 ≤ L`，則 `u(t) ≤ u(a)·exp(L(t−a))`。 -/
theorem gronwall_differential {u u' : Real → Real} {a b L : Real} (hab : a ≤ b)
    (hL : 0 ≤ L) (hu : ∀ t, HasDerivAt u t (u' t))
    (hu' : ∀ x, ContinuousAt u' x)
    (h : ∀ t, a ≤ t → t ≤ b → u' t ≤ L * u t) :
    ∀ t, a ≤ t → t ≤ b → u t ≤ u a * exp (L * (t - a)) := by
  apply gronwall_integral hab hL (fun x => continuousAt_of_deriv (hu x))
  intro t hat htb
  -- `u(t) = u(a) + ∫ₐᵗ u' ≤ u(a) + L·∫ₐᵗ u`
  have hftc : integral u' a t = u t - u a :=
    ftc2 hat (fun s _ _ => continuousAt_of_deriv (hu s))
      (fun s _ _ => hu s) (contOn_of_cont hu' a t)
  have hmono : integral u' a t ≤ integral (fun s => L * u s) a t :=
    integral_mono hat (contOn_of_cont hu' a t)
      (fun s _ _ => continuousAt_const_mul L (continuousAt_of_deriv (hu s)))
      (fun s hs1 hs2 => h s hs1 (le_trans _ _ _ hs2 htb))
  have hlin : integral (fun s => L * u s) a t = L * integral u a t :=
    integral_const_mul L hat (fun s _ _ => continuousAt_of_deriv (hu s))
  grind

section Ode

variable {f : Real → Real → Real} {a b L : Real}

/-- ODE 解的差滿足 Grönwall 前提：`|y(t) − z(t)| ≤ |y(a) − z(a)| +
L·∫ₐᵗ |y − z|`（右端對 `y` 全域 Lipschitz、解滿足積分方程）。 -/
theorem abs_sub_le_integral (_hL : 0 ≤ L)
    (hlip : ∀ t y z, abs (f t y - f t z) ≤ L * abs (y - z))
    {y z : Real → Real} (hy : ∀ x, ContinuousAt y x) (hz : ∀ x, ContinuousAt z x)
    (hyeq : ∀ t, a ≤ t → t ≤ b → y t = y a + integral (fun s => f s (y s)) a t)
    (hzeq : ∀ t, a ≤ t → t ≤ b → z t = z a + integral (fun s => f s (z s)) a t)
    (hfcont : ∀ w : Real → Real, (∀ x, ContinuousAt w x) →
      ∀ x, ContinuousAt (fun s => f s (w s)) x) :
    ∀ t, a ≤ t → t ≤ b →
      abs (y t - z t) ≤ abs (y a - z a) + L * integral (fun s => abs (y s - z s)) a t := by
  intro t hat htb
  have hdiff : y t - z t = (y a - z a) +
      integral (fun s => f s (y s) - f s (z s)) a t := by
    rw [hyeq t hat htb, hzeq t hat htb]
    have hadd : integral (fun s => f s (y s) - f s (z s)) a t =
        integral (fun s => f s (y s)) a t - integral (fun s => f s (z s)) a t := by
      have h := integral_add hat (contOn_of_cont (hfcont y hy) a t)
        (contOn_of_cont (fun x => continuousAt_neg (hfcont z hz x)) a t)
      have hneg : integral (fun s => -f s (z s)) a t =
          -integral (fun s => f s (z s)) a t := by
        have := integral_const_mul (-1) hat (contOn_of_cont (hfcont z hz) a t)
        grind
      grind
    grind
  have hbound : abs (integral (fun s => f s (y s) - f s (z s)) a t) ≤
      L * integral (fun s => abs (y s - z s)) a t := by
    have hcont1 : ContinuousOn (fun s => f s (y s) - f s (z s)) a t :=
      fun s _ _ => continuousAt_sub (hfcont y hy s) (hfcont z hz s)
    have h1 := abs_integral_le hat hcont1
    have h2 : integral (fun s => abs (f s (y s) - f s (z s))) a t ≤
        integral (fun s => L * abs (y s - z s)) a t :=
      integral_mono hat (continuousOn_abs hcont1)
        (fun s _ _ => continuousAt_const_mul L
          (continuousAt_abs_of_cont (fun x => continuousAt_sub (hy x) (hz x)) s))
        (fun s _ _ => hlip s (y s) (z s))
    rw [integral_const_mul L hat (fun s _ _ =>
      continuousAt_abs_of_cont (fun x => continuousAt_sub (hy x) (hz x)) s)] at h2
    exact le_trans _ _ _ h1 h2
  rw [hdiff]
  exact le_trans _ _ _ (abs_triangle _ _) (add_le_add (le_refl _) hbound)

/-- **對初值的連續依賴（定量版）**：右端對 `y` 全域 Lipschitz（常數 `L ≥ 0`）
的 ODE 兩解滿足 `|y(t) − z(t)| ≤ |y(a) − z(a)|·exp(L(t−a))` 於 `[a, b]`。 -/
theorem ode_continuous_dependence (hab : a ≤ b) (hL : 0 ≤ L)
    (hlip : ∀ t y z, abs (f t y - f t z) ≤ L * abs (y - z))
    {y z : Real → Real} (hy : ∀ x, ContinuousAt y x) (hz : ∀ x, ContinuousAt z x)
    (hyeq : ∀ t, a ≤ t → t ≤ b → y t = y a + integral (fun s => f s (y s)) a t)
    (hzeq : ∀ t, a ≤ t → t ≤ b → z t = z a + integral (fun s => f s (z s)) a t)
    (hfcont : ∀ w : Real → Real, (∀ x, ContinuousAt w x) →
      ∀ x, ContinuousAt (fun s => f s (w s)) x) :
    ∀ t, a ≤ t → t ≤ b →
      abs (y t - z t) ≤ abs (y a - z a) * exp (L * (t - a)) :=
  gronwall_integral hab hL
    (fun x => continuousAt_abs_of_cont (fun x => continuousAt_sub (hy x) (hz x)) x)
    (abs_sub_le_integral hL hlip hy hz hyeq hzeq hfcont)

/-- **解的唯一性**：同初值 ⇒ 兩解在 `[a, b]` 上相等（Grönwall 推論）。 -/
theorem ode_unique_of_lipschitz (hab : a ≤ b) (hL : 0 ≤ L)
    (hlip : ∀ t y z, abs (f t y - f t z) ≤ L * abs (y - z))
    {y z : Real → Real} (hy : ∀ x, ContinuousAt y x) (hz : ∀ x, ContinuousAt z x)
    (hyeq : ∀ t, a ≤ t → t ≤ b → y t = y a + integral (fun s => f s (y s)) a t)
    (hzeq : ∀ t, a ≤ t → t ≤ b → z t = z a + integral (fun s => f s (z s)) a t)
    (hfcont : ∀ w : Real → Real, (∀ x, ContinuousAt w x) →
      ∀ x, ContinuousAt (fun s => f s (w s)) x)
    (hinit : y a = z a) :
    ∀ t, a ≤ t → t ≤ b → y t = z t := by
  intro t hat htb
  have h := ode_continuous_dependence hab hL hlip hy hz hyeq hzeq hfcont t hat htb
  rw [hinit] at h
  have : abs (y t - z t) ≤ 0 := by grind [abs]
  have hnn := abs_nonneg (y t - z t)
  grind [abs]

/-- **對初值的連續依賴（`ε`–`δ` 版）**：任給 `ε > 0`，初值差小於
`ε·exp(−L(b−a))` 時，兩解在整個 `[a, b]` 上差小於 `ε`。 -/
theorem ode_continuous_dependence_eps (hab : a ≤ b) (hL : 0 ≤ L)
    (hlip : ∀ t y z, abs (f t y - f t z) ≤ L * abs (y - z))
    {y z : Real → Real} (hy : ∀ x, ContinuousAt y x) (hz : ∀ x, ContinuousAt z x)
    (hyeq : ∀ t, a ≤ t → t ≤ b → y t = y a + integral (fun s => f s (y s)) a t)
    (hzeq : ∀ t, a ≤ t → t ≤ b → z t = z a + integral (fun s => f s (z s)) a t)
    (hfcont : ∀ w : Real → Real, (∀ x, ContinuousAt w x) →
      ∀ x, ContinuousAt (fun s => f s (w s)) x)
    {ε : Real} (_hε : 0 < ε)
    (hinit : abs (y a - z a) < ε * exp (-L * (b - a))) :
    ∀ t, a ≤ t → t ≤ b → abs (y t - z t) < ε := by
  intro t hat htb
  have h := ode_continuous_dependence hab hL hlip hy hz hyeq hzeq hfcont t hat htb
  have hexp_le : exp (L * (t - a)) ≤ exp (L * (b - a)) := by
    apply exp_le_exp
    have hsub : t - a ≤ b - a := by grind
    have := mul_le_mul_left hsub L hL
    grind
  have hpos : 0 < exp (L * (b - a)) := exp_pos _
  have h1 : abs (y a - z a) * exp (L * (t - a)) ≤
      abs (y a - z a) * exp (L * (b - a)) :=
    mul_le_mul_left hexp_le _ (abs_nonneg _)
  have h2 : abs (y a - z a) * exp (L * (b - a)) < ε := by
    have hmul := mul_lt_mul_right hinit hpos
    have he : exp (-L * (b - a)) * exp (L * (b - a)) = 1 := by
      rw [← exp_add]
      have : -L * (b - a) + L * (b - a) = 0 := by grind
      rw [this, exp_zero]
    have : ε * exp (-L * (b - a)) * exp (L * (b - a)) = ε := by
      rw [mul_assoc, he, mul_one]
    rwa [this] at hmul
  exact lt_of_le_of_lt (le_trans _ _ _ h h1) h2

end Ode

end Gronwall

end Minilib

#print axioms Minilib.Gronwall.gronwall_integral
#print axioms Minilib.Gronwall.gronwall_differential
#print axioms Minilib.Gronwall.ode_unique_of_lipschitz
#print axioms Minilib.Gronwall.ode_continuous_dependence
#print axioms Minilib.Gronwall.ode_continuous_dependence_eps
