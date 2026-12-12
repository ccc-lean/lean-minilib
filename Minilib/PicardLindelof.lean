/-
# Minilib.PicardLindelof

**Picard–Lindelöf 定理**：純量 ODE `y' = f(t, y)`、初值 `y(a) = y₀` 在 `[a, b]` 上
**存在唯一解**（全域 Lipschitz 右端）。本層不新增公理（用既有 `Real`/完備性/`em`）。

假設：`f` 對 `t` 處處連續（每個固定 `y`）、對 `y` 全域 Lipschitz（常數 `L`，所有 `t`）、
`|f(t, y₀)| ≤ M` 於 `[a, b]`。證明路線（roadmap v1.193–v1.195 合併交付）：

- **Picard 迭代** `y₀(t) ≡ y₀`、`yₙ₊₁(t) = y₀ + ∫ₐᵗ f(s, yₙ(s)) ds`
  （區間外以 clamp 延拓，使每個迭代在全直線連續）。
- **階乘衰減估計**：`|yₙ₊₁(t) − yₙ(t)| ≤ C·(L(t−a))ⁿ/n!`，`C = M(b−a)`，
  其中 `(L(t−a))ⁿ/n!` 即 `Series.expTerm`；關鍵一步是 FTC：
  `∫ₐᵗ L·expTerm (L(s−a)) n ds = expTerm (L(t−a)) (n+1)`。
- 故迭代在 `[a, b]` 上一致 Cauchy，極限 `y` 連續且滿足積分方程
  `y(t) = y₀ + ∫ₐᵗ f(s, y(s)) ds`；由 FTC 第一部分，`(a, b)` 內 `y' = f(t, y)`。
- **唯一性**：兩解之差滿足同型估計 `|y(t) − z(t)| ≤ D·(L(t−a))ⁿ/n!`（∀n），
  右端 → 0，故 `y = z`（不需 Grönwall；v1.195 的連續依賴未做）。

限制：純量、全域 Lipschitz（非局部）、解的導數只陳述於開區間 `(a, b)`。
-/

import Minilib.FTC
import Minilib.Exp

set_option autoImplicit false

namespace Minilib

namespace Picard

open LinearOrderedField Ring CommRing Field Real RealAnalysis Integral FTC Series Exp

attribute [local instance] Classical.propDecidable

/-- 把 `t` 夾進 `[a, b]`（區間外取端點），使迭代函數在全直線有定義且連續。 -/
noncomputable def clamp (a b t : Real) : Real :=
  if t < a then a else if b < t then b else t

/-- clamp 落在區間內。 -/
theorem clamp_mem {a b t : Real} (hab : a ≤ b) : a ≤ clamp a b t ∧ clamp a b t ≤ b := by
  unfold clamp; grind

/-- 區間內的點 clamp 後不變。 -/
theorem clamp_of_mem {a b t : Real} (h1 : a ≤ t) (h2 : t ≤ b) : clamp a b t = t := by
  unfold clamp; grind

/-- **clamp 是 1-Lipschitz**。 -/
theorem clamp_lip {a b t x : Real} (hab : a ≤ b) :
    abs (clamp a b t - clamp a b x) ≤ abs (t - x) := by
  unfold clamp; grind [abs]

/-- **Picard 迭代**：`pic 0 ≡ y₀`，`pic (n+1) t = y₀ + ∫ₐ^{clamp t} f(s, pic n s) ds`。 -/
noncomputable def pic (f : Real → Real → Real) (a b y0 : Real) : Nat → Real → Real
  | 0 => fun _ => y0
  | n + 1 => fun t => y0 + integral (fun s => f s (pic f a b y0 n s)) a (clamp a b t)

/-- **解**：在 `[a, b]` 連續、滿足初值與積分方程。 -/
def IsSolution (f : Real → Real → Real) (a b y0 : Real) (y : Real → Real) : Prop :=
  (∀ x, ContinuousAt y x) ∧ y a = y0 ∧
    ∀ t, a ≤ t → t ≤ b → y t = y0 + integral (fun s => f s (y s)) a t

section

variable {f : Real → Real → Real} {a b y0 L M : Real}

/-- 積分的基本估計：`|g| ≤ K` ⇒ `|∫ₓʸ g| ≤ K(y − x)`。 -/
theorem abs_integral_le {g : Real → Real} {x y K : Real} (hxy : x ≤ y)
    (hg : ContinuousOn g x y) (hK : ∀ s, x ≤ s → s ≤ y → abs (g s) ≤ K) :
    abs (integral g x y) ≤ K * (y - x) := by
  obtain ⟨h1, h2⟩ := integral_bounds (m := -K) (M := K) hxy hg
    (fun s hs1 hs2 => by have := hK s hs1 hs2; grind [abs])
    (fun s hs1 hs2 => by have := hK s hs1 hs2; grind [abs])
  grind [abs]

/-- 積分估計（函數版）：`|g| ≤ φ` ⇒ `|∫ₐᵗ g| ≤ ∫ₐᵗ φ`。 -/
theorem abs_integral_le_integral {g φ : Real → Real} {t : Real} (hat : a ≤ t)
    (hg : ContinuousOn g a t) (hφ : ContinuousOn φ a t)
    (h : ∀ s, a ≤ s → s ≤ t → abs (g s) ≤ φ s) :
    abs (integral g a t) ≤ integral φ a t := by
  have hneg : ContinuousOn (fun s => -φ s) a t :=
    fun x hx1 hx2 => continuousAt_neg (hφ x hx1 hx2)
  have e : integral (fun s => -φ s) a t = -integral φ a t := by
    have h1 := integral_const_mul (-1) hat hφ
    rw [show (fun x => (-1 : Real) * φ x) = (fun s => -φ s) from funext fun s => by grind] at h1
    rw [h1]; grind
  have h1 := integral_mono hat hg hφ (fun s hs1 hs2 => by have := h s hs1 hs2; grind [abs])
  have h2 := integral_mono hat hneg hg (fun s hs1 hs2 => by have := h s hs1 hs2; grind [abs])
  rw [e] at h2
  grind [abs]

/-- **被積函數連續**：`y` 處處連續、`f` 對 `t` 處處連續、對 `y` Lipschitz
    ⇒ `s ↦ f(s, y(s))` 處處連續。 -/
theorem cont_integrand (hL : 0 ≤ L)
    (hfcont : ∀ y x, ContinuousAt (fun t => f t y) x)
    (hlip : ∀ t y1 y2, abs (f t y1 - f t y2) ≤ L * abs (y1 - y2))
    {y : Real → Real} (hy : ∀ x, ContinuousAt y x) :
    ∀ x, ContinuousAt (fun s => f s (y s)) x := by
  intro x ε hε
  obtain ⟨δ1, hδ1, hc1⟩ := hfcont (y x) x (half ε) (half_pos hε)
  have hLp : (0 : Real) < L + 1 := by grind
  obtain ⟨δ2, hδ2, hc2⟩ := hy x (half ε * inv (L + 1))
    (mul_pos (half_pos hε) (inv_pos hLp))
  refine ⟨LinearOrderedField.min δ1 δ2, lt_min hδ1 hδ2, fun t ht hd => ?_⟩
  rw [dist_eq_abs] at hd
  have hd1 : abs (t - x) < δ1 := lt_of_lt_of_le hd (min_le_left δ1 δ2)
  have hd2 : abs (t - x) < δ2 := lt_of_lt_of_le hd (min_le_right δ1 δ2)
  have e1 : abs (f t (y x) - f x (y x)) < half ε := hc1 t ht (by rw [dist_eq_abs]; exact hd1)
  have e2 : abs (y t - y x) < half ε * inv (L + 1) := hc2 t ht (by rw [dist_eq_abs]; exact hd2)
  have e3 := hlip t (y t) (y x)
  have e4 : L * abs (y t - y x) ≤ half ε := by
    have h1 : L * abs (y t - y x) ≤ L * (half ε * inv (L + 1)) :=
      mul_le_mul_left (le_of_lt e2) L hL
    have h2 : L * (half ε * inv (L + 1)) ≤ half ε := by
      have h3 : (L + 1) * inv (L + 1) = 1 := mul_inv_cancel _ (fun e => hLp.2 e.symm)
      have h4 : (0 : Real) ≤ half ε * inv (L + 1) :=
        mul_nonneg (le_of_lt (half_pos hε)) (le_of_lt (inv_pos hLp))
      have h5 : L * (half ε * inv (L + 1)) ≤ (L + 1) * (half ε * inv (L + 1)) :=
        mul_le_mul_right (by grind) h4
      have h6 : (L + 1) * (half ε * inv (L + 1)) = half ε := by grind
      grind
    grind
  have htri := abs_triangle (f t (y t) - f t (y x)) (f t (y x) - f x (y x))
  rw [show f t (y t) - f t (y x) + (f t (y x) - f x (y x)) = f t (y t) - f x (y x) by grind]
    at htri
  have hh := half_add ε
  grind

/-- 處處連續 ⇒ 區間上連續。 -/
theorem contOn_of_cont {g : Real → Real} (hg : ∀ x, ContinuousAt g x) :
    ContinuousOn g a b := fun x _ _ => hg x

/-- **連續函數在閉區間上有界**（絕對值版）。 -/
theorem bdd_abs {g : Real → Real} (hab : a ≤ b) (hg : ContinuousOn g a b) :
    ∃ K, 0 ≤ K ∧ ∀ s, a ≤ s → s ≤ b → abs (g s) ≤ K := by
  obtain ⟨B1, hB1⟩ := continuousOn_bddAbove hab hg
  obtain ⟨B2, hB2⟩ := continuousOn_bddAbove hab
    (f := fun s => -g s) (fun x hx1 hx2 => continuousAt_neg (hg x hx1 hx2))
  exact ⟨abs B1 + abs B2, add_nonneg (abs_nonneg _) (abs_nonneg _), fun s hs1 hs2 => by
    have h1 := hB1 s hs1 hs2
    have h2 := hB2 s hs1 hs2
    grind [abs]⟩

/-- **積分函數 Lipschitz**：`|∫ₐᵗ g − ∫ₐˢ g| ≤ K|t − s|`（`s, t ∈ [a, b]`）。 -/
theorem integral_lip {g : Real → Real} {K : Real} (_hab : a ≤ b)
    (hg : ContinuousOn g a b) (hK : ∀ s, a ≤ s → s ≤ b → abs (g s) ≤ K)
    {s t : Real} (hs1 : a ≤ s) (hs2 : s ≤ b) (ht1 : a ≤ t) (ht2 : t ≤ b) :
    abs (integral g a t - integral g a s) ≤ K * abs (t - s) := by
  rcases le_total s t with h | h
  · have e := integral_add_interval hs1 h (continuousOn_sub hg (le_refl a) ht2)
    have h1 : abs (integral g s t) ≤ K * (t - s) :=
      abs_integral_le h (continuousOn_sub hg hs1 ht2)
        (fun u hu1 hu2 => hK u (le_trans _ _ _ hs1 hu1) (le_trans _ _ _ hu2 ht2))
    grind [abs]
  · have e := integral_add_interval ht1 h (continuousOn_sub hg (le_refl a) hs2)
    have h1 : abs (integral g t s) ≤ K * (s - t) :=
      abs_integral_le h (continuousOn_sub hg ht1 hs2)
        (fun u hu1 hu2 => hK u (le_trans _ _ _ ht1 hu1) (le_trans _ _ _ hu2 hs2))
    rw [show abs (t - s) = s - t by grind [abs]]
    grind [abs]

/-- **每個 Picard 迭代處處連續**。 -/
theorem pic_cont (hab : a ≤ b) (hL : 0 ≤ L)
    (hfcont : ∀ y x, ContinuousAt (fun t => f t y) x)
    (hlip : ∀ t y1 y2, abs (f t y1 - f t y2) ≤ L * abs (y1 - y2)) :
    ∀ n x, ContinuousAt (pic f a b y0 n) x := by
  intro n
  induction n with
  | zero => intro x; exact continuousAt_const y0 x
  | succ n ih =>
    intro x ε hε
    have hgcont : ∀ u, ContinuousAt (fun s => f s (pic f a b y0 n s)) u :=
      cont_integrand hL hfcont hlip ih
    obtain ⟨K, hK0, hK⟩ := bdd_abs hab (contOn_of_cont hgcont)
    have hKp : (0 : Real) < K + 1 := by grind
    refine ⟨ε * inv (K + 1), mul_pos hε (inv_pos hKp), fun t _ hd => ?_⟩
    rw [dist_eq_abs] at hd
    have hcm := clamp_mem (a := a) (b := b) (t := t) hab
    have hcx := clamp_mem (a := a) (b := b) (t := x) hab
    have h1 := integral_lip hab (contOn_of_cont hgcont) hK hcx.1 hcx.2 hcm.1 hcm.2
    have h2 := clamp_lip (a := a) (b := b) (t := t) (x := x) hab
    have h3 : K * abs (clamp a b t - clamp a b x) ≤ K * abs (t - x) :=
      mul_le_mul_left h2 K hK0
    have h4 : K * abs (t - x) ≤ (K + 1) * abs (t - x) :=
      mul_le_mul_right (by grind) (abs_nonneg _)
    have h5 : (K + 1) * abs (t - x) < ε := by
      have h6 := mul_lt_mul_left hd hKp
      have h7 : (K + 1) * inv (K + 1) = 1 := mul_inv_cancel _ (fun e => hKp.2 e.symm)
      have h8 : (K + 1) * (ε * inv (K + 1)) = ε := by grind
      grind
    show abs (pic f a b y0 (n + 1) t - pic f a b y0 (n + 1) x) < ε
    have e : pic f a b y0 (n + 1) t - pic f a b y0 (n + 1) x
        = integral (fun s => f s (pic f a b y0 n s)) a (clamp a b t)
          - integral (fun s => f s (pic f a b y0 n s)) a (clamp a b x) := by
      show (y0 + _) - (y0 + _) = _; grind
    rw [e]; grind

/-- `expTerm 0 (n+1) = 0`。 -/
theorem expTerm_zero_succ (n : Nat) : expTerm 0 (n + 1) = 0 := by
  show expTerm 0 n * 0 * inv (natCast n + 1) = 0; grind

/-- **關鍵估計**：`|g(s)| ≤ K·L·expTerm (L(s−a)) n` ⇒
    `|∫ₐᵗ g| ≤ K·expTerm (L(t−a)) (n+1)`（FTC 第二部分）。 -/
theorem integral_expTerm_le {g : Real → Real} {K : Real} (n : Nat)
    (hg : ∀ x, ContinuousAt g x) {t : Real} (hat : a ≤ t)
    (hbound : ∀ s, a ≤ s → s ≤ t → abs (g s) ≤ K * L * expTerm (L * (s - a)) n) :
    abs (integral g a t) ≤ K * expTerm (L * (t - a)) (n + 1) := by
  -- φ(s) = K·L·expTerm (L(s-a)) n 的原函數 F(s) = K·expTerm (L(s-a)) (n+1)
  have hderiv : ∀ s, HasDerivAt (fun u => K * expTerm (L * (u - a)) (n + 1)) s
      (K * L * expTerm (L * (s - a)) n) := by
    intro s
    have hinner : HasDerivAt (fun u => L * (u - a)) s L := by
      have h1 : HasDerivAt (fun u => u - a) s (1 - 0) :=
        deriv_sub (deriv_id s) (deriv_const a s)
      have h2 := deriv_const_mul L h1
      exact deriv_eq_of h2 (by grind)
    have hcomp := deriv_comp hinner (deriv_expTerm n (L * (s - a)))
    have h3 := deriv_const_mul K hcomp
    exact deriv_eq_of h3 (by grind)
  have hφcont : ∀ s, ContinuousAt (fun u => K * L * expTerm (L * (u - a)) n) s := by
    intro s
    -- φ = F' 且 F 可微 ⇒ 用 F 的導數連續性太繞；改由 expTerm 本身可微
    have h1 : ∀ u, ContinuousAt (fun v => expTerm v n) u := by
      intro u
      cases n with
      | zero => exact continuousAt_const 1 u
      | succ m => exact continuousAt_of_deriv (deriv_expTerm m u)
    have h2 : ContinuousAt (fun u => L * (u - a)) s :=
      continuousAt_const_mul L (continuousAt_sub (continuousAt_id s) (continuousAt_const a s))
    exact continuousAt_const_mul (K * L) (continuousAt_comp h2 (h1 _))
  have hFcont : ContinuousOn (fun u => K * expTerm (L * (u - a)) (n + 1)) a t :=
    fun s _ _ => continuousAt_of_deriv (hderiv s)
  have hftc := ftc2 hat hFcont (fun s _ _ => hderiv s)
    (fun s _ _ => hφcont s)
  have hle := abs_integral_le_integral hat (fun s _ _ => hg s) (fun s _ _ => hφcont s) hbound
  rw [hftc] at hle
  have e1 : L * (a - a) = 0 := by grind
  rw [e1, expTerm_zero_succ] at hle
  grind

/-- **階乘衰減估計**：`|pic (n+1) t − pic n t| ≤ M(b−a)·(L(t−a))ⁿ/n!`。 -/
theorem pic_diff_le (hab : a ≤ b) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hfcont : ∀ y x, ContinuousAt (fun t => f t y) x)
    (hlip : ∀ t y1 y2, abs (f t y1 - f t y2) ≤ L * abs (y1 - y2))
    (hbound : ∀ t, a ≤ t → t ≤ b → abs (f t y0) ≤ M) :
    ∀ n t, a ≤ t → t ≤ b →
      abs (pic f a b y0 (n + 1) t - pic f a b y0 n t)
        ≤ M * (b - a) * expTerm (L * (t - a)) n := by
  intro n
  induction n with
  | zero =>
    intro t hat htb
    have e : pic f a b y0 1 t - pic f a b y0 0 t
        = integral (fun s => f s y0) a t := by
      show (y0 + integral (fun s => f s y0) a (clamp a b t)) - y0 = _
      rw [clamp_of_mem hat htb]; grind
    rw [e]
    have h1 : abs (integral (fun s => f s y0) a t) ≤ M * (t - a) :=
      abs_integral_le hat (fun s _ _ => hfcont y0 s) (fun s hs1 hs2 => hbound s hs1 (le_trans _ _ _ hs2 htb))
    have h2 : M * (t - a) ≤ M * (b - a) := mul_le_mul_left (by grind) M hM
    have h3 : expTerm (L * (t - a)) 0 = 1 := rfl
    rw [h3, mul_one]; exact le_trans _ _ _ h1 h2
  | succ n ih =>
    intro t hat htb
    have hcont : ∀ k u, ContinuousAt (fun s => f s (pic f a b y0 k s)) u :=
      fun k => cont_integrand hL hfcont hlip (pic_cont hab hL hfcont hlip k)
    have e : pic f a b y0 (n + 2) t - pic f a b y0 (n + 1) t
        = integral (fun s => f s (pic f a b y0 (n + 1) s) - f s (pic f a b y0 n s)) a t := by
      have hadd := integral_add (f := fun s => f s (pic f a b y0 (n + 1) s)
          - f s (pic f a b y0 n s)) (g := fun s => f s (pic f a b y0 n s)) hat
        (fun s _ _ => continuousAt_sub (hcont (n + 1) s) (hcont n s))
        (fun s _ _ => hcont n s)
      rw [show (fun x => (f x (pic f a b y0 (n + 1) x) - f x (pic f a b y0 n x))
          + f x (pic f a b y0 n x)) = (fun s => f s (pic f a b y0 (n + 1) s))
        from funext fun s => by grind] at hadd
      show (y0 + integral (fun s => f s (pic f a b y0 (n + 1) s)) a (clamp a b t))
          - (y0 + integral (fun s => f s (pic f a b y0 n s)) a (clamp a b t)) = _
      rw [clamp_of_mem hat htb, hadd]; grind
    rw [e]
    refine integral_expTerm_le (K := M * (b - a)) n
      (fun u => continuousAt_sub (hcont (n + 1) u) (hcont n u)) hat (fun s has hst => ?_)
    have h1 := hlip s (pic f a b y0 (n + 1) s) (pic f a b y0 n s)
    have h2 := ih s has (le_trans _ _ _ hst htb)
    have h3 : L * abs (pic f a b y0 (n + 1) s - pic f a b y0 n s)
        ≤ L * (M * (b - a) * expTerm (L * (s - a)) n) := mul_le_mul_left h2 L hL
    grind

/-- 迭代距離以指數級數尾巴控制：`|pic (n+d) t − pic n t| ≤ C·(Sₙ₊_d − Sₙ)`。 -/
theorem pic_dist_le (hab : a ≤ b) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hfcont : ∀ y x, ContinuousAt (fun t => f t y) x)
    (hlip : ∀ t y1 y2, abs (f t y1 - f t y2) ≤ L * abs (y1 - y2))
    (hbound : ∀ t, a ≤ t → t ≤ b → abs (f t y0) ≤ M) :
    ∀ d n t, a ≤ t → t ≤ b →
      abs (pic f a b y0 (n + d) t - pic f a b y0 n t)
        ≤ M * (b - a) * (partialSum (expTerm (L * (b - a))) (n + d)
          - partialSum (expTerm (L * (b - a))) n) := by
  intro d
  induction d with
  | zero =>
    intro n t _ _
    show abs (pic f a b y0 (n + 0) t - pic f a b y0 n t) ≤ _
    rw [Nat.add_zero]
    grind [abs]
  | succ d ih =>
    intro n t hat htb
    have hC : (0 : Real) ≤ M * (b - a) := mul_nonneg hM (sub_nonneg hab)
    have hdiff := pic_diff_le hab hL hM hfcont hlip hbound (n + d) t hat htb
    have hmono : expTerm (L * (t - a)) (n + d) ≤ expTerm (L * (b - a)) (n + d) :=
      expTerm_mono (mul_nonneg hL (sub_nonneg hat))
        (mul_le_mul_left (by grind) L hL) (n + d)
    have hdiff2 : abs (pic f a b y0 (n + d + 1) t - pic f a b y0 (n + d) t)
        ≤ M * (b - a) * expTerm (L * (b - a)) (n + d) :=
      le_trans _ _ _ hdiff (mul_le_mul_left hmono _ hC)
    have htri := abs_triangle (pic f a b y0 (n + d + 1) t - pic f a b y0 (n + d) t)
      (pic f a b y0 (n + d) t - pic f a b y0 n t)
    rw [show pic f a b y0 (n + d + 1) t - pic f a b y0 (n + d) t
        + (pic f a b y0 (n + d) t - pic f a b y0 n t)
        = pic f a b y0 (n + (d + 1)) t - pic f a b y0 n t by
      rw [show n + (d + 1) = n + d + 1 from by omega]; grind] at htri
    have hps : partialSum (expTerm (L * (b - a))) (n + (d + 1))
        = partialSum (expTerm (L * (b - a))) (n + d)
          + expTerm (L * (b - a)) (n + d) := by
      rw [show n + (d + 1) = (n + d) + 1 from by omega]; rfl
    have hih := ih n t hat htb
    rw [hps]
    grind

/-- **迭代逐點 Cauchy**（在 `[a, b]` 上一致地由級數尾巴控制）。 -/
theorem pic_cauchy (hab : a ≤ b) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hfcont : ∀ y x, ContinuousAt (fun t => f t y) x)
    (hlip : ∀ t y1 y2, abs (f t y1 - f t y2) ≤ L * abs (y1 - y2))
    (hbound : ∀ t, a ≤ t → t ≤ b → abs (f t y0) ≤ M)
    {t : Real} (hat : a ≤ t) (htb : t ≤ b) :
    IsCauchy (fun n => pic f a b y0 n t) := by
  intro ε hε
  have hC : (0 : Real) ≤ M * (b - a) := mul_nonneg hM (sub_nonneg hab)
  have hCp : (0 : Real) < M * (b - a) + 1 := by grind
  obtain ⟨N, hN⟩ := cauchy_of_tendsTo (hasSum_exp (L * (b - a)))
    (ε * inv (M * (b - a) + 1)) (mul_pos hε (inv_pos hCp))
  refine ⟨N, fun m n hm hn => ?_⟩
  -- 一般情形：設 wlog 形式由兩種次序分別處理
  have key : ∀ p q : Nat, N ≤ p → p ≤ q →
      abs (pic f a b y0 q t - pic f a b y0 p t) < ε := by
    intro p q hp hpq
    obtain ⟨d, rfl⟩ : ∃ d, q = p + d := ⟨q - p, by omega⟩
    have h1 := pic_dist_le hab hL hM hfcont hlip hbound d p t hat htb
    have h2 := hN (p + d) p (Nat.le_trans hp (Nat.le_add_right p d)) hp
    have h3 : M * (b - a) * (partialSum (expTerm (L * (b - a))) (p + d)
        - partialSum (expTerm (L * (b - a))) p)
        ≤ (M * (b - a) + 1) * abs (partialSum (expTerm (L * (b - a))) (p + d)
          - partialSum (expTerm (L * (b - a))) p) := by
      have ha : partialSum (expTerm (L * (b - a))) (p + d)
          - partialSum (expTerm (L * (b - a))) p
          ≤ abs (partialSum (expTerm (L * (b - a))) (p + d)
            - partialSum (expTerm (L * (b - a))) p) := le_abs_self _
      have hb := mul_le_mul_left ha (M * (b - a)) hC
      have hc : M * (b - a) * abs (partialSum (expTerm (L * (b - a))) (p + d)
          - partialSum (expTerm (L * (b - a))) p)
          ≤ (M * (b - a) + 1) * abs (partialSum (expTerm (L * (b - a))) (p + d)
            - partialSum (expTerm (L * (b - a))) p) :=
        mul_le_mul_right (by grind) (abs_nonneg _)
      grind
    have h4 : (M * (b - a) + 1) * abs (partialSum (expTerm (L * (b - a))) (p + d)
        - partialSum (expTerm (L * (b - a))) p) < ε := by
      have h5 := mul_lt_mul_left h2 hCp
      have h6 : (M * (b - a) + 1) * inv (M * (b - a) + 1) = 1 :=
        mul_inv_cancel _ (fun e => hCp.2 e.symm)
      have h7 : (M * (b - a) + 1) * (ε * inv (M * (b - a) + 1)) = ε := by grind
      grind
    grind
  rcases Nat.le_total m n with h | h
  · have := key m n hm h
    rwa [show abs (pic f a b y0 m t - pic f a b y0 n t)
        = abs (pic f a b y0 n t - pic f a b y0 m t) by
      rw [show pic f a b y0 m t - pic f a b y0 n t
        = -(pic f a b y0 n t - pic f a b y0 m t) by grind, abs_neg]]
  · exact key n m hn h

/-- 迭代只依賴 clamp 後的值。 -/
theorem pic_clamp (hab : a ≤ b) : ∀ n t, pic f a b y0 n t = pic f a b y0 n (clamp a b t) := by
  intro n t
  cases n with
  | zero => rfl
  | succ n =>
    show (y0 + integral _ a (clamp a b t)) = (y0 + integral _ a (clamp a b (clamp a b t)))
    rw [clamp_of_mem (clamp_mem hab).1 (clamp_mem hab).2]

/-- **尾巴界**：極限與第 `n` 個迭代之差 ≤ `C·(exp(L(b−a)) − Sₙ)`。 -/
theorem pic_tail_le (hab : a ≤ b) (hL : 0 ≤ L) (hM : 0 ≤ M)
  (hfcont : ∀ y x, ContinuousAt (fun t => f t y) x)
  (hlip : ∀ t y1 y2, abs (f t y1 - f t y2) ≤ L * abs (y1 - y2))
  (hbound : ∀ t, a ≤ t → t ≤ b → abs (f t y0) ≤ M)
  {y : Real → Real} (hylim : ∀ t, SeqTendsTo (fun n => pic f a b y0 n t) (y t)) :
  ∀ n t, abs (y t - pic f a b y0 n t)
    ≤ M * (b - a) * (exp (L * (b - a)) - partialSum (expTerm (L * (b - a))) n) := by
  have hC : (0 : Real) ≤ M * (b - a) := mul_nonneg hM (sub_nonneg hab)
  intro n t
  have hcm := clamp_mem (a := a) (b := b) (t := t) hab
  apply abs_le_of_tendsTo (u := fun d => pic f a b y0 (n + d) t - pic f a b y0 n t)
  · intro ε hε
    obtain ⟨N, hN⟩ := hylim t ε hε
    refine ⟨N, fun d hd => ?_⟩
    have h1 := hN (n + d) (Nat.le_trans hd (Nat.le_add_left d n))
    grind [abs]
  · intro d
    have h1 : abs (pic f a b y0 (n + d) t - pic f a b y0 n t)
        ≤ M * (b - a) * (partialSum (expTerm (L * (b - a))) (n + d)
          - partialSum (expTerm (L * (b - a))) n) := by
      rw [pic_clamp hab (n + d) t, pic_clamp hab n t]
      exact pic_dist_le hab hL hM hfcont hlip hbound d n (clamp a b t) hcm.1 hcm.2
    have h2 : partialSum (expTerm (L * (b - a))) (n + d) ≤ exp (L * (b - a)) :=
      le_lim_of_mono (partialSum_mono (expTerm_nonneg (mul_nonneg hL (sub_nonneg hab))))
        (hasSum_exp (L * (b - a))) (n + d)
    have h3 := mul_le_mul_left (show partialSum (expTerm (L * (b - a))) (n + d)
        - partialSum (expTerm (L * (b - a))) n
        ≤ exp (L * (b - a)) - partialSum (expTerm (L * (b - a))) n by grind)
      (M * (b - a)) hC
    grind

/-- **一致收斂 ⇒ 極限連續**（由尾巴界，ε/3 論證）。 -/
theorem cont_of_pic_tail (hab : a ≤ b) (hL : 0 ≤ L) (hM : 0 ≤ M)
  (hfcont : ∀ y x, ContinuousAt (fun t => f t y) x)
  (hlip : ∀ t y1 y2, abs (f t y1 - f t y2) ≤ L * abs (y1 - y2))
  {y : Real → Real}
  (htail : ∀ n t, abs (y t - pic f a b y0 n t)
    ≤ M * (b - a) * (exp (L * (b - a)) - partialSum (expTerm (L * (b - a))) n)) :
  ∀ x, ContinuousAt y x := by
  have hC : (0 : Real) ≤ M * (b - a) := mul_nonneg hM (sub_nonneg hab)
  intro x ε hε
  have h3p : (0 : Real) < 1 + 1 + 1 := by grind
  have he : (0 : Real) < ε * inv (1 + 1 + 1) := mul_pos hε (inv_pos h3p)
  have hCp : (0 : Real) < M * (b - a) + 1 := by grind
  obtain ⟨N, hN⟩ := hasSum_exp (L * (b - a))
    (ε * inv (1 + 1 + 1) * inv (M * (b - a) + 1)) (mul_pos he (inv_pos hCp))
  have htailN : ∀ t, abs (y t - pic f a b y0 N t) < ε * inv (1 + 1 + 1) := by
    intro t
    have h1 := htail N t
    have h2 := hN N (Nat.le_refl N)
    have h3 : M * (b - a) * (exp (L * (b - a)) - partialSum (expTerm (L * (b - a))) N)
        ≤ (M * (b - a) + 1) * abs (partialSum (expTerm (L * (b - a))) N
          - exp (L * (b - a))) := by
      have ha : exp (L * (b - a)) - partialSum (expTerm (L * (b - a))) N
          ≤ abs (partialSum (expTerm (L * (b - a))) N - exp (L * (b - a))) := by
        rw [show abs (partialSum (expTerm (L * (b - a))) N - exp (L * (b - a)))
            = abs (exp (L * (b - a)) - partialSum (expTerm (L * (b - a))) N) by
          rw [show partialSum (expTerm (L * (b - a))) N - exp (L * (b - a))
              = -(exp (L * (b - a)) - partialSum (expTerm (L * (b - a))) N) by grind, abs_neg]]
        exact le_abs_self _
      have hb := mul_le_mul_left ha (M * (b - a)) hC
      have hc : M * (b - a) * abs (partialSum (expTerm (L * (b - a))) N
          - exp (L * (b - a)))
          ≤ (M * (b - a) + 1) * abs (partialSum (expTerm (L * (b - a))) N
            - exp (L * (b - a))) := mul_le_mul_right (by grind) (abs_nonneg _)
      grind
    have h4 : (M * (b - a) + 1) * abs (partialSum (expTerm (L * (b - a))) N
        - exp (L * (b - a))) < ε * inv (1 + 1 + 1) := by
      have h5 := mul_lt_mul_left h2 hCp
      have h6 : (M * (b - a) + 1) * inv (M * (b - a) + 1) = 1 :=
        mul_inv_cancel _ (fun e => hCp.2 e.symm)
      have h7 : (M * (b - a) + 1) * (ε * inv (1 + 1 + 1) * inv (M * (b - a) + 1)) = ε * inv (1 + 1 + 1) := by grind
      grind
    grind
  obtain ⟨δ, hδ, hc⟩ := pic_cont hab hL hfcont hlip N x (ε * inv (1 + 1 + 1)) he
  refine ⟨δ, hδ, fun t ht hd => ?_⟩
  have e1 := htailN t
  have e2 := htailN x
  have e3 : abs (pic f a b y0 N t - pic f a b y0 N x) < ε * inv (1 + 1 + 1) := hc t ht hd
  have htri := abs_triangle (y t - pic f a b y0 N t) (pic f a b y0 N t - y x)
  have htri2 := abs_triangle (pic f a b y0 N t - pic f a b y0 N x)
    (pic f a b y0 N x - y x)
  rw [show y t - pic f a b y0 N t + (pic f a b y0 N t - y x) = y t - y x by grind] at htri
  rw [show pic f a b y0 N t - pic f a b y0 N x + (pic f a b y0 N x - y x)
      = pic f a b y0 N t - y x by grind] at htri2
  have hsym : abs (pic f a b y0 N x - y x) = abs (y x - pic f a b y0 N x) := by
    rw [show pic f a b y0 N x - y x = -(y x - pic f a b y0 N x) by grind, abs_neg]
  have hh : ε * inv (1 + 1 + 1) + ε * inv (1 + 1 + 1) + ε * inv (1 + 1 + 1) = ε := by
    have h6 : (1 + 1 + 1 : Real) * inv (1 + 1 + 1) = 1 :=
      mul_inv_cancel _ (fun e => h3p.2 e.symm)
    grind
  grind

/-- **極限滿足積分方程**：`y t = y₀ + ∫ₐᵗ f(s, y(s)) ds`。 -/
theorem integral_eq_of_pic_tail (hab : a ≤ b) (hL : 0 ≤ L) (hM : 0 ≤ M)
  (hfcont : ∀ y x, ContinuousAt (fun t => f t y) x)
  (hlip : ∀ t y1 y2, abs (f t y1 - f t y2) ≤ L * abs (y1 - y2))
  {y : Real → Real} (hycont : ∀ x, ContinuousAt y x)
  (htail : ∀ n t, abs (y t - pic f a b y0 n t)
    ≤ M * (b - a) * (exp (L * (b - a)) - partialSum (expTerm (L * (b - a))) n))
  (hylim : ∀ t, SeqTendsTo (fun n => pic f a b y0 n t) (y t)) :
  ∀ t, a ≤ t → t ≤ b → y t = y0 + integral (fun s => f s (y s)) a t := by
  have hC : (0 : Real) ≤ M * (b - a) := mul_nonneg hM (sub_nonneg hab)
  intro t hat htb
  have hgcont : ∀ k u, ContinuousAt (fun s => f s (pic f a b y0 k s)) u :=
    fun k => cont_integrand hL hfcont hlip (pic_cont hab hL hfcont hlip k)
  have hyint : ∀ u, ContinuousAt (fun s => f s (y s)) u :=
    cont_integrand hL hfcont hlip hycont
  have hlim1 : SeqTendsTo (fun n => pic f a b y0 (n + 1) t) (y t) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hylim t ε hε
    exact ⟨N, fun n hn => hN (n + 1) (Nat.le_trans hn (Nat.le_succ n))⟩
  have hlim2 : SeqTendsTo (fun n => pic f a b y0 (n + 1) t)
      (y0 + integral (fun s => f s (y s)) a t) := by
    intro ε hε
    have hD : (0 : Real) < L * (M * (b - a)) * (b - a) + 1 := by
      have h1 : (0 : Real) ≤ L * (M * (b - a)) * (b - a) :=
        mul_nonneg (mul_nonneg hL hC) (sub_nonneg hab)
      grind
    obtain ⟨N, hN⟩ := hasSum_exp (L * (b - a)) (ε * inv (L * (M * (b - a)) * (b - a) + 1))
      (mul_pos hε (inv_pos hD))
    refine ⟨N, fun n hn => ?_⟩
    have hps := hN n hn
    -- ∫ f(pic n) − ∫ f(y) = ∫ (f(pic n) − f(y))
    have hadd := integral_add (f := fun s => f s (pic f a b y0 n s) - f s (y s))
      (g := fun s => f s (y s)) hat
      (fun s _ _ => continuousAt_sub (hgcont n s) (hyint s))
      (fun s _ _ => hyint s)
    rw [show (fun x => (f x (pic f a b y0 n x) - f x (y x)) + f x (y x))
        = (fun s => f s (pic f a b y0 n s)) from funext fun s => by grind] at hadd
    have hdiffbound : abs (integral (fun s => f s (pic f a b y0 n s) - f s (y s)) a t)
        ≤ L * (M * (b - a)) * (b - a)
          * abs (partialSum (expTerm (L * (b - a))) n - exp (L * (b - a))) := by
      have h1 : abs (integral (fun s => f s (pic f a b y0 n s) - f s (y s)) a t)
          ≤ (L * (M * (b - a) * (exp (L * (b - a))
            - partialSum (expTerm (L * (b - a))) n))) * (t - a) := by
        refine abs_integral_le hat
          (fun s _ _ => continuousAt_sub (hgcont n s) (hyint s)) (fun s has hst => ?_)
        have e1 := hlip s (pic f a b y0 n s) (y s)
        have e2 := htail n s
        have e3 : abs (pic f a b y0 n s - y s) = abs (y s - pic f a b y0 n s) := by
          rw [show pic f a b y0 n s - y s = -(y s - pic f a b y0 n s) by grind, abs_neg]
        have e4 := mul_le_mul_left e2 L hL
        grind
      have hnn : (0 : Real) ≤ exp (L * (b - a))
          - partialSum (expTerm (L * (b - a))) n := by
        have := le_lim_of_mono (partialSum_mono (expTerm_nonneg (mul_nonneg hL (sub_nonneg hab))))
          (hasSum_exp (L * (b - a))) n
        grind
      have h2 : (L * (M * (b - a) * (exp (L * (b - a))
          - partialSum (expTerm (L * (b - a))) n))) * (t - a)
          ≤ L * (M * (b - a)) * (b - a)
            * abs (partialSum (expTerm (L * (b - a))) n - exp (L * (b - a))) := by
        have habs : abs (partialSum (expTerm (L * (b - a))) n - exp (L * (b - a)))
            = exp (L * (b - a)) - partialSum (expTerm (L * (b - a))) n := by
          rw [show partialSum (expTerm (L * (b - a))) n - exp (L * (b - a))
              = -(exp (L * (b - a)) - partialSum (expTerm (L * (b - a))) n) by grind,
            abs_neg, abs_of_nonneg hnn]
        rw [habs]
        have hcoef : L * (M * (b - a)) * (t - a) ≤ L * (M * (b - a)) * (b - a) :=
          mul_le_mul_left (by grind) _ (mul_nonneg hL hC)
        have := mul_le_mul_right hcoef hnn
        grind
      grind
    have hsmall : L * (M * (b - a)) * (b - a)
        * abs (partialSum (expTerm (L * (b - a))) n - exp (L * (b - a))) < ε := by
      have h1 : L * (M * (b - a)) * (b - a)
          * abs (partialSum (expTerm (L * (b - a))) n - exp (L * (b - a)))
          ≤ (L * (M * (b - a)) * (b - a) + 1)
            * abs (partialSum (expTerm (L * (b - a))) n - exp (L * (b - a))) :=
        mul_le_mul_right (by grind) (abs_nonneg _)
      have h2 := mul_lt_mul_left hps hD
      have h3 : (L * (M * (b - a)) * (b - a) + 1)
          * inv (L * (M * (b - a)) * (b - a) + 1) = 1 :=
        mul_inv_cancel _ (fun e => hD.2 e.symm)
      have h4 : (L * (M * (b - a)) * (b - a) + 1)
          * (ε * inv (L * (M * (b - a)) * (b - a) + 1)) = ε := by grind
      grind
    have e : pic f a b y0 (n + 1) t
        = y0 + integral (fun s => f s (pic f a b y0 n s)) a t := by
      show (y0 + integral (fun s => f s (pic f a b y0 n s)) a (clamp a b t)) = _
      rw [clamp_of_mem hat htb]
    show abs (pic f a b y0 (n + 1) t - (y0 + integral (fun s => f s (y s)) a t)) < ε
    rw [e, hadd]
    grind [abs]
  exact seq_unique hlim1 hlim2

/-- **Picard–Lindelöf 存在性**：全域 Lipschitz 右端 ⇒ `[a, b]` 上有解，
    且解是 Picard 迭代的一致極限。 -/
theorem exists_solution (hab : a ≤ b) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hfcont : ∀ y x, ContinuousAt (fun t => f t y) x)
    (hlip : ∀ t y1 y2, abs (f t y1 - f t y2) ≤ L * abs (y1 - y2))
    (hbound : ∀ t, a ≤ t → t ≤ b → abs (f t y0) ≤ M) :
    ∃ y, IsSolution f a b y0 y ∧
      ∀ t, SeqTendsTo (fun n => pic f a b y0 n t) (y t) := by
  have hC : (0 : Real) ≤ M * (b - a) := mul_nonneg hM (sub_nonneg hab)
  -- 逐點極限（經 clamp 定義到全直線）
  have hex : ∀ t, ∃ Y, SeqTendsTo (fun n => pic f a b y0 n (clamp a b t)) Y := by
    intro t
    exact tendsTo_of_cauchy (pic_cauchy hab hL hM hfcont hlip hbound
      (clamp_mem hab).1 (clamp_mem hab).2)
  obtain ⟨y, hy⟩ := Classical.skolem.mp hex
  have hylim : ∀ t, SeqTendsTo (fun n => pic f a b y0 n t) (y t) := by
    intro t
    have h := hy t
    rwa [show (fun n => pic f a b y0 n (clamp a b t)) = (fun n => pic f a b y0 n t)
      from funext fun n => (pic_clamp hab n t).symm] at h
  have htail := pic_tail_le hab hL hM hfcont hlip hbound hylim
  have hycont := cont_of_pic_tail hab hL hM hfcont hlip htail
  have hinteq := integral_eq_of_pic_tail hab hL hM hfcont hlip hycont htail hylim
  refine ⟨y, ⟨hycont, ?_, hinteq⟩, hylim⟩
  have h := hinteq a (le_refl a) hab
  have h0 : integral (fun s => f s (y s)) a a = 0 := by
    have h1 : abs (integral (fun s => f s (y s)) a a) ≤ abs (f a (y a)) * (a - a) :=
      abs_integral_le (le_refl a)
        (fun s _ _ => cont_integrand hL hfcont hlip hycont s)
        (fun s hs1 hs2 => by
          have : s = a := by grind
          rw [this]; exact le_refl _)
    grind [abs]
  rw [h0] at h; grind

/-- 指數級數的通項趨於 0：`expTerm c n → 0`。 -/
theorem expTerm_tends_zero (c : Real) : SeqTendsTo (expTerm c) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := cauchy_of_tendsTo (hasSum_exp c) ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h := hN (n + 1) n (Nat.le_trans hn (Nat.le_succ n)) hn
  have hps : partialSum (expTerm c) (n + 1) = partialSum (expTerm c) n + expTerm c n := rfl
  rw [hps] at h
  grind [abs]

/-- **唯一性**：兩解在 `[a, b]` 上相等（差滿足階乘估計，∀n）。 -/
theorem solution_unique (hab : a ≤ b) (hL : 0 ≤ L)
    (hfcont : ∀ y x, ContinuousAt (fun t => f t y) x)
    (hlip : ∀ t y1 y2, abs (f t y1 - f t y2) ≤ L * abs (y1 - y2))
    {y z : Real → Real} (hy : IsSolution f a b y0 y) (hz : IsSolution f a b y0 z) :
    ∀ t, a ≤ t → t ≤ b → y t = z t := by
  obtain ⟨K, hK0, hK⟩ := bdd_abs hab
    (contOn_of_cont (fun x => continuousAt_sub (hy.1 x) (hz.1 x)))
  have hclaim : ∀ n t, a ≤ t → t ≤ b →
      abs (y t - z t) ≤ K * expTerm (L * (t - a)) n := by
    intro n
    induction n with
    | zero =>
      intro t hat htb
      have h1 := hK t hat htb
      have h2 : expTerm (L * (t - a)) 0 = 1 := rfl
      rw [h2, mul_one]; exact h1
    | succ n ih =>
      intro t hat htb
      have hyint : ∀ u, ContinuousAt (fun s => f s (y s)) u :=
        cont_integrand hL hfcont hlip hy.1
      have hzint : ∀ u, ContinuousAt (fun s => f s (z s)) u :=
        cont_integrand hL hfcont hlip hz.1
      have hadd := integral_add (f := fun s => f s (y s) - f s (z s))
        (g := fun s => f s (z s)) hat
        (fun s _ _ => continuousAt_sub (hyint s) (hzint s))
        (fun s _ _ => hzint s)
      rw [show (fun x => (f x (y x) - f x (z x)) + f x (z x))
          = (fun s => f s (y s)) from funext fun s => by grind] at hadd
      have e : y t - z t
          = integral (fun s => f s (y s) - f s (z s)) a t := by
        rw [hy.2.2 t hat htb, hz.2.2 t hat htb, hadd]; grind
      rw [e]
      refine integral_expTerm_le (K := K) n
        (fun u => continuousAt_sub (hyint u) (hzint u)) hat (fun s has hst => ?_)
      have e1 := hlip s (y s) (z s)
      have e2 := ih s has (le_trans _ _ _ hst htb)
      have e3 := mul_le_mul_left e2 L hL
      grind
  intro t hat htb
  have h0 : abs (y t - z t) = 0 := by
    refine eq_zero_of_abs_le (K := 1) zero_le_one (fun ε hε => ?_)
    have hKp : (0 : Real) < K + 1 := by grind
    obtain ⟨N, hN⟩ := expTerm_tends_zero (L * (b - a))
      (ε * inv (K + 1)) (mul_pos hε (inv_pos hKp))
    have h1 := hclaim N t hat htb
    have h2 : expTerm (L * (t - a)) N ≤ expTerm (L * (b - a)) N :=
      expTerm_mono (mul_nonneg hL (sub_nonneg hat)) (mul_le_mul_left (by grind) L hL) N
    have h3 := mul_le_mul_left h2 K hK0
    have h4 := hN N (Nat.le_refl N)
    have h5 : K * expTerm (L * (b - a)) N ≤ (K + 1) * abs (expTerm (L * (b - a)) N) := by
      have ha : expTerm (L * (b - a)) N ≤ abs (expTerm (L * (b - a)) N) :=
        le_abs_self _
      have hb := mul_le_mul_left ha K hK0
      have hc : K * abs (expTerm (L * (b - a)) N)
          ≤ (K + 1) * abs (expTerm (L * (b - a)) N) :=
        mul_le_mul_right (by grind) (abs_nonneg _)
      grind
    have h6 : (K + 1) * abs (expTerm (L * (b - a)) N) < ε := by
      have h7 : abs (expTerm (L * (b - a)) N - 0) < ε * inv (K + 1) := h4
      have h8 := mul_lt_mul_left h7 hKp
      have h9 : (K + 1) * inv (K + 1) = 1 := mul_inv_cancel _ (fun e => hKp.2 e.symm)
      have h10 : (K + 1) * (ε * inv (K + 1)) = ε := by grind
      grind [abs]
    grind [abs]
  grind [abs]

/-- 導數是局部性質（局部相等 ⇒ 導數相同）。 -/
theorem deriv_congr_local {F y : Real → Real} {x d : Real}
    (h : ∃ δ, 0 < δ ∧ ∀ t, abs (t - x) < δ → F t = y t)
    (hF : HasDerivAt F x d) : HasDerivAt y x d := by
  obtain ⟨δ0, hδ0, hloc⟩ := h
  intro ε hε
  obtain ⟨δ, hδ, hlim⟩ := hF ε hε
  refine ⟨LinearOrderedField.min δ δ0, lt_min hδ hδ0, fun t ht hd => ?_⟩
  rw [dist_eq_abs] at hd
  have h1 : abs (t - x) < δ := lt_of_lt_of_le hd (min_le_left _ _)
  have h2 : abs (t - x) < δ0 := lt_of_lt_of_le hd (min_le_right _ _)
  have haa : abs (x - x) < δ0 := by
    have : abs (x - x) = 0 := by grind [abs]
    rw [this]; exact hδ0
  have hlim' : abs ((F t - F x) / (t - x) - d) < ε := hlim t ht (by rw [dist_eq_abs]; exact h1)
  rwa [hloc t h2, hloc x haa] at hlim'

/-- **解滿足 ODE**：`(a, b)` 內 `y'(x) = f(x, y(x))`（FTC 第一部分）。 -/
theorem solution_deriv (hL : 0 ≤ L)
    (hfcont : ∀ y x, ContinuousAt (fun t => f t y) x)
    (hlip : ∀ t y1 y2, abs (f t y1 - f t y2) ≤ L * abs (y1 - y2))
    {y : Real → Real} (hy : IsSolution f a b y0 y)
    {x : Real} (hax : a < x) (hxb : x < b) :
    HasDerivAt y x (f x (y x)) := by
  have hgcont : ContinuousOn (fun s => f s (y s)) a b :=
    contOn_of_cont (cont_integrand hL hfcont hlip hy.1)
  have hF : HasDerivAt (fun t => y0 + integral (fun s => f s (y s)) a t) x (f x (y x)) := by
    have h1 := deriv_add (deriv_const y0 x) (ftc1 hgcont hax hxb)
    exact deriv_eq_of h1 (by grind)
  refine deriv_congr_local ⟨LinearOrderedField.min (x - a) (b - x),
    lt_min (sub_pos hax) (sub_pos hxb), fun t ht => ?_⟩ hF
  have h1 : abs (t - x) < x - a := lt_of_lt_of_le ht (min_le_left _ _)
  have h2 : abs (t - x) < b - x := lt_of_lt_of_le ht (min_le_right _ _)
  have hat : a ≤ t := by grind [abs]
  have htb : t ≤ b := by grind [abs]
  rw [hy.2.2 t hat htb]

/-- **Picard–Lindelöf 定理**：`y' = f(t, y)`、`y(a) = y₀` 在 `[a, b]` 上
    **存在唯一解**，且解是 Picard 迭代的逐點（一致）極限、`(a, b)` 內滿足 ODE。 -/
theorem picard_lindelof (hab : a ≤ b) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hfcont : ∀ y x, ContinuousAt (fun t => f t y) x)
    (hlip : ∀ t y1 y2, abs (f t y1 - f t y2) ≤ L * abs (y1 - y2))
    (hbound : ∀ t, a ≤ t → t ≤ b → abs (f t y0) ≤ M) :
    ∃ y, IsSolution f a b y0 y ∧
      (∀ z, IsSolution f a b y0 z → ∀ t, a ≤ t → t ≤ b → z t = y t) ∧
      (∀ t, SeqTendsTo (fun n => pic f a b y0 n t) (y t)) ∧
      (∀ x, a < x → x < b → HasDerivAt y x (f x (y x))) := by
  obtain ⟨y, hy, hylim⟩ := exists_solution hab hL hM hfcont hlip hbound
  exact ⟨y, hy, fun z hz t hat htb => solution_unique hab hL hfcont hlip hz hy t hat htb,
    hylim, fun x hax hxb => solution_deriv hL hfcont hlip hy hax hxb⟩

end

end Picard

#print axioms Picard.picard_lindelof
#print axioms Picard.exists_solution
#print axioms Picard.solution_unique

end Minilib
