/-
# Minilib.VectorCalculus

平面向量微積分的**微分部分**。**本層零公理**。

- **平面曲線** `γ : Real → Point`：逐分量求導（`HasCurveDeriv`），重用一維的 `HasDerivAt`；
  直線、和、縮放、內積的乘積法則；**圓上的切向量垂直於半徑**（`tangent_perp_radius`）。

刻意的範圍（見 `doc/roadmap.md`）：只做固定維度 `ℝ²`、只做微分；
全微分與多變數鏈式法則需要另一套 `Point → Real` 的極限，積分定理（Green、Stokes）需要積分，都不做。
-/

import Minilib.Geometry
import Minilib.RealAnalysis

set_option autoImplicit false

namespace Minilib

namespace Point

open Ring CommRing Field LinearOrderedField

/-- 導數值可改寫成相等的式子。 -/
theorem deriv_eq {f : Real → Real} {a d d' : Real} (h : HasDerivAt f a d) (e : d = d') :
    HasDerivAt f a d' := e ▸ h

/-! ## 平面曲線 -/

/-- 曲線 `γ` 在 `t` 的速度向量為 `v`：兩個分量各自可微。 -/
def HasCurveDeriv (γ : Real → Point) (t : Real) (v : Point) : Prop :=
  HasDerivAt (fun s => (γ s).1) t v.1 ∧ HasDerivAt (fun s => (γ s).2) t v.2

/-- 常數曲線速度為零。 -/
theorem curve_const (p : Point) (t : Real) : HasCurveDeriv (fun _ => p) t zero :=
  ⟨deriv_const p.1 t, deriv_const p.2 t⟩

/-- 直線 `s ↦ p + s·v` 的速度是 `v`。 -/
theorem curve_line (p v : Point) (t : Real) :
    HasCurveDeriv (fun s => p + scale s v) t v := by
  refine ⟨?_, ?_⟩
  · exact deriv_eq (deriv_add (deriv_const p.1 t) (deriv_mul (deriv_id t) (deriv_const v.1 t)))
      (by ring_ac)
  · exact deriv_eq (deriv_add (deriv_const p.2 t) (deriv_mul (deriv_id t) (deriv_const v.2 t)))
      (by ring_ac)

/-- 速度對加法線性。 -/
theorem curve_add {γ η : Real → Point} {t : Real} {v w : Point}
    (hγ : HasCurveDeriv γ t v) (hη : HasCurveDeriv η t w) :
    HasCurveDeriv (fun s => γ s + η s) t (v + w) :=
  ⟨deriv_add hγ.left hη.left, deriv_add hγ.right hη.right⟩

/-- 速度對常數縮放線性。 -/
theorem curve_scale (c : Real) {γ : Real → Point} {t : Real} {v : Point}
    (hγ : HasCurveDeriv γ t v) : HasCurveDeriv (fun s => scale c (γ s)) t (scale c v) :=
  ⟨deriv_const_mul c hγ.left, deriv_const_mul c hγ.right⟩

/-- **內積的乘積法則**：`(γ·η)' = γ'·η + γ·η'`。 -/
theorem curve_dot {γ η : Real → Point} {t : Real} {v w : Point}
    (hγ : HasCurveDeriv γ t v) (hη : HasCurveDeriv η t w) :
    HasDerivAt (fun s => dot (γ s) (η s)) t (dot v (η t) + dot (γ t) w) :=
  deriv_eq (deriv_add (deriv_mul hγ.left hη.left) (deriv_mul hγ.right hη.right))
    (by simp only [dot]; ring_ac)

/-- 導數唯一。 -/
theorem deriv_unique {f : Real → Real} {a d d' : Real} (h : HasDerivAt f a d)
    (h' : HasDerivAt f a d') : d = d' := lim_unique h h'

/-- **圓上的切向量垂直於半徑**：若 `|γ(s)|²` 恆為常數，則 `γ(t) · γ'(t) = 0`。 -/
theorem tangent_perp_radius {γ : Real → Point} {t R : Real} {v : Point}
    (hR : ∀ s, dot (γ s) (γ s) = R) (hγ : HasCurveDeriv γ t v) : dot (γ t) v = 0 := by
  have hconst : (fun s => dot (γ s) (γ s)) = fun _ => R := funext hR
  have h1 := curve_dot hγ hγ
  rw [hconst] at h1
  have h2 := deriv_unique (deriv_const R t) h1
  rw [dot_comm v (γ t)] at h2
  exact eq_zero_of_add_self h2.symm

end Point

end Minilib
