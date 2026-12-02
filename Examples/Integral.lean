/-
# Examples.Integral

Riemann 積分的範例（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib

set_option autoImplicit false

namespace Examples.Integral

open Minilib Integral

/-- 左端點 Riemann 和：`f(0)·1 + f(1)·1`。 -/
example (f : Minilib.Real → Minilib.Real) : rsum f 0 [1, 2] = f 0 * (1 - 0) + (f 1 * (2 - 1) + 0) :=
  rfl

/-- **兩個細分割的 Riemann 和很接近**（一致連續 ⇒ 誤差 `≤ 2ε(b − a)`）。 -/
example (f : Minilib.Real → Minilib.Real) (a b ε δ : Minilib.Real) (hε : 0 ≤ ε)
    (hu : ∀ p q, a ≤ p → p ≤ b → a ≤ q → q ≤ b →
      LinearOrderedField.abs (p - q) < δ → LinearOrderedField.abs (f p - f q) ≤ ε)
    (ps qs : List Minilib.Real) (hp : List.Pairwise (· ≤ ·) (a :: ps))
    (hq : List.Pairwise (· ≤ ·) (a :: qs)) (hpf : Fine δ a ps) (hqf : Fine δ a qs)
    (hpl : lastPt a ps = b) (hql : lastPt a qs = b) :
    LinearOrderedField.abs (rsum f a ps - rsum f a qs) ≤ (ε + ε) * (b - a) :=
  rsum_close hε hu hp hq hpf hqf hpl hql

/-- **積分的性質**：常數、線性、對區間可加。 -/
example (c a b : Minilib.Real) : integral (fun _ => c) a b = c * (b - a) := integral_const c a b
example (f g : Minilib.Real → Minilib.Real) (a b : Minilib.Real) (hab : a ≤ b)
    (hf : LinearOrderedField.ContinuousOn f a b) (hg : LinearOrderedField.ContinuousOn g a b) :
    integral (fun x => f x + g x) a b = integral f a b + integral g a b := integral_add hab hf hg
example (f : Minilib.Real → Minilib.Real) (a b c : Minilib.Real) (hab : a ≤ b) (hbc : b ≤ c)
    (hf : LinearOrderedField.ContinuousOn f a c) :
    integral f a c = integral f a b + integral f b c := integral_add_interval hab hbc hf

end Examples.Integral
