/-
# Examples.QuotRing

商環、第一同構定理、中國剩餘定理（環版）、Gaussian 整數的範例
（同時是迴歸測試：編譯通過即所有範例成立）。
以 `ℤ/(6)`、`ℤ/((3) ∩ (5)) ≅ ℤ/(3) × ℤ/(5)` 與 `ℤ[i]` 為具體實例。
-/

import Minilib
set_option autoImplicit false

namespace Examples.QuotRing

open Minilib RingHom GaussInt

/-- `(6)` 是真理想：`1` 不是 `6` 的倍數。 -/
instance span_six_proper : IsProper (span (6 : Int)) :=
  ⟨fun h => by obtain ⟨r, hr⟩ := h; omega⟩

/-- **投影 `ℤ → ℤ/(6)` 是環同態且滿射**，且 `ker π = (6)`。 -/
example : IsRingHom (proj (span_isIdeal (6 : Int)).left) :=
  proj_isRingHom _
example : Function.Surjective (proj (span_isIdeal (6 : Int)).left) :=
  proj_surjective _
example (a : Int) :
    proj (span_isIdeal (6 : Int)).left a = 0 ↔ a ∈ span (6 : Int) :=
  ker_proj _ a

/-- 商環不塌縮：`[1] ≠ [0]`；但 `[7] = [1]`（`7 − 1 = 6 ∈ (6)`）。 -/
example : proj (span_isIdeal (6 : Int)).left 1
    ≠ proj (span_isIdeal (6 : Int)).left 0 := by
  intro h
  have h' := (proj_eq_iff _ 1 0).mp h
  obtain ⟨r, hr⟩ := h'
  omega
example : proj (span_isIdeal (6 : Int)).left 7
    = proj (span_isIdeal (6 : Int)).left 1 :=
  (proj_eq_iff _ 7 1).mpr ⟨1, by decide⟩

/-- **第一同構定理**（投影 `ℤ → ℤ/(6)`）：誘導映射
`ℤ/ker π → ℤ/(6)` 是單射環同態，像是全部。 -/
instance : IsProper (ker (proj (span_isIdeal (6 : Int)).left)) :=
  ⟨ker_one_not_mem (proj_isRingHom _)⟩

example : IsRingHom (induced (proj_isRingHom (span_isIdeal (6 : Int)).left)) ∧
    Function.Injective (induced (proj_isRingHom (span_isIdeal (6 : Int)).left)) ∧
    ∀ b, (∃ x, induced (proj_isRingHom (span_isIdeal (6 : Int)).left) x = b) ↔
      b ∈ range (proj (span_isIdeal (6 : Int)).left) :=
  first_iso _

/-- **中國剩餘定理（整數版）**：`ℤ/((3) ∩ (5)) → ℤ/(3) × ℤ/(5)` 雙射；
特別地存在 `x` 使 `x ≡ 1 (mod 3)`、`x ≡ 2 (mod 5)`（如 `x = 7`）。 -/
example : Function.Injective
      (crtMap (span_isIdeal (3 : Int)).left (span_isIdeal (5 : Int)).left) ∧
    Function.Surjective
      (crtMap (span_isIdeal (3 : Int)).left (span_isIdeal (5 : Int)).left) := by
  obtain ⟨-, -, -, hinj, hsurj⟩ := crt_int (m := 3) (n := 5) (by decide)
  exact ⟨hinj, hsurj⟩
example : ∃ x : Int, (3 : Int) ∣ x - 1 ∧ (5 : Int) ∣ x - 2 :=
  NumberTheory.crt (by decide) 1 2

/-! ## Gaussian 整數 -/

/-- `i² = −1`，範數 `N(3 + 4i) = 25`，範數乘法性。 -/
example : i * i = -1 := i_mul_i
example : norm ⟨3, 4⟩ = 25 := rfl
example (z w : GaussInt) : norm (z * w) = norm z * norm w := norm_mul z w

/-- **歐幾里得除法**：`7 + 3i` 除以 `2 + i` 有餘數範數更小的商與餘數。 -/
example : ∃ q r : GaussInt, (⟨7, 3⟩ : GaussInt) = q * ⟨2, 1⟩ + r ∧
    (r = 0 ∨ norm r < norm ⟨2, 1⟩) :=
  euclidean_div _ _ (by decide)

/-- **每個理想都是主理想**，且任意兩 Gaussian 整數有最大公因數
（`2` 與 `1 + i` 的公因數都被它們的 gcd 整除）。 -/
example (I : Set GaussInt) (hI : IsIdeal I) :
    ∃ d, ∀ x, x ∈ I ↔ x ∈ span d :=
  ideal_principal I hI
example : ∃ d : GaussInt, d ∣ ⟨2, 0⟩ ∧ d ∣ ⟨1, 1⟩ ∧
    ∀ c, c ∣ ⟨2, 0⟩ → c ∣ ⟨1, 1⟩ → c ∣ d :=
  exists_gcd _ _

end Examples.QuotRing
