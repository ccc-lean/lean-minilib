/-
# Minilib.NumberTheory

自然數上的初等數論。**本層零公理**，只用 Lean core 的 `Nat` 與本庫的 `Logic`。

- **`p² = 2q²` 沒有正整數解**（`no_sqrt_two`，無窮遞降）：√2 是無理數的算術核心；
  實數版本 `Real.sqrt_two_irrational` 在 `Sqrt`。
-/

import Minilib.Logic

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

/-- 平方是偶數 ⇒ 本身是偶數。 -/
theorem even_of_sq_even {p : Nat} (h : p * p % 2 = 0) : p % 2 = 0 := by
  cases Nat.mod_two_eq_zero_or_one p with
  | inl h0 => exact h0
  | inr h1 =>
    have : p * p % 2 = 1 := by rw [Nat.mul_mod, h1]
    omega

/-- `X > 0` ⇒ `X < 2X`（把 `q·q` 當成一個數處理，避開非線性）。 -/
theorem lt_two_mul_self {X : Nat} (h : 0 < X) : X < 2 * X := by omega

/-- **`p² = 2q²` 沒有 `q ≠ 0` 的自然數解**（無窮遞降）：
    `p` 必為偶數 `2k`，於是 `q² = 2k²` 是更小的解。 -/
theorem no_sqrt_two (p : Nat) : ∀ q : Nat, q ≠ 0 → p * p ≠ 2 * q * q := by
  induction p using Nat.strongRecOn with
  | _ p ih =>
    intro q hq h
    -- p 是偶數
    have hpe : p % 2 = 0 := even_of_sq_even (by rw [h, Nat.mul_assoc]; exact Nat.mul_mod_right 2 _)
    obtain ⟨k, hk⟩ : ∃ k, p = 2 * k := ⟨p / 2, by omega⟩
    -- q² = 2k²
    have hqk : q * q = 2 * k * k := by
      have h2 : 2 * (2 * (k * k)) = 2 * (q * q) := by
        rw [hk] at h
        have e1 : 2 * k * (2 * k) = 2 * (2 * (k * k)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
        have e2 : 2 * q * q = 2 * (q * q) := Nat.mul_assoc 2 q q
        rw [← e1, ← e2]; exact h
      have h3 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2
      rw [Nat.mul_assoc]; exact h3.symm
    -- 遞降：q < p 且 k ≠ 0
    have hqp : q < p := by
      refine Nat.lt_of_not_le fun hpq => ?_
      have hle : p * p ≤ q * q := Nat.mul_le_mul hpq hpq
      have hpos : 0 < q * q := Nat.mul_pos (Nat.pos_of_ne_zero hq) (Nat.pos_of_ne_zero hq)
      have hlt := lt_two_mul_self hpos
      rw [h, Nat.mul_assoc] at hle
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hle)
    have hk0 : k ≠ 0 := by
      intro hk0
      rw [hk0, Nat.mul_zero] at hqk
      have hpos : 0 < q * q := Nat.mul_pos (Nat.pos_of_ne_zero hq) (Nat.pos_of_ne_zero hq)
      rw [hqk] at hpos
      exact Nat.lt_irrefl 0 hpos
    exact ih q hqp k hk0 hqk

end NumberTheory

end Minilib
