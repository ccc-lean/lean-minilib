/-
# Minilib.NumberTheory

自然數上的初等數論。**本層零公理**，只用 Lean core 的 `Nat` 與本庫的 `Logic`。

- **`p² = 2q²` 沒有正整數解**（`no_sqrt_two`，無窮遞降）：√2 是無理數的算術核心；
  實數版本 `Real.sqrt_two_irrational` 在 `Sqrt`。
- 質數 `Prime`、階乘 `fact`；**每個 `n ≥ 2` 都有質因數**（`exists_prime_dvd`，強歸納）；
  **質數有無限多個**（`exists_prime_gt`，Euclid：`n! + 1` 的質因數大於 `n`）。
  整除 `∣` 與其基本引理沿用 Lean core。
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

/-! ## 質數有無限多個 -/

/-- **質數**：`p ≥ 2`，且只有 `1` 與 `p` 兩個因數。 -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p

/-- 階乘 `n! = 1·2·⋯·n`。 -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

/-- `1 ≤ m ≤ n` ⇒ `m ∣ n!`。 -/
theorem dvd_fact {m n : Nat} (hm : 1 ≤ m) (hmn : m ≤ n) : m ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases Nat.lt_or_ge m (n + 1) with
    | inl hlt => exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left (fact n) (n + 1))
    | inr hge =>
      have he : m = n + 1 := by omega
      rw [he]; exact Nat.dvd_mul_right (n + 1) (fact n)

/-- **每個 `n ≥ 2` 都有質因數**（強歸納：`n` 不是質數就取一個真因數）。 -/
theorem exists_prime_dvd (n : Nat) : 2 ≤ n → ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    cases em (Prime n) with
    | inl hp => exact ⟨n, hp, Nat.dvd_refl n⟩
    | inr hnp =>
      -- 不是質數：有因數 `m ≠ 1, m ≠ n`
      have hm : ∃ m, m ∣ n ∧ m ≠ 1 ∧ m ≠ n := by
        refine by_contra fun hno => hnp ⟨hn, fun m hmn => ?_⟩
        cases em (m = 1) with
        | inl h1 => exact Or.inl h1
        | inr h1 =>
          cases em (m = n) with
          | inl h2 => exact Or.inr h2
          | inr h2 => exact absurd ⟨m, hmn, h1, h2⟩ hno
      obtain ⟨m, hmn, hm1, hmne⟩ := hm
      have hnpos : 0 < n := by omega
      have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hmn hnpos
      have hmle : m ≤ n := Nat.le_of_dvd hnpos hmn
      obtain ⟨p, hp, hpm⟩ := ih m (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpm hmn⟩

/-- **質數有無限多個**（Euclid）：對每個 `n` 都有比 `n` 大的質數。
    取 `n! + 1` 的質因數 `p`；若 `p ≤ n` 則 `p ∣ n!`，於是 `p ∣ 1`，矛盾。 -/
theorem exists_prime_gt (n : Nat) : ∃ p, n < p ∧ Prime p := by
  have h2 : 2 ≤ fact n + 1 := by have := fact_pos n; omega
  obtain ⟨p, hp, hpd⟩ := exists_prime_dvd (fact n + 1) h2
  refine ⟨p, Nat.lt_of_not_le fun hpn => ?_, hp⟩
  have hdf : p ∣ fact n := dvd_fact (by have := hp.left; omega) hpn
  have h1 : p ∣ 1 := (Nat.dvd_add_right hdf).mp hpd
  have := hp.left
  rw [Nat.dvd_one.mp h1] at this
  omega

end NumberTheory

end Minilib
