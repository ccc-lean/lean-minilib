/-
# Minilib.NumberTheory

自然數上的初等數論。**本層零公理**，只用 Lean core 的 `Nat` 與本庫的 `Logic`。

- **Euclid 引理**（`euclid_lemma`）：質數整除乘積 ⇒ 整除其中一個因數（借用 core 的 gcd 引理）。
- **`x² = p·y²` 沒有正整數解**（`no_sqrt_prime`，`p` 質數，無窮遞降）：√p 是無理數的算術核心；
  `no_sqrt_two` 是 `p = 2` 的特例。實數版本 `Real.sqrt_prime_irrational` 在 `Sqrt`。
- 質數 `Prime`、階乘 `fact`；**每個 `n ≥ 2` 都有質因數**（`exists_prime_dvd`，強歸納）；
  **質數有無限多個**（`exists_prime_gt`，Euclid：`n! + 1` 的質因數大於 `n`）。
  整除 `∣` 與其基本引理沿用 Lean core。
-/

import Minilib.Logic

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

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

/-! ## Euclid 引理與 √p 的無理性 -/

/-- `2` 是質數。 -/
theorem prime_two : Prime 2 := by
  refine ⟨Nat.le_refl 2, fun m hm => ?_⟩
  have hle : m ≤ 2 := Nat.le_of_dvd (by decide) hm
  have hpos : 0 < m := Nat.pos_of_dvd_of_pos hm (by decide)
  omega

/-- **Euclid 引理**：質數 `p` 整除 `ab` ⇒ `p ∣ a` 或 `p ∣ b`。
    `gcd(p, a)` 整除 `p`，只能是 `1`（互質，用 core 的 `Coprime.dvd_of_dvd_mul_left`）或 `p`。 -/
theorem euclid_lemma {p a b : Nat} (hp : Prime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  cases hp.right (Nat.gcd p a) (Nat.gcd_dvd_left p a) with
  | inl h1 => exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left h1 h)
  | inr hpa =>
    refine Or.inl ?_
    have := Nat.gcd_dvd_right p a
    rwa [hpa] at this

/-- **`x² = p·y²` 沒有 `y ≠ 0` 的自然數解**（`p` 質數；無窮遞降）：
    由 Euclid 引理 `p ∣ x`，寫成 `x = pk`，得 `y² = p·k²` 是更小的解。 -/
theorem no_sqrt_prime {p : Nat} (hp : Prime p) (x : Nat) :
    ∀ y : Nat, y ≠ 0 → x * x ≠ p * y * y := by
  induction x using Nat.strongRecOn with
  | _ x ih =>
    intro y hy h
    have hp0 : 0 < p := by have := hp.left; omega
    -- `p ∣ x`
    have hdvd : p ∣ x * x := ⟨y * y, by rw [h, Nat.mul_assoc]⟩
    have hpx : p ∣ x := (euclid_lemma hp hdvd).elim id id
    obtain ⟨k, hk⟩ := hpx
    -- `y² = p·k²`
    have hyk : y * y = p * k * k := by
      have h2 : p * (p * (k * k)) = p * (y * y) := by
        rw [hk] at h
        have e1 : p * k * (p * k) = p * (p * (k * k)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
        rw [← e1, h, Nat.mul_assoc]
      have h3 := Nat.eq_of_mul_eq_mul_left hp0 h2
      rw [Nat.mul_assoc]; exact h3.symm
    -- 遞降：`y < x`、`k ≠ 0`
    have hyx : y < x := by
      refine Nat.lt_of_not_le fun hxy => ?_
      have hle : x * x ≤ y * y := Nat.mul_le_mul hxy hxy
      have hpos : 0 < y * y := Nat.mul_pos (Nat.pos_of_ne_zero hy) (Nat.pos_of_ne_zero hy)
      have h2 : 2 * (y * y) ≤ p * (y * y) := Nat.mul_le_mul_right _ hp.left
      rw [h, Nat.mul_assoc] at hle
      omega
    have hk0 : k ≠ 0 := by
      intro hk0
      rw [hk0, Nat.mul_zero] at hyk
      have hpos : 0 < y * y := Nat.mul_pos (Nat.pos_of_ne_zero hy) (Nat.pos_of_ne_zero hy)
      rw [hyk] at hpos
      exact Nat.lt_irrefl 0 hpos
    exact ih y hyx k hk0 hyk

/-- **`p² = 2q²` 沒有 `q ≠ 0` 的自然數解**（`no_sqrt_prime` 取 `p = 2`）。 -/
theorem no_sqrt_two (p : Nat) : ∀ q : Nat, q ≠ 0 → p * p ≠ 2 * q * q :=
  no_sqrt_prime prime_two p

end NumberTheory

end Minilib
