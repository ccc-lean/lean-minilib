/-
# Minilib.QuadReciprocity

**二次互反律**與兩個補充定律。**零新增公理**（僅白名單 `em` 與標準公理），
依賴 `QuadReciprocityPrep`（Euler 判準、Legendre 符號、Gauss 引理）。

證明路線（Gauss–Eisenstein 格點計數）：

- **Eisenstein 引理**（`gaussMu_parity`）：`a` 為奇數時 Gauss 引理的
  `μ ≡ Σ_{k=1}^{m} ⌊ka/p⌋ (mod 2)`，`m = (p−1)/2`。
  由 `Σ ka = p·Σ⌊ka/p⌋ + Σ rₖ` 與摺疊剩餘的和比較模 2 得到。
- **格點計數**（`lattice_count`）：
  `Σ_{k=1}^{m} ⌊kq/p⌋ + Σ_{j=1}^{n} ⌊jp/q⌋ = m·n`（`n = (q−1)/2`）：
  矩形 `[1,m]×[1,n]` 的格點依 `pj < kq` 或 `qk < pj` 二分（等號不可能）。
- **二次互反律**（`quadratic_reciprocity`）：相異奇質數 `p, q`，
  `(p/q)(q/p) = (−1)^{((p−1)/2)((q−1)/2)}`。
- **補充定律**：`legendre_neg_one`：`(−1/p) = (−1)^{(p−1)/2}`
  （以 `legendre p (p−1)` 表述）；`legendre_two`：
  `(2/p) = (−1)^{(p²−1)/8}`，及 `p mod 8` 形式 `legendre_two_mod_eight`。
-/

import Minilib.QuadReciprocityPrep

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

/-- `(−1)^a = (−1)^b` 若 `a ≡ b (mod 2)`。 -/
theorem neg_one_pow_eq_of_mod {a b : Nat} (h : a % 2 = b % 2) :
    (-1 : Int) ^ a = (-1 : Int) ^ b := by
  have key : ∀ x k : Nat, (-1 : Int) ^ (x + 2 * k) = (-1 : Int) ^ x := by
    intro x k
    rw [Int.pow_add]
    have : (-1 : Int) ^ (2 * k) = 1 := by
      rw [Int.pow_mul, show (-1 : Int) ^ 2 = 1 from by decide, Int.one_pow]
    rw [this, Int.mul_one]
  rcases Nat.le_total a b with hab | hab
  · have hb : b = a + 2 * ((b - a) / 2) := by omega
    rw [hb, key]
  · have ha : a = b + 2 * ((a - b) / 2) := by omega
    rw [ha, key]

theorem neg_one_pow_of_even {m : Nat} (h : m % 2 = 0) : (-1 : Int) ^ m = 1 := by
  have : (-1 : Int) ^ m = (-1 : Int) ^ 0 := neg_one_pow_eq_of_mod (by omega)
  rwa [Int.pow_zero] at this

theorem neg_one_pow_of_odd {m : Nat} (h : m % 2 = 1) : (-1 : Int) ^ m = -1 := by
  have : (-1 : Int) ^ m = (-1 : Int) ^ 1 := neg_one_pow_eq_of_mod (by omega)
  rwa [Int.pow_one] at this

/-! ## Eisenstein 引理 -/

/-- **Eisenstein 引理**：奇質數 `p`、`a` 奇數、`p ∤ a` 時
    `μ ≡ Σ_{k=1}^{m} ⌊ka/p⌋ (mod 2)`，`m = (p−1)/2`，`μ = gaussMu p a`。 -/
theorem gaussMu_parity {p a : Nat} (hp : Prime p) (h2 : p ≠ 2)
    (ha : ¬ p ∣ a) (haodd : a % 2 = 1) :
    gaussMu p a % 2
      = sumTo (fun i => ((i + 1) * a) / p) ((p - 1) / 2) % 2 := by
  have hp2 := hp.left
  have hodd := odd_of_prime hp h2
  -- 記號：T0 = Σ(i+1)，S = Σ⌊(i+1)a/p⌋，R = Σ((i+1)a mod p)
  -- 方程一：a·T0 = p·S + R
  have heq1 : a * sumTo (fun i => i + 1) ((p - 1) / 2)
      = p * sumTo (fun i => ((i + 1) * a) / p) ((p - 1) / 2)
        + sumTo (fun i => ((i + 1) * a) % p) ((p - 1) / 2) := by
    rw [mul_sumTo, mul_sumTo, ← sumTo_add]
    apply sumTo_congr
    intro i _
    -- `a·(i+1) = p·⌊(i+1)a/p⌋ + ((i+1)a mod p)`
    have e : (i + 1) * a = p * (((i + 1) * a) / p) + ((i + 1) * a) % p :=
      (Nat.div_add_mod ((i + 1) * a) p).symm
    rw [Nat.mul_comm a (i + 1)]; exact e
  -- 方程二：R + 2·Tneg = T0 + μ·p
  have heq2 : sumTo (fun i => ((i + 1) * a) % p) ((p - 1) / 2)
        + 2 * sumTo (fun i => if (p - 1) / 2 < ((i + 1) * a) % p
            then foldRes p a (i + 1) else 0) ((p - 1) / 2)
      = sumTo (fun i => i + 1) ((p - 1) / 2) + gaussMu p a * p := by
    have hpoint : ∀ i, i < (p - 1) / 2 →
        ((i + 1) * a) % p
          + 2 * (if (p - 1) / 2 < ((i + 1) * a) % p then foldRes p a (i + 1) else 0)
        = foldRes p a (i + 1)
          + (if (p - 1) / 2 < ((i + 1) * a) % p then p else 0) := by
      intro i _
      have hrp : ((i + 1) * a) % p < p := Nat.mod_lt _ (by omega)
      unfold foldRes
      by_cases hc : (p - 1) / 2 < ((i + 1) * a) % p
      · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_right (by omega)]
        omega
      · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_left (by omega)]
    have hsum := sumTo_congr hpoint
    rw [sumTo_add, sumTo_add] at hsum
    have hmul : sumTo (fun i => 2 * (if (p - 1) / 2 < ((i + 1) * a) % p
          then foldRes p a (i + 1) else 0)) ((p - 1) / 2)
        = 2 * sumTo (fun i => if (p - 1) / 2 < ((i + 1) * a) % p
          then foldRes p a (i + 1) else 0) ((p - 1) / 2) :=
      (mul_sumTo 2 _ _).symm
    have hmu : sumTo (fun i => if (p - 1) / 2 < ((i + 1) * a) % p then p else 0)
          ((p - 1) / 2)
        = gaussMu p a * p := by
      unfold gaussMu
      rw [Nat.mul_comm, mul_sumTo]
      apply sumTo_congr
      intro i _
      by_cases hc : (p - 1) / 2 < ((i + 1) * a) % p <;> simp [hc]
    rw [hmul, foldRes_sum hp h2 ha, hmu] at hsum
    exact hsum
  -- 合併取模 2
  have heq : a * sumTo (fun i => i + 1) ((p - 1) / 2)
        + 2 * sumTo (fun i => if (p - 1) / 2 < ((i + 1) * a) % p
            then foldRes p a (i + 1) else 0) ((p - 1) / 2)
      = p * sumTo (fun i => ((i + 1) * a) / p) ((p - 1) / 2)
        + sumTo (fun i => i + 1) ((p - 1) / 2) + gaussMu p a * p := by
    omega
  obtain ⟨a1, rfl⟩ : ∃ a1, a = 2 * a1 + 1 := ⟨a / 2, by omega⟩
  obtain ⟨p1, rfl⟩ : ∃ p1, p = 2 * p1 + 1 := ⟨p / 2, by omega⟩
  have e1 : (2 * a1 + 1) * sumTo (fun i => i + 1) ((2 * p1 + 1 - 1) / 2)
      = 2 * (a1 * sumTo (fun i => i + 1) ((2 * p1 + 1 - 1) / 2))
        + sumTo (fun i => i + 1) ((2 * p1 + 1 - 1) / 2) := by grind
  have e2 : (2 * p1 + 1)
        * sumTo (fun i => ((i + 1) * (2 * a1 + 1)) / (2 * p1 + 1))
          ((2 * p1 + 1 - 1) / 2)
      = 2 * (p1 * sumTo (fun i => ((i + 1) * (2 * a1 + 1)) / (2 * p1 + 1))
          ((2 * p1 + 1 - 1) / 2))
        + sumTo (fun i => ((i + 1) * (2 * a1 + 1)) / (2 * p1 + 1))
          ((2 * p1 + 1 - 1) / 2) := by grind
  have e3 : gaussMu (2 * p1 + 1) (2 * a1 + 1) * (2 * p1 + 1)
      = 2 * (gaussMu (2 * p1 + 1) (2 * a1 + 1) * p1)
        + gaussMu (2 * p1 + 1) (2 * a1 + 1) := by grind
  rw [e1, e2, e3] at heq
  omega

/-! ## 格點計數與二次互反律 -/

/-- Eisenstein 和 `Σ_{k=1}^{m} ⌊kq/p⌋`，`m = (p−1)/2`。 -/
def eisensteinSum (p q : Nat) : Nat :=
  sumTo (fun i => ((i + 1) * q) / p) ((p - 1) / 2)

/-- 相異質數互不整除。 -/
theorem not_dvd_of_prime_ne {p q : Nat} (hq : Prime q) (h : p ≠ q) (hp : 2 ≤ p) :
    ¬ p ∣ q := by
  intro hd
  rcases hq.right p hd with h1 | h1
  · omega
  · exact h h1

/-- `⌊kq/p⌋` 是矩形中滿足 `pj < kq` 的 `j` 的個數（`1 ≤ k ≤ m`）。 -/
theorem div_eq_count {p q : Nat} (hp : Prime p) (h2p : p ≠ 2)
    (hq : Prime q) (h2q : q ≠ 2) (hne : p ≠ q)
    {i : Nat} (hi : i < (p - 1) / 2) :
    ((i + 1) * q) / p
      = sumTo (fun j => if p * (j + 1) < (i + 1) * q then 1 else 0)
          ((q - 1) / 2) := by
  have hp2 := hp.left
  have hq2 := hq.left
  have hoddp := odd_of_prime hp h2p
  have hoddq := odd_of_prime hq h2q
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨(p - 1) / 2, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, q = 2 * n + 1 := ⟨(q - 1) / 2, by omega⟩
  have hm' : (p - 1) / 2 = m := by omega
  have hn' : (q - 1) / 2 = n := by omega
  rw [hn']
  -- `t = ⌊(i+1)q/p⌋ ≤ n`
  have ht : ((i + 1) * q) / p ≤ n := by
    refine Nat.le_of_not_lt fun hlt => ?_
    have h1 : p * (n + 1) ≤ (i + 1) * q := by
      calc p * (n + 1) ≤ p * (((i + 1) * q) / p) :=
            Nat.mul_le_mul_left p hlt
        _ ≤ (i + 1) * q := Nat.mul_div_le _ _
    have h2 : (i + 1) * q ≤ m * q := Nat.mul_le_mul_right q (by omega)
    rw [hm, hn] at h1
    rw [hn] at h2
    have e1 : (2 * m + 1) * (n + 1) = 2 * (m * n) + 2 * m + n + 1 := by grind
    have e2 : m * (2 * n + 1) = 2 * (m * n) + m := by grind
    omega
  -- 指示函數等價：`p(j+1) < (i+1)q ↔ j < t`
  have hiff : ∀ j, (p * (j + 1) < (i + 1) * q) ↔ j < ((i + 1) * q) / p := by
    intro j
    constructor
    · intro hlt
      refine Nat.lt_of_not_le fun hle => ?_
      have h1 : (i + 1) * q < p * (((i + 1) * q) / p + 1) := by
        have hdm := Nat.div_add_mod ((i + 1) * q) p
        have hr := Nat.mod_lt ((i + 1) * q) (show 0 < p by omega)
        have e : p * (((i + 1) * q) / p + 1) = p * (((i + 1) * q) / p) + p := by
          grind
        omega
      have h2 : p * (((i + 1) * q) / p + 1) ≤ p * (j + 1) :=
        Nat.mul_le_mul_left p (by omega)
      omega
    · intro hlt
      have h1 : p * (j + 1) ≤ (i + 1) * q := by
        calc p * (j + 1) ≤ p * (((i + 1) * q) / p) :=
              Nat.mul_le_mul_left p hlt
          _ ≤ (i + 1) * q := Nat.mul_div_le _ _
      refine Nat.lt_of_le_of_ne h1 fun heq => ?_
      -- 等號 ⇒ `p ∣ (i+1)q`，不可能
      have hd : p ∣ (i + 1) * q := ⟨j + 1, heq.symm⟩
      cases euclid_lemma hp hd with
      | inl h =>
        have hle := Nat.le_of_dvd (by omega) h
        omega
      | inr h => exact not_dvd_of_prime_ne hq hne hp2 h
  have hsum : sumTo (fun j => if p * (j + 1) < (i + 1) * q then 1 else 0) n
      = sumTo (fun j => if j < ((i + 1) * q) / p then 1 else 0) n :=
    sumTo_congr fun j _ => by
      by_cases hc : p * (j + 1) < (i + 1) * q
      · rw [ite_eq_left hc, ite_eq_left ((hiff j).mp hc)]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc ((hiff j).mpr h))]
  rw [hsum, sumTo_indicator_lt]
  omega

/-- **格點計數**：`Σ_{k=1}^{m} ⌊kq/p⌋ + Σ_{j=1}^{n} ⌊jp/q⌋ = m·n`。 -/
theorem lattice_count {p q : Nat} (hp : Prime p) (h2p : p ≠ 2)
    (hq : Prime q) (h2q : q ≠ 2) (hne : p ≠ q) :
    eisensteinSum p q + eisensteinSum q p = ((p - 1) / 2) * ((q - 1) / 2) := by
  have hp2 := hp.left
  have hq2 := hq.left
  unfold eisensteinSum
  rw [sumTo_congr (fun i hi => div_eq_count hp h2p hq h2q hne hi),
    sumTo_congr (fun j hj => div_eq_count hq h2q hp h2p (fun h => hne h.symm) hj),
    sumTo_sumTo_comm (fun j i => if q * (i + 1) < (j + 1) * p then 1 else 0)
      ((q - 1) / 2) ((p - 1) / 2),
    ← sumTo_add]
  -- 逐項：兩個指示函數恰一為 1
  have hpoint : ∀ i, i < (p - 1) / 2 →
      sumTo (fun j => if p * (j + 1) < (i + 1) * q then 1 else 0) ((q - 1) / 2)
        + sumTo (fun j => if q * (i + 1) < (j + 1) * p then 1 else 0) ((q - 1) / 2)
      = (q - 1) / 2 := by
    intro i hi
    rw [← sumTo_add]
    have hone : ∀ j, j < (q - 1) / 2 →
        (if p * (j + 1) < (i + 1) * q then 1 else 0)
          + (if q * (i + 1) < (j + 1) * p then 1 else 0) = 1 := by
      intro j _
      have hne' : p * (j + 1) ≠ (i + 1) * q := by
        intro heq
        have hd : p ∣ (i + 1) * q := ⟨j + 1, heq.symm⟩
        cases euclid_lemma hp hd with
        | inl h =>
          have hle := Nat.le_of_dvd (by omega) h
          have hodd := odd_of_prime hp h2p
          omega
        | inr h => exact not_dvd_of_prime_ne hq hne hp2 h
      by_cases hc : p * (j + 1) < (i + 1) * q
      · rw [ite_eq_left hc, ite_eq_right (by
          rw [Nat.mul_comm q (i + 1), Nat.mul_comm (j + 1) p]; omega)]
      · rw [ite_eq_right hc, ite_eq_left (by
          rw [Nat.mul_comm q (i + 1), Nat.mul_comm (j + 1) p]; omega)]
    rw [sumTo_congr hone, sumTo_const]
    simp
  rw [sumTo_congr hpoint, sumTo_const]

/-- **二次互反律**：相異奇質數 `p, q`，
    `(p/q)·(q/p) = (−1)^{((p−1)/2)·((q−1)/2)}`。 -/
theorem quadratic_reciprocity {p q : Nat} (hp : Prime p) (h2p : p ≠ 2)
    (hq : Prime q) (h2q : q ≠ 2) (hne : p ≠ q) :
    legendre q p * legendre p q
      = (-1 : Int) ^ (((p - 1) / 2) * ((q - 1) / 2)) := by
  have hp2 := hp.left
  have hq2 := hq.left
  have hoddp := odd_of_prime hp h2p
  have hoddq := odd_of_prime hq h2q
  rw [gauss_lemma hq h2q (not_dvd_of_prime_ne hp (fun h => hne h.symm) hq2),
    gauss_lemma hp h2p (not_dvd_of_prime_ne hq hne hp2),
    ← Int.pow_add]
  apply neg_one_pow_eq_of_mod
  have h1 := gaussMu_parity hp h2p (not_dvd_of_prime_ne hq hne hp2) hoddq
  have h2 := gaussMu_parity hq h2q
    (not_dvd_of_prime_ne hp (fun h => hne h.symm) hq2) hoddp
  have h3 := lattice_count hp h2p hq h2q hne
  unfold eisensteinSum at h3
  omega

/-! ## 補充定律 -/

/-- **第一補充定律**：`(−1/p) = (−1)^{(p−1)/2}`（以 `legendre p (p−1)` 表述）。 -/
theorem legendre_neg_one {p : Nat} (hp : Prime p) (h2 : p ≠ 2) :
    legendre p (p - 1) = (-1 : Int) ^ ((p - 1) / 2) := by
  have hp2 := hp.left
  have hodd := odd_of_prime hp h2
  have h0 : (p - 1) % p ≠ 0 := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  by_cases hm : ((p - 1) / 2) % 2 = 0
  · rw [neg_one_pow_of_even hm]
    apply legendre_eq_one h0
    rw [pow_pred_mod hp2, ite_eq_left hm]
  · have hm1 : ((p - 1) / 2) % 2 = 1 := by omega
    rw [neg_one_pow_of_odd hm1]
    apply legendre_eq_neg_one h0
    rw [pow_pred_mod hp2, ite_eq_right hm]
    omega

/-- `(−1/p) = 1 ⇔ p ≡ 1 (mod 4)`。 -/
theorem legendre_neg_one_eq_one_iff {p : Nat} (hp : Prime p) (h2 : p ≠ 2) :
    legendre p (p - 1) = 1 ↔ p % 4 = 1 := by
  rw [legendre_neg_one hp h2]
  have hodd := odd_of_prime hp h2
  constructor
  · intro h
    by_cases hm : ((p - 1) / 2) % 2 = 0
    · omega
    · rw [neg_one_pow_of_odd (by omega)] at h
      omega
  · intro h
    apply neg_one_pow_of_even
    omega

/-- Gauss 引理中 `a = 2` 的 `μ = m − ⌊m/2⌋`，`m = (p−1)/2`。 -/
theorem gaussMu_two {p : Nat} (hp : Prime p) (h2 : p ≠ 2) :
    gaussMu p 2 = (p - 1) / 2 - ((p - 1) / 2) / 2 := by
  have hp2 := hp.left
  have hodd := odd_of_prime hp h2
  unfold gaussMu
  have hpoint : ∀ i, i < (p - 1) / 2 →
      (if (p - 1) / 2 < ((i + 1) * 2) % p then 1 else 0)
        = (if ((p - 1) / 2) / 2 ≤ i then 1 else 0) := by
    intro i hi
    have hmod : ((i + 1) * 2) % p = (i + 1) * 2 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    by_cases hc : (p - 1) / 2 < (i + 1) * 2
    · rw [ite_eq_left hc, ite_eq_left (by omega)]
    · rw [ite_eq_right hc, ite_eq_right (by omega)]
  rw [sumTo_congr hpoint, sumTo_indicator_ge]

/-- 奇偶性：`(m − ⌊m/2⌋) ≡ m(m+1)/2 (mod 2)`（依 `m mod 4` 分案）。 -/
theorem parity_mu_two (m : Nat) :
    (m - m / 2) % 2 = (m * (m + 1) / 2) % 2 := by
  obtain ⟨t, r, hm, hr⟩ : ∃ t r, m = 4 * t + r ∧ r < 4 :=
    ⟨m / 4, m % 4, by omega, Nat.mod_lt _ (by omega)⟩
  subst hm
  rcases r with _ | _ | _ | _ | r
  · -- m = 4t：μ = 2t，m(m+1)/2 = 2t(4t+1)
    have e : (4 * t + 0) * (4 * t + 0 + 1) / 2 = 2 * (t * (4 * t + 1)) := by
      have h : (4 * t + 0) * (4 * t + 0 + 1) = 2 * (2 * (t * (4 * t + 1))) := by
        grind
      rw [h, Nat.mul_div_cancel_left _ (by omega)]
    rw [e]; omega
  · -- m = 4t+1：μ = 2t+1，m(m+1)/2 = (4t+1)(2t+1)
    have e : (4 * t + 1) * (4 * t + 1 + 1) / 2 = (4 * t + 1) * (2 * t + 1) := by
      have h : (4 * t + 1) * (4 * t + 1 + 1) = 2 * ((4 * t + 1) * (2 * t + 1)) := by
        grind
      rw [h, Nat.mul_div_cancel_left _ (by omega)]
    have e2 : (4 * t + 1) * (2 * t + 1) = 2 * (4 * t * t + 3 * t) + 1 := by grind
    rw [e, e2]; omega
  · -- m = 4t+2：μ = 2t+1，m(m+1)/2 = (2t+1)(4t+3)
    have e : (4 * t + 2) * (4 * t + 2 + 1) / 2 = (2 * t + 1) * (4 * t + 3) := by
      have h : (4 * t + 2) * (4 * t + 2 + 1) = 2 * ((2 * t + 1) * (4 * t + 3)) := by
        grind
      rw [h, Nat.mul_div_cancel_left _ (by omega)]
    have e2 : (2 * t + 1) * (4 * t + 3) = 2 * (4 * t * t + 5 * t + 1) + 1 := by grind
    rw [e, e2]; omega
  · -- m = 4t+3：μ = 2t+2，m(m+1)/2 = (4t+3)(2t+2)
    have e : (4 * t + 3) * (4 * t + 3 + 1) / 2 = 2 * ((4 * t + 3) * (t + 1)) := by
      have h : (4 * t + 3) * (4 * t + 3 + 1) = 2 * (2 * ((4 * t + 3) * (t + 1))) := by
        grind
      rw [h, Nat.mul_div_cancel_left _ (by omega)]
    rw [e]; omega
  · omega

/-- **第二補充定律**：`(2/p) = (−1)^{(p²−1)/8}`（奇質數 `p`）。 -/
theorem legendre_two {p : Nat} (hp : Prime p) (h2 : p ≠ 2) :
    legendre p 2 = (-1 : Int) ^ ((p * p - 1) / 8) := by
  have hp2 := hp.left
  have hodd := odd_of_prime hp h2
  have h2nd : ¬ p ∣ 2 := by
    intro hd
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  rw [gauss_lemma hp h2 h2nd, gaussMu_two hp h2]
  apply neg_one_pow_eq_of_mod
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨(p - 1) / 2, by omega⟩
  have hm' : (p - 1) / 2 = m := by omega
  rw [hm']
  have e : ((2 * m + 1) * (2 * m + 1) - 1) / 8 = m * (m + 1) / 2 := by
    have h : (2 * m + 1) * (2 * m + 1) - 1 = 4 * (m * (m + 1)) := by grind
    rw [hm] at *
    rw [h]
    omega
  rw [show p = 2 * m + 1 from hm, e]
  exact parity_mu_two m

/-- `(2/p) = 1 ⇔ p ≡ ±1 (mod 8)`。 -/
theorem legendre_two_eq_one_iff {p : Nat} (hp : Prime p) (h2 : p ≠ 2) :
    legendre p 2 = 1 ↔ p % 8 = 1 ∨ p % 8 = 7 := by
  have hp2 := hp.left
  have hodd := odd_of_prime hp h2
  have h2nd : ¬ p ∣ 2 := by
    intro hd
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  rw [gauss_lemma hp h2 h2nd, gaussMu_two hp h2]
  constructor
  · intro h
    by_cases hm : ((p - 1) / 2 - ((p - 1) / 2) / 2) % 2 = 0
    · have := parity_mu_two ((p - 1) / 2)
      omega
    · rw [neg_one_pow_of_odd (by omega)] at h
      omega
  · intro h
    apply neg_one_pow_of_even
    have := parity_mu_two ((p - 1) / 2)
    omega

end NumberTheory

end Minilib

#print axioms Minilib.NumberTheory.gaussMu_parity
#print axioms Minilib.NumberTheory.lattice_count
#print axioms Minilib.NumberTheory.quadratic_reciprocity
#print axioms Minilib.NumberTheory.legendre_neg_one
#print axioms Minilib.NumberTheory.legendre_two
