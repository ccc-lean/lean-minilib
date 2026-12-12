/-
# Minilib.HarmonicPythag

調和數與畢氏三元數。**不新增公理**（依賴 `Logic` 的排中律 `em` 與
Lean core 的三個公理，見檔尾 `#print axioms`），建立在 `NumberTheory` 之上。

- **`Hₙ`（`n ≥ 2`）不是整數**（`harmonic_not_integer`）：2-adic 論證。
  取 `2ᵗ ≤ n < 2ᵗ⁺¹`，乘上 `D = 2ᵗ · (≤ n 的奇數之積)`：
  `D·Hₙ = Σₖ D/k` 中只有 `k = 2ᵗ` 那一項是奇數，其餘皆偶，
  故 `D·Hₙ` 是奇數；但 `t ≥ 1` 使 `D` 為偶數，`Hₙ` 若為整數
  `D·Hₙ` 應為偶數，矛盾。
- **本原畢氏三元數分類**（`primitive_pythag_iff`）：`a` 奇、`b` 偶、
  `gcd(a, b) = 1`、`a² + b² = c²` 當且僅當存在互質、奇偶相異的
  `m > n ≥ 1` 使 `a = m² − n²`、`b = 2mn`、`c = m² + n²`。
  關鍵引理是「互質兩數之積為平方 ⇒ 各自為平方」
  （`isSquare_of_coprime_mul`，對質因數下降），套用在
  `((c+a)/2)·((c−a)/2) = (b/2)²` 上。
- **一般畢氏三元數**（`pythag_classification`）：每個正整數解都是
  本原解的倍數（兩股至多交換）。
-/

import Minilib.NumberTheory

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

/-! ## 調和數不是整數 -/

/-- **調和數** `Hₙ = 1 + 1/2 + ⋯ + 1/n`（有理數）。 -/
def harmonic : Nat → Rat
  | 0 => 0
  | n + 1 => harmonic n + ((n + 1 : Nat) : Rat)⁻¹

/-- 有限和 `Σ_{k < n} f k`。 -/
def sumToN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumToN f n + f n

theorem sumTo_mod_two {f g : Nat → Nat} :
    ∀ {n : Nat}, (∀ k, k < n → f k % 2 = g k % 2) →
      sumToN f n % 2 = sumToN g n % 2
  | 0, _ => rfl
  | n + 1, h => by
    have ih := sumTo_mod_two (n := n) (fun k hk => h k (by omega))
    show (sumToN f n + f n) % 2 = (sumToN g n + g n) % 2
    rw [Nat.add_mod, Nat.add_mod, ih, h n (by omega)]
    have h1 : sumToN g n % 2 < 2 := Nat.mod_lt _ (by decide)
    have h2 : g n % 2 < 2 := Nat.mod_lt _ (by decide)
    omega

theorem sumTo_eq_zero {f : Nat → Nat} :
    ∀ {n : Nat}, (∀ k, k < n → f k = 0) → sumToN f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    show sumToN f n + f n = 0
    rw [sumTo_eq_zero (fun k hk => h k (by omega)), h n (by omega)]

/-- 指標函數的和：`a < n` 時 `Σ_{k < n} [k = a] = 1`。 -/
theorem sumTo_indicator {a : Nat} :
    ∀ {n : Nat}, a < n → sumToN (fun k => if k = a then 1 else 0) n = 1
  | 0, h => absurd h (Nat.not_lt_zero a)
  | n + 1, h => by
    show sumToN (fun k => if k = a then 1 else 0) n
      + (if n = a then 1 else 0) = 1
    cases Nat.lt_or_ge a n with
    | inl hlt =>
      rw [sumTo_indicator hlt, ite_eq_right (by omega : n ≠ a)]
    | inr hge =>
      have han : a = n := by omega
      subst han
      rw [ite_eq_left rfl,
        sumTo_eq_zero (fun k hk => ite_eq_right (by omega : k ≠ a))]

/-- `≤ n` 的奇數之積。 -/
def oddProd (n : Nat) : Nat := prodSel (fun k => k % 2 == 1) (n + 1)

/-- 奇數之積是奇數。 -/
theorem oddProd_odd (n : Nat) : oddProd n % 2 = 1 := by
  have h : ∀ N : Nat, prodSel (fun k => k % 2 == 1) N % 2 = 1 := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih =>
      show ((if (N % 2 == 1) = true then N else 1)
        * prodSel (fun k => k % 2 == 1) N) % 2 = 1
      rw [Nat.mul_mod, ih]
      cases hN : N % 2 with
      | zero => simp
      | succ m =>
        have hm : m = 0 := by
          have := Nat.mod_lt N (by decide : 0 < 2); omega
        subst hm
        simp [hN]
  exact h (n + 1)

/-- 奇數 `u ≤ n` 整除 `oddProd n`。 -/
theorem dvd_oddProd {u n : Nat} (hu : u % 2 = 1) (hun : u ≤ n) :
    u ∣ oddProd n := by
  have hs : (fun k => k % 2 == 1) u = true := by
    show (u % 2 == 1) = true; simp [hu]
  have h := prodSel_erase (s := fun k => k % 2 == 1) (a := u) hs
    (n := n + 1) (by omega)
  exact ⟨prodSel (eraseSel (fun k => k % 2 == 1) u) (n + 1), h⟩

/-- 每個正整數都是 2 的冪乘上一個奇數。 -/
theorem exists_odd_factor : ∀ k : Nat, 1 ≤ k →
    ∃ s u : Nat, k = 2 ^ s * u ∧ u % 2 = 1 := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk
    cases hpar : k % 2 with
    | zero =>
      -- k 為偶數：k = 2 * (k / 2)，對 k / 2 用歸納假設
      have hk2 : k = 2 * (k / 2) := by
        have h := Nat.div_add_mod k 2
        omega
      have hlt : k / 2 < k := by omega
      have hpos : 1 ≤ k / 2 := by omega
      obtain ⟨s, u, hu, huodd⟩ := ih (k / 2) hlt hpos
      exact ⟨s + 1, u, by rw [hk2, hu, Nat.pow_succ]; grind, huodd⟩
    | succ m =>
      have hm : m = 0 := by
        have := Nat.mod_lt k (by decide : 0 < 2); omega
      subst hm
      exact ⟨0, k, by simp, hpar⟩

/-- 調和數的公分母 `Dₙ = 2^(log₂ n) · oddProd n`。 -/
def harmDenom (n : Nat) : Nat := 2 ^ Nat.log2 n * oddProd n

theorem pow_log2_le {n : Nat} (hn : n ≠ 0) : 2 ^ Nat.log2 n ≤ n := by
  cases Nat.lt_or_ge n (2 ^ Nat.log2 n) with
  | inl hlt =>
    have h : Nat.log2 n < Nat.log2 n := (Nat.log2_lt hn).mpr hlt
    omega
  | inr hge => exact hge

theorem lt_pow_succ_log2 (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  have h : Nat.log2 n < Nat.log2 n + 1 := by omega
  cases Nat.eq_zero_or_pos n with
  | inl h0 => rw [h0]; exact Nat.two_pow_pos _
  | inr hpos => exact (Nat.log2_lt (by omega)).mp h

/-- `1 ≤ k ≤ n` ⇒ `k ∣ Dₙ`（`Dₙ` 是 `1, …, n` 的公倍數）。 -/
theorem dvd_harmDenom {k n : Nat} (hk : 1 ≤ k) (hkn : k ≤ n) :
    k ∣ harmDenom n := by
  obtain ⟨s, u, rfl, huodd⟩ := exists_odd_factor k hk
  -- s ≤ log₂ n：否則 2^(log₂ n + 1) ≤ 2^s ≤ k ≤ n，矛盾
  have hst : s ≤ Nat.log2 n := by
    cases Nat.lt_or_ge (Nat.log2 n) s with
    | inl hlt =>
      have h1 : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ s :=
        Nat.pow_le_pow_right (by decide) hlt
      have h2 : 2 ^ s ≤ 2 ^ s * u := by
        cases u with
        | zero => simp at huodd
        | succ u => exact Nat.le_mul_of_pos_right _ (by omega)
      have h3 := lt_pow_succ_log2 n
      omega
    | inr hge => exact hge
  have hu_le : u ≤ n := by
    cases s with
    | zero => simpa using hkn
    | succ s =>
      have h1 : 1 * u ≤ 2 ^ (s + 1) * u :=
        Nat.mul_le_mul_right u (Nat.one_le_two_pow)
      omega
  obtain ⟨w, hw⟩ := dvd_oddProd huodd hu_le
  obtain ⟨d, hd⟩ : ∃ d, Nat.log2 n = s + d := ⟨Nat.log2 n - s, by omega⟩
  refine ⟨2 ^ d * w, ?_⟩
  show harmDenom n = 2 ^ s * u * (2 ^ d * w)
  rw [harmDenom, hd, hw, Nat.pow_add]
  grind

/-- `Dₙ / k` 的奇偶性：只有 `k = 2^(log₂ n)` 那一項是奇數。 -/
theorem harmDenom_div_mod_two {k n : Nat} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (harmDenom n / k) % 2 = if k = 2 ^ Nat.log2 n then 1 else 0 := by
  cases em (k = 2 ^ Nat.log2 n) with
  | inl heq =>
    rw [ite_eq_left heq, heq]
    show (2 ^ Nat.log2 n * oddProd n / 2 ^ Nat.log2 n) % 2 = 1
    rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    exact oddProd_odd n
  | inr hne =>
    rw [ite_eq_right hne]
    obtain ⟨s, u, rfl, huodd⟩ := exists_odd_factor k hk
    -- s < log₂ n：s = log₂ n 時 u = 1 給出 k = 2^(log₂ n)（排除），
    -- u ≥ 3 則 k ≥ 3·2^(log₂ n) > n（排除）；s > log₂ n 同 dvd_harmDenom
    have hst : s ≤ Nat.log2 n := by
      cases Nat.lt_or_ge (Nat.log2 n) s with
      | inl hlt =>
        have h1 : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ s :=
          Nat.pow_le_pow_right (by decide) hlt
        have h2 : 2 ^ s ≤ 2 ^ s * u := by
          cases u with
          | zero => simp at huodd
          | succ u => exact Nat.le_mul_of_pos_right _ (by omega)
        have h3 := lt_pow_succ_log2 n
        omega
      | inr hge => exact hge
    have hslt : s < Nat.log2 n := by
      cases Nat.lt_or_ge s (Nat.log2 n) with
      | inl h => exact h
      | inr hge =>
        have hseq : s = Nat.log2 n := by omega
        subst hseq
        cases em (u = 1) with
        | inl hu1 =>
          subst hu1
          exact absurd (by simp : 2 ^ Nat.log2 n * 1 = 2 ^ Nat.log2 n) hne
        | inr hu1 =>
          have hu3 : 3 ≤ u := by omega
          have h1 : 2 ^ Nat.log2 n * 3 ≤ 2 ^ Nat.log2 n * u :=
            Nat.mul_le_mul_left _ hu3
          have h2 := lt_pow_succ_log2 n
          rw [Nat.pow_succ] at h2
          have hpos := Nat.two_pow_pos (Nat.log2 n)
          omega
    have hu_le : u ≤ n := by
      cases s with
      | zero => simpa using hkn
      | succ s =>
        have h1 : 1 * u ≤ 2 ^ (s + 1) * u :=
          Nat.mul_le_mul_right u (Nat.one_le_two_pow)
        omega
    obtain ⟨w, hw⟩ := dvd_oddProd huodd hu_le
    obtain ⟨d, hd⟩ : ∃ d, Nat.log2 n = s + d + 1 :=
      ⟨Nat.log2 n - s - 1, by omega⟩
    have hquot : harmDenom n / (2 ^ s * u) = 2 ^ (d + 1) * w := by
      have he : harmDenom n = (2 ^ s * u) * (2 ^ (d + 1) * w) := by
        rw [harmDenom, hd, hw]
        rw [show s + d + 1 = s + (d + 1) by omega, Nat.pow_add]
        grind
      rw [he, Nat.mul_div_cancel_left _ (by
        exact Nat.mul_pos (Nat.two_pow_pos s) (by omega))]
    rw [hquot, Nat.pow_succ, Nat.mul_mod]
    have h2 : (2 ^ d * 2) % 2 = 0 := by omega
    rw [h2]; simp

/-- `Dₙ · Hₙ = Σ_{k=1}^n Dₙ/k`（整數和）。 -/
theorem harmDenom_mul_harmonic (n : Nat) :
    (harmDenom n : Rat) * harmonic n
      = (sumToN (fun k => harmDenom n / (k + 1)) n : Rat) := by
  have key : ∀ (D : Nat) (m : Nat),
      (∀ k, 1 ≤ k → k ≤ m → k ∣ D) →
      (D : Rat) * harmonic m = (sumToN (fun k => D / (k + 1)) m : Rat) := by
    intro D m
    induction m with
    | zero => intro _; simp [harmonic, sumToN]
    | succ m ih =>
      intro hD
      obtain ⟨q, hq⟩ := hD (m + 1) (by omega) (by omega)
      have hterm : (D : Rat) * ((m + 1 : Nat) : Rat)⁻¹ = (q : Rat) := by
        have hk' : ((m + 1 : Nat) : Rat) ≠ 0 := by
          exact_mod_cast (by omega : m + 1 ≠ 0)
        rw [hq, Rat.natCast_mul,
          Rat.mul_comm (((m + 1 : Nat)) : Rat) (q : Rat), Rat.mul_assoc,
          Rat.mul_inv_cancel _ hk', Rat.mul_one]
      have hdiv : D / (m + 1) = q := by
        rw [hq, Nat.mul_div_cancel_left _ (by omega)]
      show (D : Rat) * harmonic (m + 1) = _
      rw [harmonic, Rat.mul_add, ih (fun k hk1 hkm => hD k hk1 (by omega)),
        hterm]
      show ((sumToN (fun k => D / (k + 1)) m : Nat) : Rat) + (q : Rat)
        = ((sumToN (fun k => D / (k + 1)) m + D / (m + 1) : Nat) : Rat)
      rw [hdiv, Rat.natCast_add]
  exact key _ _ (fun k hk hkn => dvd_harmDenom hk hkn)

/-- **`Hₙ`（`n ≥ 2`）不是整數**。 -/
theorem harmonic_not_integer {n : Nat} (hn : 2 ≤ n) :
    ¬ ∃ m : Nat, harmonic n = (m : Rat) := by
  rintro ⟨m, hm⟩
  -- Dₙ · m = Σ Dₙ/k，左邊偶、右邊奇
  have hSodd : sumToN (fun k => harmDenom n / (k + 1)) n % 2 = 1 := by
    have h := sumTo_mod_two (n := n)
      (f := fun k => harmDenom n / (k + 1))
      (g := fun k => if k = 2 ^ Nat.log2 n - 1 then 1 else 0)
      (fun k hk => by
        have hpar := harmDenom_div_mod_two (k := k + 1) (n := n)
          (by omega) (by omega)
        rw [hpar]
        have hpow : 1 ≤ 2 ^ Nat.log2 n := Nat.one_le_two_pow
        cases em (k + 1 = 2 ^ Nat.log2 n) with
        | inl he => rw [ite_eq_left he, ite_eq_left (by omega)]
        | inr he => rw [ite_eq_right he, ite_eq_right (by omega)])
    rw [h, sumTo_indicator (a := 2 ^ Nat.log2 n - 1) (by
      have h1 := pow_log2_le (n := n) (by omega)
      have h2 : 1 ≤ 2 ^ Nat.log2 n := Nat.one_le_two_pow
      omega)]
  have hDeven : harmDenom n % 2 = 0 := by
    have ht : 1 ≤ Nat.log2 n := by
      rw [Nat.le_log2 (by omega : n ≠ 0)]
      simpa using hn
    obtain ⟨d, hd⟩ : ∃ d, Nat.log2 n = d + 1 := ⟨Nat.log2 n - 1, by omega⟩
    rw [harmDenom, hd, Nat.pow_succ, Nat.mul_mod]
    have h2 : (2 ^ d * 2) % 2 = 0 := by omega
    rw [h2]; simp
  have heq : harmDenom n * m
      = sumToN (fun k => harmDenom n / (k + 1)) n := by
    have h := harmDenom_mul_harmonic n
    rw [hm] at h
    have hcast : ((harmDenom n * m : Nat) : Rat)
        = ((sumToN (fun k => harmDenom n / (k + 1)) n : Nat) : Rat) := by
      rw [Rat.natCast_mul]; exact h
    exact_mod_cast hcast
  have hmod := congrArg (· % 2) heq
  rw [Nat.mul_mod, hDeven] at hmod
  omega

/-! ## 畢氏三元數分類 -/

/-- 平方模 2 等於自身模 2。 -/
theorem sq_mod_two (n : Nat) : (n * n) % 2 = n % 2 := by
  rw [Nat.mul_mod]
  have h : n % 2 = 0 ∨ n % 2 = 1 := by
    have := Nat.mod_lt n (by decide : 0 < 2); omega
  cases h with
  | inl h => rw [h]
  | inr h => rw [h]

/-- 平方模 4 只能是 0 或 1（寫成存在形式）。 -/
theorem sq_mod_four (n : Nat) :
    ∃ k : Nat, n * n = 4 * k ∨ n * n = 4 * k + 1 := by
  cases hpar : n % 2 with
  | zero =>
    obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q := ⟨n / 2, by
      have h := Nat.div_add_mod n 2; omega⟩
    exact ⟨q * q, Or.inl (by grind)⟩
  | succ m =>
    have hm : m = 0 := by
      have := Nat.mod_lt n (by decide : 0 < 2); omega
    subst hm
    obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by
      have h := Nat.div_add_mod n 2; omega⟩
    exact ⟨q * q + q, Or.inr (by grind)⟩

/-- 若沒有質數同時整除 `x` 與 `y`，則 `gcd(x, y) = 1`。 -/
theorem gcd_eq_one_of_prime_not_dvd {x y : Nat}
    (h : ∀ p : Nat, Prime p → p ∣ x → ¬ p ∣ y) : Nat.gcd x y = 1 := by
  cases em (Nat.gcd x y = 1) with
  | inl he => exact he
  | inr hne =>
    cases Nat.eq_zero_or_pos (Nat.gcd x y) with
    | inl h0 =>
      have hx : x = 0 := (Nat.gcd_eq_zero_iff.mp h0).left
      have hy : y = 0 := (Nat.gcd_eq_zero_iff.mp h0).right
      exact absurd ⟨0, by rw [hy]⟩ (h 2 prime_two ⟨0, by rw [hx]⟩)
    | inr hpos =>
      obtain ⟨p, hp, hpdvd⟩ := exists_prime_dvd (Nat.gcd x y) (by omega)
      exact absurd (Nat.dvd_trans hpdvd (Nat.gcd_dvd_right x y))
        (h p hp (Nat.dvd_trans hpdvd (Nat.gcd_dvd_left x y)))

theorem dvd_mul_of_dvd_left' {p a : Nat} (h : p ∣ a) (b : Nat) :
    p ∣ a * b := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k * b, by grind⟩

/-- 質數整除平方 ⇒ 整除底數。 -/
theorem prime_dvd_of_dvd_sq {p x : Nat} (hp : Prime p) (h : p ∣ x * x) :
    p ∣ x := by
  cases euclid_lemma hp h with
  | inl h1 => exact h1
  | inr h2 => exact h2

/-- **互質兩數之積為平方 ⇒ 第一個是平方**（對 `u` 強歸納：
質因數 `p ∣ u` 必出現偶數次）。 -/
theorem isSquare_of_coprime_mul :
    ∀ u v w : Nat, u * v = w * w → Nat.gcd u v = 1 →
      ∃ x : Nat, u = x * x := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
    intro v w huv hgcd
    cases Nat.lt_or_ge u 2 with
    | inl hlt =>
      cases u with
      | zero => exact ⟨0, rfl⟩
      | succ u =>
        have : u = 0 := by omega
        subst this
        exact ⟨1, rfl⟩
    | inr hge =>
      obtain ⟨p, hp, ⟨u', hu'⟩⟩ := exists_prime_dvd u hge
      have hp2 : 2 ≤ p := hp.left
      have hpv : ¬ p ∣ v := by
        intro hpv
        have : p ∣ Nat.gcd u v := Nat.dvd_gcd ⟨u', hu'⟩ hpv
        rw [hgcd] at this
        have := Nat.le_of_dvd (by decide) this
        omega
      have hpw : p ∣ w := by
        apply prime_dvd_of_dvd_sq hp
        rw [← huv, hu']
        exact ⟨u' * v, by grind⟩
      obtain ⟨w', hw'⟩ := hpw
      -- p * u' * v = p * p * (w' * w')，消去 p：u' * v = p * (w' * w')
      have h1 : u' * v = p * (w' * w') := by
        have he : p * (u' * v) = p * (p * (w' * w')) := by
          have hstep : p * (u' * v) = u * v := by rw [hu']; grind
          rw [hstep, huv, hw']; grind
        exact Nat.eq_of_mul_eq_mul_left (by omega) he
      have hpu' : p ∣ u' := by
        have hpdvd : p ∣ u' * v := ⟨w' * w', h1⟩
        cases euclid_lemma hp hpdvd with
        | inl h2 => exact h2
        | inr h2 => exact absurd h2 hpv
      obtain ⟨u'', hu''⟩ := hpu'
      -- u'' * v = w' * w'，且 gcd(u'', v) = 1、u'' < u
      have h2 : u'' * v = w' * w' := by
        have he : p * (u'' * v) = p * (w' * w') := by
          rw [← h1, hu'']; grind
        exact Nat.eq_of_mul_eq_mul_left (by omega) he
      have hgcd2 : Nat.gcd u'' v = 1 := by
        have hdvd : Nat.gcd u'' v ∣ Nat.gcd u v :=
          Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left u'' v)
            ⟨p * p, by rw [hu', hu'']; grind⟩) (Nat.gcd_dvd_right u'' v)
        rw [hgcd] at hdvd
        exact Nat.dvd_one.mp hdvd
      have hlt : u'' < u := by
        cases u'' with
        | zero =>
          rw [hu''] at hu'
          simp at hu'
          omega
        | succ u'' =>
          rw [hu', hu'']
          have hp4 : 4 ≤ p * p := Nat.mul_le_mul hp2 hp2
          have h4 : 4 * (u'' + 1) ≤ (p * p) * (u'' + 1) :=
            Nat.mul_le_mul_right _ hp4
          have he : p * (p * (u'' + 1)) = (p * p) * (u'' + 1) := by grind
          omega
      obtain ⟨x, hx⟩ := ih u'' hlt v w' h2 hgcd2
      exact ⟨p * x, by rw [hu', hu'', hx]; grind⟩

/-- **本原畢氏三元數**（`a` 奇股、`b` 偶股、`gcd(a, b) = 1`）。 -/
def IsPrimitivePythag (a b c : Nat) : Prop :=
  0 < a ∧ 0 < b ∧ a * a + b * b = c * c ∧ Nat.gcd a b = 1
    ∧ a % 2 = 1 ∧ b % 2 = 0

/-- **本原畢氏三元數必有參數表示**：`a = m² − n²`、`b = 2mn`、
`c = m² + n²`，其中 `m > n ≥ 1`、`gcd(m, n) = 1`、`m` 與 `n` 奇偶相異。
證明：`((c+a)/2)·((c−a)/2) = (b/2)²`，兩因子互質故皆為平方。 -/
theorem exists_params_of_primitive {a b c : Nat}
    (h : IsPrimitivePythag a b c) :
    ∃ m n : Nat, n < m ∧ 1 ≤ n ∧ Nat.gcd m n = 1 ∧ m % 2 ≠ n % 2
      ∧ a = m * m - n * n ∧ b = 2 * m * n ∧ c = m * m + n * n := by
  obtain ⟨ha, hb, heq, hgcd, haodd, hbeven⟩ := h
  obtain ⟨A, rfl⟩ : ∃ A, a = 2 * A + 1 := ⟨a / 2, by
    have h := Nat.div_add_mod a 2; omega⟩
  obtain ⟨B, rfl⟩ : ∃ B, b = 2 * B := ⟨b / 2, by
    have h := Nat.div_add_mod b 2; omega⟩
  have hB : 0 < B := by omega
  -- c 是奇數
  have hcodd : c % 2 = 1 := by
    have h := congrArg (· % 2) heq
    rw [Nat.add_mod, sq_mod_two, sq_mod_two, sq_mod_two] at h
    omega
  obtain ⟨C, rfl⟩ : ∃ C, c = 2 * C + 1 := ⟨c / 2, by
    have h := Nat.div_add_mod c 2; omega⟩
  -- A < C（因 a < c）
  have hAC : A < C := by
    cases Nat.lt_or_ge A C with
    | inl h => exact h
    | inr hge =>
      have h1 : (2 * C + 1) * (2 * C + 1) ≤ (2 * A + 1) * (2 * A + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hBsq : 0 < (2 * B) * (2 * B) :=
        Nat.mul_pos (by omega) (by omega)
      omega
  obtain ⟨d, rfl⟩ : ∃ d, C = A + d + 1 := ⟨C - A - 1, by omega⟩
  -- u = (c+a)/2 = 2A+d+2，v = (c−a)/2 = d+1，u·v = B²
  generalize hu : 2 * A + d + 2 = u
  generalize hv : d + 1 = v
  have huv : u * v = B * B := by
    -- 由 (2A+1)² + (2B)² = (2(A+d+1)+1)² 展開整理
    have h2 : (2 * A + d + 2) * (d + 1) = B * B := by
      have h3 : (2 * (A + d + 1) + 1) * (2 * (A + d + 1) + 1)
          = (2 * A + 1) * (2 * A + 1) + 4 * ((2 * A + d + 2) * (d + 1)) := by
        grind
      have hBsq : (2 * B) * (2 * B) = 4 * (B * B) := by grind
      omega
    rw [← hu, ← hv]; exact h2
  have hgcd_uv : Nat.gcd u v = 1 := by
    apply gcd_eq_one_of_prime_not_dvd
    intro p hp hpu hpv
    -- p ∣ u+v = c 且 p ∣ u−v = a，故 p ∣ b²，p ∣ b，與 gcd(a,b)=1 矛盾
    have hpc : p ∣ 2 * (A + d + 1) + 1 := by
      have hsum : u + v = 2 * (A + d + 1) + 1 := by rw [← hu, ← hv]; omega
      rw [← hsum]; exact Nat.dvd_add hpu hpv
    have hpa : p ∣ 2 * A + 1 := by
      have hdiff : u - v = 2 * A + 1 := by rw [← hu, ← hv]; omega
      rw [← hdiff]; exact Nat.dvd_sub hpu hpv
    have hpb : p ∣ 2 * B := by
      apply prime_dvd_of_dvd_sq hp
      have h1 : (2 * B) * (2 * B)
          = (2 * (A + d + 1) + 1) * (2 * (A + d + 1) + 1)
            - (2 * A + 1) * (2 * A + 1) := by omega
      rw [h1]
      exact Nat.dvd_sub (dvd_mul_of_dvd_left' hpc _)
        (dvd_mul_of_dvd_left' hpa _)
    have : p ∣ Nat.gcd (2 * A + 1) (2 * B) := Nat.dvd_gcd hpa hpb
    rw [hgcd] at this
    have := Nat.le_of_dvd (by decide) this
    have := hp.left
    omega
  obtain ⟨m, hm⟩ := isSquare_of_coprime_mul u v B huv hgcd_uv
  obtain ⟨n, hn⟩ := isSquare_of_coprime_mul v u B (by rw [Nat.mul_comm]; exact huv)
    (by rw [Nat.gcd_comm]; exact hgcd_uv)
  have hmn : n < m := by
    cases Nat.lt_or_ge n m with
    | inl h => exact h
    | inr hge =>
      have h1 : m * m ≤ n * n := Nat.mul_le_mul hge hge
      omega
  have hn1 : 1 ≤ n := by
    cases n with
    | zero => simp at hn; omega
    | succ n => omega
  have hgcd_mn : Nat.gcd m n = 1 := by
    apply gcd_eq_one_of_prime_not_dvd
    intro p hp hpm hpn
    have hpu : p ∣ u := by rw [hm]; exact dvd_mul_of_dvd_left' hpm _
    have hpv : p ∣ v := by rw [hn]; exact dvd_mul_of_dvd_left' hpn _
    have : p ∣ Nat.gcd u v := Nat.dvd_gcd hpu hpv
    rw [hgcd_uv] at this
    have := Nat.le_of_dvd (by decide) this
    have := hp.left
    omega
  have hpar : m % 2 ≠ n % 2 := by
    intro hpar
    -- a = u − v 為奇數，但 u ≡ m、v ≡ n (mod 2) 且 m ≡ n，矛盾
    have h1 : u % 2 = m % 2 := by rw [hm]; exact sq_mod_two m
    have h2 : v % 2 = n % 2 := by rw [hn]; exact sq_mod_two n
    have h3 : (u - v) % 2 = 1 := by
      have : u - v = 2 * A + 1 := by rw [← hu, ← hv]; omega
      rw [this]; omega
    have h4 : u = v + (u - v) := by omega
    have h5 := congrArg (· % 2) h4
    rw [Nat.add_mod, h1, h2, h3] at h5
    have hm2 : m % 2 < 2 := Nat.mod_lt _ (by decide)
    have hn2 : n % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  refine ⟨m, n, hmn, hn1, hgcd_mn, hpar, by omega, ?_, by omega⟩
  -- b = 2B = 2mn（B² = u·v = (mn)²）
  have hBmn : B = m * n := by
    apply Nat.mul_self_inj.mp
    rw [← huv, hm, hn]; grind
  rw [hBmn]; grind

/-- **參數表示給出本原畢氏三元數**（直接驗證）。 -/
theorem primitive_of_params {a b c : Nat}
    (h : ∃ m n : Nat, n < m ∧ 1 ≤ n ∧ Nat.gcd m n = 1 ∧ m % 2 ≠ n % 2
      ∧ a = m * m - n * n ∧ b = 2 * m * n ∧ c = m * m + n * n) :
    IsPrimitivePythag a b c := by
  obtain ⟨m, n, hmn, hn1, hgcd, hpar, rfl, rfl, rfl⟩ := h
  have hsq : n * n < m * m := by
    obtain ⟨d, rfl⟩ : ∃ d, m = n + d + 1 := ⟨m - n - 1, by omega⟩
    have h1 : n * n < (n + d + 1) * (n + d + 1) := by
      have h2 : (n + d + 1) * (n + d + 1)
          = n * n + (2 * n * (d + 1) + (d + 1) * (d + 1)) := by grind
      have hpos : 0 < (d + 1) * (d + 1) :=
        Nat.mul_pos (by omega) (by omega)
      omega
    exact h1
  have haodd : (m * m - n * n) % 2 = 1 := by
    have h1 : (m * m) % 2 = m % 2 := sq_mod_two m
    have h2 : (n * n) % 2 = n % 2 := sq_mod_two n
    have h3 : m * m = n * n + (m * m - n * n) := by omega
    have h4 := congrArg (· % 2) h3
    rw [Nat.add_mod, h1, h2] at h4
    have hm2 : m % 2 < 2 := Nat.mod_lt _ (by decide)
    have hn2 : n % 2 < 2 := Nat.mod_lt _ (by decide)
    have ha2 : (m * m - n * n) % 2 < 2 := Nat.mod_lt _ (by decide)
    have h4' : m % 2 = (n % 2 + (m * m - n * n) % 2) % 2 := h4
    generalize hgen : (m * m - n * n) % 2 = a
    omega
  have hbeven : (2 * m * n) % 2 = 0 := by
    rw [Nat.mul_mod]
    have h2m : (2 * m) % 2 = 0 := by omega
    rw [h2m]; simp
  refine ⟨Nat.sub_pos_of_lt hsq, Nat.mul_pos (Nat.mul_pos (by decide) (by omega))
      (by omega), ?_, ?_, haodd, hbeven⟩
  · obtain ⟨d, rfl⟩ : ∃ d, m = n + d + 1 := ⟨m - n - 1, by omega⟩
    have ha_eq : (n + d + 1) * (n + d + 1) - n * n
        = 2 * n * (d + 1) + (d + 1) * (d + 1) := by
      have h3 : (n + d + 1) * (n + d + 1)
          = n * n + (2 * n * (d + 1) + (d + 1) * (d + 1)) := by grind
      omega
    rw [ha_eq]; grind
  · apply gcd_eq_one_of_prime_not_dvd
    intro p hp hpa hpb
    have hp2 : p ≠ 2 := by
      intro hp2
      rw [hp2] at hpa
      obtain ⟨k, hk⟩ := hpa
      omega
    have hpc : p ∣ m * m + n * n := by
      apply prime_dvd_of_dvd_sq hp
      have heq : (m * m + n * n) * (m * m + n * n)
          = (m * m - n * n) * (m * m - n * n)
            + (2 * m * n) * (2 * m * n) := by
        obtain ⟨d, rfl⟩ : ∃ d, m = n + d + 1 := ⟨m - n - 1, by omega⟩
        have ha_eq : (n + d + 1) * (n + d + 1) - n * n
            = 2 * n * (d + 1) + (d + 1) * (d + 1) := by
          have h3 : (n + d + 1) * (n + d + 1)
              = n * n + (2 * n * (d + 1) + (d + 1) * (d + 1)) := by grind
          omega
        rw [ha_eq]; grind
      rw [heq]
      exact Nat.dvd_add (dvd_mul_of_dvd_left' hpa _)
        (dvd_mul_of_dvd_left' hpb _)
    have hpm : p ∣ m := by
      have h1 : p ∣ 2 * (m * m) := by
        have hsum : (m * m + n * n) + (m * m - n * n) = 2 * (m * m) := by
          omega
        rw [← hsum]; exact Nat.dvd_add hpc hpa
      cases euclid_lemma hp h1 with
      | inl h2 =>
        cases prime_two.right p h2 with
        | inl h3 => have := hp.left; omega
        | inr h3 => exact absurd h3 hp2
      | inr h2 => exact prime_dvd_of_dvd_sq hp h2
    have hpn : p ∣ n := by
      have h1 : p ∣ 2 * (n * n) := by
        have hdiff : (m * m + n * n) - (m * m - n * n) = 2 * (n * n) := by
          omega
        rw [← hdiff]; exact Nat.dvd_sub hpc hpa
      cases euclid_lemma hp h1 with
      | inl h2 =>
        cases prime_two.right p h2 with
        | inl h3 => have := hp.left; omega
        | inr h3 => exact absurd h3 hp2
      | inr h2 => exact prime_dvd_of_dvd_sq hp h2
    have : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm hpn
    rw [hgcd] at this
    have := Nat.le_of_dvd (by decide) this
    have := hp.left
    omega

/-- **本原畢氏三元數分類**（兩方向合併）。 -/
theorem primitive_pythag_iff {a b c : Nat} :
    IsPrimitivePythag a b c ↔
      ∃ m n : Nat, n < m ∧ 1 ≤ n ∧ Nat.gcd m n = 1 ∧ m % 2 ≠ n % 2
        ∧ a = m * m - n * n ∧ b = 2 * m * n ∧ c = m * m + n * n :=
  ⟨exists_params_of_primitive, primitive_of_params⟩

/-- `d² ∣ c²` ⇒ `d ∣ c`（對 `d` 強歸納，質因數下降）。 -/
theorem dvd_of_sq_dvd_sq :
    ∀ d c : Nat, d * d ∣ c * c → d ∣ c := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro c h
    cases Nat.lt_or_ge d 2 with
    | inl hlt =>
      cases d with
      | zero =>
        obtain ⟨k, hk⟩ := h
        simp at hk
        have hc : c = 0 := by
          cases c with
          | zero => rfl
          | succ c =>
            have : 0 < (c + 1) * (c + 1) :=
              Nat.mul_pos (by omega) (by omega)
            omega
        rw [hc]; exact ⟨0, rfl⟩
      | succ d =>
        have : d = 0 := by omega
        subst this
        exact Nat.one_dvd c
    | inr hge =>
      obtain ⟨p, hp, ⟨d', hd'⟩⟩ := exists_prime_dvd d hge
      have hp2 : 2 ≤ p := hp.left
      have hpc : p ∣ c := by
        apply prime_dvd_of_dvd_sq hp
        exact Nat.dvd_trans ⟨p * (d' * d'), by rw [hd']; grind⟩ h
      obtain ⟨c', hc'⟩ := hpc
      obtain ⟨k, hk⟩ := h
      have h' : d' * d' ∣ c' * c' := by
        refine ⟨k, ?_⟩
        have he : (p * p) * (c' * c') = (p * p) * (d' * d' * k) := by
          have hL : (p * p) * (c' * c') = c * c := by rw [hc']; grind
          have hR : (p * p) * (d' * d' * k) = d * d * k := by
            rw [hd']; grind
          rw [hL, hR]; exact hk
        exact Nat.eq_of_mul_eq_mul_left
          (Nat.mul_pos (by omega) (by omega)) he
      have hd'pos : 0 < d' := by
        cases d' with
        | zero => simp at hd'; omega
        | succ d' => omega
      have hlt : d' < d := by
        rw [hd']
        have h3 : 1 * d' < p * d' :=
          Nat.mul_lt_mul_of_pos_right (by omega) hd'pos
        omega
      obtain ⟨t, ht⟩ := ih d' hlt c' h'
      exact ⟨t, by rw [hd', hc', ht]; grind⟩

/-- **一般畢氏三元數分類**：每個正整數解 `a² + b² = c²` 都是本原解的
`d` 倍（兩股至多交換），即
`{a, b} = {d(m² − n²), d(2mn)}`、`c = d(m² + n²)`，
其中 `m > n ≥ 1`、`gcd(m, n) = 1`、`m` 與 `n` 奇偶相異。 -/
theorem pythag_classification {a b c : Nat} (ha : 0 < a) (hb : 0 < b)
    (heq : a * a + b * b = c * c) :
    ∃ d m n : Nat, 1 ≤ d ∧ n < m ∧ 1 ≤ n ∧ Nat.gcd m n = 1
      ∧ m % 2 ≠ n % 2
      ∧ ((a = d * (m * m - n * n) ∧ b = d * (2 * m * n))
        ∨ (a = d * (2 * m * n) ∧ b = d * (m * m - n * n)))
      ∧ c = d * (m * m + n * n) := by
  -- 除以 d = gcd(a, b) 化約到本原情形
  obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right a b
  have hdpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hgcd' : Nat.gcd a' b' = 1 := by
    have h := Nat.coprime_div_gcd_div_gcd (m := a) (n := b) hdpos
    have key : ∀ d x x' : Nat, x = d * x' → 0 < d → x / d = x' := by
      intro d x x' hx hd
      rw [hx, Nat.mul_div_cancel_left _ hd]
    have h1 : a / Nat.gcd a b = a' := key _ _ _ ha' hdpos
    have h2 : b / Nat.gcd a b = b' := key _ _ _ hb' hdpos
    rw [h1, h2] at h
    exact h
  have ha'pos : 0 < a' := by
    cases a' with
    | zero => simp at ha'; omega
    | succ a' => omega
  have hb'pos : 0 < b' := by
    cases b' with
    | zero => simp at hb'; omega
    | succ b' => omega
  -- d ∣ c，寫 c = d·c'，得 a'² + b'² = c'²
  have hdc : Nat.gcd a b ∣ c := by
    apply dvd_of_sq_dvd_sq
    refine ⟨a' * a' + b' * b', ?_⟩
    rw [← heq, ha', hb']; grind
  obtain ⟨c', hc'⟩ := hdc
  have heq' : a' * a' + b' * b' = c' * c' := by
    have he : (Nat.gcd a b * Nat.gcd a b) * (a' * a' + b' * b')
        = (Nat.gcd a b * Nat.gcd a b) * (c' * c') := by
      have hL : (Nat.gcd a b * Nat.gcd a b) * (a' * a' + b' * b')
          = a * a + b * b := by rw [ha', hb']; grind
      have hR : (Nat.gcd a b * Nat.gcd a b) * (c' * c') = c * c := by
        rw [hc']; grind
      rw [hL, hR]; exact heq
    exact Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos hdpos hdpos) he
  -- a'、b' 一奇一偶：不能同偶（與互質矛盾），不能同奇（模 4 矛盾）
  have hpar_a : a' % 2 = 0 ∨ a' % 2 = 1 := by
    have := Nat.mod_lt a' (by decide : 0 < 2); omega
  have hpar_b : b' % 2 = 0 ∨ b' % 2 = 1 := by
    have := Nat.mod_lt b' (by decide : 0 < 2); omega
  have hnot_even : ¬ (a' % 2 = 0 ∧ b' % 2 = 0) := by
    rintro ⟨h1, h2⟩
    have hdvd : 2 ∣ Nat.gcd a' b' := by
      apply Nat.dvd_gcd <;> omega
    rw [hgcd'] at hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hnot_odd : ¬ (a' % 2 = 1 ∧ b' % 2 = 1) := by
    rintro ⟨h1, h2⟩
    obtain ⟨ka, hka⟩ := sq_mod_four a'
    obtain ⟨kb, hkb⟩ := sq_mod_four b'
    obtain ⟨kc, hkc⟩ := sq_mod_four c'
    have hsq_a : (a' * a') % 2 = 1 := by rw [sq_mod_two]; exact h1
    have hsq_b : (b' * b') % 2 = 1 := by rw [sq_mod_two]; exact h2
    cases hka with
    | inl hka => rw [hka] at hsq_a; omega
    | inr hka =>
      cases hkb with
      | inl hkb => rw [hkb] at hsq_b; omega
      | inr hkb =>
        cases hkc with
        | inl hkc => omega
        | inr hkc => omega
  cases hpar_a with
  | inl ha_even =>
    -- a' 偶、b' 奇：交換兩股套用本原分類
    have hb_odd : b' % 2 = 1 := by
      cases hpar_b with
      | inl h => exact absurd ⟨ha_even, h⟩ hnot_even
      | inr h => exact h
    have hprim : IsPrimitivePythag b' a' c' :=
      ⟨hb'pos, ha'pos, by rw [Nat.add_comm]; exact heq',
        by rw [Nat.gcd_comm]; exact hgcd', hb_odd, ha_even⟩
    obtain ⟨m, n, hmn, hn1, hgcd_mn, hpar, hb_eq, ha_eq, hc_eq⟩ :=
      primitive_pythag_iff.mp hprim
    exact ⟨Nat.gcd a b, m, n, hdpos, hmn, hn1, hgcd_mn, hpar,
      Or.inr ⟨ha'.trans (congrArg _ ha_eq), hb'.trans (congrArg _ hb_eq)⟩,
      hc'.trans (congrArg _ hc_eq)⟩
  | inr ha_odd =>
    have hb_even : b' % 2 = 0 := by
      cases hpar_b with
      | inl h => exact h
      | inr h => exact absurd ⟨ha_odd, h⟩ hnot_odd
    have hprim : IsPrimitivePythag a' b' c' :=
      ⟨ha'pos, hb'pos, heq', hgcd', ha_odd, hb_even⟩
    obtain ⟨m, n, hmn, hn1, hgcd_mn, hpar, ha_eq, hb_eq, hc_eq⟩ :=
      primitive_pythag_iff.mp hprim
    exact ⟨Nat.gcd a b, m, n, hdpos, hmn, hn1, hgcd_mn, hpar,
      Or.inl ⟨ha'.trans (congrArg _ ha_eq), hb'.trans (congrArg _ hb_eq)⟩,
      hc'.trans (congrArg _ hc_eq)⟩

#print axioms harmonic_not_integer
#print axioms primitive_pythag_iff
#print axioms pythag_classification

end NumberTheory

end Minilib
