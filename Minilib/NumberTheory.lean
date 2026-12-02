/-
# Minilib.NumberTheory

自然數上的初等數論。**本層零公理**，只用 Lean core 的 `Nat` 與本庫的 `Logic`。

- **Euclid 引理**（`euclid_lemma`）：質數整除乘積 ⇒ 整除其中一個因數（借用 core 的 gcd 引理）。
- **`x² = p·y²` 沒有正整數解**（`no_sqrt_prime`，`p` 質數，無窮遞降）：√p 是無理數的算術核心；
  `no_sqrt_two` 是 `p = 2` 的特例。實數版本 `Real.sqrt_prime_irrational` 在 `Sqrt`。
- **費馬小定理**（`fermat_little`）：`p ∣ aᵖ − a`。用吸收恆等式與 Euclid 引理證 `p ∣ C(p, k)`，
  再對 `a` 歸納並用 `Binomial` 的二項式定理（為此給 core 的 `Int` 建了 `CommRing` 實例）。
- **算術基本定理**：每個 `n ≥ 1` 都是質數的乘積（`exists_prime_factorization`），
  且分解在排列意義下唯一（`prime_factorization_unique`，借用 core 的 `List.Perm`）。
- **Bézout 恆等式**（`bezout`）與**中國剩餘定理**（`crt`，兩個互質模數）。
- **Wilson 定理**（`wilson`）：`p ∣ (p − 1)! + 1`。模反元素取 `xᵖ⁻² mod p`（費馬小定理），
  `[2, p − 2]` 的元素與反元素兩兩配對（`prodSel_pairing`，對最大元素歸納）。
- 質數 `Prime`、階乘 `fact`；**每個 `n ≥ 2` 都有質因數**（`exists_prime_dvd`，強歸納）；
  **質數有無限多個**（`exists_prime_gt`，Euclid：`n! + 1` 的質因數大於 `n`）。
  整除 `∣` 與其基本引理沿用 Lean core。
-/

import Minilib.Logic
import Minilib.Binomial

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

/-! ## 費馬小定理 -/

open Binomial

/-- 吸收恆等式：`(k+1)·C(n+1, k+1) = (n+1)·C(n, k)`。 -/
theorem choose_absorb : ∀ (n k : Nat), (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by
    rw [choose_succ_succ, choose_eq_zero_of_lt (by omega : 0 < k + 1),
      choose_eq_zero_of_lt (by omega : 0 < k + 1 + 1)]
    simp
  | n + 1, 0 => by
    have ih := choose_absorb n 0
    rw [choose_succ_succ (n + 1) 0, choose_zero_right]
    rw [choose_zero_right] at ih
    generalize choose (n + 1) (0 + 1) = Z at *
    omega
  | n + 1, k + 1 => by
    have ih1 := choose_absorb n k
    have ih2 := choose_absorb n (k + 1)
    rw [choose_succ_succ (n + 1) (k + 1), choose_succ_succ n k] at *
    generalize choose n k = X at *
    generalize choose n (k + 1) = Y at *
    generalize choose (n + 1) (k + 1 + 1) = W at *
    simp only [Nat.mul_add, Nat.add_mul] at *
    generalize k * X = kX at *
    generalize k * Y = kY at *
    generalize k * W = kW at *
    generalize n * X = nX at *
    generalize n * Y = nY at *
    omega

/-- `p` 質數、`0 < k < p` ⇒ **`p ∣ C(p, k)`**（吸收恆等式＋Euclid 引理）。 -/
theorem prime_dvd_choose {p k : Nat} (hp : Prime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ choose p k := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.left; omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hdvd : m + 1 ∣ (j + 1) * choose (m + 1) (j + 1) := ⟨choose m j, choose_absorb m j⟩
  cases euclid_lemma hp hdvd with
  | inl h1 => exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
  | inr h2 => exact h2

/-- 整數是本庫意義下的交換環（欄位用 Lean core 的 `Int` 引理填入）。 -/
instance intCommRing : CommRing Int where
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  zero_ne_one := by decide
  mul_comm := Int.mul_comm

/-- 本庫的冪就是 core 的 `^`。 -/
theorem npow_int (x : Int) (n : Nat) : npow x n = x ^ n := by
  induction n with
  | zero => rw [npow_zero, Int.pow_zero]; rfl
  | succ n ih => rw [npow_succ, ih, Int.pow_succ]

/-- `nsmul m x = m·x`。 -/
theorem nsmul_int (m : Nat) (x : Int) : nsmul m x = (m : Int) * x := by
  induction m with
  | zero => show (0 : Int) = 0 * x; rw [Int.zero_mul]
  | succ m ih =>
    show nsmul m x + x = ((m + 1 : Nat) : Int) * x
    rw [ih, Int.natCast_add, Int.add_mul]
    show (m : Int) * x + x = (m : Int) * x + 1 * x
    rw [Int.one_mul]

/-- `1ⁿ = 1`。 -/
theorem npow_one_left (n : Nat) : npow (1 : Int) n = 1 := by
  rw [npow_int]; exact Int.one_pow

/-- 每項都被 `d` 整除 ⇒ 有限和被 `d` 整除。 -/
theorem dvd_sumRange {d : Int} {f : Nat → Int} {n : Nat} (h : ∀ k, k < n → d ∣ f k) :
    d ∣ sumRange f n := by
  induction n with
  | zero => exact Int.dvd_zero d
  | succ n ih => exact Int.dvd_add (ih fun k hk => h k (by omega)) (h n (Nat.lt_succ_self n))

/-- `(x + 1)ᵖ = xᵖ + 1 + M`，其中 `p ∣ M`（`p` 質數；二項式定理的中間項）。 -/
theorem add_one_pow_prime {p : Nat} (hp : Prime p) (x : Int) :
    ∃ M, (p : Int) ∣ M ∧ (x + 1) ^ p = x ^ p + 1 + M := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.left; omega⟩
  have hb := binomial x 1 (m + 1)
  rw [sumRange_shift, sumRange_succ] at hb
  refine ⟨sumRange (fun k => term x 1 (m + 1) (k + 1)) m, ?_, ?_⟩
  · apply dvd_sumRange
    intro k hk
    show (↑(m + 1) : Int) ∣ nsmul (choose (m + 1) (k + 1)) (npow x (k + 1) * npow 1 (m + 1 - (k + 1)))
    rw [nsmul_int]
    exact Int.dvd_trans (Int.natCast_dvd_natCast.mpr (prime_dvd_choose hp (by omega) (by omega)))
      (Int.dvd_mul_right _ _)
  · have h0 : term x 1 (m + 1) 0 = 1 := by
      show nsmul (choose (m + 1) 0) (npow x 0 * npow 1 (m + 1 - 0)) = 1
      rw [choose_zero_right, nsmul_one, npow_one_left]; rfl
    have hp' : term x 1 (m + 1) (m + 1) = x ^ (m + 1) := by
      show nsmul (choose (m + 1) (m + 1)) (npow x (m + 1) * npow 1 (m + 1 - (m + 1))) = _
      rw [choose_self, nsmul_one, npow_one_left, npow_int]; exact Int.mul_one _
    rw [← npow_int, hb, h0, hp']
    generalize sumRange (fun k => term x 1 (m + 1) (k + 1)) m = M
    generalize x ^ (m + 1) = P
    show 1 + (M + P) = P + 1 + M
    omega

/-- **費馬小定理**：`p` 質數 ⇒ `p ∣ aᵖ − a`（對每個自然數 `a`）。
    對 `a` 歸納：`(a+1)ᵖ − (a+1) = M + (aᵖ − a)`，`M` 是二項式展開的中間項。 -/
theorem fermat_little {p : Nat} (hp : Prime p) (a : Nat) : (p : Int) ∣ (a : Int) ^ p - a := by
  induction a with
  | zero =>
    have hp0 : p ≠ 0 := by have := hp.left; omega
    show (p : Int) ∣ (0 : Int) ^ p - 0
    rw [Int.zero_pow hp0]; exact Int.dvd_zero _
  | succ a ih =>
    obtain ⟨M, hM, hpow⟩ := add_one_pow_prime hp (a : Int)
    have e : ((a + 1 : Nat) : Int) ^ p - ((a + 1 : Nat) : Int) = M + ((a : Int) ^ p - a) := by
      rw [Int.natCast_add, show ((1 : Nat) : Int) = 1 from rfl, hpow]
      generalize (a : Int) ^ p = P
      omega
    rw [e]
    exact Int.dvd_add hM ih

/-! ## 算術基本定理 -/

/-- 串列的乘積。 -/
def prodL : List Nat → Nat
  | [] => 1
  | a :: l => a * prodL l

/-- 排列不改變乘積。 -/
theorem prodL_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : prodL l₁ = prodL l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => show x * prodL _ = x * prodL _; rw [ih]
  | swap x y l => show y * (x * prodL l) = x * (y * prodL l); rw [Nat.mul_left_comm]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-- **存在性**：每個 `n ≥ 1` 都是一串質數的乘積。 -/
theorem exists_prime_factorization (n : Nat) :
    1 ≤ n → ∃ l : List Nat, (∀ p ∈ l, Prime p) ∧ prodL l = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    cases Nat.lt_or_ge n 2 with
    | inl h1 =>
      have : n = 1 := by omega
      exact ⟨[], fun p hp => absurd hp (List.not_mem_nil), by rw [this]; rfl⟩
    | inr h2 =>
      obtain ⟨p, hp, ⟨m, hm⟩⟩ := exists_prime_dvd n h2
      have hp2 := hp.left
      have hm1 : 1 ≤ m := by
        refine Nat.pos_of_ne_zero fun h0 => ?_
        rw [h0, Nat.mul_zero] at hm; omega
      have hmn : m < n := by
        rw [hm]
        have : 1 * m < p * m := Nat.mul_lt_mul_of_pos_right (by omega) hm1
        omega
      obtain ⟨l, hl, hprod⟩ := ih m hmn hm1
      refine ⟨p :: l, fun q hq => ?_, ?_⟩
      · cases List.mem_cons.mp hq with
        | inl h => rw [h]; exact hp
        | inr h => exact hl q h
      · show p * prodL l = n; rw [hprod, hm]

/-- 質數整除質數串列的乘積 ⇒ 它出現在串列中。 -/
theorem prime_mem_of_dvd_prodL {p : Nat} (hp : Prime p) :
    ∀ {l : List Nat}, (∀ q ∈ l, Prime q) → p ∣ prodL l → p ∈ l
  | [], _, h => by
    have h1 : p ∣ 1 := h
    have := Nat.le_of_dvd (by decide) h1
    have := hp.left
    omega
  | q :: l, hl, h => by
    cases euclid_lemma hp h with
    | inl hq =>
      cases (hl q (List.mem_cons_self ..)).right p hq with
      | inl h1 => exact absurd h1 (by have := hp.left; omega)
      | inr h2 => rw [h2]; exact List.mem_cons_self ..
    | inr hrest =>
      exact List.mem_cons_of_mem q (prime_mem_of_dvd_prodL hp (fun r hr => hl r (List.mem_cons_of_mem q hr)) hrest)

/-- **唯一性**：兩串質數乘積相同 ⇒ 只差排列順序。 -/
theorem prime_factorization_unique :
    ∀ {l₁ l₂ : List Nat}, (∀ p ∈ l₁, Prime p) → (∀ p ∈ l₂, Prime p) →
      prodL l₁ = prodL l₂ → l₁.Perm l₂
  | [], l₂, _, h₂, h => by
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons q l =>
      have hq := (h₂ q (List.mem_cons_self ..)).left
      have hpos : 0 < prodL l := by
        refine Nat.pos_of_ne_zero fun h0 => ?_
        have : prodL (q :: l) = 0 := by show q * prodL l = 0; rw [h0, Nat.mul_zero]
        rw [← h] at this; exact absurd this (by decide)
      have : q * prodL l = 1 := h.symm
      have h2 : 2 * 1 ≤ q * prodL l := Nat.mul_le_mul hq hpos
      omega
  | p :: l₁, l₂, h₁, h₂, h => by
    have hp := h₁ p (List.mem_cons_self ..)
    have hmem : p ∈ l₂ := prime_mem_of_dvd_prodL hp h₂ ⟨prodL l₁, by rw [← h]; rfl⟩
    have hperm := List.perm_cons_erase hmem
    have hprod : p * prodL l₁ = p * prodL (l₂.erase p) := by
      show prodL (p :: l₁) = prodL (p :: l₂.erase p)
      rw [h, prodL_perm hperm]
    have hcancel := Nat.eq_of_mul_eq_mul_left (by have := hp.left; omega) hprod
    have herase : ∀ q ∈ l₂.erase p, Prime q := fun q hq => h₂ q (List.mem_of_mem_erase hq)
    have ih := prime_factorization_unique (fun q hq => h₁ q (List.mem_cons_of_mem p hq)) herase hcancel
    exact List.Perm.trans (List.Perm.cons p ih) hperm.symm

/-! ## Bézout 恆等式與中國剩餘定理 -/

/-- **Bézout 恆等式**：存在整數 `x, y` 使 `x·a + y·b = gcd(a, b)`（輾轉相除法，對 `a` 強歸納）。 -/
theorem bezout (a : Nat) : ∀ b : Nat, ∃ x y : Int, x * a + y * b = (Nat.gcd a b : Int) := by
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro b
    cases Nat.eq_zero_or_pos a with
    | inl h0 =>
      subst h0
      exact ⟨0, 1, by rw [Nat.gcd_zero_left]; omega⟩
    | inr hpos =>
      obtain ⟨x', y', h'⟩ := ih (b % a) (Nat.mod_lt b hpos) a
      rw [← Nat.gcd_rec] at h'
      -- `b % a = b − a·(b / a)`
      have hmod : ((b % a : Nat) : Int) = (b : Int) - (a : Int) * ((b / a : Nat) : Int) := by
        have h := Nat.mod_add_div b a
        have hc : ((b % a : Nat) : Int) + (a : Int) * ((b / a : Nat) : Int) = (b : Int) := by
          exact_mod_cast h
        omega
      refine ⟨y' - x' * ((b / a : Nat) : Int), x', ?_⟩
      rw [← h', hmod]
      generalize ((b / a : Nat) : Int) = q
      generalize (a : Int) = A
      generalize (b : Int) = B
      ring_ac

/-- **中國剩餘定理**（兩個模數）：`gcd(m, n) = 1` ⇒ 對任意整數 `a, b`，
    存在 `x` 使 `m ∣ x − a` 且 `n ∣ x − b`。取 `x = a·v·n + b·u·m`（`u·m + v·n = 1`）。 -/
theorem crt {m n : Nat} (h : Nat.gcd m n = 1) (a b : Int) :
    ∃ x : Int, (m : Int) ∣ x - a ∧ (n : Int) ∣ x - b := by
  obtain ⟨u, v, huv⟩ := bezout m n
  rw [h] at huv
  generalize (m : Int) = M at huv ⊢
  generalize (n : Int) = N at huv ⊢
  refine ⟨a * v * N + b * u * M, ⟨b * u - a * u, ?_⟩, ⟨a * v - b * v, ?_⟩⟩
  · -- `x − a = a(vN − 1) + buM = M(bu − au)`
    have e : a * v * N + b * u * M - a = a * (v * N - 1) + b * u * M := by ring_ac
    rw [e, show v * N - 1 = -(u * M) by omega]
    ring_ac
  · have e : a * v * N + b * u * M - b = a * v * N + b * (u * M - 1) := by ring_ac
    rw [e, show u * M - 1 = -(v * N) by omega]
    ring_ac

/-! ## Wilson 定理 -/

/-- 費馬小定理（模形式）：`p ∤ x` ⇒ `xᵖ⁻¹ ≡ 1 (mod p)`。 -/
theorem fermat_mod {p : Nat} (hp : Prime p) {x : Nat} (hx : ¬ p ∣ x) : x ^ (p - 1) % p = 1 := by
  have hp2 := hp.left
  have hx0 : 1 ≤ x := by
    cases x with
    | zero => exact absurd (Nat.dvd_zero p) hx
    | succ x => omega
  have hpow : x ^ p = x * x ^ (p - 1) := by
    rw [show p = (p - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]; rfl
  have hge : 1 ≤ x ^ (p - 1) := Nat.pow_pos hx0
  have h1 := fermat_little hp x
  have hle : x ≤ x ^ p := by
    rw [hpow]; exact Nat.le_mul_of_pos_right x hge
  rw [← Int.natCast_pow, ← Int.ofNat_sub hle] at h1
  have h2 : p ∣ x * (x ^ (p - 1) - 1) := by
    rw [Nat.mul_sub_one, ← hpow]; exact Int.natCast_dvd_natCast.mp h1
  cases euclid_lemma hp h2 with
  | inl h => exact absurd h hx
  | inr h =>
    obtain ⟨k, hk⟩ := h
    have : x ^ (p - 1) = p * k + 1 := by omega
    rw [this, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)

/-- 由布林謂詞選出的乘積：`∏_{k < n, s k} k`。 -/
def prodSel (s : Nat → Bool) : Nat → Nat
  | 0 => 1
  | n + 1 => (if s n then n else 1) * prodSel s n

/-- 兩個謂詞在 `[0, n)` 上一致 ⇒ 乘積相同。 -/
theorem prodSel_congr {s t : Nat → Bool} {n : Nat} (h : ∀ k, k < n → s k = t k) :
    prodSel s n = prodSel t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (if s n then n else 1) * prodSel s n = (if t n then n else 1) * prodSel t n
    rw [h n (Nat.lt_succ_self n), ih (fun k hk => h k (by omega))]

/-- 從謂詞拿掉 `a`。 -/
def eraseSel (s : Nat → Bool) (a : Nat) : Nat → Bool := fun x => s x && x != a

/-- `a` 被選中且 `a < n` ⇒ 乘積可以把 `a` 提出來。 -/
theorem prodSel_erase {s : Nat → Bool} {a : Nat} (ha : s a = true) :
    ∀ {n : Nat}, a < n → prodSel s n = a * prodSel (eraseSel s a) n
  | 0, h => absurd h (Nat.not_lt_zero a)
  | n + 1, h => by
    show (if s n then n else 1) * prodSel s n
      = a * ((if eraseSel s a n then n else 1) * prodSel (eraseSel s a) n)
    cases Nat.lt_or_ge a n with
    | inl hlt =>
      rw [prodSel_erase ha hlt]
      have e : eraseSel s a n = s n := by
        have hne : (n != a) = true := bne_iff_ne.mpr (by omega)
        show (s n && n != a) = s n
        rw [hne, Bool.and_true]
      rw [e, Nat.mul_left_comm]
    | inr hge =>
      have han : a = n := by omega
      subst han
      have e : eraseSel s a a = false := by simp [eraseSel]
      have hz : prodSel (eraseSel s a) a = prodSel s a :=
        prodSel_congr fun k hk => by simp [eraseSel, show k ≠ a by omega]
      rw [ha, e, hz]; simp

/-- **兩兩配對**：`s ⊆ [0, N)` 在「模 `p` 反元素」`inv` 下封閉、沒有不動點 ⇒ `∏ s ≡ 1 (mod p)`。
    對 `N` 歸納：若最大可能元素 `N − 1` 被選中，就連同它的反元素一起拿掉。 -/
theorem prodSel_pairing {p : Nat} (hp : 2 ≤ p) (inv : Nat → Nat) :
    ∀ (N : Nat) (s : Nat → Bool), (∀ x, s x = true → x < N) →
    (∀ x, s x = true → s (inv x) = true ∧ inv x ≠ x ∧ inv (inv x) = x ∧ x * inv x % p = 1) →
    prodSel s N % p = 1
  | 0, _, _, _ => show 1 % p = 1 from Nat.mod_eq_of_lt (by omega)
  | N + 1, s, hN, hinv => by
    cases hsN : s N with
    | false =>
      have hlt : ∀ x, s x = true → x < N := fun x hx => by
        have := hN x hx
        rcases Nat.lt_or_ge x N with h | h
        · exact h
        · have : x = N := by omega
          subst this; rw [hsN] at hx; exact absurd hx (by decide)
      show (if s N then N else 1) * prodSel s N % p = 1
      rw [hsN]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
      exact prodSel_pairing hp inv N s hlt hinv
    | true =>
      obtain ⟨hb, hbN, hbb, hNb⟩ := hinv N hsN
      have hbN' : inv N < N := by have := hN _ hb; omega
      let s' := eraseSel (eraseSel s N) (inv N)
      have hs'N : ∀ x, s' x = true → x < N := fun x hx => by
        simp only [s', eraseSel, Bool.and_eq_true, bne_iff_ne, ne_eq] at hx
        have := hN x hx.1.1; omega
      have hs'inv : ∀ x, s' x = true →
          s' (inv x) = true ∧ inv x ≠ x ∧ inv (inv x) = x ∧ x * inv x % p = 1 := by
        intro x hx
        simp only [s', eraseSel, Bool.and_eq_true, bne_iff_ne, ne_eq] at hx
        obtain ⟨⟨hsx, hxN⟩, hxb⟩ := hx
        obtain ⟨h1, h2, h3, h4⟩ := hinv x hsx
        refine ⟨?_, h2, h3, h4⟩
        simp only [s', eraseSel, Bool.and_eq_true, bne_iff_ne, ne_eq]
        refine ⟨⟨h1, fun h => hxb ?_⟩, fun h => hxN ?_⟩
        · rw [← h3, h]
        · rw [← h3, h, hbb]
      have hrec := prodSel_pairing hp inv N s' hs'N hs'inv
      have e1 : prodSel s (N + 1) = N * (inv N * prodSel s' (N + 1)) := by
        rw [prodSel_erase hsN (Nat.lt_succ_self N),
          prodSel_erase (s := eraseSel s N) (a := inv N)
            (by simp only [eraseSel, Bool.and_eq_true, bne_iff_ne, ne_eq]; exact ⟨hb, hbN⟩)
            (by omega)]
      have e2 : prodSel s' (N + 1) = prodSel s' N := by
        show (if s' N then N else 1) * prodSel s' N = prodSel s' N
        have : s' N = false := by simp [s', eraseSel]
        rw [this]; simp
      rw [e1, e2, ← Nat.mul_assoc, Nat.mul_mod, hNb, hrec]
      exact Nat.mod_eq_of_lt (by omega)


/-- 模 `p` 反元素（由費馬小定理）：`x⁻¹ = xᵖ⁻² mod p`。 -/
def invMod (p x : Nat) : Nat := x ^ (p - 2) % p

/-- `1 ≤ x < p` ⇒ `x · x⁻¹ ≡ 1 (mod p)`。 -/
theorem mul_invMod {p : Nat} (hp : Prime p) {x : Nat} (hx1 : 1 ≤ x) (hxp : x < p) :
    x * invMod p x % p = 1 := by
  have hp2 := hp.left
  have hnd : ¬ p ∣ x := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  unfold invMod
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
    show x * x ^ (p - 2) = x ^ (p - 1) by
      rw [show p - 1 = (p - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]]
  exact fermat_mod hp hnd

/-- `2 ≤ x ≤ p − 2` ⇒ 反元素也在 `[2, p − 2]`、不等於自己、且反元素的反元素是自己。 -/
theorem invMod_spec {p : Nat} (hp : Prime p) {x : Nat} (hx2 : 2 ≤ x) (hxp : x ≤ p - 2) :
    (2 ≤ invMod p x ∧ invMod p x ≤ p - 2) ∧ invMod p x ≠ x ∧ invMod p (invMod p x) = x := by
  have hp2 := hp.left
  have hxy := mul_invMod hp (show 1 ≤ x by omega) (show x < p by omega)
  generalize hy : invMod p x = y at hxy
  have hyp : y < p := by rw [← hy]; exact Nat.mod_lt _ (by omega)
  have hy0 : y ≠ 0 := fun h => by rw [h, Nat.mul_zero, Nat.zero_mod] at hxy; omega
  have hy1 : y ≠ 1 := fun h => by
    rw [h, Nat.mul_one, Nat.mod_eq_of_lt (by omega)] at hxy; omega
  have hyp1 : y ≠ p - 1 := fun h => by
    -- `x(p − 1) + x = xp ≡ 0`，但左邊 `≡ 1 + x`
    have e : x * y + x = x * p := by
      rw [h, Nat.mul_sub_one]; have := Nat.le_mul_of_pos_right x (show 0 < p by omega); omega
    have h1 : (x * y + x) % p = 1 + x := by
      rw [Nat.add_mod, hxy, Nat.mod_eq_of_lt (show x < p by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e, Nat.mul_mod_left] at h1; omega
  have hyx : y ≠ x := fun h => by
    -- `x² ≡ 1` ⇒ `p ∣ (x − 1)(x + 1)`
    rw [h] at hxy
    have e : (x - 1) * (x + 1) + 1 = x * x := by
      obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
    have hd : p ∣ (x - 1) * (x + 1) := by
      have := Nat.div_add_mod (x * x) p
      rw [hxy] at this
      exact ⟨x * x / p, by omega⟩
    cases euclid_lemma hp hd with
    | inl h1 => have := Nat.le_of_dvd (by omega) h1; omega
    | inr h1 => have := Nat.le_of_dvd (by omega) h1; omega
  refine ⟨⟨by omega, by omega⟩, hyx, ?_⟩
  have hyz := mul_invMod hp (show 1 ≤ y by omega) hyp
  have hzp : invMod p y < p := Nat.mod_lt _ (by omega)
  generalize invMod p y = z at hyz hzp
  -- `xyz` 模 `p` 兩種算法：`(xy)z ≡ z`、`x(yz) ≡ x`
  have h1 : x * y * z % p = z := by
    rw [Nat.mul_mod, hxy, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hzp]
  have h2 : x * y * z % p = x := by
    rw [Nat.mul_assoc, Nat.mul_mod, hyz, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  rw [← h1, h2]

/-- `n! = ∏_{1 ≤ k ≤ n} k`。 -/
theorem fact_eq_prodSel (n : Nat) : fact n = prodSel (fun k => decide (1 ≤ k)) (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (n + 1) * fact n = (if decide (1 ≤ n + 1) then n + 1 else 1) * prodSel _ (n + 1)
    rw [ih]; simp

/-- **Wilson 定理**：`p` 質數 ⇒ `p ∣ (p − 1)! + 1`，即 `(p − 1)! ≡ −1 (mod p)`。
    `(p − 1)! = 1 · (p − 1) · ∏_{2 ≤ x ≤ p−2} x`，後者的元素與其模反元素兩兩配對，乘積 `≡ 1`。 -/
theorem wilson {p : Nat} (hp : Prime p) : (fact (p - 1) + 1) % p = 0 := by
  have hp2 := hp.left
  rcases Nat.lt_or_ge p 3 with h3 | h3
  · have : p = 2 := by omega
    subst this; rfl
  let full : Nat → Bool := fun k => decide (1 ≤ k)
  let s : Nat → Bool := fun k => decide (2 ≤ k ∧ k ≤ p - 2)
  have hX : prodSel s p % p = 1 := by
    refine prodSel_pairing hp2 (invMod p) p s (fun x hx => ?_) (fun x hx => ?_)
    · simp only [s, decide_eq_true_eq] at hx; omega
    · simp only [s, decide_eq_true_eq] at hx
      obtain ⟨hr, hne, hinv⟩ := invMod_spec hp hx.1 hx.2
      refine ⟨?_, hne, hinv, mul_invMod hp (by omega) (by omega)⟩
      simp only [s, decide_eq_true_eq]; exact hr
  have e1 : fact (p - 1) = (p - 1) * (1 * prodSel s p) := by
    rw [fact_eq_prodSel, show p - 1 + 1 = p by omega,
      prodSel_erase (s := full) (a := p - 1) (by simp only [full, decide_eq_true_eq]; omega)
        (by omega),
      prodSel_erase (s := eraseSel full (p - 1)) (a := 1)
        (by simp only [eraseSel, full, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
            omega) (by omega)]
    congr 2
    apply prodSel_congr
    intro k _
    simp only [eraseSel, full, s]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    omega
  rw [e1, Nat.one_mul]
  have := Nat.div_add_mod (prodSel s p) p
  rw [hX] at this
  generalize prodSel s p / p = q at this
  rw [← this, Nat.mul_add, Nat.mul_one, Nat.add_assoc, show p - 1 + 1 = p by omega,
    Nat.mul_left_comm, show p * ((p - 1) * q) + p = p * ((p - 1) * q + 1) by
      rw [Nat.mul_add, Nat.mul_one]]
  exact Nat.mul_mod_right _ _

end NumberTheory

end Minilib
