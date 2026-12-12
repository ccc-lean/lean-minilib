/-
# Minilib.BertrandPrep

**Bertrand 假設的準備**（Erdős 證明）：質數乘積界與 `p` 進賦值。
**零新增公理**（僅白名單 `em`、`Classical.choice` 與標準公理），
依賴 `NumberTheory`、`BinomUnimodal`（`4ⁿ ≤ (2n+1)·C(2n,n)`）。

- `primeB p`：質數的可計算判定（`primeB_iff` 與 `Prime` 等價），
  使「`≤ n` 的質數乘積」可以寫成有限乘積 `primorial n`。
- **`primorial_lt_four_pow`**：`∏_{p ≤ n} p < 4ⁿ`（對 `n` 強歸納：
  偶數步平凡；奇數 `2t+1` 時 `(t+1, 2t+1]` 的質數乘積整除
  `C(2t+1, t) ≤ 4ᵗ`）。
- `vp p k`：`p` 在 `k` 中的指數（最大的 `a` 使 `pᵃ ∣ k`），
  `vp_mul`（質數時可加）、**Legendre 公式**
  `vp_fact`：`vp p (m!) = Σ_{i≥1} ⌊m / pⁱ⌋`。
- 中央二項式係數的賦值界：`p ^ vp p C(2n,n) ≤ 2n`、
  `p² > 2n ⇒ vp ≤ 1`、`2n/3 < p ≤ n ⇒ vp = 0`。
-/

import Minilib.NumberTheory
import Minilib.BinomUnimodal

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

open Binomial

/-! ## 質數的可計算判定 -/

/-- 質數的可計算判定：檢查 `[0, p)` 中每個因數只能是 `1` 或 `p`。 -/
def primeB (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun m => decide (m ∣ p → m = 1 ∨ m = p))

/-- **`primeB` 與 `Prime` 等價**。 -/
theorem primeB_iff {p : Nat} : primeB p = true ↔ Prime p := by
  constructor
  · intro h
    simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    refine ⟨h.left, fun m hm => ?_⟩
    cases Nat.lt_or_ge m p with
    | inl hlt =>
      exact h.right m (List.mem_range.mpr hlt) hm
    | inr hge =>
      have hle : m ≤ p := Nat.le_of_dvd (by omega) hm
      exact Or.inr (by omega)
  · intro h
    simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨h.left, fun m _ => h.right m⟩

/-- 質數判定為真 ⇒ 質數。 -/
theorem prime_of_primeB {p : Nat} (h : primeB p = true) : Prime p := primeB_iff.mp h

/-- 質數 ⇒ 質數判定為真。 -/
theorem primeB_of_prime {p : Nat} (h : Prime p) : primeB p = true := primeB_iff.mpr h

/-- 偶數 `≥ 4` 不是質數。 -/
theorem primeB_even_ge_four {k : Nat} (hk : 4 ≤ k) (he : 2 ∣ k) : primeB k = false := by
  cases hb : primeB k with
  | false => rfl
  | true =>
    exfalso
    cases (prime_of_primeB hb).right 2 he with
    | inl h => omega
    | inr h => omega

/-! ## 有限乘積 `genProd` -/

/-- 有限乘積 `f 0 · f 1 · ⋯ · f (n-1)`。 -/
def genProd (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => f n * genProd f n

theorem genProd_congr {f g : Nat → Nat} {n : Nat} (h : ∀ k, k < n → f k = g k) :
    genProd f n = genProd g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show f n * genProd f n = g n * genProd g n
    rw [h n (Nat.lt_succ_self n), ih (fun k hk => h k (by omega))]

theorem genProd_pos {f : Nat → Nat} (hf : ∀ k, 0 < f k) : ∀ n, 0 < genProd f n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (hf n) (genProd_pos hf n)

theorem genProd_le {f g : Nat → Nat} (h : ∀ k, f k ≤ g k) : ∀ n, genProd f n ≤ genProd g n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul (h n) (genProd_le h n)

/-- 乘積在 `a` 處拆開：`∏_{k<a+b} = ∏_{k<a} · ∏_{k<b} f (a+k)`。 -/
theorem genProd_split (f : Nat → Nat) (a : Nat) : ∀ b,
    genProd f (a + b) = genProd f a * genProd (fun k => f (a + k)) b
  | 0 => by simp [genProd]
  | b + 1 => by
    show genProd f (a + b + 1) = genProd f a * (f (a + b) * genProd (fun k => f (a + k)) b)
    show f (a + b) * genProd f (a + b) = _
    rw [genProd_split f a b]; grind

/-- 因子皆 `≥ 1` 時，乘積隨範圍擴大而單調。 -/
theorem genProd_le_of_le {f : Nat → Nat} (hf : ∀ k, 1 ≤ f k) {a b : Nat} (h : a ≤ b) :
    genProd f a ≤ genProd f b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
  rw [genProd_split]
  have hpos : 0 < genProd (fun k => f (a + k)) c :=
    genProd_pos (fun k => hf (a + k)) c
  have h1 : 1 ≤ genProd (fun k => f (a + k)) c := hpos
  calc genProd f a = genProd f a * 1 := (Nat.mul_one _).symm
    _ ≤ genProd f a * genProd (fun k => f (a + k)) c :=
        Nat.mul_le_mul_left _ h1

theorem genProd_eq_one {f : Nat → Nat} {n : Nat} (h : ∀ k, k < n → f k = 1) :
    genProd f n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show f n * genProd f n = 1
    rw [h n (Nat.lt_succ_self n), ih (fun k hk => h k (by omega))]

/-! ## 質數乘積 `primorial` -/

/-- 質數因子：`k` 是質數時取 `k`，否則取 `1`。 -/
def primeFactor (k : Nat) : Nat := if primeB k then k else 1

theorem primeFactor_pos (k : Nat) : 0 < primeFactor k := by
  unfold primeFactor
  by_cases hb : primeB k = true
  · simp only [hb, ↓reduceIte]; have := (prime_of_primeB hb).left; omega
  · simp [hb]

theorem primeFactor_of_prime {k : Nat} (h : Prime k) : primeFactor k = k := by
  unfold primeFactor; simp only [primeB_of_prime h, ↓reduceIte]

/-- **`primorial n = ∏_{p ≤ n} p`**。 -/
def primorial (n : Nat) : Nat := genProd primeFactor (n + 1)

theorem primorial_pos (n : Nat) : 0 < primorial n :=
  genProd_pos primeFactor_pos (n + 1)

theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

/-- 質數整除階乘 ⇒ 質數不超過階乘的參數。 -/
theorem prime_le_of_dvd_fact {p m : Nat} (hp : Prime p) (h : p ∣ fact m) : p ≤ m := by
  induction m with
  | zero =>
    have : p ∣ 1 := h
    have := Nat.le_of_dvd Nat.one_pos this
    have := hp.left; omega
  | succ m ih =>
    show p ≤ m + 1
    have h' : p ∣ (m + 1) * fact m := h
    cases euclid_lemma hp h' with
    | inl h1 => exact Nat.le_of_dvd (Nat.succ_pos m) h1
    | inr h2 => have := ih h2; omega

/-- 階乘與二項式係數：`C(m,k) · k! · (m-k)! = m!`。 -/
theorem choose_mul_fact : ∀ m k, k ≤ m → choose m k * fact k * fact (m - k) = fact m
  | m, 0, _ => by rw [choose_zero_right, Nat.sub_zero]; simp [fact]
  | 0, k + 1, h => absurd h (by omega)
  | m + 1, k + 1, h => by
    by_cases hkm : k = m
    · subst hkm
      rw [choose_self, show k + 1 - (k + 1) = 0 by omega]
      simp [fact]
    · have hk : k ≤ m := by omega
      have e1 := choose_mul_fact m k hk
      have e2 := choose_mul_fact m (k + 1) (by omega)
      rw [choose_succ_succ]
      have hsub : m + 1 - (k + 1) = m - k := by omega
      rw [hsub, fact_succ k, fact_succ m]
      have key : (choose m k + choose m (k + 1)) * ((k + 1) * fact k) * fact (m - k)
          = (k + 1) * (choose m k * fact k * fact (m - k))
            + (choose m (k + 1) * fact (k + 1) * fact (m - (k + 1))) * (m - k) := by
        have hsub2 : m - k = (m - (k + 1)) + 1 := by omega
        rw [hsub2, fact_succ (m - (k + 1)), fact_succ k]
        grind
      rw [key, e1, e2]
      have hsum : (k + 1) + (m - k) = m + 1 := by omega
      calc (k + 1) * fact m + fact m * (m - k)
          = ((k + 1) + (m - k)) * fact m := by grind
        _ = (m + 1) * fact m := by rw [hsum]

/-- `k ≤ m` 時 `C(m,k) > 0`。 -/
theorem choose_pos {m k : Nat} (h : k ≤ m) : 0 < choose m k := by
  have e := choose_mul_fact m k h
  have hfact := fact_pos m
  cases Nat.eq_zero_or_pos (choose m k) with
  | inl h0 => rw [h0] at e; simp at e; omega
  | inr hpos => exact hpos

/-! ## `primorial n < 4ⁿ` -/

/-- 區間 `(t+1, 2t+1]` 的質數整除 `C(2t+1, t)`。 -/
theorem prime_dvd_choose_odd {p t : Nat} (hp : Prime p) (h1 : t + 1 < p)
    (h2 : p ≤ 2 * t + 1) : p ∣ choose (2 * t + 1) t := by
  have e := choose_mul_fact (2 * t + 1) t (by omega)
  rw [show 2 * t + 1 - t = t + 1 by omega] at e
  have hdvd : p ∣ fact (2 * t + 1) := dvd_fact (by have := hp.left; omega) h2
  rw [← e] at hdvd
  have hdvd' : p ∣ choose (2 * t + 1) t * (fact t * fact (t + 1)) := by
    have he : choose (2 * t + 1) t * fact t * fact (t + 1)
        = choose (2 * t + 1) t * (fact t * fact (t + 1)) := by grind
    rw [he] at hdvd; exact hdvd
  cases euclid_lemma hp hdvd' with
  | inl h => exact h
  | inr h =>
    cases euclid_lemma hp h with
    | inl h1' => have := prime_le_of_dvd_fact hp h1'; omega
    | inr h2' => have := prime_le_of_dvd_fact hp h2'; omega

/-- 質數整除有限乘積 ⇒ 整除某個因子。 -/
theorem prime_dvd_genProd {p : Nat} (hp : Prime p) (f : Nat → Nat) :
    ∀ {n : Nat}, p ∣ genProd f n → ∃ k, k < n ∧ p ∣ f k
  | 0, h => by
    have := Nat.le_of_dvd Nat.one_pos h
    have := hp.left; omega
  | n + 1, h => by
    have h' : p ∣ f n * genProd f n := h
    cases euclid_lemma hp h' with
    | inl h1 => exact ⟨n, Nat.lt_succ_self n, h1⟩
    | inr h2 =>
      obtain ⟨k, hk, hpk⟩ := prime_dvd_genProd hp f h2
      exact ⟨k, by omega, hpk⟩

/-- 區間 `(a, N)` 內相異質數的乘積整除 `M`（若每個這種質數都整除 `M`）。 -/
theorem genProd_interval_prime_dvd (a M : Nat) :
    ∀ N, (∀ p, Prime p → a < p → p < N → p ∣ M) →
      genProd (fun k => if primeB k = true ∧ a < k then k else 1) N ∣ M
  | 0, _ => Nat.one_dvd M
  | N + 1, hM => by
    have ih := genProd_interval_prime_dvd a M N
      (fun p hp h1 h2 => hM p hp h1 (by omega))
    show (if primeB N = true ∧ a < N then N else 1)
        * genProd (fun k => if primeB k = true ∧ a < k then k else 1) N ∣ M
    by_cases hb : primeB N = true ∧ a < N
    · have hpN : Prime N := prime_of_primeB hb.left
      simp only [hb]
      have hcop : Nat.Coprime N
          (genProd (fun k => if primeB k = true ∧ a < k then k else 1) N) := by
        cases hpN.right (Nat.gcd N _) (Nat.gcd_dvd_left N _) with
        | inl h1 => exact h1
        | inr hN =>
          exfalso
          have hdvd : N ∣ genProd (fun k => if primeB k = true ∧ a < k then k else 1) N := by
            obtain ⟨c, hc⟩ := Nat.gcd_dvd_right N
              (genProd (fun k => if primeB k = true ∧ a < k then k else 1) N)
            exact ⟨c, by rw [hc, hN]⟩
          obtain ⟨k, hk, hpk⟩ := prime_dvd_genProd hpN _ hdvd
          by_cases hbk : primeB k = true ∧ a < k
          · simp only [hbk] at hpk
            have hkpos : 0 < k := by
              have := (prime_of_primeB hbk.left).left; omega
            have := Nat.le_of_dvd hkpos hpk; omega
          · simp [hbk] at hpk
            have := hpN.left; omega
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop
        (hM N hpN hb.right (Nat.lt_succ_self N)) ih
    · simp [hb]
      exact ih

/-- 兩個相異項之和不超過總和。 -/
theorem sumN_pair_le (f : Nat → Nat) {a b m : Nat} (hab : a < b) (hbm : b < m) :
    f a + f b ≤ sumN f m := by
  induction m with
  | zero => omega
  | succ m ih =>
    show f a + f b ≤ sumN f m + f m
    cases Nat.lt_or_ge b m with
    | inl hlt => have := ih hlt; omega
    | inr hge =>
      have hb : b = m := by omega
      subst hb
      have := le_sumN f (show a < b by omega)
      omega

/-- **`C(2t+1, t) ≤ 4ᵗ`**（與對稱項一起不超過 `2²ᵗ⁺¹`）。 -/
theorem choose_odd_le (t : Nat) : choose (2 * t + 1) t ≤ 4 ^ t := by
  have hpair := sumN_pair_le (choose (2 * t + 1)) (show t < t + 1 by omega)
    (show t + 1 < 2 * t + 1 + 1 by omega)
  rw [sum_choose_nat] at hpair
  have hsymm : choose (2 * t + 1) (t + 1) = choose (2 * t + 1) t := by
    rw [choose_symm (show t + 1 ≤ 2 * t + 1 by omega),
      show 2 * t + 1 - (t + 1) = t by omega]
  rw [hsymm] at hpair
  have hpow : 2 ^ (2 * t + 1) = 2 * 4 ^ t := by
    rw [Nat.pow_add, Nat.pow_mul, show (2 : Nat) ^ 2 = 4 from rfl]
    grind
  rw [hpow] at hpair
  omega

/-- **`∏_{p ≤ n} p < 4ⁿ`**（`n ≥ 1`，Erdős）。 -/
theorem primorial_lt_four_pow : ∀ n, 1 ≤ n → primorial n < 4 ^ n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    cases Nat.lt_or_ge n 3 with
    | inl hlt =>
      have : n = 1 ∨ n = 2 := by omega
      cases this with
      | inl h => rw [h]; decide
      | inr h => rw [h]; decide
    | inr hge =>
      by_cases heven : 2 ∣ n
      · have hn4 : 4 ≤ n := by omega
        have heq : primorial n = primorial (n - 1) := by
          unfold primorial
          show genProd primeFactor (n + 1) = genProd primeFactor (n - 1 + 1)
          rw [show n - 1 + 1 = n by omega]
          show primeFactor n * genProd primeFactor n = genProd primeFactor n
          unfold primeFactor
          rw [primeB_even_ge_four hn4 heven]
          simp
        rw [heq]
        have h1 := ih (n - 1) (by omega) (by omega)
        have h2 : 4 ^ (n - 1) < 4 ^ n :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      · obtain ⟨t, ht⟩ : ∃ t, n = 2 * t + 1 := ⟨n / 2, by omega⟩
        subst ht
        have ht1 : 1 ≤ t := by omega
        have hsplit : primorial (2 * t + 1)
            = primorial (t + 1)
              * genProd (fun k => primeFactor (t + 2 + k)) t := by
          unfold primorial
          rw [show 2 * t + 1 + 1 = (t + 2) + t by omega, genProd_split]
        have hinterval : genProd (fun k => primeFactor (t + 2 + k)) t
            = genProd (fun k => if primeB k = true ∧ t + 1 < k then k else 1)
                (2 * t + 2) := by
          rw [show 2 * t + 2 = (t + 2) + t by omega, genProd_split,
            genProd_eq_one (f := fun k => if primeB k = true ∧ t + 1 < k then k else 1)
              (n := t + 2) (fun k hk => by
                have : ¬ t + 1 < k := by omega
                simp [this]), Nat.one_mul]
          exact genProd_congr (fun k _ => by
            have hlt : t + 1 < t + 2 + k := by omega
            unfold primeFactor
            by_cases hb : primeB (t + 2 + k) = true <;> simp [hb, hlt])
        have hdvd : genProd (fun k => primeFactor (t + 2 + k)) t
            ∣ choose (2 * t + 1) t := by
          rw [hinterval]
          exact genProd_interval_prime_dvd (t + 1) (choose (2 * t + 1) t) (2 * t + 2)
            (fun p hp h1 h2 => prime_dvd_choose_odd hp h1 (by omega))
        have hle : genProd (fun k => primeFactor (t + 2 + k)) t ≤ 4 ^ t :=
          Nat.le_trans (Nat.le_of_dvd (choose_pos (by omega)) hdvd) (choose_odd_le t)
        have hprim : primorial (t + 1) < 4 ^ (t + 1) :=
          ih (t + 1) (by omega) (by omega)
        rw [hsplit]
        have hprod := Nat.mul_lt_mul_of_lt_of_le hprim hle
          (Nat.pow_pos (by omega))
        have hpow : 4 ^ (t + 1) * 4 ^ t = 4 ^ (2 * t + 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        omega

/-! ## `p` 進賦值 `vp` -/

/-- 最大指數存在：`pᵃ ∣ k` 且 `pᵃ⁺¹ ∤ k`。 -/
theorem exists_vp_spec (p : Nat) : ∀ k, 0 < k → 2 ≤ p →
    ∃ a, p ^ a ∣ k ∧ ¬ p ^ (a + 1) ∣ k := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk hp
    by_cases hdvd : p ∣ k
    · obtain ⟨k', hk'⟩ := hdvd
      have hk'pos : 0 < k' := by
        cases Nat.eq_zero_or_pos k' with
        | inl h0 => rw [h0, Nat.mul_zero] at hk'; omega
        | inr h => exact h
      have hk'lt : k' < k := by
        rw [hk']
        have : 1 * k' < p * k' := Nat.mul_lt_mul_of_pos_right (by omega) hk'pos
        omega
      obtain ⟨a, ha1, ha2⟩ := ih k' hk'lt hk'pos hp
      refine ⟨a + 1, ?_, ?_⟩
      · obtain ⟨c, hc⟩ := ha1
        exact ⟨c, by rw [hk', hc, Nat.pow_succ]; ac_rfl⟩
      · intro hcon
        apply ha2
        obtain ⟨c, hc⟩ := hcon
        refine ⟨c, ?_⟩
        have he : p * k' = p * (p ^ (a + 1) * c) := by
          rw [← hk', hc, Nat.pow_succ]; ac_rfl
        exact Nat.mul_left_cancel (by omega) he
    · exact ⟨0, Nat.one_dvd k, by simpa using hdvd⟩

/-- **`vp p k`**：`p` 在 `k` 中的指數（`k = 0` 或 `p < 2` 時為 `0`）。 -/
noncomputable def vp (p k : Nat) : Nat :=
  if h : 2 ≤ p ∧ 0 < k then Classical.choose (exists_vp_spec p k h.right h.left) else 0

/-- `vp` 的規格：`p ^ vp p k ∣ k` 且 `p ^ (vp p k + 1) ∤ k`。 -/
theorem vp_spec {p k : Nat} (hp : 2 ≤ p) (hk : 0 < k) :
    p ^ vp p k ∣ k ∧ ¬ p ^ (vp p k + 1) ∣ k := by
  unfold vp
  rw [dite_eq_left ⟨hp, hk⟩]
  exact Classical.choose_spec (exists_vp_spec p k hk hp)

/-- `pᵃ ∣ k` ⇒ `a ≤ vp p k`。 -/
theorem le_vp_of_pow_dvd {p k a : Nat} (hp : 2 ≤ p) (hk : 0 < k) (h : p ^ a ∣ k) :
    a ≤ vp p k := by
  apply by_contra
  intro hcon
  have hle : vp p k + 1 ≤ a := by omega
  have hdvd : p ^ (vp p k + 1) ∣ k :=
    Nat.dvd_trans (Nat.pow_dvd_pow p hle) h
  exact (vp_spec hp hk).right hdvd

/-- `vp p 1 = 0`。 -/
theorem vp_one {p : Nat} (hp : 2 ≤ p) : vp p 1 = 0 := by
  cases hv : vp p 1 with
  | zero => rfl
  | succ v =>
    exfalso
    have h := (vp_spec hp Nat.one_pos).left
    rw [hv, Nat.pow_succ] at h
    have hle := Nat.le_of_dvd Nat.one_pos h
    have hpos : 0 < p ^ v := Nat.pow_pos (by omega)
    have hge : p * p ^ v ≥ p := Nat.le_mul_of_pos_right p hpos
    have hcomm : p ^ v * p = p * p ^ v := Nat.mul_comm _ _
    omega

/-- **`vp` 對乘法可加**（`p` 質數）。 -/
theorem vp_mul {p a b : Nat} (hp : Prime p) (ha : 0 < a) (hb : 0 < b) :
    vp p (a * b) = vp p a + vp p b := by
  have hp2 := hp.left
  obtain ⟨ha1, ha2⟩ := vp_spec hp2 ha
  obtain ⟨hb1, hb2⟩ := vp_spec hp2 hb
  have ha1' := ha1
  have hb1' := hb1
  obtain ⟨a', ha'⟩ := ha1
  obtain ⟨b', hb'⟩ := hb1
  have hpa' : ¬ p ∣ a' := by
    intro h
    obtain ⟨c, hc⟩ := h
    apply ha2
    refine ⟨c, ?_⟩
    conv => lhs; rw [ha', hc]
    rw [Nat.pow_succ]; ac_rfl
  have hpb' : ¬ p ∣ b' := by
    intro h
    obtain ⟨c, hc⟩ := h
    apply hb2
    refine ⟨c, ?_⟩
    conv => lhs; rw [hb', hc]
    rw [Nat.pow_succ]; ac_rfl
  have hspec1 : p ^ (vp p a + vp p b) ∣ a * b := by
    rw [Nat.pow_add]
    exact Nat.mul_dvd_mul ha1' hb1'
  have hspec2 : ¬ p ^ (vp p a + vp p b + 1) ∣ a * b := by
    intro hcon
    obtain ⟨c, hc⟩ := hcon
    have he : p ^ (vp p a + vp p b) * (a' * b')
        = p ^ (vp p a + vp p b) * (p * c) := by
      have e1 : a * b = p ^ (vp p a + vp p b) * (a' * b') := by
        conv => lhs; rw [ha', hb']
        rw [Nat.pow_add]; ac_rfl
      have e2 : a * b = p ^ (vp p a + vp p b) * (p * c) := by
        rw [hc, Nat.pow_succ]; ac_rfl
      rw [← e1, e2]
    have hcancel : a' * b' = p * c :=
      Nat.mul_left_cancel (Nat.pow_pos (by omega)) he
    have hdvd : p ∣ a' * b' := ⟨c, hcancel⟩
    cases euclid_lemma hp hdvd with
    | inl h => exact hpa' h
    | inr h => exact hpb' h
  have hle1 : vp p a + vp p b ≤ vp p (a * b) :=
    le_vp_of_pow_dvd hp2 (Nat.mul_pos ha hb) hspec1
  have hle2 : vp p (a * b) ≤ vp p a + vp p b := by
    apply by_contra
    intro hcon
    have hle : vp p a + vp p b + 1 ≤ vp p (a * b) := by omega
    exact hspec2 (Nat.dvd_trans (Nat.pow_dvd_pow p hle)
      (vp_spec hp2 (Nat.mul_pos ha hb)).left)
  omega

/-! ## Legendre 公式 -/

theorem sumN_mono {f g : Nat → Nat} (h : ∀ k, f k ≤ g k) :
    ∀ m, sumN f m ≤ sumN g m
  | 0 => Nat.le_refl 0
  | m + 1 => by
    show sumN f m + f m ≤ sumN g m + g m
    have := sumN_mono h m
    have := h m
    omega

theorem sumN_comm (g : Nat → Nat → Nat) (M : Nat) :
    ∀ m, sumN (fun k => sumN (g k) M) m = sumN (fun i => sumN (fun k => g k i) m) M
  | 0 => by
    show 0 = sumN (fun i => sumN (fun k => g k i) 0) M
    induction M with
    | zero => rfl
    | succ M ih => show 0 = sumN (fun i => sumN (fun k => g k i) 0) M + 0; omega
  | m + 1 => by
    show sumN (fun k => sumN (g k) M) m + sumN (g m) M
        = sumN (fun i => sumN (fun k => g k i) (m + 1)) M
    rw [sumN_comm g M m]
    have he : (fun i => sumN (fun k => g k i) (m + 1))
        = (fun i => sumN (fun k => g k i) m + g m i) := rfl
    rw [he, sumN_add]

theorem sumN_indicator_lt (a : Nat) : ∀ m,
    sumN (fun i => if i < a then 1 else 0) m = min m a
  | 0 => rfl
  | m + 1 => by
    show sumN (fun i => if i < a then 1 else 0) m + (if m < a then 1 else 0)
        = min (m + 1) a
    rw [sumN_indicator_lt a m]
    by_cases h : m < a <;> simp [h] <;> omega

/-- `vp p k` 是滿足 `pⁱ⁺¹ ∣ k` 的 `i` 的個數（範圍夠大時）。 -/
theorem vp_eq_sum_indicator {p k M : Nat} (hp : 2 ≤ p) (hk : 0 < k)
    (hM : vp p k ≤ M) :
    vp p k = sumN (fun i => if p ^ (i + 1) ∣ k then 1 else 0) M := by
  have he : sumN (fun i => if p ^ (i + 1) ∣ k then 1 else 0) M
      = sumN (fun i => if i < vp p k then 1 else 0) M := by
    apply sumN_congr
    intro i _
    by_cases hi : i < vp p k
    · have hdvd : p ^ (i + 1) ∣ k :=
        Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) (vp_spec hp hk).left
      simp [hi, hdvd]
    · have hndvd : ¬ p ^ (i + 1) ∣ k := by
        intro h
        have := le_vp_of_pow_dvd hp hk h
        omega
      simp [hi, hndvd]
  rw [he, sumN_indicator_lt, Nat.min_eq_right hM]

/-- 除法遞增：`(m+1)/q = m/q + [q ∣ m+1]`。 -/
theorem div_succ_indicator {q : Nat} (hq : 0 < q) (m : Nat) :
    (m + 1) / q = m / q + (if q ∣ m + 1 then 1 else 0) := by
  by_cases h : q ∣ m + 1
  · have hdvd := h
    obtain ⟨t, ht⟩ := h
    have htpos : 0 < t := by
      cases Nat.eq_zero_or_pos t with
      | inl h0 => rw [h0, Nat.mul_zero] at ht; omega
      | inr h' => exact h'
    have h1 : (m + 1) / q = t := by rw [ht, Nat.mul_div_cancel_left t hq]
    have h2 : m / q = t - 1 := by
      apply Nat.div_eq_of_lt_le
      · have he : (t - 1) * q + q = t * q := by
          cases t with
          | zero => omega
          | succ t => simp [Nat.succ_mul]
        have hqt : q * t = t * q := Nat.mul_comm q t
        omega
      · have he : (t - 1 + 1) * q = t * q := by
          rw [show t - 1 + 1 = t by omega]
        rw [he]
        have hqt : q * t = t * q := Nat.mul_comm q t
        omega
    simp [hdvd, h1, h2]
    omega
  · have h2 : (m + 1) / q = m / q := by
      apply Nat.div_eq_of_lt_le
      · have hdm := Nat.div_add_mod m q
        have hcomm : m / q * q = q * (m / q) := Nat.mul_comm _ _
        omega
      · apply by_contra
        intro hle
        apply h
        have hdm := Nat.div_add_mod m q
        have hmod := Nat.mod_lt m hq
        have hexp : (m / q + 1) * q = q * (m / q) + q := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (m / q) q]
        have hr : m % q + 1 = q := by omega
        refine ⟨m / q + 1, ?_⟩
        have hexp2 : q * (m / q + 1) = q * (m / q) + q := by
          rw [Nat.mul_add, Nat.mul_one]
        rw [hexp2]; omega
    simp [h, h2]

/-- 倍數計數：`#{k < m : q ∣ k+1} = m / q`。 -/
theorem sumN_dvd_indicator {q : Nat} (hq : 0 < q) : ∀ m,
    sumN (fun k => if q ∣ k + 1 then 1 else 0) m = m / q
  | 0 => by simp [sumN]
  | m + 1 => by
    show sumN (fun k => if q ∣ k + 1 then 1 else 0) m
        + (if q ∣ m + 1 then 1 else 0) = (m + 1) / q
    rw [sumN_dvd_indicator hq m, div_succ_indicator hq m]

/-- **Legendre 公式**：`vp p (m!) = Σ_{i<M} ⌊m / pⁱ⁺¹⌋`（`m ≤ M`）。 -/
theorem vp_fact_sum {p m M : Nat} (hp : Prime p) (hmM : m ≤ M) :
    vp p (fact m) = sumN (fun i => m / p ^ (i + 1)) M := by
  have hfact : vp p (fact m) = sumN (fun k => vp p (k + 1)) m := by
    induction m with
    | zero => simp [fact, vp_one hp.left, sumN]
    | succ m ih =>
      rw [fact_succ, vp_mul hp (Nat.succ_pos m) (fact_pos m), ih (by omega)]
      show vp p (m + 1) + sumN (fun k => vp p (k + 1)) m
          = sumN (fun k => vp p (k + 1)) m + vp p (m + 1)
      omega
  rw [hfact]
  have step1 : sumN (fun k => vp p (k + 1)) m
      = sumN (fun k => sumN (fun i => if p ^ (i + 1) ∣ k + 1 then 1 else 0) M) m := by
    apply sumN_congr
    intro k hk
    apply vp_eq_sum_indicator hp.left (Nat.succ_pos k)
    have hdvd := (vp_spec hp.left (Nat.succ_pos k)).left
    have hle1 : p ^ vp p (k + 1) ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) hdvd
    have hle2 : 2 ^ vp p (k + 1) ≤ p ^ vp p (k + 1) :=
      Nat.pow_le_pow_left hp.left _
    have hlt : vp p (k + 1) < 2 ^ vp p (k + 1) := Nat.lt_two_pow_self
    show vp p (k + 1) ≤ M
    omega
  rw [step1, sumN_comm]
  apply sumN_congr
  intro i _
  exact sumN_dvd_indicator (Nat.pow_pos (by have := hp.left; omega)) m

/-! ## 中央二項式係數的賦值界 -/

/-- `vp p C(2n,n) + 2·Σ⌊n/pⁱ⁺¹⌋ = Σ⌊2n/pⁱ⁺¹⌋`。 -/
theorem vp_choose_eq {p n : Nat} (hp : Prime p) :
    vp p (choose (n + n) n)
      + 2 * sumN (fun i => n / p ^ (i + 1)) (n + n)
      = sumN (fun i => (n + n) / p ^ (i + 1)) (n + n) := by
  have e := choose_mul_fact (n + n) n (by omega)
  rw [show n + n - n = n by omega] at e
  have hvp : vp p (choose (n + n) n) + vp p (fact n) + vp p (fact n)
      = vp p (fact (n + n)) := by
    rw [← e, vp_mul hp (Nat.mul_pos (choose_pos (by omega)) (fact_pos n))
      (fact_pos n),
      vp_mul hp (choose_pos (by omega)) (fact_pos n)]
  rw [vp_fact_sum hp (show n ≤ n + n by omega),
    vp_fact_sum hp (Nat.le_refl (n + n))] at hvp
  omega

/-- `⌊2n/q⌋ ≤ 2⌊n/q⌋ + 1`。 -/
theorem div_two_mul_le {n q : Nat} (hq : 0 < q) :
    (n + n) / q ≤ 2 * (n / q) + 1 := by
  have hlt : (n + n) / q < 2 * (n / q) + 2 := by
    rw [Nat.div_lt_iff_lt_mul hq]
    have hdm := Nat.div_add_mod n q
    have hmod := Nat.mod_lt n hq
    have hexp : (2 * (n / q) + 2) * q = 2 * (q * (n / q)) + 2 * q := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (n / q) q]
    omega
  omega

/-- **`p ^ vp p C(2n,n) ≤ 2n`**。 -/
theorem vp_choose_pow_le {p n : Nat} (hp : Prime p) (hn : 1 ≤ n) :
    p ^ vp p (choose (n + n) n) ≤ n + n := by
  generalize ht : sumN (fun i => if p ^ (i + 1) ≤ n + n then 1 else 0) (n + n) = t
  have hvp_le : vp p (choose (n + n) n) ≤ t := by
    have heq := vp_choose_eq hp (n := n)
    have hsum : sumN (fun i => (n + n) / p ^ (i + 1)) (n + n)
        ≤ 2 * sumN (fun i => n / p ^ (i + 1)) (n + n) + t := by
      have hmono := sumN_mono (f := fun i => (n + n) / p ^ (i + 1))
        (g := fun i => 2 * (n / p ^ (i + 1))
          + (if p ^ (i + 1) ≤ n + n then 1 else 0)) (fun i => by
          by_cases hi : p ^ (i + 1) ≤ n + n
          · simp only [hi, ↓reduceIte]
            have := div_two_mul_le (n := n) (q := p ^ (i + 1))
              (Nat.pow_pos (by have := hp.left; omega))
            omega
          · have h0 : (n + n) / p ^ (i + 1) = 0 :=
              Nat.div_eq_of_lt (by omega)
            simp [hi, h0]) (n + n)
      rw [sumN_add, sumN_mul, ht] at hmono
      exact hmono
    omega
  have hpt : p ^ t ≤ n + n := by
    cases Nat.eq_zero_or_pos t with
    | inl h0 => rw [h0]; simp; omega
    | inr htpos =>
      apply by_contra
      intro hcon
      have hle : t ≤ t - 1 := by
        have hmono := sumN_mono
          (f := fun i => if p ^ (i + 1) ≤ n + n then 1 else 0)
          (g := fun i => if i < t - 1 then 1 else 0) (fun i => by
            by_cases hi : i < t - 1
            · by_cases hc : p ^ (i + 1) ≤ n + n <;> simp [hi, hc]
            · have hpow : p ^ t ≤ p ^ (i + 1) :=
                Nat.pow_le_pow_right (by have := hp.left; omega) (by omega)
              have hnot : ¬ p ^ (i + 1) ≤ n + n := by omega
              simp [hi, hnot]) (n + n)
        rw [sumN_indicator_lt] at hmono
        have hmin : min (n + n) (t - 1) ≤ t - 1 := Nat.min_le_right _ _
        omega
      omega
  exact Nat.le_trans (Nat.pow_le_pow_right (by have := hp.left; omega) hvp_le) hpt

theorem sumN_split_first (f : Nat → Nat) {M : Nat} (hM : 1 ≤ M) :
    sumN f M = f 0 + sumN (fun i => f (i + 1)) (M - 1) := by
  have h := sumN_shift f (M - 1)
  rwa [show M - 1 + 1 = M by omega] at h

/-- `p² > 2n` ⇒ `vp p C(2n,n) ≤ 1`。 -/
theorem vp_choose_le_one {p n : Nat} (hp : Prime p) (hn : 1 ≤ n)
    (h : n + n < p * p) : vp p (choose (n + n) n) ≤ 1 := by
  have heq := vp_choose_eq hp (n := n)
  have hsplit2 : sumN (fun i => (n + n) / p ^ (i + 1)) (n + n)
      = (n + n) / p + sumN (fun i => (n + n) / p ^ (i + 2)) (n + n - 1) := by
    rw [sumN_split_first _ (by omega)]
    show (n + n) / p ^ 1 + sumN (fun i => (n + n) / p ^ (i + 2)) (n + n - 1) = _
    rw [Nat.pow_one]
  have hsplit1 : sumN (fun i => n / p ^ (i + 1)) (n + n)
      = n / p + sumN (fun i => n / p ^ (i + 2)) (n + n - 1) := by
    rw [sumN_split_first _ (by omega)]
    show n / p ^ 1 + sumN (fun i => n / p ^ (i + 2)) (n + n - 1) = _
    rw [Nat.pow_one]
  have htail : sumN (fun i => (n + n) / p ^ (i + 2)) (n + n - 1)
      ≤ 2 * sumN (fun i => n / p ^ (i + 2)) (n + n - 1) := by
    have hmono := sumN_mono (f := fun i => (n + n) / p ^ (i + 2))
      (g := fun i => 2 * (n / p ^ (i + 2))) (fun i => by
        have hpow : p * p ≤ p ^ (i + 2) := by
          have := Nat.pow_le_pow_right (show 0 < p by have := hp.left; omega)
            (show 2 ≤ i + 2 by omega)
          rwa [Nat.pow_two] at this
        have h0 : (n + n) / p ^ (i + 2) = 0 := Nat.div_eq_of_lt (by omega)
        rw [h0]; omega) (n + n - 1)
    rwa [sumN_mul] at hmono
  have hfirst := div_two_mul_le (n := n) (q := p) (by have := hp.left; omega)
  rw [hsplit2, hsplit1] at heq
  omega

/-- `2n/3 < p ≤ n`（`n ≥ 5`）⇒ `vp p C(2n,n) = 0`。 -/
theorem vp_choose_eq_zero {p n : Nat} (hp : Prime p) (hn : 5 ≤ n)
    (hpn : p ≤ n) (h : n + n < 3 * p) : vp p (choose (n + n) n) = 0 := by
  have heq := vp_choose_eq hp (n := n)
  have hpp : n + n < p * p := by
    have hp4 : 4 ≤ p := by omega
    have h1 : 4 * p ≤ p * p := Nat.mul_le_mul_right p hp4
    omega
  have hsplit2 : sumN (fun i => (n + n) / p ^ (i + 1)) (n + n)
      = (n + n) / p + sumN (fun i => (n + n) / p ^ (i + 2)) (n + n - 1) := by
    rw [sumN_split_first _ (by omega)]
    show (n + n) / p ^ 1 + sumN (fun i => (n + n) / p ^ (i + 2)) (n + n - 1) = _
    rw [Nat.pow_one]
  have hsplit1 : sumN (fun i => n / p ^ (i + 1)) (n + n)
      = n / p + sumN (fun i => n / p ^ (i + 2)) (n + n - 1) := by
    rw [sumN_split_first _ (by omega)]
    show n / p ^ 1 + sumN (fun i => n / p ^ (i + 2)) (n + n - 1) = _
    rw [Nat.pow_one]
  have htail : sumN (fun i => (n + n) / p ^ (i + 2)) (n + n - 1)
      = 2 * sumN (fun i => n / p ^ (i + 2)) (n + n - 1) := by
    have he : sumN (fun i => (n + n) / p ^ (i + 2)) (n + n - 1)
        = sumN (fun i => 2 * (n / p ^ (i + 2))) (n + n - 1) := by
      apply sumN_congr
      intro i _
      have hpow : p * p ≤ p ^ (i + 2) := by
        have hle := Nat.pow_le_pow_right (show 0 < p by have := hp.left; omega)
          (show 2 ≤ i + 2 by omega)
        rwa [Nat.pow_two] at hle
      have h0 : (n + n) / p ^ (i + 2) = 0 := Nat.div_eq_of_lt (by omega)
      have h0' : n / p ^ (i + 2) = 0 := Nat.div_eq_of_lt (by omega)
      rw [h0, h0']
    rw [he, sumN_mul]
  have hdiv1 : n / p = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have hdiv2 : (n + n) / p = 2 := by
    apply Nat.div_eq_of_lt_le <;> omega
  rw [hsplit2, hsplit1, htail, hdiv1, hdiv2] at heq
  omega

end NumberTheory

end Minilib
