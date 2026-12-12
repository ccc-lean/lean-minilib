/-
# Minilib.QuadReciprocityPrep

**Legendre 符號與 Gauss 引理**（二次互反律的前置層）。**零新增公理**
（僅白名單 `em` 與標準公理），依賴 `PrimitiveRoot`（整數版 Euclid 引理）
與 `QuadResidue`（`pow_pred_mod`、`odd_of_prime`）。

- `sumTo f n = f 0 + ⋯ + f (n−1)`、`prodTo`/`prodToZ` 乘積版，及排列不變性
  （單射自映射的和/積不變）——本庫沒有 Finset，這是計數論證的最小工具。
- **Euler 判準**（`euler_criterion`）：奇質數 `p`、`m = (p−1)/2` 時
  `aᵐ mod p ∈ {0, 1, p−1}`，且 `= 0 ⇔ p ∣ a`。
- `legendre p a : Int` 以 Euler 判準定義：`p ∣ a` 時 `0`，`aᵐ ≡ 1` 時 `1`，
  否則 `−1`。**乘法性** `legendre_mul`、同餘不變性 `legendre_mod`、
  `legendre_one`、`legendre_sq`（`p ∤ a ⇒ (a²/p) = 1`）。
- **Gauss 引理**（`gauss_lemma`）：`p ∤ a` 時 `(a/p) = (−1)^μ`，其中
  `μ = gaussMu p a` 是 `a, 2a, …, ma` 的最小正剩餘中大於 `m` 的個數。
  證明：摺疊剩餘 `foldRes p a k` 是 `1, …, m` 的排列，比較兩種乘積模 `p`。
-/

import Minilib.PrimitiveRoot
import Minilib.QuadResidue
import Minilib.FourSquares

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

/-! ## 有限和/積（`sumTo`/`prodTo`）與排列不變性 -/

/-- `sumTo f n = f 0 + f 1 + ⋯ + f (n − 1)`。 -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- `prodTo f n = f 0 · f 1 · ⋯ · f (n − 1)`。 -/
def prodTo (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => prodTo f n * f n

/-- 整數版乘積 `prodToZ f n = f 0 · ⋯ · f (n − 1)`。 -/
def prodToZ (f : Nat → Int) : Nat → Int
  | 0 => 1
  | n + 1 => prodToZ f n * f n

theorem sumTo_congr {f g : Nat → Nat} {n : Nat} (h : ∀ k, k < n → f k = g k) :
    sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumTo f n + f n = sumTo g n + g n
    rw [ih (fun k hk => h k (by omega)), h n (Nat.lt_succ_self n)]

theorem prodTo_congr {f g : Nat → Nat} {n : Nat} (h : ∀ k, k < n → f k = g k) :
    prodTo f n = prodTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show prodTo f n * f n = prodTo g n * g n
    rw [ih (fun k hk => h k (by omega)), h n (Nat.lt_succ_self n)]

theorem prodToZ_congr {f g : Nat → Int} {n : Nat} (h : ∀ k, k < n → f k = g k) :
    prodToZ f n = prodToZ g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show prodToZ f n * f n = prodToZ g n * g n
    rw [ih (fun k hk => h k (by omega)), h n (Nat.lt_succ_self n)]

theorem sumTo_add (f g : Nat → Nat) : ∀ n,
    sumTo (fun k => f k + g k) n = sumTo f n + sumTo g n
  | 0 => rfl
  | n + 1 => by
    show sumTo (fun k => f k + g k) n + (f n + g n) = (sumTo f n + f n) + (sumTo g n + g n)
    rw [sumTo_add f g n]; omega

theorem sumTo_const (c : Nat) : ∀ n, sumTo (fun _ => c) n = n * c
  | 0 => by simp [sumTo]
  | n + 1 => by
    show sumTo (fun _ => c) n + c = (n + 1) * c
    rw [sumTo_const c n, Nat.succ_mul]

theorem mul_sumTo (c : Nat) (f : Nat → Nat) : ∀ n,
    c * sumTo f n = sumTo (fun k => c * f k) n
  | 0 => by simp [sumTo]
  | n + 1 => by
    show c * (sumTo f n + f n) = sumTo (fun k => c * f k) n + c * f n
    rw [Nat.mul_add, mul_sumTo c f n]

theorem prodTo_mul (f g : Nat → Nat) : ∀ n,
    prodTo (fun k => f k * g k) n = prodTo f n * prodTo g n
  | 0 => rfl
  | n + 1 => by
    show prodTo (fun k => f k * g k) n * (f n * g n)
        = (prodTo f n * f n) * (prodTo g n * g n)
    rw [prodTo_mul f g n]; grind

theorem prodTo_const (c : Nat) : ∀ n, prodTo (fun _ => c) n = c ^ n
  | 0 => rfl
  | n + 1 => by
    show prodTo (fun _ => c) n * c = c ^ (n + 1)
    rw [prodTo_const c n, Nat.pow_succ]

/-- 雙重和交換次序。 -/
theorem sumTo_sumTo_comm (f : Nat → Nat → Nat) : ∀ m n,
    sumTo (fun k => sumTo (f k) n) m = sumTo (fun j => sumTo (fun k => f k j) m) n := by
  intro m
  induction m with
  | zero =>
    intro n
    have : sumTo (fun j => sumTo (fun k => f k j) 0) n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => show sumTo (fun j => sumTo (fun k => f k j) 0) n + 0 = 0; rw [ih]
    exact this.symm
  | succ m ih =>
    intro n
    show sumTo (fun k => sumTo (f k) n) m + sumTo (f m) n
        = sumTo (fun j => sumTo (fun k => f k j) (m + 1)) n
    rw [ih n, ← sumTo_add]
    exact sumTo_congr fun j _ => rfl

theorem sumTo_eq_list_sum (f : Nat → Nat) : ∀ n,
    sumTo f n = ((List.range n).map f).sum
  | 0 => rfl
  | n + 1 => by
    show sumTo f n + f n = ((List.range (n + 1)).map f).sum
    rw [List.range_succ, List.map_append, List.sum_append, ← sumTo_eq_list_sum f n]
    simp

theorem prodTo_eq_list_prod (f : Nat → Nat) : ∀ n,
    prodTo f n = ((List.range n).map f).prod
  | 0 => rfl
  | n + 1 => by
    show prodTo f n * f n = ((List.range (n + 1)).map f).prod
    rw [List.range_succ, List.map_append, List.prod_append, ← prodTo_eq_list_prod f n]
    simp

theorem prodToZ_eq_list_prod (f : Nat → Int) : ∀ n,
    prodToZ f n = ((List.range n).map f).prod
  | 0 => rfl
  | n + 1 => by
    show prodToZ f n * f n = ((List.range (n + 1)).map f).prod
    rw [List.range_succ, List.map_append, List.prod_append, ← prodToZ_eq_list_prod f n]
    simp

theorem perm_sum_eq {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [List.sum_cons, ih]
  | swap a b l => simp [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

theorem perm_prod_eq {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : l₁.prod = l₂.prod := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [List.prod_cons, ih]
  | swap a b l => simp [List.prod_cons]; grind
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

theorem perm_prodZ_eq {l₁ l₂ : List Int} (h : l₁.Perm l₂) : l₁.prod = l₂.prod := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [List.prod_cons, ih]
  | swap a b l => simp [List.prod_cons]; grind
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-- 單射映射保持 `Nodup`。 -/
theorem nodup_map_inj_on {f : Nat → Nat} : ∀ l : List Nat, l.Nodup →
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, hinj => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj_on l h.2 (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    simp only [List.mem_map]
    rintro ⟨b, hb, hfb⟩
    exact h.1 (hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hfb ▸ hb)

/-- 無重複、等長、包含 ⇒ 排列。 -/
theorem perm_of_nodup_subset_length : ∀ (l₁ l₂ : List Nat), l₁.Nodup → l₂.Nodup →
    l₁.length = l₂.length → (∀ a ∈ l₁, a ∈ l₂) → l₁.Perm l₂
  | [], [], _, _, _, _ => List.Perm.nil
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | a :: l₁, l₂, h₁, h₂, hlen, hsub => by
    rw [List.nodup_cons] at h₁
    have ha : a ∈ l₂ := hsub a List.mem_cons_self
    have hperm : l₂.Perm (a :: l₂.erase a) := List.perm_cons_erase ha
    have hlen' : l₁.length = (l₂.erase a).length := by
      rw [List.length_erase_of_mem ha]; simp only [List.length_cons] at hlen; omega
    have hsub' : ∀ x ∈ l₁, x ∈ l₂.erase a := by
      intro x hx
      have hx2 : x ∈ l₂ := hsub x (List.mem_cons_of_mem a hx)
      have hxa : x ≠ a := fun e => h₁.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr hx2
    exact (List.Perm.cons a
      (perm_of_nodup_subset_length l₁ (l₂.erase a) h₁.2 (h₂.erase a) hlen' hsub')).trans
      hperm.symm

/-- **單射自映射的和/積不變**：`f` 把 `[0, n)` 單射地映入自身 ⇒
    `Σ f = Σ id`、`Π f = Π id`（整數版乘積亦然）。 -/
theorem perm_map_range {f : Nat → Nat} {n : Nat}
    (hlt : ∀ k, k < n → f k < n)
    (hinj : ∀ a, a < n → ∀ b, b < n → f a = f b → a = b) :
    ((List.range n).map f).Perm (List.range n) := by
  apply perm_of_nodup_subset_length
  · exact nodup_map_inj_on (List.range n) List.nodup_range
      (fun a ha b hb => hinj a (List.mem_range.mp ha) b (List.mem_range.mp hb))
  · exact List.nodup_range
  · simp
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    exact List.mem_range.mpr (hlt k (List.mem_range.mp hk))

theorem sumTo_perm {f : Nat → Nat} {n : Nat}
    (hlt : ∀ k, k < n → f k < n)
    (hinj : ∀ a, a < n → ∀ b, b < n → f a = f b → a = b) :
    sumTo f n = sumTo (fun k => k) n := by
  rw [sumTo_eq_list_sum, sumTo_eq_list_sum]
  have h := perm_sum_eq (perm_map_range hlt hinj)
  rw [List.map_id']; exact h

theorem prodTo_perm {f : Nat → Nat} {n : Nat}
    (hlt : ∀ k, k < n → f k < n)
    (hinj : ∀ a, a < n → ∀ b, b < n → f a = f b → a = b) :
    prodTo f n = prodTo (fun k => k) n := by
  rw [prodTo_eq_list_prod, prodTo_eq_list_prod]
  have h := perm_prod_eq (perm_map_range hlt hinj)
  rw [List.map_id']; exact h

/-- 指示函數和：`Σ_{k<n} [k < t] = min t n`。 -/
theorem sumTo_indicator_lt (t : Nat) : ∀ n,
    sumTo (fun k => if k < t then 1 else 0) n = min t n
  | 0 => by simp [sumTo]
  | n + 1 => by
    show sumTo (fun k => if k < t then 1 else 0) n + (if n < t then 1 else 0)
        = min t (n + 1)
    rw [sumTo_indicator_lt t n]
    by_cases h : n < t <;> simp [h] <;> omega

/-- 指示函數和：`Σ_{k<n} [t ≤ k] = n − t`。 -/
theorem sumTo_indicator_ge (t : Nat) : ∀ n,
    sumTo (fun k => if t ≤ k then 1 else 0) n = n - t
  | 0 => by simp [sumTo]
  | n + 1 => by
    show sumTo (fun k => if t ≤ k then 1 else 0) n + (if t ≤ n then 1 else 0)
        = n + 1 - t
    rw [sumTo_indicator_ge t n]
    by_cases h : t ≤ n <;> simp [h] <;> omega

/-! ## Euler 判準與 Legendre 符號 -/

/-- **Euler 判準**：奇質數 `p` 時 `a^{(p−1)/2} mod p ∈ {0, 1, p−1}`，
    且為 `0` 若且唯若 `p ∣ a`。 -/
theorem euler_criterion {p a : Nat} (hp : Prime p) (h2 : p ≠ 2) :
    a ^ ((p - 1) / 2) % p = 0 ∨ a ^ ((p - 1) / 2) % p = 1 ∨
      a ^ ((p - 1) / 2) % p = p - 1 := by
  have hp2 := hp.left
  have hodd := odd_of_prime hp h2
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨(p - 1) / 2, by omega⟩
  have hm' : (p - 1) / 2 = m := by omega
  rw [hm']
  by_cases ha : p ∣ a
  · left
    obtain ⟨c, rfl⟩ := ha
    have hm1 : 1 ≤ m := by omega
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Nat.pow_succ]
    exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right p c) _)
  · -- `r = aᵐ mod p` 滿足 `r² ≡ 1`，故 `r = 1` 或 `r = p − 1`
    have hf := fermat_mod hp ha
    rw [show p - 1 = m * 2 by omega, Nat.pow_mul] at hf
    -- `(aᵐ)² % p = 1`
    have hsq : (a ^ m % p) * (a ^ m % p) % p = 1 := by
      rw [← Nat.mul_mod, ← Nat.pow_two]
      exact hf
    generalize hr : a ^ m % p = r
    rw [hr] at hsq
    have hrp : r < p := hr ▸ Nat.mod_lt _ (by omega)
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0] at hsq; simp at hsq
    -- `p ∣ (r − 1)(r + 1)`
    have hdvd : p ∣ (r - 1) * (r + 1) := by
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      have h1 : (s + 1) * (s + 1) % p = 1 := hsq
      have h2 : (s + 1) * (s + 1) = p * ((s + 1) * (s + 1) / p) + 1 := by
        have := Nat.div_add_mod ((s + 1) * (s + 1)) p
        omega
      refine ⟨(s + 1) * (s + 1) / p, ?_⟩
      show s * (s + 1 + 1) = p * ((s + 1) * (s + 1) / p)
      grind
    cases euclid_lemma hp hdvd with
    | inl h =>
      right; left
      have : r - 1 = 0 := by
        rcases Nat.eq_zero_or_pos (r - 1) with h0 | hpos
        · exact h0
        · have := Nat.le_of_dvd hpos h; omega
      omega
    | inr h =>
      right; right
      have hle := Nat.le_of_dvd (by omega : 0 < r + 1) h
      omega

/-- **Legendre 符號** `(a/p)`（Euler 判準形式）：`p ∣ a` 時 `0`，
    `a^{(p−1)/2} ≡ 1 (mod p)` 時 `1`，否則 `−1`。 -/
def legendre (p a : Nat) : Int :=
  if a % p = 0 then 0 else if a ^ ((p - 1) / 2) % p = 1 then 1 else -1

theorem legendre_eq_zero {p a : Nat} (h : a % p = 0) : legendre p a = 0 := by
  simp [legendre, h]

theorem legendre_of_dvd {p a : Nat} (h : p ∣ a) : legendre p a = 0 :=
  legendre_eq_zero (Nat.dvd_iff_mod_eq_zero.mp h)

theorem legendre_eq_one {p a : Nat} (h0 : a % p ≠ 0)
    (h1 : a ^ ((p - 1) / 2) % p = 1) : legendre p a = 1 := by
  simp [legendre, h0, h1]

theorem legendre_eq_neg_one {p a : Nat} (h0 : a % p ≠ 0)
    (h1 : a ^ ((p - 1) / 2) % p ≠ 1) : legendre p a = -1 := by
  simp [legendre, h0, h1]

/-- Legendre 符號只依賴 `a mod p`。 -/
theorem legendre_mod (p a : Nat) : legendre p (a % p) = legendre p a := by
  unfold legendre
  rw [Nat.mod_mod, ← Nat.pow_mod]

/-- `(1/p) = 1`（`p ≥ 2`）。 -/
theorem legendre_one {p : Nat} (hp : 2 ≤ p) : legendre p 1 = 1 := by
  apply legendre_eq_one
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp [Nat.mod_eq_of_lt (show 1 < p by omega)]

/-- `m ∣ a` ⇒ `m ∣ a * b`（整數）。 -/
theorem dvd_mul_right_int {m a : Int} (h : m ∣ a) (b : Int) : m ∣ a * b := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k * b, by grind⟩

/-- 小整數被大質數整除 ⇒ 為零。 -/
theorem eq_zero_of_dvd_small {p : Nat} {d : Int} (hp : 3 ≤ p)
    (h : (p : Int) ∣ d) (h1 : -2 ≤ d) (h2 : d ≤ 2) : d = 0 := by
  obtain ⟨k, rfl⟩ := h
  by_cases hk : k = 0
  · rw [hk]; simp
  · exfalso
    have hk1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
    have habs : 3 ≤ ((p : Int) * k).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      calc 3 = 3 * 1 := rfl
        _ ≤ p * k.natAbs := Nat.mul_le_mul hp hk1
    have hle := Int.le_natAbs (a := (p : Int) * k)
    have hle2 := Int.le_natAbs (a := -((p : Int) * k))
    rw [Int.natAbs_neg] at hle2
    omega

/-- Euler 判準的同餘形式：`a^{(p−1)/2} ≡ (a/p) (mod p)`。 -/
theorem legendre_congr {p a : Nat} (hp : Prime p) (h2 : p ≠ 2) :
    (p : Int) ∣ (a : Int) ^ ((p - 1) / 2) - legendre p a := by
  have hp2 := hp.left
  have hodd := odd_of_prime hp h2
  rcases euler_criterion hp h2 with h | h | h
  · -- `aᵐ ≡ 0`，且此時 `p ∣ a`，符號為 0
    have ha : p ∣ a := by
      refine by_contra fun hna => ?_
      have hf := fermat_mod hp hna
      rw [show p - 1 = ((p - 1) / 2) * 2 by omega, Nat.pow_mul, Nat.pow_two, Nat.mul_mod, h] at hf
      simp at hf
    rw [legendre_of_dvd ha, Int.sub_zero]
    obtain ⟨c, rfl⟩ := ha
    have hm1 : 1 ≤ (p - 1) / 2 := by
      have := odd_of_prime hp h2; omega
    obtain ⟨m', hm'⟩ : ∃ m', (p - 1) / 2 = m' + 1 := ⟨(p - 1) / 2 - 1, by omega⟩
    rw [hm', Int.pow_succ]
    push_cast
    exact dvd_mul_left_int (Int.dvd_mul_right (p : Int) c) _
  · have h0 : a % p ≠ 0 := by
      intro h0
      have ha : p ∣ a := Nat.dvd_iff_mod_eq_zero.mpr h0
      obtain ⟨c, rfl⟩ := ha
      have hm1 : 1 ≤ (p - 1) / 2 := by
        have := odd_of_prime hp h2; omega
      obtain ⟨m', hm'⟩ : ∃ m', (p - 1) / 2 = m' + 1 := ⟨(p - 1) / 2 - 1, by omega⟩
      rw [hm', Nat.pow_succ] at h
      have : p ∣ (p * c) ^ m' * (p * c) :=
        Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right p c) _
      rw [Nat.dvd_iff_mod_eq_zero] at this
      rw [this] at h; simp at h
    rw [legendre_eq_one h0 h]
    obtain ⟨k, hk⟩ : ∃ k, a ^ ((p - 1) / 2) = p * k + 1 := by
      refine ⟨a ^ ((p - 1) / 2) / p, ?_⟩
      have := Nat.div_add_mod (a ^ ((p - 1) / 2)) p
      omega
    refine ⟨k, ?_⟩
    push_cast [hk]
    grind
  · have h0 : a % p ≠ 0 := by
      intro h0
      have ha : p ∣ a := Nat.dvd_iff_mod_eq_zero.mpr h0
      obtain ⟨c, rfl⟩ := ha
      have hm1 : 1 ≤ (p - 1) / 2 := by
        have := odd_of_prime hp h2; omega
      obtain ⟨m', hm'⟩ : ∃ m', (p - 1) / 2 = m' + 1 := ⟨(p - 1) / 2 - 1, by omega⟩
      rw [hm', Nat.pow_succ] at h
      have hd : p ∣ (p * c) ^ m' * (p * c) :=
        Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right p c) _
      rw [Nat.dvd_iff_mod_eq_zero] at hd
      rw [hd] at h; omega
    have h1 : a ^ ((p - 1) / 2) % p ≠ 1 := by rw [h]; omega
    rw [legendre_eq_neg_one h0 h1]
    obtain ⟨k, hk⟩ : ∃ k, a ^ ((p - 1) / 2) = p * k + (p - 1) := by
      refine ⟨a ^ ((p - 1) / 2) / p, ?_⟩
      have := Nat.div_add_mod (a ^ ((p - 1) / 2)) p
      omega
    refine ⟨k + 1, ?_⟩
    have hp1 : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by
      rw [Int.ofNat_sub (by omega)]; simp
    push_cast [hk, hp1]
    grind

/-- **Legendre 符號的乘法性**：`(ab/p) = (a/p)(b/p)`（奇質數 `p`）。 -/
theorem legendre_mul {p a b : Nat} (hp : Prime p) (h2 : p ≠ 2) :
    legendre p (a * b) = legendre p a * legendre p b := by
  have hp2 := hp.left
  -- 兩邊都 ≡ (ab)ᵐ 且取值在 {−1, 0, 1}，p ≥ 3 ⇒ 相等
  have hcong : (p : Int) ∣ legendre p (a * b) - legendre p a * legendre p b := by
    have h1 := legendre_congr hp h2 (a := a * b)
    have h2' := legendre_congr hp h2 (a := a)
    have h3 := legendre_congr hp h2 (a := b)
    have hmul : (p : Int) ∣ (a : Int) ^ ((p - 1) / 2) * (b : Int) ^ ((p - 1) / 2)
        - legendre p a * legendre p b := by
      have e : (a : Int) ^ ((p - 1) / 2) * (b : Int) ^ ((p - 1) / 2)
          - legendre p a * legendre p b
          = ((a : Int) ^ ((p - 1) / 2) - legendre p a) * (b : Int) ^ ((p - 1) / 2)
            + legendre p a * ((b : Int) ^ ((p - 1) / 2) - legendre p b) := by grind
      rw [e]
      exact Int.dvd_add (dvd_mul_right_int h2' _) (dvd_mul_left_int h3 _)
    have hpow : ((a * b : Nat) : Int) ^ ((p - 1) / 2)
        = (a : Int) ^ ((p - 1) / 2) * (b : Int) ^ ((p - 1) / 2) := by
      push_cast; rw [Int.mul_pow]
    rw [hpow] at h1
    have := Int.dvd_sub h1 hmul
    rw [show ((a : Int) ^ ((p - 1) / 2) * (b : Int) ^ ((p - 1) / 2) - legendre p (a * b))
        - ((a : Int) ^ ((p - 1) / 2) * (b : Int) ^ ((p - 1) / 2)
          - legendre p a * legendre p b)
        = legendre p a * legendre p b - legendre p (a * b) by grind] at this
    obtain ⟨k, hk⟩ := this
    exact ⟨-k, by grind⟩
  -- 取值範圍
  have hval : ∀ x : Nat, legendre p x = 0 ∨ legendre p x = 1 ∨ legendre p x = -1 := by
    intro x
    unfold legendre
    by_cases h0 : x % p = 0
    · simp [h0]
    · by_cases h1 : x ^ ((p - 1) / 2) % p = 1 <;> simp [h0, h1]
  have hp3 : 3 ≤ p := by have := odd_of_prime hp h2; omega
  have hbound : ∀ x : Nat, -1 ≤ legendre p x ∧ legendre p x ≤ 1 := by
    intro x
    rcases hval x with h | h | h <;> rw [h] <;> omega
  have hab := hbound (a * b)
  have ha := hbound a
  have hb := hbound b
  have hprod : -1 ≤ legendre p a * legendre p b ∧ legendre p a * legendre p b ≤ 1 := by
    rcases hval a with h | h | h <;> rcases hval b with h' | h' | h' <;>
      rw [h, h'] <;> omega
  have hdiff := eq_zero_of_dvd_small hp3 hcong (by omega) (by omega)
  omega

/-- `p ∤ a ⇒ (a²/p) = 1`。 -/
theorem legendre_sq {p a : Nat} (hp : Prime p) (h2 : p ≠ 2) (ha : ¬ p ∣ a) :
    legendre p (a * a) = 1 := by
  rw [legendre_mul hp h2]
  have h0 : a % p ≠ 0 := fun h => ha (Nat.dvd_iff_mod_eq_zero.mpr h)
  by_cases h1 : a ^ ((p - 1) / 2) % p = 1
  · rw [legendre_eq_one h0 h1]; decide
  · rw [legendre_eq_neg_one h0 h1]; decide

/-! ## Gauss 引理 -/

/-- 摺疊剩餘：`k·a mod p` 摺到 `[0, (p−1)/2]`（大於一半時取 `p − r`）。 -/
def foldRes (p a k : Nat) : Nat :=
  if (k * a) % p ≤ (p - 1) / 2 then (k * a) % p else p - (k * a) % p

/-- 摺疊的符號：剩餘 ≤ `(p−1)/2` 時 `1`，否則 `−1`。 -/
def signZ (p a k : Nat) : Int :=
  if (k * a) % p ≤ (p - 1) / 2 then 1 else -1

/-- Gauss 引理的 `μ`：`a, 2a, …, ma`（`m = (p−1)/2`）的最小正剩餘中
    大於 `m` 的個數。 -/
def gaussMu (p a : Nat) : Nat :=
  sumTo (fun i => if (p - 1) / 2 < ((i + 1) * a) % p then 1 else 0) ((p - 1) / 2)

theorem prodToZ_mul (f g : Nat → Int) : ∀ n,
    prodToZ (fun k => f k * g k) n = prodToZ f n * prodToZ g n
  | 0 => by simp [prodToZ]
  | n + 1 => by
    show prodToZ (fun k => f k * g k) n * (f n * g n)
        = (prodToZ f n * f n) * (prodToZ g n * g n)
    rw [prodToZ_mul f g n]; grind

theorem prodToZ_const (c : Int) : ∀ n, prodToZ (fun _ => c) n = c ^ n
  | 0 => by simp [prodToZ]
  | n + 1 => by
    show prodToZ (fun _ => c) n * c = c ^ (n + 1)
    rw [prodToZ_const c n, Int.pow_succ]

theorem prodToZ_natCast (f : Nat → Nat) : ∀ n,
    prodToZ (fun k => (f k : Int)) n = (prodTo f n : Int)
  | 0 => rfl
  | n + 1 => by
    show prodToZ (fun k => (f k : Int)) n * (f n : Int) = ((prodTo f n * f n : Nat) : Int)
    rw [prodToZ_natCast f n, Int.natCast_mul]

/-- 逐項同餘 ⇒ 乘積同餘（整數）。 -/
theorem prodToZ_congr_mod {p : Nat} {f g : Nat → Int} :
    ∀ n, (∀ k, k < n → (p : Int) ∣ f k - g k) →
      (p : Int) ∣ prodToZ f n - prodToZ g n
  | 0, _ => by simp [prodToZ]
  | n + 1, h => by
    have ih := prodToZ_congr_mod n (fun k hk => h k (by omega))
    have hn := h n (Nat.lt_succ_self n)
    show (p : Int) ∣ prodToZ f n * f n - prodToZ g n * g n
    have e : prodToZ f n * f n - prodToZ g n * g n
        = (prodToZ f n - prodToZ g n) * f n + prodToZ g n * (f n - g n) := by grind
    rw [e]
    exact Int.dvd_add (dvd_mul_right_int ih _) (dvd_mul_left_int hn _)

/-- `∏ (−1)^{eₖ} = (−1)^{Σ eₖ}`。 -/
theorem prodToZ_neg_one_pow (e : Nat → Nat) : ∀ n,
    prodToZ (fun k => (-1 : Int) ^ e k) n = (-1 : Int) ^ sumTo e n
  | 0 => rfl
  | n + 1 => by
    show prodToZ (fun k => (-1 : Int) ^ e k) n * (-1 : Int) ^ e n
        = (-1 : Int) ^ (sumTo e n + e n)
    rw [prodToZ_neg_one_pow e n, Int.pow_add]

theorem neg_one_pow_cases (n : Nat) :
    (-1 : Int) ^ n = 1 ∨ (-1 : Int) ^ n = -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [Int.pow_succ]
    rcases ih with h | h <;> rw [h]
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)

/-- 質數不整除乘積（每因子都不被整除時）。 -/
theorem prodTo_not_dvd {p : Nat} (hp : Prime p) {f : Nat → Nat} :
    ∀ n, (∀ k, k < n → ¬ p ∣ f k) → ¬ p ∣ prodTo f n
  | 0, _ => by
    show ¬ p ∣ 1
    intro h
    have := Nat.le_of_dvd (by omega) h
    have := hp.left; omega
  | n + 1, h => by
    show ¬ p ∣ prodTo f n * f n
    intro hd
    cases euclid_lemma hp hd with
    | inl h1 => exact prodTo_not_dvd hp n (fun k hk => h k (by omega)) h1
    | inr h1 => exact h n (Nat.lt_succ_self n) h1

/-- `1 ≤ k ≤ (p−1)/2`、`p ∤ a` ⇒ `(k·a) mod p ≠ 0`。 -/
theorem mul_mod_ne_zero {p a k : Nat} (hp : Prime p) (h2 : p ≠ 2)
    (ha : ¬ p ∣ a) (hk1 : 1 ≤ k) (hk2 : k ≤ (p - 1) / 2) :
    (k * a) % p ≠ 0 := by
  intro h0
  have hd : p ∣ k * a := Nat.dvd_iff_mod_eq_zero.mpr h0
  cases euclid_lemma hp hd with
  | inl h =>
    have hle := Nat.le_of_dvd hk1 h
    have hodd := odd_of_prime hp h2
    omega
  | inr h => exact ha h

/-- 摺疊剩餘落在 `[1, (p−1)/2]`。 -/
theorem foldRes_bounds {p a k : Nat} (hp : Prime p) (h2 : p ≠ 2)
    (ha : ¬ p ∣ a) (hk1 : 1 ≤ k) (hk2 : k ≤ (p - 1) / 2) :
    1 ≤ foldRes p a k ∧ foldRes p a k ≤ (p - 1) / 2 := by
  have hp2 := hp.left
  have hodd := odd_of_prime hp h2
  have hr0 := mul_mod_ne_zero hp h2 ha hk1 hk2
  have hrp : (k * a) % p < p := Nat.mod_lt _ (by omega)
  unfold foldRes
  by_cases h : (k * a) % p ≤ (p - 1) / 2
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h]; omega

/-- `k·a ≡ sign · foldRes (mod p)`。 -/
theorem foldRes_congr (p a k : Nat) (hp : 2 ≤ p) :
    (p : Int) ∣ ((k * a : Nat) : Int) - signZ p a k * (foldRes p a k : Int) := by
  obtain ⟨q, hq⟩ : ∃ q, k * a = p * q + (k * a) % p :=
    ⟨k * a / p, by have := Nat.div_add_mod (k * a) p; omega⟩
  unfold signZ foldRes
  by_cases h : (k * a) % p ≤ (p - 1) / 2
  · rw [ite_eq_left h, ite_eq_left h]
    refine ⟨q, ?_⟩
    rw [show ((k * a : Nat) : Int) = (p : Int) * q + ((k * a) % p : Nat) from by
      exact_mod_cast hq]
    grind
  · rw [ite_eq_right h, ite_eq_right h]
    have hrp : (k * a) % p ≤ p := Nat.le_of_lt (Nat.mod_lt _ (by omega))
    have hcast : ((p - (k * a) % p : Nat) : Int) = (p : Int) - ((k * a) % p : Nat) := by
      rw [Int.ofNat_sub hrp]
    refine ⟨q + 1, ?_⟩
    rw [hcast, show ((k * a : Nat) : Int) = (p : Int) * q + ((k * a) % p : Nat) from by
      exact_mod_cast hq]
    push_cast
    grind

/-- 摺疊剩餘在 `k = 1, …, m` 上單射。 -/
theorem foldRes_inj {p a : Nat} (hp : Prime p) (h2 : p ≠ 2) (ha : ¬ p ∣ a)
    {i j : Nat} (hi : i < (p - 1) / 2) (hj : j < (p - 1) / 2)
    (h : foldRes p a (i + 1) = foldRes p a (j + 1)) : i = j := by
  have hp2 := hp.left
  have hodd := odd_of_prime hp h2
  have hci := foldRes_congr p a (i + 1) hp2
  have hcj := foldRes_congr p a (j + 1) hp2
  -- 符號相同 ⇒ p ∣ (i − j)·a；符號不同 ⇒ p ∣ (i + j + 2)·a
  by_cases hs : signZ p a (i + 1) = signZ p a (j + 1)
  · have hd : (p : Int) ∣ ((i : Int) - j) * a := by
      have hsub := Int.dvd_sub hci hcj
      have e : (((i + 1) * a : Nat) : Int) - signZ p a (i + 1) * (foldRes p a (i + 1) : Int)
          - ((((j + 1) * a : Nat) : Int)
            - signZ p a (j + 1) * (foldRes p a (j + 1) : Int))
          = ((i : Int) - j) * a := by
        rw [← hs, h]; push_cast; grind
      rwa [e] at hsub
    cases prime_dvd_mul_int hp hd with
    | inl h1 =>
      -- `p ∣ i − j` 且 `|i − j| < p` ⇒ `i = j`
      by_cases hij : i = j
      · exact hij
      · exfalso
        have hpos : 0 < ((i : Int) - j).natAbs := by
          rw [Int.natAbs_pos]
          intro h0
          apply hij
          have : (i : Int) = j := by omega
          exact_mod_cast this
        have hlt : ((i : Int) - j).natAbs < p := by
          have hi' : (i : Int) < p := by exact_mod_cast (by omega : i < p)
          have hj' : (j : Int) < p := by exact_mod_cast (by omega : j < p)
          omega
        have hle := Nat.le_of_dvd hpos (Int.ofNat_dvd_left.mp h1)
        omega
    | inr h1 => exact absurd (Int.ofNat_dvd_left.mp h1) ha
  · exfalso
    -- 符號一正一負
    have hsign : ∀ k, signZ p a k = 1 ∨ signZ p a k = -1 := by
      intro k
      unfold signZ
      by_cases hc : (k * a) % p ≤ (p - 1) / 2 <;> simp [hc]
    have hadd : (p : Int) ∣ ((i + j + 2 : Nat) : Int) * a := by
      have hsum := Int.dvd_add hci hcj
      have e : (((i + 1) * a : Nat) : Int) - signZ p a (i + 1) * (foldRes p a (i + 1) : Int)
          + ((((j + 1) * a : Nat) : Int)
            - signZ p a (j + 1) * (foldRes p a (j + 1) : Int))
          = ((i + j + 2 : Nat) : Int) * a := by
        rcases hsign (i + 1) with hsi | hsi <;> rcases hsign (j + 1) with hsj | hsj
        · exact absurd (hsi.trans hsj.symm) hs
        · rw [hsi, hsj, h]; push_cast; grind
        · rw [hsi, hsj, h]; push_cast; grind
        · exact absurd (hsi.trans hsj.symm) hs
      rwa [e] at hsum
    cases prime_dvd_mul_int hp hadd with
    | inl h1 =>
      have hle := Nat.le_of_dvd (by omega : 0 < i + j + 2)
        (Int.ofNat_dvd_left.mp h1)
      omega
    | inr h1 => exact absurd (Int.ofNat_dvd_left.mp h1) ha

/-- **摺疊剩餘是 `1, …, m` 的排列**。 -/
theorem foldRes_perm {p a : Nat} (hp : Prime p) (h2 : p ≠ 2) (ha : ¬ p ∣ a) :
    ((List.range ((p - 1) / 2)).map (fun i => foldRes p a (i + 1))).Perm
      ((List.range ((p - 1) / 2)).map (fun i => i + 1)) := by
  have hp2 := hp.left
  have hodd := odd_of_prime hp h2
  apply perm_of_nodup_subset_length
  · apply nodup_map_inj_on _ List.nodup_range
    intro x hx y hy hxy
    exact foldRes_inj hp h2 ha (List.mem_range.mp hx) (List.mem_range.mp hy) hxy
  · apply nodup_map_inj_on _ List.nodup_range
    intro x _ y _ hxy; omega
  · simp
  · intro x hx
    rw [List.mem_map] at hx ⊢
    obtain ⟨i, hi, rfl⟩ := hx
    have hi' := List.mem_range.mp hi
    obtain ⟨hb1, hb2⟩ := foldRes_bounds (k := i + 1) hp h2 ha (by omega) (by omega)
    exact ⟨foldRes p a (i + 1) - 1, List.mem_range.mpr (by omega), by omega⟩

/-- 摺疊剩餘的乘積 = `1 · 2 · ⋯ · m`。 -/
theorem foldRes_prod {p a : Nat} (hp : Prime p) (h2 : p ≠ 2) (ha : ¬ p ∣ a) :
    prodTo (fun i => foldRes p a (i + 1)) ((p - 1) / 2)
      = prodTo (fun i => i + 1) ((p - 1) / 2) := by
  rw [prodTo_eq_list_prod, prodTo_eq_list_prod]
  exact perm_prod_eq (foldRes_perm hp h2 ha)

/-- 摺疊剩餘的和 = `1 + 2 + ⋯ + m`。 -/
theorem foldRes_sum {p a : Nat} (hp : Prime p) (h2 : p ≠ 2) (ha : ¬ p ∣ a) :
    sumTo (fun i => foldRes p a (i + 1)) ((p - 1) / 2)
      = sumTo (fun i => i + 1) ((p - 1) / 2) := by
  rw [sumTo_eq_list_sum, sumTo_eq_list_sum]
  exact perm_sum_eq (foldRes_perm hp h2 ha)

/-- **Gauss 引理**：奇質數 `p`、`p ∤ a` ⇒ `(a/p) = (−1)^μ`，
    `μ = gaussMu p a` 為 `a, 2a, …, ma` 剩餘大於 `m = (p−1)/2` 的個數。 -/
theorem gauss_lemma {p a : Nat} (hp : Prime p) (h2 : p ≠ 2) (ha : ¬ p ∣ a) :
    legendre p a = (-1 : Int) ^ gaussMu p a := by
  have hp2 := hp.left
  have hodd := odd_of_prime hp h2
  -- 乘積同餘：`aᵐ · m! ≡ (−1)^μ · m! (mod p)`
  have hprod : (p : Int) ∣ (a : Int) ^ ((p - 1) / 2)
        * (prodTo (fun i => i + 1) ((p - 1) / 2) : Int)
      - (-1 : Int) ^ gaussMu p a
        * (prodTo (fun i => i + 1) ((p - 1) / 2) : Int) := by
    have hcong := prodToZ_congr_mod ((p - 1) / 2)
      (f := fun i => (((i + 1) * a : Nat) : Int))
      (g := fun i => signZ p a (i + 1) * (foldRes p a (i + 1) : Int))
      (fun i _ => foldRes_congr p a (i + 1) hp2)
    have hleft : prodToZ (fun i => (((i + 1) * a : Nat) : Int)) ((p - 1) / 2)
        = (a : Int) ^ ((p - 1) / 2)
          * (prodTo (fun i => i + 1) ((p - 1) / 2) : Int) := by
      have e : (fun i => (((i + 1) * a : Nat) : Int))
          = fun i => ((i + 1 : Nat) : Int) * (a : Int) := by
        funext i; push_cast; grind
      rw [e, prodToZ_mul, prodToZ_natCast, prodToZ_const]
      grind
    have hright : prodToZ (fun i => signZ p a (i + 1) * (foldRes p a (i + 1) : Int))
          ((p - 1) / 2)
        = (-1 : Int) ^ gaussMu p a
          * (prodTo (fun i => i + 1) ((p - 1) / 2) : Int) := by
      rw [prodToZ_mul, prodToZ_natCast, foldRes_prod hp h2 ha]
      congr 1
      -- `∏ sign = (−1)^μ`
      unfold gaussMu
      rw [← prodToZ_neg_one_pow]
      apply prodToZ_congr
      intro i _
      unfold signZ
      by_cases hc : ((i + 1) * a) % p ≤ (p - 1) / 2
      · rw [ite_eq_left hc, ite_eq_right (by omega)]; rfl
      · rw [ite_eq_right hc, ite_eq_left (by omega)]; rfl
    rwa [hleft, hright] at hcong
  -- 消去 `m!`
  have hfact : ¬ (p : Int) ∣ (prodTo (fun i => i + 1) ((p - 1) / 2) : Int) := by
    intro hd
    have hd' : p ∣ prodTo (fun i => i + 1) ((p - 1) / 2) :=
      Int.ofNat_dvd_left.mp hd
    exact prodTo_not_dvd hp _ (fun i hi hdvd => by
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega) hd'
  have hcancel : (p : Int) ∣ (a : Int) ^ ((p - 1) / 2) - (-1 : Int) ^ gaussMu p a := by
    have e : (a : Int) ^ ((p - 1) / 2)
          * (prodTo (fun i => i + 1) ((p - 1) / 2) : Int)
        - (-1 : Int) ^ gaussMu p a
          * (prodTo (fun i => i + 1) ((p - 1) / 2) : Int)
        = ((a : Int) ^ ((p - 1) / 2) - (-1 : Int) ^ gaussMu p a)
          * (prodTo (fun i => i + 1) ((p - 1) / 2) : Int) := by grind
    rw [e] at hprod
    cases prime_dvd_mul_int hp hprod with
    | inl h => exact h
    | inr h => exact absurd h hfact
  -- 與 Euler 判準比較
  have hleg := legendre_congr hp h2 (a := a)
  have hdiff : (p : Int) ∣ legendre p a - (-1 : Int) ^ gaussMu p a := by
    have := Int.dvd_sub hleg hcancel
    rw [show (a : Int) ^ ((p - 1) / 2) - legendre p a
        - ((a : Int) ^ ((p - 1) / 2) - (-1 : Int) ^ gaussMu p a)
        = (-1 : Int) ^ gaussMu p a - legendre p a by grind] at this
    obtain ⟨k, hk⟩ := this
    exact ⟨-k, by grind⟩
  have hval : legendre p a = 1 ∨ legendre p a = -1 := by
    unfold legendre
    have h0 : a % p ≠ 0 := fun h => ha (Nat.dvd_iff_mod_eq_zero.mpr h)
    by_cases h1 : a ^ ((p - 1) / 2) % p = 1 <;> simp [h0, h1]
  have hp3 : 3 ≤ p := by omega
  rcases hval with h | h <;> rcases neg_one_pow_cases (gaussMu p a) with h' | h' <;>
    rw [h, h'] at hdiff ⊢
  · exfalso
    have := eq_zero_of_dvd_small hp3 hdiff (by omega) (by omega)
    omega
  · exfalso
    have := eq_zero_of_dvd_small hp3 hdiff (by omega) (by omega)
    omega

end NumberTheory

end Minilib

#print axioms Minilib.NumberTheory.euler_criterion
#print axioms Minilib.NumberTheory.legendre_mul
#print axioms Minilib.NumberTheory.gauss_lemma
