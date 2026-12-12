/-
# Minilib.Bertrand

**Bertrand 假設**（Erdős 證明）：`n ≥ 1` ⇒ 存在質數 `n < p ≤ 2n`。
**零新增公理**（僅白名單 `em`、`Classical.choice` 與標準公理），
依賴 `BertrandPrep`（`primorial n < 4ⁿ`、`vp` 賦值界）。

證明梗概（`n ≥ 200`，`n < 200` 用質數鏈 `2,3,5,7,13,23,43,83,163,167,199,211`）：
假設 `(n, 2n]` 無質數。把 `C(2n,n)` 的質因數分解依質數分組，
`C(2n,n) = ∏_{p≤2n} p^{count}`，逐項估計：
`p ≤ √(2n)` 時 `p^count ≤ 2n`，且這種質數至多 `√(2n)/2 + 1` 個
（偶數 `≥ 4` 不是質數的配對論證）；
`√(2n) < p ≤ 2n/3` 時 `count ≤ 1`，乘積不超過 `primorial (2n/3) < 4^{2n/3}`；
`2n/3 < p ≤ n` 時 `count = 0`；`n < p ≤ 2n` 由假設不存在。
於是 `4ⁿ ≤ (2n+1)·C(2n,n) < (2n+1)(2n)^{√(2n)/2+1}·4^{2n/3}`，
但解析界 `(2n+1)(2n)^{√(2n)/2+1} < 4^{n-2n/3}`（`n ≥ 200`）給出矛盾。
-/

import Minilib.BertrandPrep

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

open Binomial

/-! ## 質因數分解依質數分組 -/

/-- 把串列中所有 `p` 提出：`prodL L = p^{count} · prodL (L \ {p})`。 -/
theorem prodL_eq_pow_count_mul_filter (p : Nat) : ∀ L : List Nat,
    prodL L = p ^ (L.count p) * prodL (L.filter (fun q => decide (q ≠ p)))
  | [] => rfl
  | a :: L => by
    by_cases hap : a = p
    · subst hap
      show a * prodL L = a ^ ((a :: L).count a)
          * prodL ((a :: L).filter (fun q => decide (q ≠ a)))
      rw [List.count_cons_self]
      have hfilter : (a :: L).filter (fun q => decide (q ≠ a))
          = L.filter (fun q => decide (q ≠ a)) := by simp [List.filter]
      rw [hfilter, prodL_eq_pow_count_mul_filter a L, Nat.pow_succ]
      ac_rfl
    · show a * prodL L = p ^ ((a :: L).count p)
          * prodL ((a :: L).filter (fun q => decide (q ≠ p)))
      rw [List.count_cons_of_ne hap]
      have hfilter : (a :: L).filter (fun q => decide (q ≠ p))
          = a :: L.filter (fun q => decide (q ≠ p)) := by
        simp [List.filter, hap]
      rw [hfilter, prodL_eq_pow_count_mul_filter p L]
      show a * (p ^ L.count p * prodL (L.filter (fun q => decide (q ≠ p))))
          = p ^ L.count p * (a * prodL (L.filter (fun q => decide (q ≠ p))))
      ac_rfl

theorem count_filter_of_ne {p q : Nat} (h : p ≠ q) : ∀ L : List Nat,
    (L.filter (fun x => decide (x ≠ q))).count p = L.count p
  | [] => rfl
  | a :: L => by
    by_cases haq : a = q
    · subst haq
      have hfilter : (a :: L).filter (fun x => decide (x ≠ a))
          = L.filter (fun x => decide (x ≠ a)) := by simp [List.filter]
      rw [hfilter, count_filter_of_ne h L, List.count_cons_of_ne (Ne.symm h)]
    · have hfilter : (a :: L).filter (fun x => decide (x ≠ q))
          = a :: L.filter (fun x => decide (x ≠ q)) := by
        simp [List.filter, haq]
      rw [hfilter]
      by_cases hap : a = p
      · subst hap
        rw [List.count_cons_self, List.count_cons_self, count_filter_of_ne h L]
      · rw [List.count_cons_of_ne hap, List.count_cons_of_ne hap,
          count_filter_of_ne h L]

/-- **分組**：元素皆 `< N` 的串列乘積 `= ∏_{p<N} p^{count p L}`。 -/
theorem prodL_count_genProd : ∀ (N : Nat) (L : List Nat),
    (∀ x ∈ L, x < N) → prodL L = genProd (fun p => p ^ (L.count p)) N
  | 0, [], _ => rfl
  | 0, a :: _, h => absurd (h a List.mem_cons_self) (by omega)
  | N + 1, L, hL => by
    show prodL L = N ^ (L.count N) * genProd (fun p => p ^ (L.count p)) N
    rw [prodL_eq_pow_count_mul_filter N L]
    congr 1
    rw [prodL_count_genProd N (L.filter (fun q => decide (q ≠ N)))
      (fun x hx => by
        have hxL : x ∈ L := (List.mem_filter.mp hx).left
        have hxne : x ≠ N := of_decide_eq_true (List.mem_filter.mp hx).right
        have := hL x hxL
        omega)]
    exact genProd_congr (fun p hp =>
      by rw [count_filter_of_ne (show p ≠ N by omega) L])

/-- 串列元素整除串列乘積。 -/
theorem prodL_dvd_of_mem {p : Nat} : ∀ {L : List Nat}, p ∈ L → p ∣ prodL L
  | [], h => absurd h List.not_mem_nil
  | a :: L, h => by
    cases List.mem_cons.mp h with
    | inl hap => rw [hap]; exact Nat.dvd_mul_right a (prodL L)
    | inr hmem =>
      exact Nat.dvd_trans (prodL_dvd_of_mem hmem) (Nat.dvd_mul_left (prodL L) a)

/-! ## 小質數個數的配對界 -/

/-- **`∏_{k≤s} [k 質數 ? c : 1] ≤ c^{s/2+1}`**（`c ≥ 1`）：
相鄰兩數中至少一個是偶數 `≥ 4`（`s ≥ 4` 時），故不是質數。 -/
theorem genProd_primeB_le_pow {c : Nat} (hc : 1 ≤ c) : ∀ s,
    genProd (fun k => if primeB k = true then c else 1) (s + 1) ≤ c ^ (s / 2 + 1) := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
    have hfactor : ∀ k, (if primeB k = true then c else 1) ≤ c := by
      intro k
      by_cases hb : primeB k = true <;> simp [hb, hc]
    cases Nat.lt_or_ge s 4 with
    | inl hlt =>
      have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
      have hb0 : primeB 0 = false := by decide
      have hb1 : primeB 1 = false := by decide
      have hb2 : primeB 2 = true := by decide
      have hb3 : primeB 3 = true := by decide
      cases hs with
      | inl h => rw [h]; simp [genProd, hb0, hc]
      | inr hs =>
      cases hs with
      | inl h => rw [h]; simp [genProd, hb0, hb1, hc]
      | inr hs =>
      cases hs with
      | inl h =>
        rw [h]
        show (if primeB 2 = true then c else 1)
            * ((if primeB 1 = true then c else 1)
              * ((if primeB 0 = true then c else 1) * 1)) ≤ c ^ (2 / 2 + 1)
        simp [hb0, hb1, hb2, Nat.pow_two]
        have : c ≤ c * c := Nat.le_mul_of_pos_right c (by omega)
        omega
      | inr h =>
        rw [h]
        show (if primeB 3 = true then c else 1)
            * ((if primeB 2 = true then c else 1)
              * ((if primeB 1 = true then c else 1)
                * ((if primeB 0 = true then c else 1) * 1))) ≤ c ^ (3 / 2 + 1)
        simp [hb0, hb1, hb2, hb3, Nat.pow_two]
    | inr hge =>
      obtain ⟨s', hs'⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
      subst hs'
      have hih := ih s' (by omega)
      have hpair : (if primeB (s' + 2) = true then c else 1)
          * (if primeB (s' + 1) = true then c else 1) ≤ c := by
        by_cases heven : 2 ∣ s' + 1
        · have hnot : primeB (s' + 1) = false :=
            primeB_even_ge_four (by omega) heven
          simp [hnot, hfactor (s' + 2)]
        · have heven2 : 2 ∣ s' + 2 := by omega
          have hnot : primeB (s' + 2) = false :=
            primeB_even_ge_four (by omega) heven2
          simp [hnot, hfactor (s' + 1)]
      show (if primeB (s' + 2) = true then c else 1)
          * ((if primeB (s' + 1) = true then c else 1)
            * genProd (fun k => if primeB k = true then c else 1) (s' + 1))
          ≤ c ^ ((s' + 2) / 2 + 1)
      have hexp : (s' + 2) / 2 + 1 = (s' / 2 + 1) + 1 := by omega
      rw [hexp, Nat.pow_succ]
      calc (if primeB (s' + 2) = true then c else 1)
            * ((if primeB (s' + 1) = true then c else 1)
              * genProd (fun k => if primeB k = true then c else 1) (s' + 1))
          = ((if primeB (s' + 2) = true then c else 1)
              * (if primeB (s' + 1) = true then c else 1))
            * genProd (fun k => if primeB k = true then c else 1) (s' + 1) := by
            ac_rfl
        _ ≤ c * c ^ (s' / 2 + 1) := Nat.mul_le_mul hpair hih
        _ = c ^ (s' / 2 + 1) * c := Nat.mul_comm _ _

/-! ## 解析界（`n ≥ 200`） -/

/-- `s ≥ 20` ⇒ `s + 1 ≤ 2^{s/4}`（四步歸納）。 -/
theorem succ_le_two_pow_div_four : ∀ s, 20 ≤ s → s + 1 ≤ 2 ^ (s / 4) := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
    intro hs
    cases Nat.lt_or_ge s 24 with
    | inl hlt =>
      have : s = 20 ∨ s = 21 ∨ s = 22 ∨ s = 23 := by omega
      cases this with
      | inl h => rw [h]; decide
      | inr this =>
      cases this with
      | inl h => rw [h]; decide
      | inr this =>
      cases this with
      | inl h => rw [h]; decide
      | inr h => rw [h]; decide
    | inr hge =>
      have hih := ih (s - 4) (by omega) (by omega)
      have hdiv : (s - 4) / 4 = s / 4 - 1 := by omega
      rw [hdiv] at hih
      have hpow : 2 ^ (s / 4) = 2 ^ (s / 4 - 1) * 2 := by
        conv => lhs; rw [show s / 4 = (s / 4 - 1) + 1 by omega, Nat.pow_succ]
      have hge4 : 4 ≤ 2 ^ (s / 4 - 1) := by
        have h1 : (2 : Nat) ^ 2 ≤ 2 ^ (s / 4 - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      omega

/-- **解析界**：`n ≥ 200` ⇒
`(2n+1)(2n)^{√(2n)/2+1} < 4^{n-2n/3}`。 -/
theorem analytic_bound {n : Nat} (hn : 200 ≤ n) :
    (n + n + 1) * (n + n) ^ (Nat.sqrt (n + n) / 2 + 1)
      < 4 ^ (n - (2 * n) / 3) := by
  generalize hs : Nat.sqrt (n + n) = s
  have hs_sq : s * s ≤ n + n := by
    rw [← hs]; exact Nat.sqrt_le (n + n)
  have hlt_sq : n + n < (s + 1) * (s + 1) := by
    rw [← hs]; exact Nat.lt_succ_sqrt (n + n)
  have hs20 : 20 ≤ s := by
    apply by_contra
    intro hcon
    have hle : (s + 1) * (s + 1) ≤ 20 * 20 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hbase : s + 1 ≤ 2 ^ (s / 4) := succ_le_two_pow_div_four s hs20
  have hstep1 : (n + n + 1) * (n + n) ^ (s / 2 + 1) ≤ (s + 1) ^ (s + 4) := by
    have h1 : n + n + 1 ≤ (s + 1) ^ 2 := by
      rw [Nat.pow_two]; omega
    have h2 : (n + n) ^ (s / 2 + 1) ≤ (s + 1) ^ (2 * (s / 2 + 1)) := by
      have hle : (n + n) ^ (s / 2 + 1) ≤ ((s + 1) * (s + 1)) ^ (s / 2 + 1) :=
        Nat.pow_le_pow_left (by omega) _
      have he : ((s + 1) * (s + 1)) ^ (s / 2 + 1)
          = (s + 1) ^ (2 * (s / 2 + 1)) := by
        rw [← Nat.pow_two, ← Nat.pow_mul]
      rwa [he] at hle
    calc (n + n + 1) * (n + n) ^ (s / 2 + 1)
        ≤ (s + 1) ^ 2 * (s + 1) ^ (2 * (s / 2 + 1)) := Nat.mul_le_mul h1 h2
      _ = (s + 1) ^ (2 + 2 * (s / 2 + 1)) := by rw [← Nat.pow_add]
      _ ≤ (s + 1) ^ (s + 4) :=
          Nat.pow_le_pow_right (by omega) (by omega)
  have hstep2 : (s + 1) ^ (s + 4) ≤ 2 ^ ((s / 4) * (s + 4)) := by
    have hle := Nat.pow_le_pow_left hbase (s + 4)
    rwa [← Nat.pow_mul] at hle
  have hexp : (s / 4) * (s + 4) < 2 * (n - (2 * n) / 3) := by
    have he3 : n ≤ 3 * (n - (2 * n) / 3) := by omega
    have h2s : 2 * s < n - (2 * n) / 3 := by
      apply by_contra
      intro hcon
      have h13 : s * 13 ≤ s * s := Nat.mul_le_mul_left s (by omega)
      omega
    have hA : 4 * ((s / 4) * (s + 4)) ≤ s * s + 4 * s := by
      calc 4 * ((s / 4) * (s + 4)) = (4 * (s / 4)) * (s + 4) := by
            rw [Nat.mul_assoc]
        _ ≤ s * (s + 4) := Nat.mul_le_mul_right (s + 4) (Nat.mul_div_le s 4)
        _ = s * s + 4 * s := by
            rw [Nat.mul_add, Nat.mul_comm s 4]
    omega
  have hstep3 : 2 ^ ((s / 4) * (s + 4)) < 4 ^ (n - (2 * n) / 3) := by
    have he : (4 : Nat) ^ (n - (2 * n) / 3) = 2 ^ (2 * (n - (2 * n) / 3)) := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
    rw [he]
    exact Nat.pow_lt_pow_right (by omega) hexp
  exact Nat.lt_of_le_of_lt (Nat.le_trans hstep1 hstep2) hstep3

/-! ## 組裝：無質數假設下的中央係數上界 -/

/-- 平移後的區間質數乘積不超過 `primorial m`（`s ≤ m`）。 -/
theorem shifted_interval_le_primorial {s m N : Nat} (hsm : s ≤ m) :
    genProd (fun k => if primeB (s + 1 + k) = true ∧ s + 1 + k ≤ m
      then s + 1 + k else 1) N ≤ primorial m := by
  have hf1 : ∀ k, 1 ≤ (if primeB (s + 1 + k) = true ∧ s + 1 + k ≤ m
      then s + 1 + k else 1) := by
    intro k
    by_cases hc : primeB (s + 1 + k) = true ∧ s + 1 + k ≤ m
    · simp [hc]
      omega
    · simp [hc]
  have hle_range : genProd (fun k => if primeB (s + 1 + k) = true ∧ s + 1 + k ≤ m
        then s + 1 + k else 1) N
      ≤ genProd (fun k => if primeB (s + 1 + k) = true ∧ s + 1 + k ≤ m
        then s + 1 + k else 1) (m - s) := by
    cases Nat.lt_or_ge N (m - s) with
    | inl hlt => exact genProd_le_of_le hf1 (by omega)
    | inr hge =>
      have heq : genProd (fun k => if primeB (s + 1 + k) = true ∧ s + 1 + k ≤ m
            then s + 1 + k else 1) N
          = genProd (fun k => if primeB (s + 1 + k) = true ∧ s + 1 + k ≤ m
            then s + 1 + k else 1) (m - s) := by
        conv => lhs; rw [show N = (m - s) + (N - (m - s)) by omega, genProd_split]
        have htail : genProd (fun k => if primeB (s + 1 + (m - s + k)) = true
              ∧ s + 1 + (m - s + k) ≤ m then s + 1 + (m - s + k) else 1)
            (N - (m - s)) = 1 :=
          genProd_eq_one (fun k _ => by
            have hnot : ¬ (primeB (s + 1 + (m - s + k)) = true
                ∧ s + 1 + (m - s + k) ≤ m) := by
              intro hc; omega
            simp [hnot])
        show genProd (fun k => if primeB (s + 1 + k) = true ∧ s + 1 + k ≤ m
              then s + 1 + k else 1) (m - s)
            * genProd (fun k => if primeB (s + 1 + (m - s + k)) = true
              ∧ s + 1 + (m - s + k) ≤ m then s + 1 + (m - s + k) else 1)
              (N - (m - s))
            = genProd (fun k => if primeB (s + 1 + k) = true ∧ s + 1 + k ≤ m
              then s + 1 + k else 1) (m - s)
        rw [htail, Nat.mul_one]
      exact Nat.le_of_eq heq
  have hprim : primorial m
      = genProd (fun q => if primeB q = true ∧ q ≤ m then q else 1) (s + 1)
        * genProd (fun k => if primeB (s + 1 + k) = true ∧ s + 1 + k ≤ m
            then s + 1 + k else 1) (m - s) := by
    unfold primorial
    have hcongr : genProd primeFactor (m + 1)
        = genProd (fun q => if primeB q = true ∧ q ≤ m then q else 1) (m + 1) := by
      apply genProd_congr
      intro q hq
      by_cases hb : primeB q = true
      · simp [primeFactor, hb, show q ≤ m by omega]
      · simp [primeFactor, hb]
    rw [hcongr, show m + 1 = (s + 1) + (m - s) by omega, genProd_split]
  rw [hprim]
  have hpos : 1 ≤ genProd (fun q => if primeB q = true ∧ q ≤ m then q else 1)
      (s + 1) :=
    genProd_pos (fun q => by
      by_cases hc : primeB q = true ∧ q ≤ m
      · have hq := (prime_of_primeB hc.left).left
        simp [hc]
        omega
      · simp [hc]) (s + 1)
  calc genProd (fun k => if primeB (s + 1 + k) = true ∧ s + 1 + k ≤ m
          then s + 1 + k else 1) N
      ≤ genProd (fun k => if primeB (s + 1 + k) = true ∧ s + 1 + k ≤ m
          then s + 1 + k else 1) (m - s) := hle_range
    _ = 1 * genProd (fun k => if primeB (s + 1 + k) = true ∧ s + 1 + k ≤ m
          then s + 1 + k else 1) (m - s) := (Nat.one_mul _).symm
    _ ≤ genProd (fun q => if primeB q = true ∧ q ≤ m then q else 1) (s + 1)
          * genProd (fun k => if primeB (s + 1 + k) = true ∧ s + 1 + k ≤ m
            then s + 1 + k else 1) (m - s) :=
        Nat.mul_le_mul hpos (Nat.le_refl _)

/-- 逐質因數界：`C(2n,n)` 的質因數分解中，小質數（`≤ √(2n)`）的冪
`≤ 2n`、中質數（`≤ 2n/3`）至多一次方、大質數不出現。 -/
private theorem factor_le {n s : Nat} {L : List Nat} (hn : 200 ≤ n)
    (hlt_sq : n + n < (s + 1) * (s + 1))
    (hno : ∀ p, Prime p → n < p → p ≤ 2 * n → False)
    (hLprime : ∀ p ∈ L, Prime p)
    (hLprod : prodL L = choose (n + n) n)
    (hmem_le : ∀ p ∈ L, p ≤ n + n) :
    ∀ p, p ^ (L.count p)
      ≤ (if primeB p = true then
          (if p ≤ s then n + n else if p ≤ (2 * n) / 3 then p else 1)
        else 1) := by
  intro p
  by_cases hb : primeB p = true
  · have hp : Prime p := prime_of_primeB hb
    have hcount_vp : L.count p ≤ vp p (choose (n + n) n) := by
      apply le_vp_of_pow_dvd hp.left (choose_pos (by omega))
      rw [← hLprod, prodL_eq_pow_count_mul_filter p L]
      exact Nat.dvd_mul_right _ _
    by_cases hps : p ≤ s
    · simp only [hb, hps, ↓reduceIte]
      exact Nat.le_trans
        (Nat.pow_le_pow_right (by have := hp.left; omega) hcount_vp)
        (vp_choose_pow_le hp (by omega))
    · by_cases hpm : p ≤ (2 * n) / 3
      · simp only [hb, hps, hpm, ↓reduceIte]
        have hpp : n + n < p * p := by
          have h1 : (s + 1) * (s + 1) ≤ p * p :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
        have hcount1 : L.count p ≤ 1 :=
          Nat.le_trans hcount_vp (vp_choose_le_one hp (by omega) hpp)
        calc p ^ (L.count p) ≤ p ^ 1 :=
              Nat.pow_le_pow_right (by have := hp.left; omega) hcount1
          _ = p := Nat.pow_one p
      · simp only [hb, hps, hpm, ↓reduceIte]
        have hcount0 : L.count p = 0 := by
          by_cases hpn : p ≤ n
          · have hv0 : vp p (choose (n + n) n) = 0 :=
              vp_choose_eq_zero hp (by omega) hpn (by omega)
            omega
          · apply List.count_eq_zero_of_not_mem
            intro hpL
            have := hmem_le p hpL
            exact hno p hp (by omega) (by omega)
        rw [hcount0]; simp
  · simp only [hb]
    have hcount0 : L.count p = 0 := by
      apply List.count_eq_zero_of_not_mem
      intro hpL
      exact hb (primeB_of_prime (hLprime p hpL))
    rw [hcount0]; simp

/-- **上界**：`n ≥ 200` 且 `(n, 2n]` 無質數 ⇒
`C(2n,n) ≤ (2n)^{√(2n)/2+1} · primorial (2n/3)`。 -/
theorem choose_le_of_no_prime {n : Nat} (hn : 200 ≤ n)
    (hno : ∀ p, Prime p → n < p → p ≤ 2 * n → False) :
    choose (n + n) n
      ≤ (n + n) ^ (Nat.sqrt (n + n) / 2 + 1) * primorial ((2 * n) / 3) := by
  generalize hs : Nat.sqrt (n + n) = s
  have hs_sq : s * s ≤ n + n := by
    rw [← hs]; exact Nat.sqrt_le (n + n)
  have hlt_sq : n + n < (s + 1) * (s + 1) := by
    rw [← hs]; exact Nat.lt_succ_sqrt (n + n)
  have hs20 : 20 ≤ s := by
    apply by_contra
    intro hcon
    have hle : (s + 1) * (s + 1) ≤ 20 * 20 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hs_le : s ≤ n + n := by
    have h1 : s * 1 ≤ s * s := Nat.mul_le_mul_left s (by omega)
    omega
  have hs_m : s ≤ (2 * n) / 3 := by
    apply by_contra
    intro hcon
    have h20 : s * 20 ≤ s * s := Nat.mul_le_mul_left s hs20
    omega
  obtain ⟨L, hLprime, hLprod⟩ :=
    exists_prime_factorization (choose (n + n) n) (choose_pos (by omega))
  have hmem_le : ∀ p ∈ L, p ≤ n + n := by
    intro p hpL
    have hp : Prime p := hLprime p hpL
    have hdvd1 : p ∣ choose (n + n) n := by
      rw [← hLprod]; exact prodL_dvd_of_mem hpL
    have e := choose_mul_fact (n + n) n (by omega)
    rw [show n + n - n = n by omega] at e
    have hdvd2 : p ∣ fact (n + n) := by
      rw [← e]
      exact Nat.dvd_trans hdvd1 ⟨fact n * fact n, by ac_rfl⟩
    exact prime_le_of_dvd_fact hp hdvd2
  have hfactor := factor_le hn hlt_sq hno hLprime hLprod hmem_le
  have hC : choose (n + n) n
      ≤ genProd (fun p => if primeB p = true then
          (if p ≤ s then n + n else if p ≤ (2 * n) / 3 then p else 1)
        else 1) (n + n + 1) := by
    rw [← hLprod, prodL_count_genProd (n + n + 1) L
      (fun x hx => by have := hmem_le x hx; omega)]
    exact genProd_le hfactor (n + n + 1)
  have hsplit : genProd (fun p => if primeB p = true then
        (if p ≤ s then n + n else if p ≤ (2 * n) / 3 then p else 1)
      else 1) (n + n + 1)
      = genProd (fun p => if primeB p = true then
          (if p ≤ s then n + n else if p ≤ (2 * n) / 3 then p else 1)
        else 1) (s + 1)
        * genProd (fun k => if primeB (s + 1 + k) = true then
            (if s + 1 + k ≤ s then n + n
             else if s + 1 + k ≤ (2 * n) / 3 then s + 1 + k else 1)
          else 1) (n + n - s) := by
    rw [show n + n + 1 = (s + 1) + (n + n - s) by omega, genProd_split]
  have hsmall : genProd (fun p => if primeB p = true then
        (if p ≤ s then n + n else if p ≤ (2 * n) / 3 then p else 1)
      else 1) (s + 1) ≤ (n + n) ^ (s / 2 + 1) := by
    refine Nat.le_trans (genProd_le (fun k => ?_) (s + 1))
      (genProd_primeB_le_pow (by omega) s)
    by_cases hb : primeB k = true
    · simp only [hb, ↓reduceIte]
      by_cases hk1 : k ≤ s
      · simp [hk1]
      · by_cases hk2 : k ≤ (2 * n) / 3 <;> simp [hk1, hk2] <;> omega
    · simp [hb]
  have hshift : genProd (fun k => if primeB (s + 1 + k) = true then
        (if s + 1 + k ≤ s then n + n
         else if s + 1 + k ≤ (2 * n) / 3 then s + 1 + k else 1)
      else 1) (n + n - s) ≤ primorial ((2 * n) / 3) := by
    refine Nat.le_trans (genProd_le (fun k => ?_) (n + n - s))
      (shifted_interval_le_primorial hs_m)
    by_cases hb : primeB (s + 1 + k) = true
    · by_cases hk : s + 1 + k ≤ (2 * n) / 3
      · simp [hb, hk, show ¬ s + 1 + k ≤ s by omega]
      · simp [hb, hk, show ¬ s + 1 + k ≤ s by omega]
    · simp [hb]
  calc choose (n + n) n
      ≤ genProd (fun p => if primeB p = true then
          (if p ≤ s then n + n else if p ≤ (2 * n) / 3 then p else 1)
        else 1) (n + n + 1) := hC
    _ = genProd (fun p => if primeB p = true then
          (if p ≤ s then n + n else if p ≤ (2 * n) / 3 then p else 1)
        else 1) (s + 1)
        * genProd (fun k => if primeB (s + 1 + k) = true then
            (if s + 1 + k ≤ s then n + n
             else if s + 1 + k ≤ (2 * n) / 3 then s + 1 + k else 1)
          else 1) (n + n - s) := hsplit
    _ ≤ (n + n) ^ (s / 2 + 1) * primorial ((2 * n) / 3) :=
        Nat.mul_le_mul hsmall hshift

/-! ## Bertrand 假設 -/

/-- **`n ≥ 1` ⇒ 存在質數 `n < p ≤ 2n`**（Bertrand 假設，Erdős 證明）。 -/
theorem bertrand {n : Nat} (hn : 1 ≤ n) :
    ∃ p, Prime p ∧ n < p ∧ p ≤ 2 * n := by
  cases Nat.lt_or_ge n 200 with
  | inl hlt =>
    by_cases h1 : n < 2
    · exact ⟨2, prime_of_primeB (by decide), by omega, by omega⟩
    by_cases h2 : n < 3
    · exact ⟨3, prime_of_primeB (by decide), by omega, by omega⟩
    by_cases h3 : n < 5
    · exact ⟨5, prime_of_primeB (by decide), by omega, by omega⟩
    by_cases h4 : n < 7
    · exact ⟨7, prime_of_primeB (by decide), by omega, by omega⟩
    by_cases h5 : n < 13
    · exact ⟨13, prime_of_primeB (by decide), by omega, by omega⟩
    by_cases h6 : n < 23
    · exact ⟨23, prime_of_primeB (by decide), by omega, by omega⟩
    by_cases h7 : n < 43
    · exact ⟨43, prime_of_primeB (by decide), by omega, by omega⟩
    by_cases h8 : n < 83
    · exact ⟨83, prime_of_primeB (by decide), by omega, by omega⟩
    by_cases h9 : n < 163
    · exact ⟨163, prime_of_primeB (by decide), by omega, by omega⟩
    by_cases h10 : n < 167
    · exact ⟨167, prime_of_primeB (by decide), by omega, by omega⟩
    by_cases h11 : n < 199
    · exact ⟨199, prime_of_primeB (by decide), by omega, by omega⟩
    · exact ⟨211, prime_of_primeB (by decide), by omega, by omega⟩
  | inr hge =>
    cases em (∃ p, Prime p ∧ n < p ∧ p ≤ 2 * n) with
    | inl h => exact h
    | inr hno =>
      exfalso
      have hno' : ∀ p, Prime p → n < p → p ≤ 2 * n → False :=
        fun p hp h1 h2 => hno ⟨p, hp, h1, h2⟩
      have hC := choose_le_of_no_prime hge hno'
      have hlower := four_pow_le_central n
      have hprim := primorial_lt_four_pow ((2 * n) / 3) (by omega)
      have hanalytic := analytic_bound hge
      have hlt : (n + n + 1) * choose (n + n) n < 4 ^ n := by
        calc (n + n + 1) * choose (n + n) n
            ≤ (n + n + 1)
                * ((n + n) ^ (Nat.sqrt (n + n) / 2 + 1)
                  * primorial ((2 * n) / 3)) :=
              Nat.mul_le_mul_left (n + n + 1) hC
          _ < (n + n + 1)
                * ((n + n) ^ (Nat.sqrt (n + n) / 2 + 1)
                  * 4 ^ ((2 * n) / 3)) := by
              apply (Nat.mul_lt_mul_left (by omega)).mpr
              apply (Nat.mul_lt_mul_left
                (Nat.pow_pos (by omega))).mpr
              exact hprim
          _ = ((n + n + 1) * (n + n) ^ (Nat.sqrt (n + n) / 2 + 1))
                * 4 ^ ((2 * n) / 3) := by rw [Nat.mul_assoc]
          _ < 4 ^ (n - (2 * n) / 3) * 4 ^ ((2 * n) / 3) :=
              (Nat.mul_lt_mul_right (Nat.pow_pos (by omega))).mpr hanalytic
          _ = 4 ^ n := by
              rw [← Nat.pow_add]
              congr 1
              omega
      omega

#print axioms bertrand
#print axioms primorial_lt_four_pow
#print axioms vp_choose_pow_le

end NumberTheory

end Minilib
