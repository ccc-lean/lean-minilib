/-
# Minilib.PrimitiveRoot

**原根存在**：模質數 `p` 的乘法群是循環群。**零新增公理**
（僅白名單 `em` 與標準公理），依賴 `MobiusInversion`（`Σ_{d∣n} φ(d) = n`）
與 `Polynomial`（因式定理）。

- `ordMod p a`：`a` 模 `p` 的**乘法階**（最小的 `d > 0` 使 `a^d ≡ 1 (mod p)`；
  不存在時為 `0`）。
- **`primitive_root_exists`**：質數 `p` ⇒ 存在 `g < p` 使 `ordMod p g = p - 1`。
  證明是經典計數論證：令 `ψ(d)` 為階恰為 `d` 的剩餘個數。
  `x^d - 1` 模 `p` 至多 `d` 個根（`card_roots_mod_le`，整係數多項式版的
  因式定理），故階為 `d` 的元素若存在，恰是某個 `g` 的冪 `g^i`（`gcd(i, d) = 1`），
  得 `ψ(d) ≤ φ(d)`。而 `Σ_{d∣p-1} ψ(d) = p - 1 = Σ_{d∣p-1} φ(d)`，
  且 `φ(p - 1) ≥ 1`，迫使 `ψ(p - 1) > 0`。
-/

import Minilib.MobiusInversion
import Minilib.Polynomial

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

/-! ## 乘法階 -/

/-- 自然數上的最小元：有 `P n` ⇒ 有最小的 `d` 使 `P d`。 -/
theorem exists_least_nat {P : Nat → Prop} : ∀ n, P n → ∃ d, P d ∧ ∀ k, k < d → ¬ P k := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases h : ∃ k, k < n ∧ P k
    · obtain ⟨k, hk, hpk⟩ := h; exact ih k hk hpk
    · exact ⟨n, hn, fun k hk hpk => h ⟨k, hk, hpk⟩⟩

/-- 階的存在性（最小元形式）：若有正指數使 `a^d ≡ 1`，則有最小的這種 `d`。 -/
theorem exists_ordMod (p a : Nat) :
    ∃ d, (∃ e, 0 < e ∧ a ^ e % p = 1) →
      0 < d ∧ a ^ d % p = 1 ∧ ∀ k, 0 < k → k < d → a ^ k % p ≠ 1 := by
  by_cases h : ∃ e, 0 < e ∧ a ^ e % p = 1
  · obtain ⟨e, he⟩ := h
    obtain ⟨d, hd, hmin⟩ := exists_least_nat (P := fun d => 0 < d ∧ a ^ d % p = 1) e he
    exact ⟨d, fun _ => ⟨hd.left, hd.right, fun k hk1 hk2 h3 => hmin k hk2 ⟨hk1, h3⟩⟩⟩
  · exact ⟨0, fun hh => absurd hh h⟩

/-- `a` 模 `p` 的乘法階：最小的 `d > 0` 使 `a^d % p = 1`（不存在時任意）。 -/
noncomputable def ordMod (p a : Nat) : Nat := Classical.choose (exists_ordMod p a)

/-- `p ∤ a` 時階存在（費馬小定理給 `a^(p-1) ≡ 1`）。 -/
theorem ordMod_exists {p a : Nat} (hp : Prime p) (ha : ¬ p ∣ a) :
    ∃ d, 0 < d ∧ a ^ d % p = 1 :=
  ⟨p - 1, by have := hp.left; omega, fermat_mod hp ha⟩

theorem ordMod_spec {p a : Nat} (hp : Prime p) (ha : ¬ p ∣ a) :
    0 < ordMod p a ∧ a ^ ordMod p a % p = 1 ∧
      ∀ k, 0 < k → k < ordMod p a → a ^ k % p ≠ 1 :=
  Classical.choose_spec (exists_ordMod p a) (ordMod_exists hp ha)

/-- 階為正。 -/
theorem ordMod_pos {p a : Nat} (hp : Prime p) (ha : ¬ p ∣ a) : 0 < ordMod p a :=
  (ordMod_spec hp ha).left

/-- **`a^(ordMod p a) ≡ 1 (mod p)`**。 -/
theorem pow_ordMod {p a : Nat} (hp : Prime p) (ha : ¬ p ∣ a) :
    a ^ ordMod p a % p = 1 :=
  (ordMod_spec hp ha).right.left

/-- 階是最小的：更小的正指數都不給 `1`。 -/
theorem ordMod_min {p a e : Nat} (hp : Prime p) (ha : ¬ p ∣ a)
    (he : 0 < e) (hlt : e < ordMod p a) : a ^ e % p ≠ 1 :=
  (ordMod_spec hp ha).right.right e he hlt

/-- 若 `a^d ≡ 1 (mod p)`，則 `a^(dq + r) ≡ a^r (mod p)`。 -/
theorem pow_mod_of_pow_eq_one {p a d : Nat} (hp : 2 ≤ p) (h : a ^ d % p = 1)
    (q r : Nat) : a ^ (d * q + r) % p = a ^ r % p := by
  have h1 : a ^ (d * q + r) = (a ^ d) ^ q * a ^ r := by
    rw [Nat.pow_add, Nat.pow_mul]
  rw [h1, Nat.mul_mod, Nat.pow_mod, h, Nat.one_pow, Nat.mod_eq_of_lt (by omega : 1 < p),
    Nat.one_mul, Nat.mod_mod]

/-- **階整除任何使 `a^n ≡ 1` 的指數**。 -/
theorem ordMod_dvd_of_pow_eq_one {p a n : Nat} (hp : Prime p) (ha : ¬ p ∣ a)
    (h : a ^ n % p = 1) : ordMod p a ∣ n := by
  have hd := ordMod_pos hp ha
  have hdecomp : n = ordMod p a * (n / ordMod p a) + n % ordMod p a := by
    have hdm := Nat.div_add_mod n (ordMod p a)
    omega
  have hr : a ^ (n % ordMod p a) % p = 1 := by
    have := pow_mod_of_pow_eq_one hp.left (pow_ordMod hp ha) (n / ordMod p a) (n % ordMod p a)
    rw [← hdecomp] at this
    rw [h] at this
    exact this.symm
  have hmod : n % ordMod p a = 0 := by
    by_cases hne : n % ordMod p a = 0
    · exact hne
    · exact absurd hr (ordMod_min hp ha (Nat.pos_of_ne_zero hne) (Nat.mod_lt n hd))
  exact Nat.dvd_of_mod_eq_zero hmod

/-- **階整除 `p - 1`**。 -/
theorem ordMod_dvd_pred {p a : Nat} (hp : Prime p) (ha : ¬ p ∣ a) :
    ordMod p a ∣ p - 1 :=
  ordMod_dvd_of_pow_eq_one hp ha (fermat_mod hp ha)

/-- 模 `p` 乘法消去律（`a` 與 `p` 互質時）。 -/
theorem mul_mod_cancel_left {p a x y : Nat} (hp : 2 ≤ p) (hcop : Nat.gcd a p = 1)
    (h : a * x % p = a * y % p) : x % p = y % p := by
  obtain ⟨b, hb⟩ := exists_inv_mod hp hcop
  have hx : x % p = (b * (a * x)) % p := by
    have e : b * (a * x) = (b * a) * x := by rw [Nat.mul_assoc]
    rw [e, Nat.mul_mod, Nat.mul_comm b a, hb, Nat.one_mul, Nat.mod_mod]
  have hy : y % p = (b * (a * y)) % p := by
    have e : b * (a * y) = (b * a) * y := by rw [Nat.mul_assoc]
    rw [e, Nat.mul_mod, Nat.mul_comm b a, hb, Nat.one_mul, Nat.mod_mod]
  rw [hx, hy, Nat.mul_mod b (a * x) p, Nat.mul_mod b (a * y) p, h]

/-- 質數整除冪 ⇒ 整除底數。 -/
theorem prime_dvd_pow {p a : Nat} (hp : Prime p) :
    ∀ n : Nat, p ∣ a ^ n → n = 0 ∨ p ∣ a := by
  intro n
  induction n with
  | zero => intro _; exact Or.inl rfl
  | succ n ih =>
    intro h
    rw [Nat.pow_succ] at h
    cases euclid_lemma hp h with
    | inl h1 =>
      cases ih h1 with
      | inl hn => subst hn; simp at h; exact Or.inr h
      | inr h2 => exact Or.inr h2
    | inr h1 => exact Or.inr h1

/-- 與質數互質：`p ∤ a` ⇒ `gcd(a, p) = 1`。 -/
theorem gcd_prime_eq_one {p a : Nat} (hp : Prime p) (ha : ¬ p ∣ a) :
    Nat.gcd a p = 1 := by
  have h := hp.right (Nat.gcd a p) (Nat.gcd_dvd_right a p)
  cases h with
  | inl h1 => exact h1
  | inr h1 => exact absurd (h1 ▸ Nat.gcd_dvd_left a p) ha

/-! ## `x^d - 1` 模 `p` 的根數 -/

/-- 質數整除整數乘積 ⇒ 整除某一因子（Euclid 引理的整數版）。 -/
theorem prime_dvd_mul_int {p : Nat} (hp : Prime p) {x y : Int}
    (h : (p : Int) ∣ x * y) : (p : Int) ∣ x ∨ (p : Int) ∣ y := by
  have h' : p ∣ x.natAbs * y.natAbs := by
    have := Int.ofNat_dvd_left.mp h
    rwa [Int.natAbs_mul] at this
  cases euclid_lemma hp h' with
  | inl h1 => exact Or.inl (Int.ofNat_dvd_left.mpr h1)
  | inr h1 => exact Or.inr (Int.ofNat_dvd_left.mpr h1)

/-- **整係數多項式模質數的根數上界**：首項係數不被 `p` 整除的 `n` 次
    多項式在 `[0, p)` 中至多 `n` 個根（因式定理逐一除去 `x - r`）。 -/
theorem card_roots_mod_le {p : Nat} (hp : Prime p) (n : Nat) :
    ∀ (q : List Int) (k : Int), q.length = n → ¬ (p : Int) ∣ k →
    ∀ rs : List Nat, rs.Nodup →
      (∀ r ∈ rs, r < p ∧ (p : Int) ∣ Poly.eval (q ++ [k]) (r : Int)) →
      rs.length ≤ n := by
  induction n with
  | zero =>
    intro q k hq hk rs _ hroot
    cases rs with
    | nil => exact Nat.zero_le _
    | cons r _ =>
      have hq0 : q = [] := List.eq_nil_of_length_eq_zero hq
      have h := (hroot r (List.mem_cons_self ..)).right
      rw [hq0] at h
      simp only [List.nil_append, Poly.eval_cons, Poly.eval_nil] at h
      simp at h
      exact absurd h hk
  | succ n ih =>
    intro q k hq hk rs hnd hroot
    cases rs with
    | nil => exact Nat.zero_le _
    | cons r rs =>
      have hqne : q ≠ [] := fun h => by rw [h] at hq; simp at hq
      obtain ⟨q', k', hd, hk', hl⟩ := Poly.divLin_append q k (r : Int) hqne
      have hnd' := List.nodup_cons.mp hnd
      have hr := hroot r (List.mem_cons_self ..)
      have hrs : ∀ s ∈ rs, s < p ∧ (p : Int) ∣ Poly.eval (q' ++ [k]) (s : Int) := by
        intro s hs
        have hs' := hroot s (List.mem_cons_of_mem r hs)
        refine ⟨hs'.left, ?_⟩
        have hfac : ((s : Int) - r) * Poly.eval (q' ++ [k]) (s : Int)
            = Poly.eval (q ++ [k]) (s : Int) - Poly.eval (q ++ [k]) (r : Int) := by
          rw [Poly.eval_eq_divLin (q ++ [k]) (r : Int) (s : Int), hd, hk']
          grind
        have hdvd : (p : Int) ∣ ((s : Int) - r) * Poly.eval (q' ++ [k]) (s : Int) := by
          rw [hfac]; exact Int.dvd_sub hs'.right hr.right
        cases prime_dvd_mul_int hp hdvd with
        | inl h1 =>
          exfalso
          have hne : s ≠ r := fun h => hnd'.left (h ▸ hs)
          have hpos : 0 < ((s : Int) - r).natAbs := by
            rw [Int.natAbs_pos]
            intro h0
            apply hne
            have : (s : Int) = r := by omega
            exact_mod_cast this
          have hlt : ((s : Int) - r).natAbs < p := by
            have h1' : (s : Int) < p := by exact_mod_cast hs'.left
            have h2' : (r : Int) < p := by exact_mod_cast hr.left
            omega
          have hle : p ≤ ((s : Int) - r).natAbs :=
            Nat.le_of_dvd hpos (Int.ofNat_dvd_left.mp h1)
          omega
        | inr h1 => exact h1
      have := ih q' k (by rw [hq] at hl; omega) hk rs hnd'.right hrs
      simp only [List.length_cons]; omega

/-- `eval (0…0 1) r = r^n`（係數串列 `replicate n 0 ++ [1]`）。 -/
theorem eval_replicate_zero_append_one (n : Nat) (r : Int) :
    Poly.eval (List.replicate n (0 : Int) ++ [1]) r = r ^ n := by
  induction n with
  | zero => simp [Poly.eval]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, Poly.eval_cons, ih]
    rw [Int.pow_succ']
    grind

/-- 多項式 `x^d - 1` 的係數串列求值。 -/
theorem eval_x_pow_sub_one {d : Nat} (hd : 1 ≤ d) (r : Nat) :
    Poly.eval ((-1 : Int) :: List.replicate (d - 1) 0 ++ [1]) (r : Int)
      = (r : Int) ^ d - 1 := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [List.cons_append, Poly.eval_cons, eval_replicate_zero_append_one,
    show d' + 1 - 1 = d' from rfl, Int.pow_succ']
  grind

/-- **`x^d ≡ 1 (mod p)` 在 `[0, p)` 中至多 `d` 個解**（`d ≥ 1`）。 -/
theorem card_roots_pow_eq_one_le {p d : Nat} (hp : Prime p) (hd : 0 < d)
    (rs : List Nat) (hnd : rs.Nodup)
    (hroot : ∀ r ∈ rs, r < p ∧ r ^ d % p = 1) : rs.length ≤ d := by
  refine card_roots_mod_le hp d ((-1 : Int) :: List.replicate (d - 1) 0) 1 ?_ ?_ rs hnd ?_
  · simp; omega
  · intro h
    have h1 : p ∣ 1 := Int.ofNat_dvd_left.mp (by simpa using h)
    have := Nat.le_of_dvd (by omega) h1
    have := hp.left; omega
  · intro r hr
    have hr' := hroot r hr
    refine ⟨hr'.left, ?_⟩
    rw [eval_x_pow_sub_one hd r]
    obtain ⟨q, hq⟩ : ∃ q, r ^ d = p * q + 1 :=
      ⟨r ^ d / p, by have := Nat.div_add_mod (r ^ d) p; rw [hr'.right] at this; omega⟩
    refine ⟨q, ?_⟩
    have hcast : ((r ^ d : Nat) : Int) = ((p * q + 1 : Nat) : Int) := congrArg _ hq
    simp only [Int.natCast_pow, Int.natCast_add, Int.natCast_mul, Int.natCast_one] at hcast
    omega

/-! ## 計數：`ψ(d) ≤ φ(d)` -/

/-- 模 `p` 的非零剩餘 `[1, p)`。 -/
def units (p : Nat) : List Nat := (List.range p).filter (fun k => k != 0)

theorem mem_units {p a : Nat} : a ∈ units p ↔ a < p ∧ a ≠ 0 := by
  simp [units]

/-- `ψ(d)`：模 `p` 階恰為 `d` 的剩餘個數。 -/
noncomputable def psi (p d : Nat) : Nat :=
  ((units p).filter fun a => decide (ordMod p a = d)).length

/-- 若 `g` 的階為 `d`，則 `x^d ≡ 1 (mod p)` 的每個非零剩餘解都是 `g` 的冪：
    `g^0, …, g^(d-1)` 已是 `d` 個相異的根，而根至多 `d` 個。 -/
theorem exists_pow_mod_of_pow_eq_one {p d g a : Nat} (hp : Prime p)
    (hgU : g < p ∧ g ≠ 0) (hord : ordMod p g = d)
    (ha : a ∈ units p) (ha1 : a ^ d % p = 1) :
    ∃ i, i < d ∧ a = g ^ i % p := by
  have hgp : ¬ p ∣ g := fun h => by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hgU.right) h; omega
  have hdpos : 0 < d := hord ▸ ordMod_pos hp hgp
  have hgcd : Nat.gcd g p = 1 := gcd_prime_eq_one hp hgp
  have hgd : g ^ d % p = 1 := hord ▸ pow_ordMod hp hgp
-- 根的串列 R 與 g 的冪 P
  let R := (units p).filter (fun a => decide (a ^ d % p = 1))
  let P := (List.range d).map (fun i => g ^ i % p)
  have hPnodup : P.Nodup := by
    refine nodup_map_injOn List.nodup_range (fun i hi j hj hij => ?_)
    rw [List.mem_range] at hi hj
    have key : ∀ i j : Nat, i ≤ j → j < d → g ^ i % p = g ^ j % p → i = j := by
      intro i j hij hj h
      by_cases heq : i = j
      · exact heq
      · exfalso
        have hji : 0 < j - i := by omega
        have hpow : g ^ j = g ^ i * g ^ (j - i) := by
          have hjj : g ^ j = g ^ (i + (j - i)) := by congr 1; omega
          rw [hjj, Nat.pow_add]
        have hcancel : g ^ (j - i) % p = 1 := by
          have h1 : (g ^ i * g ^ (j - i)) % p = (g ^ i * 1) % p := by
            rw [← hpow, ← h, Nat.mul_one]
          have h2 := mul_mod_cancel_left hp.left (Nat.Coprime.pow_left i hgcd) h1
          rwa [Nat.mod_eq_of_lt (by have := hp.left; omega : 1 < p)] at h2
        exact ordMod_min hp hgp hji (by rw [hord]; omega) hcancel
    cases Nat.le_total i j with
    | inl hle => exact key i j hle hj hij
    | inr hle => exact (key j i hle hi hij.symm).symm
  have hPsubR : ∀ x ∈ P, x ∈ R := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hi
    refine List.mem_filter.mpr ⟨mem_units.mpr ⟨Nat.mod_lt _ (by have := hp.left; omega), ?_⟩, ?_⟩
    · intro h0
      have hdvd : p ∣ g ^ i := Nat.dvd_of_mod_eq_zero h0
      cases prime_dvd_pow hp i hdvd with
      | inl hi0 =>
        subst hi0; simp at h0
        have := hp.left; omega
      | inr h1 => exact hgp h1
    · apply decide_eq_true_eq.mpr
      calc (g ^ i % p) ^ d % p = (g ^ i) ^ d % p := (Nat.pow_mod (g ^ i) d p).symm
        _ = g ^ (d * i) % p := by rw [← Nat.pow_mul, Nat.mul_comm i d]
        _ = (g ^ d) ^ i % p := by rw [Nat.pow_mul]
        _ = 1 := by
            rw [Nat.pow_mod, hgd, Nat.one_pow,
              Nat.mod_eq_of_lt (by have := hp.left; omega : 1 < p)]
  have hRle : R.length ≤ d := by
    refine card_roots_pow_eq_one_le hp hdpos R (List.Pairwise.filter _ ?_) (fun r hr => ?_)
    · exact List.Pairwise.filter _ List.nodup_range
    · rw [List.mem_filter] at hr
      exact ⟨(mem_units.mp hr.left).left, of_decide_eq_true hr.right⟩
  have hRsubP : ∀ a ∈ R, a ∈ P := by
    intro a ha
    by_cases haP : a ∈ P
    · exact haP
    · exfalso
      have hlen := List.Nodup.length_le_of_subset
        (l₁ := a :: P) (l₂ := R)
        (List.nodup_cons.mpr ⟨haP, hPnodup⟩)
        (fun x hx => by
          cases List.mem_cons.mp hx with
          | inl h => exact h ▸ ha
          | inr h => exact hPsubR x h)
      simp only [List.length_cons] at hlen
      have hPlen : P.length = d := by simp [P]
      omega
  have haR : a ∈ R := List.mem_filter.mpr ⟨ha, decide_eq_true_eq.mpr ha1⟩
  obtain ⟨i, hi, hai⟩ := List.mem_map.mp (hRsubP a haR)
  rw [List.mem_range] at hi
  exact ⟨i, hi, hai.symm⟩

/-- **`ψ(d) ≤ φ(d)`**：階為 `d` 的元素若存在，恰是某個 `g` 的冪
    `g^i`（`i < d`、`gcd(i, d) = 1`）——因為 `x^d ≡ 1` 至多 `d` 個根，
  而 `g^0, …, g^(d-1)` 已是 `d` 個相異的根。 -/
theorem psi_le_totient {p d : Nat} (hp : Prime p) : psi p d ≤ totient d := by
  by_cases hempty : (units p).filter (fun a => decide (ordMod p a = d)) = []
  · unfold psi; rw [hempty]; exact Nat.zero_le _
  · obtain ⟨g, hg⟩ : ∃ g, g ∈ (units p).filter (fun a => decide (ordMod p a = d)) := by
      cases h : (units p).filter (fun a => decide (ordMod p a = d)) with
      | nil => exact absurd h hempty
      | cons g _ => exact ⟨g, List.mem_cons_self ..⟩
    rw [List.mem_filter] at hg
    have hgU : g < p ∧ g ≠ 0 := mem_units.mp hg.left
    have hord : ordMod p g = d := of_decide_eq_true hg.right
    have hgp : ¬ p ∣ g := fun h => by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hgU.right) h; omega
    have hdpos : 0 < d := hord ▸ ordMod_pos hp hgp
    have hgcd : Nat.gcd g p = 1 := gcd_prime_eq_one hp hgp
    have hgd : g ^ d % p = 1 := hord ▸ pow_ordMod hp hgp
    -- 階為 d 的元素都是 g^i 且 gcd(i, d) = 1
    have hexp : ∀ a : Nat, a ∈ units p ∧ ordMod p a = d →
        ∃ i, i < d ∧ a = g ^ i % p ∧ Nat.gcd i d = 1 := by
      intro a ha
      have haU : a < p ∧ a ≠ 0 := mem_units.mp ha.left
      have hap : ¬ p ∣ a := fun h => by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero haU.right) h; omega
      obtain ⟨i, hi, hai⟩ := exists_pow_mod_of_pow_eq_one hp hgU hord ha.left
        (by rw [← ha.right]; exact pow_ordMod hp hap)
      refine ⟨i, hi, hai, ?_⟩
      by_cases hgcdid : Nat.gcd i d = 1
      · exact hgcdid
      · exfalso
        let e := Nat.gcd i d
        have he1 : e ≠ 1 := hgcdid
        have hepos : 0 < e := Nat.gcd_pos_of_pos_right i hdpos
        have he2 : 2 ≤ e := by omega
        have hed : e ∣ d := Nat.gcd_dvd_right i d
        have hei : e ∣ i := Nat.gcd_dvd_left i d
        obtain ⟨i', hi'⟩ := hei
        have hed' := hed
        obtain ⟨d', hd'⟩ := hed
        have hpow : a ^ (d / e) % p = 1 := by
          have hde : d / e = d' := by
            rw [hd']; exact Nat.mul_div_cancel_left d' hepos
          have hexp_eq : i * (d / e) = d * i' := by
            rw [hde, hi', hd']; grind
          calc a ^ (d / e) % p = (g ^ i) ^ (d / e) % p := by
                rw [hai]; exact (Nat.pow_mod (g ^ i) (d / e) p).symm
            _ = g ^ (d * i') % p := by rw [← Nat.pow_mul, hexp_eq]
            _ = (g ^ d) ^ i' % p := by rw [Nat.pow_mul]
            _ = 1 := by
                rw [Nat.pow_mod, hgd, Nat.one_pow,
                  Nat.mod_eq_of_lt (by have := hp.left; omega : 1 < p)]
        have hdvd : d ∣ d / e := by
          have h0 := ordMod_dvd_of_pow_eq_one hp hap hpow
          rwa [ha.right] at h0
        have hpos : 0 < d / e := Nat.div_pos (Nat.le_of_dvd hdpos hed') hepos
        have hle : d ≤ d / e := Nat.le_of_dvd hpos hdvd
        have hlt : d / e < d := Nat.div_lt_self hdpos he2
        omega
    -- 注入到 coprimeList d 計數
    have hexp' : ∀ a : Nat, ∃ i, (a ∈ units p ∧ ordMod p a = d) →
        i < d ∧ a = g ^ i % p ∧ Nat.gcd i d = 1 := by
      intro a
      by_cases ha : a ∈ units p ∧ ordMod p a = d
      · obtain ⟨i, hi⟩ := hexp a ha; exact ⟨i, fun _ => hi⟩
      · exact ⟨0, fun hh => absurd hh ha⟩
    obtain ⟨f, hf⟩ := Classical.skolem.mp hexp'
    unfold psi totient
    have hlen : ((units p).filter fun a => decide (ordMod p a = d)).length
        = (((units p).filter fun a => decide (ordMod p a = d)).map f).length := by
      rw [List.length_map]
    rw [hlen]
    refine List.Nodup.length_le_of_subset (nodup_map_injOn ?_ ?_) ?_
    · exact List.Pairwise.filter _ (List.Pairwise.filter _ List.nodup_range)
    · intro a ha b hb hfab
      rw [List.mem_filter] at ha hb
      have ha' := hf a ⟨ha.left, of_decide_eq_true ha.right⟩
      have hb' := hf b ⟨hb.left, of_decide_eq_true hb.right⟩
      rw [ha'.right.left, hb'.right.left, hfab]
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_filter] at ha
      have ha' := hf a ⟨ha.left, of_decide_eq_true ha.right⟩
      exact mem_coprimeList.mpr ⟨ha'.left, ha'.right.right⟩

/-! ## 原根存在 -/

/-- `φ(n) ≥ 1`（`n ≥ 1`）。 -/
theorem totient_pos {n : Nat} (hn : 0 < n) : 0 < totient n := by
  unfold totient
  by_cases hn1 : n = 1
  · subst hn1
    exact List.length_pos_of_mem (mem_coprimeList.mpr ⟨by omega, rfl⟩)
  · exact List.length_pos_of_mem
      (mem_coprimeList.mpr ⟨by omega, Nat.gcd_one_left n⟩)

/-- 逐項 `≤` ⇒ 和 `≤`。 -/
theorem sum_map_le (l : List Nat) (f g : Nat → Nat)
    (h : ∀ d ∈ l, f d ≤ g d) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun d hd => h d (List.mem_cons_of_mem a hd))
    omega

/-- 逐項 `≤` 且一項 `<` ⇒ 和 `<`。 -/
theorem sum_map_lt (l : List Nat) (f g : Nat → Nat)
    (h : ∀ d ∈ l, f d ≤ g d) {x : Nat} (hx : x ∈ l) (hlt : f x < g x) :
    (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    cases List.mem_cons.mp hx with
    | inl hax =>
      have hlt' : f a < g a := hax.symm ▸ hlt
      have h2 := sum_map_le l f g (fun d hd => h d (List.mem_cons_of_mem a hd))
      omega
    | inr hx' =>
      have h1 := h a List.mem_cons_self
      have h2 := ih (fun d hd => h d (List.mem_cons_of_mem a hd)) hx'
      omega

/-- **原根存在**：質數 `p` ⇒ 存在 `g < p` 使 `g` 模 `p` 的階恰為 `p - 1`
    （模 `p` 乘法群是循環群）。計數論證：`Σ_{d∣p-1} ψ(d) = p - 1
    = Σ_{d∣p-1} φ(d)` 且每項 `ψ(d) ≤ φ(d)`、`φ(p - 1) ≥ 1`，
    故 `ψ(p - 1) > 0`。 -/
theorem primitive_root_exists {p : Nat} (hp : Prime p) :
    ∃ g, g < p ∧ ordMod p g = p - 1 := by
  have hpp : 0 < p - 1 := by have := hp.left; omega
  have hsum_psi : ((divisors (p - 1)).map (psi p)).sum = p - 1 := by
    have h1 := length_eq_sum_filter (units p) (divisors (p - 1)) (nodup_divisors _)
      (ordMod p) (fun a ha => by
        have haU : a < p ∧ a ≠ 0 := mem_units.mp ha
        have hap : ¬ p ∣ a := fun h => by
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero haU.right) h; omega
        exact (mem_divisors hpp).mpr (ordMod_dvd_pred hp hap))
    have hlen : (units p).length = p - 1 := length_filter_ne_zero p
    rw [hlen] at h1
    exact h1.symm
  have hsum_phi : ((divisors (p - 1)).map totient).sum = p - 1 :=
    sum_totient_divisors hpp
  by_cases hpsi : psi p (p - 1) = 0
  · exfalso
    have hlt := sum_map_lt (divisors (p - 1)) (psi p) totient
      (fun d _ => psi_le_totient hp)
      ((mem_divisors hpp).mpr (Nat.dvd_refl _))
      (by rw [hpsi]; exact totient_pos hpp)
    rw [hsum_psi, hsum_phi] at hlt
    exact absurd hlt (Nat.lt_irrefl _)
  · have hpos : 0 < psi p (p - 1) := Nat.pos_of_ne_zero hpsi
    obtain ⟨g, hg⟩ : ∃ g, g ∈ (units p).filter
        (fun a => decide (ordMod p a = p - 1)) := by
      cases h : (units p).filter (fun a => decide (ordMod p a = p - 1)) with
      | nil => unfold psi at hpos; rw [h] at hpos; simp at hpos
      | cons g _ => exact ⟨g, List.mem_cons_self ..⟩
    rw [List.mem_filter] at hg
    exact ⟨g, (mem_units.mp hg.left).left, of_decide_eq_true hg.right⟩

end NumberTheory

end Minilib

#print axioms Minilib.NumberTheory.primitive_root_exists
