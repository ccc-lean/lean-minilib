/-
# Minilib.SylowPrep

**Sylow 第一定理（Wielandt 證明）的準備**。**本層零公理**，
依賴 `Vandermonde`（二項式係數）與 `NumberTheory`（質數、Euclid 引理）。

- `sublists l`：`l` 的全部子串列（子序列）；`s ∈ sublists l ⇔ s <+ l`。
  長度為 `m` 的子串列恰有 `C(|l|, m)` 個（`length_filter_sublists`）。
- 子串列由其元素集合決定：`l` 不重複、`s <+ l` ⇒
  `l.filter (· ∈ s) = s`（`filter_mem_eq_of_sublist`）。
- **`p` 質數、`0 < j < p^a` ⇒ `p ∣ C(p^a, j)`**
  （`prime_dvd_choose_pow`）：吸收恆等式 `j·C(p^a, j) = p^a·C(p^a − 1, j − 1)`
  加上「`p ∤ u` 且 `p^k ∣ u·v` ⇒ `p^k ∣ v`」（`pow_dvd_of_not_dvd_mul`）。
- **`p ∤ C(p^a·t − 1, p^a − 1)`**（`t ≥ 1`，`not_dvd_choose_pred`）：
  對 `t` 歸納，Vandermonde 展開中間項都被 `p` 整除。
- **`C(p^a·t, p^a) = t · C(p^a·t − 1, p^a − 1)`**（`choose_pow_mul_eq`，
  吸收恆等式消去 `p^a`）。合起來：`C(p^a·t, p^a)` 中 `p` 的冪次
  恰等於 `t` 中 `p` 的冪次——這是 Wielandt 計數的關鍵。
- 每個正整數可寫成 `p^v · t` 且 `p ∤ t`（`exists_pow_mul_not_dvd`）。
-/

import Minilib.Grind
import Minilib.Vandermonde
import Minilib.NumberTheory

set_option autoImplicit false

namespace Minilib

namespace Sylow

open Binomial NumberTheory

open scoped Classical

/-! ## 子串列的列舉與計數 -/

/-- `l` 的全部子串列（子序列），遞迴定義。 -/
def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => sublists l ++ (sublists l).map (a :: ·)

/-- `s` 是子串列 ⇔ `s` 是 `l` 的子序列。 -/
theorem mem_sublists_iff {α : Type} {s l : List α} :
    s ∈ sublists l ↔ List.Sublist s l := by
  induction l generalizing s with
  | nil =>
    constructor
    · intro h
      have : s = [] := by simpa [sublists] using h
      rw [this]; exact List.Sublist.slnil
    · intro h
      cases h
      simp [sublists]
  | cons a l ih =>
    constructor
    · intro h
      rw [sublists, List.mem_append] at h
      cases h with
      | inl h => exact (ih.mp h).cons a
      | inr h =>
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
        exact (ih.mp ht).cons_cons a
    · intro h
      rw [sublists, List.mem_append]
      cases h with
      | cons _ h => exact Or.inl (ih.mpr h)
      | cons_cons _ h =>
        exact Or.inr (List.mem_map.mpr ⟨_, ih.mpr h, rfl⟩)

/-- 映射後再過濾長度：`a :: s` 長度為 `m + 1` ⇔ `s` 長度為 `m`。 -/
theorem length_filter_map_cons {α : Type} (a : α) :
    ∀ (L : List (List α)) (m : Nat),
      ((L.map (a :: ·)).filter (fun s => s.length = m + 1)).length
        = (L.filter (fun s => s.length = m)).length
  | [], _ => rfl
  | s :: L, m => by
    rw [List.map_cons, List.filter_cons, List.filter_cons]
    by_cases h : s.length = m <;>
      simp [h, length_filter_map_cons a L m]

/-- **長度為 `m` 的子串列恰有 `C(|l|, m)` 個**（Pascal 遞迴）。 -/
theorem length_filter_sublists {α : Type} :
    ∀ (l : List α) (m : Nat),
      ((sublists l).filter (fun s => s.length = m)).length
        = choose l.length m
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | a :: l, 0 => by
    rw [sublists, List.filter_append, List.length_append,
      length_filter_sublists l 0]
    have h0 : ((sublists l).map (a :: ·)).filter
        (fun s => s.length = 0) = [] := by
      rw [List.filter_eq_nil_iff]
      intro s hs
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hs
      simp
    rw [h0]; simp [choose_zero_right]
  | a :: l, m + 1 => by
    rw [sublists, List.filter_append, List.length_append,
      length_filter_sublists l (m + 1), length_filter_map_cons a _ m,
      length_filter_sublists l m, List.length_cons, choose_succ_succ,
      Nat.add_comm]

/-- **子串列由其元素集合決定**：`e` 不重複、`s <+ e` ⇒
`e.filter (· ∈ s) = s`。 -/
theorem filter_mem_eq_of_sublist {α : Type} {s e : List α}
    (he : e.Nodup) (h : List.Sublist s e) :
    e.filter (fun x => @decide (x ∈ s) (Classical.propDecidable _)) = s := by
  have key : ∀ s e : List α, List.Sublist s e → e.Nodup →
      e.filter (fun x => @decide (x ∈ s) (Classical.propDecidable _)) = s := by
    intro s e h
    induction h with
    | slnil => intro _; rfl
    | cons a h ih =>
      rename_i l₁ l₂
      intro he
      have ha : a ∉ l₁ := fun has =>
        (List.nodup_cons.mp he).1 (h.subset has)
      rw [List.filter_cons, ite_eq_right (by simp [ha])]
      exact ih (List.nodup_cons.mp he).2
    | cons_cons a h ih =>
      rename_i l₁ l₂
      intro he
      rw [List.filter_cons, ite_eq_left (by simp)]
      congr 1
      calc l₂.filter (fun x => @decide (x ∈ a :: l₁) (Classical.propDecidable _))
          = l₂.filter (fun x => @decide (x ∈ l₁) (Classical.propDecidable _)) := by
            apply List.filter_congr
            intro x hx
            have hxa : x ≠ a := fun h' =>
              (List.nodup_cons.mp he).1 (h' ▸ hx)
            show @decide (x ∈ a :: l₁) (Classical.propDecidable _) = @decide (x ∈ l₁) (Classical.propDecidable _)
            congr 1
            exact propext ⟨fun h => by
              cases List.mem_cons.mp h with
              | inl h' => exact absurd h' hxa
              | inr h' => exact h',
              fun h => List.mem_cons_of_mem a h⟩
        _ = l₁ := ih (List.nodup_cons.mp he).2
  exact key s e h he

/-! ## 二項式係數與質數冪 -/

/-- `p` 質數、`p ∤ u`、`p^k ∣ u·v` ⇒ **`p^k ∣ v`**（逐次用 Euclid 引理）。 -/
theorem pow_dvd_of_not_dvd_mul {p u : Nat} (hp : Prime p) (hu : ¬ p ∣ u) :
    ∀ {k v : Nat}, p ^ k ∣ u * v → p ^ k ∣ v
  | 0, v, _ => Nat.one_dvd v
  | k + 1, v, h => by
    have hpv : p ∣ v := by
      have h1 : p ∣ u * v :=
        Nat.dvd_trans ⟨p ^ k, by rw [Nat.pow_succ']⟩ h
      cases euclid_lemma hp h1 with
      | inl h2 => exact absurd h2 hu
      | inr h2 => exact h2
    obtain ⟨v', rfl⟩ := hpv
    have h2 : p ^ k ∣ u * v' := by
      obtain ⟨c, hc⟩ := h
      refine ⟨c, ?_⟩
      rw [Nat.pow_succ] at hc
      have h3 : p * (u * v') = p * (p ^ k * c) := by
        calc p * (u * v') = u * (p * v') := by grind
          _ = p ^ k * p * c := hc
          _ = p * (p ^ k * c) := by grind
      exact Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega) h3
    obtain ⟨c, hc⟩ := pow_dvd_of_not_dvd_mul hp hu h2
    exact ⟨c, by rw [hc, Nat.pow_succ]; grind⟩

/-- **`p` 質數、`0 < j < p^a` ⇒ `p ∣ C(p^a, j)`**。 -/
theorem prime_dvd_choose_pow {p a j : Nat} (hp : Prime p)
    (hj0 : 0 < j) (hj : j < p ^ a) : p ∣ choose (p ^ a) j := by
  refine by_contra fun hnot => ?_
  have hpa : 0 < p ^ a := Nat.pow_pos (by have := hp.1; omega)
  have habs := choose_absorb (p ^ a - 1) (j - 1)
  rw [show j - 1 + 1 = j by omega, show p ^ a - 1 + 1 = p ^ a by omega]
    at habs
  -- `p^a ∣ j · C(p^a, j) = C(p^a, j) · j`，而 `p ∤ C(p^a, j)` ⇒ `p^a ∣ j`
  have hdvd : p ^ a ∣ choose (p ^ a) j * j :=
    ⟨choose (p ^ a - 1) (j - 1), by rw [Nat.mul_comm (choose (p ^ a) j) j]; exact habs⟩
  have hja : p ^ a ∣ j := pow_dvd_of_not_dvd_mul hp hnot hdvd
  exact absurd (Nat.le_of_dvd hj0 hja) (by omega)

/-- 和的每一項被 `p` 整除 ⇒ 和被 `p` 整除。 -/
theorem dvd_sumN {p : Nat} {f : Nat → Nat} :
    ∀ {m : Nat}, (∀ j, j < m → p ∣ f j) → p ∣ sumN f m
  | 0, _ => Nat.dvd_zero p
  | m + 1, h => by
    show p ∣ sumN f m + f m
    exact Nat.dvd_add (dvd_sumN (fun j hj => h j (by omega)))
      (h m (by omega))

/-- **`p ∤ C(p^a·t − 1, p^a − 1)`**（`t ≥ 1`）：對 `t` 歸納，
Vandermonde 展開的中間項都被 `p` 整除。 -/
theorem not_dvd_choose_pred {p a : Nat} (hp : Prime p) :
    ∀ t : Nat, 1 ≤ t → ¬ p ∣ choose (p ^ a * t - 1) (p ^ a - 1) := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _
    cases Nat.eq_zero_or_pos t with
    | inl ht =>
      subst ht
      rw [Nat.mul_one, choose_self]
      intro h
      exact absurd (Nat.le_of_dvd (by omega) h) (by have := hp.1; omega)
    | inr ht =>
      have hpa : 0 < p ^ a := Nat.pow_pos (by have := hp.1; omega)
      have htop : p ^ a * (t + 1) - 1 = p ^ a + (p ^ a * t - 1) := by
        have h1 : p ^ a * (t + 1) = p ^ a * t + p ^ a := by grind
        have h2 : 0 < p ^ a * t := Nat.mul_pos hpa ht
        omega
      have hvand := vandermonde (p ^ a * t - 1) (p ^ a) (p ^ a - 1)
      rw [← htop, show p ^ a - 1 + 1 = p ^ a by omega] at hvand
      -- 把和拆成第 0 項與其餘
      have hsplit : sumN (fun k => choose (p ^ a) k
            * choose (p ^ a * t - 1) (p ^ a - 1 - k)) (p ^ a)
          = choose (p ^ a * t - 1) (p ^ a - 1)
            + sumN (fun j => choose (p ^ a) (j + 1)
                * choose (p ^ a * t - 1) (p ^ a - 1 - (j + 1)))
              (p ^ a - 1) := by
        have hsh := sumN_shift (fun k => choose (p ^ a) k
          * choose (p ^ a * t - 1) (p ^ a - 1 - k)) (p ^ a - 1)
        rw [show p ^ a - 1 + 1 = p ^ a by omega] at hsh
        rw [hsh]
        simp [choose_zero_right]
      rw [hsplit] at hvand
      intro hdvd
      rw [← hvand] at hdvd
      have hrest : p ∣ sumN (fun j => choose (p ^ a) (j + 1)
            * choose (p ^ a * t - 1) (p ^ a - 1 - (j + 1))) (p ^ a - 1) := by
        apply dvd_sumN
        intro j hj
        exact Nat.dvd_mul_right_of_dvd
          (prime_dvd_choose_pow hp (by omega) (by omega)) _
      obtain ⟨c, hc⟩ := hdvd
      obtain ⟨d, hd⟩ := hrest
      exact ih ht ⟨c - d, by rw [Nat.mul_sub, ← hc, ← hd]; omega⟩

/-- **`C(p^a·t, p^a) = t · C(p^a·t − 1, p^a − 1)`**（`t ≥ 1`，吸收恆等式）。 -/
theorem choose_pow_mul_eq {p a t : Nat} (hp : Prime p) (ht : 1 ≤ t) :
    choose (p ^ a * t) (p ^ a)
      = t * choose (p ^ a * t - 1) (p ^ a - 1) := by
  have hpa : 0 < p ^ a := Nat.pow_pos (by have := hp.1; omega)
  have habs := choose_absorb (p ^ a * t - 1) (p ^ a - 1)
  rw [show p ^ a - 1 + 1 = p ^ a by omega,
    show p ^ a * t - 1 + 1 = p ^ a * t by
      have : 0 < p ^ a * t := Nat.mul_pos hpa (by omega)
      omega] at habs
  have h2 : p ^ a * choose (p ^ a * t) (p ^ a)
      = p ^ a * (t * choose (p ^ a * t - 1) (p ^ a - 1)) := by
    calc p ^ a * choose (p ^ a * t) (p ^ a)
        = p ^ a * t * choose (p ^ a * t - 1) (p ^ a - 1) := habs
      _ = p ^ a * (t * choose (p ^ a * t - 1) (p ^ a - 1)) := by grind
  exact Nat.eq_of_mul_eq_mul_left hpa h2

/-- 每個正整數可寫成 `p^v · t` 且 `p ∤ t`（抽出 `p` 的最高冪）。 -/
theorem exists_pow_mul_not_dvd {p : Nat} (hp : Prime p) :
    ∀ n : Nat, 0 < n → ∃ v t, n = p ^ v * t ∧ ¬ p ∣ t ∧ 0 < t := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases h : p ∣ n
    · obtain ⟨n', rfl⟩ := h
      have hn' : 0 < n' := by
        cases Nat.eq_zero_or_pos n' with
        | inl h0 => rw [h0, Nat.mul_zero] at hn; exact absurd hn (by omega)
        | inr h1 => exact h1
      obtain ⟨v, t, ht, hpt, ht0⟩ := ih n' (by
        have : n' < p * n' := by
          calc n' = 1 * n' := (Nat.one_mul n').symm
            _ < p * n' := (Nat.mul_lt_mul_right hn').mpr (by have := hp.1; omega)
        exact this) hn'
      exact ⟨v + 1, t, by rw [ht, Nat.pow_succ]; grind, hpt, ht0⟩
    · exact ⟨0, n, by simp, h, hn⟩

end Sylow

end Minilib
