/-
# Minilib.MobiusInversion
**Euler φ 的乘法性**、**`Σ_{d∣n} φ(d) = n`**、**Möbius 函數與 Möbius 反演**。
**零新增公理**（僅白名單 `em` 與標準公理），依賴 `Perfect`（`divisors`）。
- `divSum f n = Σ_{d∣n} f(d)`（整數值算術函數的除數和）。
- **`totient_mul`**：`gcd(m, n) = 1` ⇒ `φ(mn) = φ(m)·φ(n)`（中國剩餘定理給出 `coprimeList (mn)` 與 `coprimeList m × coprimeList n` 之間的雙射）。
- **`sum_totient_divisors`**：`Σ_{d∣n} φ(d) = n`（把 `[0, n)` 依 `gcd(k, n)` 分類）。
- `mobius μ`：最小質因數遞迴；`μ(1) = 1`，`μ(p) = -1`，`p ∣ e` ⇒ `μ(pe) = 0`，`p ∤ e` ⇒ `μ(pe) = -μ(e)`（`mobius_mul_prime`）。
- **`divSum_mobius`**：`Σ_{d∣n} μ(d) = [n = 1]`。
- **`mobius_inversion`**：`Σ_{d∣n} μ(d)·(Σ_{e∣n/d} f(e)) = f(n)`；
  **`mobius_inversion'`**：反方向。推論 **`totient_eq_divSum_mobius`**：`φ(n) = Σ_{d∣n} μ(d)·(n/d)`。
-/
import Minilib.Perfect
set_option autoImplicit false
namespace Minilib
namespace NumberTheory

/-! ## 串列小引理（排列、重索引、分割） -/
/-- 排列不改變串列的和（交換律與結合律的加法）。 -/
theorem perm_sum {α : Type} [Add α] [Zero α]
    [Std.Associative (fun x y : α => x + y)] [Std.Commutative (fun x y : α => x + y)]
    {l₁ l₂ : List α} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [List.sum_cons, ih]
  | swap a b l =>
    simp only [List.sum_cons]; rw [← Std.Associative.assoc (op := fun x y : α => x + y) a b l.sum,
      Std.Commutative.comm (op := fun x y : α => x + y) a b,
      Std.Associative.assoc (op := fun x y : α => x + y) b a l.sum]
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]
/-- 在串列上單射的映射保持無重複。 -/
theorem nodup_map_injOn {α β : Type} {l : List α} {g : α → β}
    (hl : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b) :
    (l.map g).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at hl; simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2 (fun x hx y hy h => hinj x (List.mem_cons_of_mem a hx)
      y (List.mem_cons_of_mem a hy) h)⟩
    intro hmem; obtain ⟨b, hb, hgb⟩ := List.mem_map.mp hmem
    exact hl.1 (hinj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hgb.symm ▸ hb)
/-- 雙射重索引：`g` 把無重複串列 `l` 雙射到無重複串列 `l'`，則 `map g l` 是 `l'` 的排列。 -/
theorem perm_map_of_bijection {α β : Type} {l : List α} {l' : List β} {g : α → β} (hl : l.Nodup) (hl' : l'.Nodup)
    (hmem : ∀ a ∈ l, g a ∈ l')
    (hinj : ∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b)
    (hsurj : ∀ b ∈ l', ∃ a ∈ l, g a = b) :
    (l.map g).Perm l' := by
  refine (List.perm_ext_iff_of_nodup (nodup_map_injOn hl hinj) hl').mpr fun b => ⟨?_, ?_⟩
  · intro hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb; exact hmem a ha
  · intro hb
    obtain ⟨a, ha, rfl⟩ := hsurj b hb; exact List.mem_map.mpr ⟨a, ha, rfl⟩
/-- 和的分割：依布林謂詞把串列分成兩半，整數和是兩半之和。 -/
theorem sum_map_filter_partition {α : Type} (l : List α) (p : α → Bool) (f : α → Int) :
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter (fun a => !p a)).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases hp : p a = true <;> simp [hp, List.sum_cons, ih] <;> omega
/-- 常數倍分配進串列和。 -/
theorem mul_sum_map {α : Type} (c : Int) (l : List α) (f : α → Int) :
    c * (l.map f).sum = (l.map fun a => c * f a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.sum_cons, ih, Int.mul_add]
/-- `bind` 的和：先展開再求和，等於逐項求和再總和。 -/
theorem sum_map_bind {α β : Type} (l : List α) (g : α → List β) (h : β → Int) :
    ((List.flatMap g l).map h).sum = (l.map fun a => ((g a).map h).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show (((g a ++ List.flatMap g l).map h).sum) = _
    rw [List.map_append, List.sum_append, ih]
    rfl
/-- 無重複串列的和若只有一項可能非零，和就是該項。 -/
theorem sum_map_eq_single {α : Type} {l : List α} {a : α} {f : α → Int}
    (hl : l.Nodup) (ha : a ∈ l) (h0 : ∀ x ∈ l, x ≠ a → f x = 0) :
    (l.map f).sum = f a := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    by_cases hb : b = a
    · subst hb
      have : (l.map f).sum = 0 := by
        have hsum : ∀ l' : List α, (∀ x ∈ l', f x = 0) → (l'.map f).sum = 0 := by
          intro l' hl'; induction l' with
          | nil => rfl
          | cons x l' ih' =>
            simp [List.sum_cons, hl' x List.mem_cons_self,
              ih' (fun y hy => hl' y (List.mem_cons_of_mem x hy))]
        exact hsum l (fun x hx => h0 x (List.mem_cons_of_mem b hx)
          (fun h => hl.1 (h ▸ hx)))
      simp [List.sum_cons, this]
    · have ha' : a ∈ l := by
        cases List.mem_cons.mp ha with
        | inl h => exact absurd h.symm hb
        | inr h => exact h
      simp [List.sum_cons, h0 b List.mem_cons_self hb, ih hl.2 ha' (fun x hx => h0 x (List.mem_cons_of_mem b hx))]

/-! ## 除數和 -/
/-- **除數和** `Σ_{d∣n} f(d)`（整數值）。 -/
def divSum (f : Nat → Int) (n : Nat) : Int := ((divisors n).map f).sum
/-- 除數和的逐項同餘。 -/
theorem divSum_congr {f g : Nat → Int} {n : Nat} (h : ∀ d, d ∣ n → f d = g d) : divSum f n = divSum g n := by
  unfold divSum
  congr 1
  apply List.map_congr_left
  intro d hd; by_cases hn : n = 0
  · subst hn
    -- `divisors 0 = [0]`，且 `0 ∣ 0`
    have : d = 0 := by
      unfold divisors at hd; simp at hd
      omega
    exact h d (this.symm ▸ ⟨0, rfl⟩)
  · exact h d ((mem_divisors (Nat.pos_of_ne_zero hn)).mp hd)

/-! ## 最小質因數與 Möbius 函數 -/
/-- 試除法輔助：由 `d` 起往上找 `n` 的因數（`fuel` 步內）。 -/
def leastFacAux : Nat → Nat → Nat → Nat
  | 0, _, n => n
  | fuel + 1, d, n => if d * d ≤ n then (if d ∣ n then d else leastFacAux fuel (d + 1) n) else n
/-- **最小質因數**（`n ≥ 2` 時是質數且整除 `n`，見 `leastFac_spec`）。 -/
def leastFac (n : Nat) : Nat := leastFacAux n 2 n
/-- 最小因數是質數：`d ∣ n` 且 `n` 沒有比 `d` 小的 ≥2 因數，則 `d` 是質數。 -/
theorem prime_of_minimal {d n : Nat} (hd : 2 ≤ d) (hmin : ∀ e, 2 ≤ e → e < d → ¬ e ∣ n)
    (hdn : d ∣ n) : Prime d := by
  refine ⟨hd, fun m hm => ?_⟩
  by_cases hm1 : m = 1
  · exact Or.inl hm1
  · refine Or.inr ?_
    have hm2 : 2 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · obtain ⟨c, hc⟩ := hm
        simp at hc
        omega
      · omega
    have hle := Nat.le_of_dvd (show 0 < d by omega) hm
    refine by_contra fun hmd => ?_
    exact hmin m hm2 (by omega) (Nat.dvd_trans hm hdn)
/-- 試除法的正確性：回傳值是質數、整除 `n`，且不大於 `n` 的任何 ≥2 因數。 -/
theorem leastFacAux_spec : ∀ (fuel d n : Nat), 2 ≤ d → 2 ≤ n → n ≤ d + fuel → (∀ e, 2 ≤ e → e < d → ¬ e ∣ n) →
    Prime (leastFacAux fuel d n) ∧ leastFacAux fuel d n ∣ n ∧ ∀ e, 2 ≤ e → e ∣ n → leastFacAux fuel d n ≤ e := by
  intro fuel; induction fuel with
  | zero =>
    intro d n hd hn hfuel hmin
    -- `d ≥ n`，回傳 `n`；`n` 的真因數會小於 `d`，與最小性矛盾
    have hdn : n ≤ d := by omega
    show Prime n ∧ n ∣ n ∧ ∀ e, 2 ≤ e → e ∣ n → n ≤ e
    have hprime : Prime n := prime_of_minimal hn (fun e he helt => hmin e he (by omega)) (Nat.dvd_refl n)
    refine ⟨hprime, Nat.dvd_refl n, fun e he hed => ?_⟩
    refine by_contra fun hle => ?_
    exact hmin e he (by omega) hed
  | succ fuel ih =>
    intro d n hd hn hfuel hmin; have heq : leastFacAux (fuel + 1) d n =
        if d * d ≤ n then (if d ∣ n then d else leastFacAux fuel (d + 1) n) else n := rfl
    rw [heq]
    by_cases hdd : d * d ≤ n
    · rw [ite_eq_left hdd]
      by_cases hdn : d ∣ n
      · rw [ite_eq_left hdn]
        refine ⟨prime_of_minimal hd hmin hdn, hdn, fun e he hed => ?_⟩
        refine by_contra fun hle => ?_
        exact hmin e he (by omega) hed
      · rw [ite_eq_right hdn]
        exact ih (d + 1) n (by omega) hn (by omega) (fun e he helt =>
          if h : e = d then h ▸ hdn else hmin e he (by omega))
    · rw [ite_eq_right hdd]
      -- `d² > n`：`n` 本身是質數
      have hprime : Prime n := by
        refine ⟨hn, fun m hm => ?_⟩
        by_cases hm1 : m = 1
        · exact Or.inl hm1
        · refine Or.inr ?_
          refine by_contra fun hmn => ?_
          obtain ⟨k, hk⟩ := hm; have hm2 : 2 ≤ m := by
            rcases Nat.eq_zero_or_pos m with rfl | h
            · simp at hk
              omega
            · omega
          have hk2 : 2 ≤ k := by
            rcases Nat.eq_zero_or_pos k with rfl | h
            · simp at hk
              omega
            · refine by_contra fun hk1 => ?_
              have hk1' : k = 1 := by omega
              exact hmn (by rw [hk, hk1']; simp)
          -- `m, k ≥ d`（否則與最小性矛盾），但 `n = mk ≥ d² > n`，矛盾
          have hmd : d ≤ m := by
            refine by_contra fun h => ?_
            exact hmin m hm2 (by omega) ⟨k, hk⟩
          have hkd : d ≤ k := by
            refine by_contra fun h => ?_
            exact hmin k hk2 (by omega) ⟨m, by rw [hk, Nat.mul_comm]⟩
          have : d * d ≤ m * k := Nat.mul_le_mul hmd hkd
          omega
      refine ⟨hprime, Nat.dvd_refl n, fun e he hed => ?_⟩
      rcases hprime.2 e hed with h | h <;> omega
/-- **`leastFac n` 是質數、整除 `n`，且是最小的 ≥2 因數**（`n ≥ 2`）。 -/
theorem leastFac_spec {n : Nat} (hn : 2 ≤ n) : Prime (leastFac n) ∧ leastFac n ∣ n ∧
      ∀ e, 2 ≤ e → e ∣ n → leastFac n ≤ e :=
  leastFacAux_spec n 2 n (by decide) hn (by omega) (fun e he helt => by omega)
/-- Möbius 函數的燃料遞迴：剝掉最小質因數，重複出現則為 0，否則變號。 -/
def mobiusAux : Nat → Nat → Int
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | fuel + 1, n + 2 =>
    let p := leastFac (n + 2)
    if p * p ∣ n + 2 then 0 else -mobiusAux fuel ((n + 2) / p)
/-- **Möbius 函數** `μ`：`μ(1) = 1`；`n` 有平方質因數時 `μ(n) = 0`； 否則 `μ(n) = (-1)^(相異質因數個數)`（由遞迴 `mobius_eq` 刻劃）。 -/
def mobius (n : Nat) : Int := mobiusAux n n
/-- 燃料夠多時 `mobiusAux` 與燃料無關。 -/
theorem mobiusAux_indep : ∀ (f₁ f₂ n : Nat), n ≤ f₁ → n ≤ f₂ → mobiusAux f₁ n = mobiusAux f₂ n := by
  intro f₁; induction f₁ with
  | zero =>
    intro f₂ n h₁ _; have : n = 0 := by omega
    subst this
    cases f₂ <;> rfl
  | succ f₁ ih =>
    intro f₂ n h₁ h₂; match n with
    | 0 => cases f₂ <;> rfl
    | 1 => cases f₂ with
      | zero => omega
      | succ _ => rfl
    | n + 2 => cases f₂ with
      | zero => omega
      | succ f₂ =>
        show (let p := leastFac (n + 2);
            if p * p ∣ n + 2 then 0 else -mobiusAux f₁ ((n + 2) / p)) =
          (let p := leastFac (n + 2);
            if p * p ∣ n + 2 then 0 else -mobiusAux f₂ ((n + 2) / p))
        by_cases hpp : leastFac (n + 2) * leastFac (n + 2) ∣ n + 2
        · rw [ite_eq_left hpp, ite_eq_left hpp]
        · rw [ite_eq_right hpp, ite_eq_right hpp]
          congr 1
          have hp := (leastFac_spec (show 2 ≤ n + 2 by omega)).1.1
          have hdiv : (n + 2) / leastFac (n + 2) ≤ n + 1 := Nat.div_le_of_le_mul (by
              calc n + 2 ≤ 2 * (n + 1) := by omega
                _ ≤ leastFac (n + 2) * (n + 1) := Nat.mul_le_mul_right _ hp)
          exact ih f₂ _ (by omega) (by omega)
/-- **`μ` 的遞迴刻劃**（`n ≥ 2`，`p = leastFac n`）： `p² ∣ n` ⇒ `μ(n) = 0`，否則 `μ(n) = -μ(n/p)`。 -/
theorem mobius_eq {n : Nat} (hn : 2 ≤ n) :
    mobius n = if leastFac n * leastFac n ∣ n then 0 else -mobius (n / leastFac n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩; show mobiusAux (m + 2) (m + 2) = _
  have h1 : mobiusAux (m + 2) (m + 2) =
      if leastFac (m + 2) * leastFac (m + 2) ∣ m + 2 then 0
      else -mobiusAux (m + 1) ((m + 2) / leastFac (m + 2)) := rfl
  rw [h1]
  by_cases hpp : leastFac (m + 2) * leastFac (m + 2) ∣ m + 2
  · rw [ite_eq_left hpp, ite_eq_left hpp]
  · rw [ite_eq_right hpp, ite_eq_right hpp]
    congr 1
    have hp := (leastFac_spec (show 2 ≤ m + 2 by omega)).1.1
    have hdiv : (m + 2) / leastFac (m + 2) ≤ m + 1 := Nat.div_le_of_le_mul (by
        calc m + 2 ≤ 2 * (m + 1) := by omega
          _ ≤ leastFac (m + 2) * (m + 1) := Nat.mul_le_mul_right _ hp)
    exact mobiusAux_indep (m + 1) ((m + 2) / leastFac (m + 2)) _ hdiv (Nat.le_refl _)
/-- `μ(0) = 0`。 -/
theorem mobius_zero : mobius 0 = 0 := rfl
/-- **`μ(1) = 1`**。 -/
theorem mobius_one : mobius 1 = 1 := rfl
/-- **`μ(p) = -1`**（`p` 質數）。 -/
theorem mobius_prime {p : Nat} (hp : Prime p) : mobius p = -1 := by
  have hp2 : 2 ≤ p := hp.1
  have hspec := leastFac_spec hp.1
  have hlp : leastFac p = p := by
    have hge : 2 ≤ leastFac p := hspec.1.1
    rcases hp.2 _ hspec.2.1 with h | h
    · omega
    · exact h
  rw [mobius_eq hp.1, hlp]; have hnot : ¬ p * p ∣ p := by
    intro h; have hle := Nat.le_of_dvd (show 0 < p by omega) h
    have h2 : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2
    omega
  rw [ite_eq_right hnot, Nat.div_self (by omega), mobius_one]
/-- **`μ(pe)` 的遞迴**（`p` 質數）：`p ∣ e` ⇒ `μ(pe) = 0`，否則 `μ(pe) = -μ(e)`。
    對 `e` 強歸納：`pe` 的最小質因數 `q` 若不是 `p`，就先剝 `q` 再用歸納假設。 -/
theorem mobius_mul_prime : ∀ (e p : Nat), Prime p → mobius (p * e) = if p ∣ e then 0 else -mobius e := by
  intro e; induction e using Nat.strongRecOn with
  | _ e ih =>
    intro p hp; have hp2 : 2 ≤ p := hp.1
    by_cases he0 : e = 0
    · subst he0
      simp [mobius_zero]
    by_cases he1 : e = 1
    · subst he1
      have hnot : ¬ p ∣ 1 := fun h => by
        have := Nat.le_of_dvd (by decide) h
        omega
      simp [mobius_prime hp, mobius_one, hnot]
    have he2 : 2 ≤ e := by omega
    have hpe : 2 ≤ p * e := by
      calc 2 ≤ p := hp2
        _ ≤ p * e := Nat.le_mul_of_pos_right p (by omega)
    obtain ⟨q, hqdef⟩ : ∃ q, q = leastFac (p * e) := ⟨_, rfl⟩; have hq := leastFac_spec hpe
    rw [← hqdef] at hq; have hq2 : 2 ≤ q := hq.1.1
    by_cases hqp : q = p
    · -- 最小質因數就是 `p`：直接用遞迴刻劃
      rw [mobius_eq hpe, ← hqdef, hqp]
      by_cases hpe' : p ∣ e
      · obtain ⟨c, hc⟩ := hpe'
        have hpp : p * p ∣ p * e := ⟨c, by rw [hc]; grind⟩
        rw [ite_eq_left hpp, ite_eq_left ⟨c, hc⟩]
      · have hpp : ¬ p * p ∣ p * e := by
          intro h; obtain ⟨c, hc⟩ := h
          apply hpe'
          refine ⟨c, ?_⟩
          have : p * e = p * (p * c) := by rw [hc]; grind
          exact Nat.mul_left_cancel (by omega) this
        rw [ite_eq_right hpp, ite_eq_right hpe', Nat.mul_div_cancel_left e (by omega)]
    · -- `q ≠ p`，則 `q ∣ e`，寫 `e = q·e'`
      have hqe : q ∣ e := by
        rcases euclid_lemma hq.1 hq.2.1 with h | h
        · rcases hp.2 q h with h1 | h1
          · omega
          · exact absurd h1 hqp
        · exact h
      obtain ⟨e', he'⟩ := hqe; have he'pos : 0 < e' := by
        rcases Nat.eq_zero_or_pos e' with h | h
        · rw [h] at he'
          simp at he'
          omega
        · exact h
      have he'lt : e' < e := by
        rw [he']
        calc e' = 1 * e' := (Nat.one_mul e').symm
          _ < q * e' := (Nat.mul_lt_mul_right he'pos).mpr (by omega)
      have hqnp : ¬ q ∣ p := by
        intro h; rcases hp.2 q h with h1 | h1
        · omega
        · exact hqp h1
      have hpq : ¬ p ∣ q := by
        intro h; rcases hq.1.2 p h with h1 | h1
        · omega
        · exact hqp h1.symm
      -- 先剝 `q`：`μ(pe) = if q ∣ e' then 0 else -μ(pe')`
      have hstrip : mobius (p * e) = if q ∣ e' then 0 else -mobius (p * e') := by
        rw [mobius_eq hpe, ← hqdef]; have hiff : (q * q ∣ p * e) ↔ q ∣ e' := by
          constructor
          · intro h
            obtain ⟨c, hc⟩ := h; have h1 : q ∣ p * e' := by
              refine ⟨c, ?_⟩
              have h2 : q * (p * e') = q * (q * c) := by
                have : p * e = q * (p * e') := by rw [he']; grind
                rw [← this, hc]
                grind
              exact Nat.mul_left_cancel (by omega) h2
            rcases euclid_lemma hq.1 h1 with h | h
            · exact absurd h hqnp
            · exact h
          · intro h
            obtain ⟨c, hc⟩ := h; exact ⟨p * c, by rw [he', hc]; grind⟩
        by_cases hqe' : q ∣ e'
        · rw [ite_eq_left (hiff.mpr hqe'), ite_eq_left hqe']
        · rw [ite_eq_right (fun h => hqe' (hiff.mp h)), ite_eq_right hqe']
          congr 1
          have : p * e = q * (p * e') := by rw [he']; grind
          rw [this, Nat.mul_div_cancel_left _ (by omega)]
      rw [hstrip, ih e' he'lt p hp, he', ih e' he'lt q hq.1]
      by_cases hqe' : q ∣ e'
      · rw [ite_eq_left hqe', ite_eq_left hqe']
        by_cases hpe' : p ∣ q * e'
        · rw [ite_eq_left hpe']
        · rw [ite_eq_right hpe']
          simp
      · rw [ite_eq_right hqe', ite_eq_right hqe']
        have hiff : (p ∣ q * e') ↔ p ∣ e' := by
          constructor
          · intro h
            rcases euclid_lemma hp h with h | h
            · exact absurd h hpq
            · exact h
          · intro h
            obtain ⟨c, hc⟩ := h; exact ⟨q * c, by rw [hc]; grind⟩
        by_cases hpe' : p ∣ e'
        · rw [ite_eq_left hpe', ite_eq_left (hiff.mpr hpe')]
          simp
        · rw [ite_eq_right hpe', ite_eq_right (fun h => hpe' (hiff.mp h))]
/-- 自然數串列和的 cast。 -/
theorem sum_map_natCast {α : Type} (l : List α) (f : α → Nat) :
    (l.map fun x => (f x : Int)).sum = ((l.map f).sum : Int) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.sum_cons, ih]
/-- 全零項的和為零。 -/
theorem sum_map_zero {α : Type} (l : List α) (f : α → Int) (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [List.sum_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
/-- 逐項取負的和是和的負。 -/
theorem sum_map_neg {α : Type} (l : List α) (f : α → Int) : (l.map fun x => -f x).sum = -(l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.sum_cons, ih]; omega
/-- 重索引求和：`g` 把 `l` 排列到 `l'`，且 `f x = h (g x)`，則兩邊的和相等。 -/
theorem sum_map_reindex {α β γ : Type} [Add γ] [Zero γ]
    [Std.Associative (fun x y : γ => x + y)] [Std.Commutative (fun x y : γ => x + y)]
    {l : List α} {l' : List β} {g : α → β} {f : α → γ} {h : β → γ}
    (hperm : (l.map g).Perm l') (hfh : ∀ x ∈ l, f x = h (g x)) :
    (l.map f).sum = (l'.map h).sum := by
  have h1 : l.map f = (l.map g).map h := by
    rw [List.map_map]; exact List.map_congr_left hfh
  rw [h1]; exact perm_sum (List.Perm.map h hperm)
/-- **`Σ_{d∣n} μ(d) = [n = 1]`**。`n ≥ 2` 時取質因數 `p ∣ n`， 依 `p ∣ d` 與否分割除數和，兩半互為負數。 -/
theorem divSum_mobius (n : Nat) : divSum mobius n = if n = 1 then 1 else 0 := by
  by_cases hn1 : n = 1
  · subst hn1
    decide
  by_cases hn0 : n = 0
  · subst hn0
    decide
  rw [ite_eq_right hn1]; have hn2 : 2 ≤ n := by omega
  obtain ⟨p, hp, hpn⟩ := exists_prime_dvd n hn2; have hp2 : 2 ≤ p := hp.1
  have hmpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) (by omega)
  -- 不被 `p` 整除的除數：`d ∣ n ∧ p ∤ d ⇔ d ∣ n/p ∧ p ∤ d`
  have hmem_not : ∀ d, (d ∈ (divisors n).filter (fun d => !(decide (p ∣ d)))) ↔
      (d ∈ (divisors (n / p)).filter (fun d => !(decide (p ∣ d)))) := by
    intro d; simp only [List.mem_filter, mem_divisors (show 0 < n by omega), mem_divisors hmpos]
    constructor
    · rintro ⟨hdn, hpd⟩
      have hpd' : ¬ p ∣ d := by simpa using hpd
      refine ⟨?_, hpd⟩
      -- `gcd(d, p) = 1` 且 `d ∣ p·(n/p)`，故 `d ∣ n/p`
      have hgcd : Nat.gcd d p = 1 := by
        rcases hp.2 _ (Nat.gcd_dvd_right d p) with h | h
        · exact h
        · exact absurd (h ▸ Nat.gcd_dvd_left d p) hpd'
      have : d ∣ p * (n / p) := by rw [Nat.mul_div_cancel' hpn]; exact hdn
      exact Nat.Coprime.dvd_of_dvd_mul_left hgcd this
    · rintro ⟨hdm, hpd⟩
      exact ⟨Nat.dvd_trans hdm (Nat.div_dvd_of_dvd hpn), hpd⟩
  have hperm_not : ((divisors n).filter (fun d => !(decide (p ∣ d)))).Perm
      ((divisors (n / p)).filter (fun d => !(decide (p ∣ d)))) := (List.perm_ext_iff_of_nodup
      (List.Pairwise.filter _ (nodup_divisors n))
      (List.Pairwise.filter _ (nodup_divisors (n / p)))).mpr hmem_not
  -- 被 `p` 整除的除數：`d ↦ d/p` 雙射到 `n/p` 的除數
  have hperm_dvd : (((divisors n).filter (fun d => decide (p ∣ d))).map (fun d => d / p)).Perm
      (divisors (n / p)) := by
    refine perm_map_of_bijection
      (List.Pairwise.filter _ (nodup_divisors n)) (nodup_divisors (n / p)) ?_ ?_ ?_
    · intro d hd
      rw [List.mem_filter, mem_divisors (show 0 < n by omega)] at hd; have hpd : p ∣ d := of_decide_eq_true hd.2
      rw [mem_divisors hmpos]
      obtain ⟨e, rfl⟩ := hpd; obtain ⟨m, hm⟩ := hpn
      have hpm : n / p = m := by rw [hm, Nat.mul_div_cancel_left _ (by omega)]
      rw [Nat.mul_div_cancel_left _ (by omega), hpm]
      -- `e ∣ m`：由 `p·e ∣ p·m` 消去 `p`
      have : p * e ∣ p * m := by rw [← hm]; exact hd.1
      obtain ⟨c, hc⟩ := this; rw [Nat.mul_assoc] at hc
      exact ⟨c, Nat.mul_left_cancel (show 0 < p by omega) hc⟩
    · intro d₁ hd₁ d₂ hd₂ h
      rw [List.mem_filter] at hd₁ hd₂; have h1 : p ∣ d₁ := of_decide_eq_true hd₁.2
      have h2 : p ∣ d₂ := of_decide_eq_true hd₂.2
      calc d₁ = p * (d₁ / p) := (Nat.mul_div_cancel' h1).symm
        _ = p * (d₂ / p) := by rw [h]
       
        _ = d₂ := Nat.mul_div_cancel' h2
    · intro e he
      rw [mem_divisors hmpos] at he; refine ⟨p * e, ?_, Nat.mul_div_cancel_left e (by omega)⟩
      rw [List.mem_filter, mem_divisors (show 0 < n by omega)]
      obtain ⟨c, hc⟩ := he; refine ⟨⟨c, ?_⟩, decide_eq_true ⟨e, rfl⟩⟩
      calc n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
        _ = p * (e * c) := by rw [hc]
       
        _ = p * e * c := by grind
  -- 組裝：兩半互為負數
  have hsecond : (((divisors n).filter (fun d => decide (p ∣ d))).map mobius).sum =
      -(((divisors (n / p)).filter (fun d => !(decide (p ∣ d)))).map mobius).sum := by
    have step1 : (((divisors n).filter (fun d => decide (p ∣ d))).map mobius).sum =
        ((divisors (n / p)).map (fun e => mobius (p * e))).sum := by
      refine sum_map_reindex hperm_dvd (fun d hd => ?_)
      rw [List.mem_filter] at hd; have hpd : p ∣ d := of_decide_eq_true hd.2
      rw [Nat.mul_div_cancel' hpd]
    rw [step1]; have step2 : ((divisors (n / p)).map (fun e => mobius (p * e))).sum =
        ((divisors (n / p)).map (fun e => if p ∣ e then 0 else -mobius e)).sum := by
      congr 1
      exact List.map_congr_left (fun e _ => mobius_mul_prime e p hp)
    rw [step2, sum_map_filter_partition (divisors (n / p)) (fun d => decide (p ∣ d))
      (fun e => if p ∣ e then 0 else -mobius e)]
    have hzero : (((divisors (n / p)).filter (fun d => decide (p ∣ d))).map
        (fun e => if p ∣ e then 0 else -mobius e)).sum = 0 := by
      refine sum_map_zero _ _ (fun e he => ?_)
      rw [List.mem_filter] at he; exact ite_eq_left (of_decide_eq_true he.2)
    have hneg : (((divisors (n / p)).filter (fun d => !(decide (p ∣ d)))).map
        (fun e => if p ∣ e then 0 else -mobius e)).sum =
        -(((divisors (n / p)).filter (fun d => !(decide (p ∣ d)))).map mobius).sum := by
      have : ((divisors (n / p)).filter (fun d => !(decide (p ∣ d)))).map
          (fun e => if p ∣ e then 0 else -mobius e) =
          ((divisors (n / p)).filter (fun d => !(decide (p ∣ d)))).map
          (fun e => -mobius e) := by
        refine List.map_congr_left (fun e he => ?_)
        rw [List.mem_filter] at he; have hpd : ¬ p ∣ e := by simpa using he.2
        exact ite_eq_right hpd
      rw [this, sum_map_neg]
    rw [hzero, hneg]; simp
  unfold divSum; rw [sum_map_filter_partition (divisors n) (fun d => decide (p ∣ d)) mobius, hsecond]
  have hfirst : (((divisors n).filter (fun d => !(decide (p ∣ d)))).map mobius).sum =
      (((divisors (n / p)).filter (fun d => !(decide (p ∣ d)))).map mobius).sum :=
    perm_sum (List.Perm.map mobius hperm_not)
  rw [hfirst]; omega

/-! ## 除數對與 Möbius 反演 -/
/-- `flatMap` 保持無重複（各纖維無重複且兩兩不交）。 -/
theorem nodup_flatMap {α β : Type} {l : List α} {g : α → List β} (hl : l.Nodup) (hg : ∀ a ∈ l, (g a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ g a, x ∉ g b) :
    (List.flatMap g l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    show (g a ++ List.flatMap g l).Nodup
    refine List.nodup_append.mpr ⟨hg a List.mem_cons_self, ih hl.2 (fun x hx => hg x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hxy => hdisj x (List.mem_cons_of_mem a hx)
          y (List.mem_cons_of_mem a hy) hxy), ?_⟩
    intro x hx y hy hxy; obtain ⟨b, hb, hyb⟩ := List.mem_flatMap.mp hy
    exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hb)
      (fun h => hl.1 (h ▸ hb)) x hx (hxy ▸ hyb)
/-- 除數對 `(d, e)`：`d ∣ n` 且 `e ∣ n/d`。 -/
def divPairs (n : Nat) : List (Nat × Nat) :=
  List.flatMap (fun d => (divisors (n / d)).map (Prod.mk d)) (divisors n)
/-- 除數對的成員刻劃。 -/
theorem mem_divPairs {n d e : Nat} (hn : 0 < n) : (d, e) ∈ divPairs n ↔ d ∣ n ∧ e ∣ n / d := by
  constructor
  · intro h
    obtain ⟨d', hd', hmem⟩ := List.mem_flatMap.mp h; obtain ⟨e', he', hde⟩ := List.mem_map.mp hmem
    have hd : d' = d := congrArg Prod.fst hde
    have he : e' = e := congrArg Prod.snd hde
    rw [hd] at hd'; rw [hd, he] at he'
    refine ⟨(mem_divisors hn).mp hd', ?_⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos ((mem_divisors hn).mp hd') hn
    exact (mem_divisors (Nat.div_pos (Nat.le_of_dvd hn ((mem_divisors hn).mp hd'))
      hdpos)).mp he'
  · rintro ⟨hdn, hen⟩
    refine List.mem_flatMap.mpr ⟨d, (mem_divisors hn).mpr hdn, ?_⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
    exact List.mem_map.mpr ⟨e, (mem_divisors
      (Nat.div_pos (Nat.le_of_dvd hn hdn) hdpos)).mpr hen, rfl⟩
/-- 除數對串列無重複。 -/
theorem nodup_divPairs (n : Nat) : (divPairs n).Nodup := by
  refine nodup_flatMap (nodup_divisors n) (fun d _ => ?_) (fun a _ b _ hab x hx hxb => ?_)
  · exact nodup_map_injOn (nodup_divisors (n / d))
      (fun x _ y _ h => congrArg Prod.snd h)
  · obtain ⟨e₁, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e₂, _, h⟩ := List.mem_map.mp hxb; exact hab (congrArg Prod.fst h).symm
/-- 除數對上的和 `Σ_{d∣n} Σ_{e∣n/d} F(d, e)`。 -/
def pairSum (F : Nat → Nat → Int) (n : Nat) : Int :=
  ((divPairs n).map fun p => F p.1 p.2).sum
/-- 除數對和等於逐層除數和。 -/
theorem pairSum_eq (F : Nat → Nat → Int) (n : Nat) : pairSum F n = divSum (fun d => divSum (F d) (n / d)) n := by
  unfold pairSum divPairs divSum; rw [sum_map_bind]
  refine congrArg List.sum (List.map_congr_left (fun d _ => ?_))
  rw [List.map_map]; exact congrArg List.sum (List.map_congr_left (fun e _ => rfl))
/-- 除數對交換：`(d, e) ∈ divPairs n ⇒ (e, d) ∈ divPairs n`。 -/
theorem mem_divPairs_swap {n d e : Nat} (hn : 0 < n) (h : (d, e) ∈ divPairs n) : (e, d) ∈ divPairs n := by
  rw [mem_divPairs hn] at h ⊢
  obtain ⟨hdn, hen⟩ := h; have he_dvd_n : e ∣ n := Nat.dvd_trans hen (Nat.div_dvd_of_dvd hdn)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
  have hepos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd_n hn
  obtain ⟨a, ha⟩ := hdn; obtain ⟨b, hb⟩ := hen
  have hnd : n / d = a := by rw [ha, Nat.mul_div_cancel_left _ hdpos]
  refine ⟨he_dvd_n, ?_⟩
  -- `n = e·(d·b)`，故 `n/e = d·b`
  have hne : n / e = d * b := by
    have h1 : n = e * (d * b) := by
      calc n = d * a := ha
        _ = d * (e * b) := by rw [← hnd, hb]
        _ = e * (d * b) := by grind
    rw [h1, Nat.mul_div_cancel_left _ hepos]
  rw [hne]; exact ⟨b, rfl⟩
/-- 除數對和的交換律：`Σ_{d∣n} Σ_{e∣n/d} F(d,e) = Σ_{e∣n} Σ_{d∣n/e} F(d,e)`。 -/
theorem pairSum_swap (F : Nat → Nat → Int) {n : Nat} (hn : 0 < n) :
    pairSum F n = pairSum (fun e d => F d e) n := by
  have hperm : ((divPairs n).map Prod.swap).Perm (divPairs n) := by
    refine perm_map_of_bijection (nodup_divPairs n) (nodup_divPairs n)
      (fun p hp => ?_) (fun p _ q _ h => ?_) (fun p hp => ?_)
    · obtain ⟨d, e⟩ := p
      exact mem_divPairs_swap hn hp
    · obtain ⟨d₁, e₁⟩ := p
      obtain ⟨d₂, e₂⟩ := q; simp only [Prod.swap] at h
      have h1 : e₁ = e₂ := congrArg Prod.fst h
      have h2 : d₁ = d₂ := congrArg Prod.snd h
      rw [h1, h2]
    · obtain ⟨e, d⟩ := p
      exact ⟨(d, e), mem_divPairs_swap hn hp, rfl⟩
  unfold pairSum; exact sum_map_reindex hperm (fun p _ => rfl)
/-- 關鍵計算：`Σ_{d∣n} Σ_{e∣n/d} μ(d)·f(e) = f(n)`（交換後用 `divSum_mobius`）。 -/
theorem pairSum_mobius (f : Nat → Int) {n : Nat} (hn : 0 < n) : pairSum (fun d e => mobius d * f e) n = f n := by
  rw [pairSum_swap _ hn, pairSum_eq]
  have hcongr : divSum (fun e => divSum (fun d => mobius d * f e) (n / e)) n =
      divSum (fun e => f e * (if n / e = 1 then 1 else 0)) n := by
    refine divSum_congr (fun e hen => ?_)
    have h1 : divSum (fun d => mobius d * f e) (n / e) =
        f e * divSum mobius (n / e) := by
      unfold divSum; have hcomm : (divisors (n / e)).map (fun d => mobius d * f e) =
          (divisors (n / e)).map (fun d => f e * mobius d) := List.map_congr_left (fun d _ => Int.mul_comm _ _)
      rw [hcomm, ← mul_sum_map]
    rw [h1, divSum_mobius]
  rw [hcongr]
  unfold divSum
  refine Eq.trans (sum_map_eq_single (nodup_divisors n)
    ((mem_divisors hn).mpr (Nat.dvd_refl n)) ?_) ?_
  · intro x hx hxn
    rw [mem_divisors hn] at hx
    have hne : n / x ≠ 1 := by
      intro h; apply hxn
      calc x = x * (n / x) := by rw [h]; simp
        _ = n := Nat.mul_div_cancel' hx
    rw [ite_eq_right hne]
    simp
  · simp [Nat.div_self hn]
/-- **Möbius 反演**：`Σ_{d∣n} μ(d)·(Σ_{e∣n/d} f(e)) = f(n)`。 -/
theorem mobius_inversion {f : Nat → Int} {n : Nat} (hn : 0 < n) :
    divSum (fun d => mobius d * divSum f (n / d)) n = f n := by
  rw [← pairSum_mobius f hn, pairSum_eq]
  refine divSum_congr (fun d _ => ?_)
  unfold divSum
  rw [mul_sum_map]
/-- **Möbius 反演（反方向）**：`g(n) = Σ_{d∣n} μ(d)·f(n/d)` ⇒ `Σ_{d∣n} g(d) = f(n)`。 -/
theorem mobius_inversion' {f g : Nat → Int} (h : ∀ n, g n = divSum (fun d => mobius d * f (n / d)) n)
    {n : Nat} (hn : 0 < n) : divSum g n = f n := by
  -- 左邊展開成除數對 `(d, e)`（`d ∣ n`、`e ∣ d`）上的和，項為 `μ(e)·f(d/e)`
  have hL : divSum g n =
      ((List.flatMap (fun d => (divisors d).map (Prod.mk d)) (divisors n)).map
        fun p => mobius p.2 * f (p.1 / p.2)).sum := by
    unfold divSum
    rw [sum_map_bind]
    refine congrArg List.sum (List.map_congr_left (fun d _ => ?_))
    rw [h d]
    unfold divSum
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun e _ => rfl))
  -- `(d, e) ↦ (e, d/e)` 把它雙射到除數對 `divPairs n`
  have hmem' : ∀ p : Nat × Nat, p ∈ List.flatMap (fun d => (divisors d).map (Prod.mk d)) (divisors n) ↔
        p.1 ∣ n ∧ p.2 ∣ p.1 := by
    rintro ⟨d, e⟩; constructor
    · intro hp
      obtain ⟨d', hd', hmem⟩ := List.mem_flatMap.mp hp; obtain ⟨e', he', hde⟩ := List.mem_map.mp hmem
      have hd : d' = d := congrArg Prod.fst hde
      have he : e' = e := congrArg Prod.snd hde
      rw [hd] at hd'
      rw [hd, he] at he'
      have hdn : d ∣ n := (mem_divisors hn).mp hd'
      exact ⟨hdn, (mem_divisors (Nat.pos_of_dvd_of_pos hdn hn)).mp he'⟩
    · rintro ⟨hdn, hed⟩
      refine List.mem_flatMap.mpr ⟨d, (mem_divisors hn).mpr hdn, ?_⟩
      exact List.mem_map.mpr ⟨e, (mem_divisors
        (Nat.pos_of_dvd_of_pos hdn hn)).mpr hed, rfl⟩
  have hnodup' : (List.flatMap (fun d => (divisors d).map (Prod.mk d))
      (divisors n)).Nodup := by
    refine nodup_flatMap (nodup_divisors n) (fun d _ => ?_)
      (fun a _ b _ hab x hx hxb => ?_)
    · exact nodup_map_injOn (nodup_divisors d) (fun x _ y _ hxy => congrArg Prod.snd hxy)
    · obtain ⟨e₁, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e₂, _, hxy⟩ := List.mem_map.mp hxb; exact hab (congrArg Prod.fst hxy).symm
  have hperm : ((List.flatMap (fun d => (divisors d).map (Prod.mk d))
      (divisors n)).map (fun p => (p.2, p.1 / p.2))).Perm (divPairs n) := by
    refine perm_map_of_bijection hnodup' (nodup_divPairs n) ?_ ?_ ?_
    · rintro ⟨d, e⟩ hp
      rw [hmem'] at hp
      dsimp only at hp
      obtain ⟨hdn, hed⟩ := hp; rw [mem_divPairs hn]
      have he_dvd_n : e ∣ n := Nat.dvd_trans hed hdn
      have hepos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd_n hn
      obtain ⟨a, ha⟩ := hdn; obtain ⟨b, hb⟩ := hed
      refine ⟨he_dvd_n, ?_⟩
      have hne : n / e = b * a := by
        have h1 : n = e * (b * a) := by rw [ha, hb]; grind
        rw [h1, Nat.mul_div_cancel_left _ hepos]
      rw [hne]
      have hde : d / e = b := by rw [hb, Nat.mul_div_cancel_left _ hepos]
      rw [hde]
      exact ⟨a, rfl⟩
    · rintro ⟨d₁, e₁⟩ hp₁ ⟨d₂, e₂⟩ hp₂ hxy
      rw [hmem'] at hp₁ hp₂
      dsimp only at hp₁ hp₂ hxy
      have h1 : e₁ = e₂ := congrArg Prod.fst hxy
      have h2 : d₁ / e₁ = d₂ / e₂ := congrArg Prod.snd hxy
      have hd₁ : d₁ = e₁ * (d₁ / e₁) := (Nat.mul_div_cancel' hp₁.2).symm
      have hd₂ : d₂ = e₂ * (d₂ / e₂) := (Nat.mul_div_cancel' hp₂.2).symm
      subst h1
      rw [h2] at hd₁
      rw [hd₁.trans hd₂.symm]
    · rintro ⟨u, v⟩ hp
      rw [mem_divPairs hn] at hp
      obtain ⟨hun, hvn⟩ := hp; have hupos : 0 < u := Nat.pos_of_dvd_of_pos hun hn
      obtain ⟨a, ha⟩ := hun; obtain ⟨c, hc⟩ := hvn
      have hnu : n / u = a := by rw [ha, Nat.mul_div_cancel_left _ hupos]
      refine ⟨(u * v, u), ?_, ?_⟩
      · rw [hmem']
        refine ⟨⟨c, ?_⟩, ⟨v, rfl⟩⟩
        calc n = u * a := ha
          _ = u * (v * c) := by rw [← hnu, hc]
          _ = u * v * c := by grind
      · show (u, u * v / u) = (u, v)
        rw [Nat.mul_div_cancel_left _ hupos]
  rw [hL, sum_map_reindex (h := fun q => mobius q.1 * f q.2) hperm (fun p _ => rfl)]
  exact pairSum_mobius f hn

/-! ## φ 的乘法性 -/
/-- 串列的笛卡兒積。 -/
def prodList (l₁ l₂ : List Nat) : List (Nat × Nat) :=
  List.flatMap (fun a => l₂.map (Prod.mk a)) l₁
/-- 笛卡兒積的成員刻劃。 -/
theorem mem_prodList {l₁ l₂ : List Nat} {a b : Nat} : (a, b) ∈ prodList l₁ l₂ ↔ a ∈ l₁ ∧ b ∈ l₂ := by
  constructor
  · intro h
    obtain ⟨a', ha', hmem⟩ := List.mem_flatMap.mp h; obtain ⟨b', hb', hde⟩ := List.mem_map.mp hmem
    have ha : a' = a := congrArg Prod.fst hde
    have hb : b' = b := congrArg Prod.snd hde
    rw [ha] at ha'
    rw [hb] at hb'
    exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩
/-- 笛卡兒積的長度是長度的乘積。 -/
theorem length_prodList (l₁ l₂ : List Nat) : (prodList l₁ l₂).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp [prodList]
  | cons a l₁ ih =>
    show (l₂.map (Prod.mk a) ++ prodList l₁ l₂).length = _
    rw [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul]
    omega
/-- 笛卡兒積保持無重複。 -/
theorem nodup_prodList {l₁ l₂ : List Nat} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) : (prodList l₁ l₂).Nodup := by
  refine nodup_flatMap h₁ (fun a _ => ?_) (fun a _ b _ hab x hx hxb => ?_)
  · exact nodup_map_injOn h₂ (fun x _ y _ hxy => congrArg Prod.snd hxy)
  · obtain ⟨e₁, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e₂, _, hxy⟩ := List.mem_map.mp hxb; exact hab (congrArg Prod.fst hxy).symm
/-- `coprimeList n` 無重複。 -/
theorem nodup_coprimeList (n : Nat) : (coprimeList n).Nodup :=
  List.Pairwise.filter _ List.nodup_range
/-- **`φ` 的乘法性**：`gcd(m, n) = 1` ⇒ `φ(mn) = φ(m)·φ(n)`。 `k ↦ (k mod m, k mod n)` 是中國剩餘定理給出的雙射。 -/
theorem totient_mul {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (h : Nat.gcd m n = 1) : totient (m * n) = totient m * totient n := by
  unfold totient
  rw [← length_prodList]
  have hlen : (coprimeList (m * n)).length =
      ((coprimeList (m * n)).map (fun k => (k % m, k % n))).length :=
    (List.length_map (fun k => (k % m, k % n))).symm
  rw [hlen]
  apply List.Perm.length_eq
  refine perm_map_of_bijection (nodup_coprimeList (m * n))
    (nodup_prodList (nodup_coprimeList m) (nodup_coprimeList n)) ?_ ?_ ?_
  · -- 映入：`gcd(k mod m, m) = gcd(k, m) = 1`
    intro k hk; rw [mem_coprimeList] at hk
    rw [mem_prodList, mem_coprimeList, mem_coprimeList]
    have hgcd : ∀ a : Nat, a ∣ m * n → Nat.gcd k a = 1 := by
      intro a ha; have hdvd := Nat.dvd_gcd (Nat.gcd_dvd_left k a)
        (Nat.dvd_trans (Nat.gcd_dvd_right k a) ha)
      rw [hk.2] at hdvd
      exact Nat.dvd_one.mp hdvd
    have hmod : ∀ a : Nat, 0 < a → Nat.gcd (k % a) a = Nat.gcd k a := by
      intro a _; calc Nat.gcd (k % a) a = Nat.gcd a k := (Nat.gcd_rec a k).symm
        _ = Nat.gcd k a := Nat.gcd_comm a k
    exact ⟨⟨Nat.mod_lt k hm, by rw [hmod m hm]; exact hgcd m ⟨n, rfl⟩⟩,
      ⟨Nat.mod_lt k hn, by rw [hmod n hn]; exact hgcd n ⟨m, Nat.mul_comm m n⟩⟩⟩
  · -- 單射：同餘於 `m`、`n` 且互質 ⇒ 同餘於 `mn`，範圍內故相等
    intro k hk l hl hkl; rw [mem_coprimeList] at hk hl
    have hkm : k % m = l % m := congrArg Prod.fst hkl
    have hkn : k % n = l % n := congrArg Prod.snd hkl
    have hdvd : ∀ a : Nat, k % a = l % a → a ∣ (k - l) + (l - k) := by
      intro a ha; have hk' := Nat.div_add_mod k a
      have hl' := Nat.div_add_mod l a
      by_cases hle : k ≤ l
      · have h1 : l - k = a * (l / a - k / a) := by
          rw [Nat.mul_sub]
          omega
        exact ⟨l / a - k / a, by omega⟩
      · have h1 : k - l = a * (k / a - l / a) := by
          rw [Nat.mul_sub]
          omega
        exact ⟨k / a - l / a, by omega⟩
    have hmn : m * n ∣ (k - l) + (l - k) := Nat.Coprime.mul_dvd_of_dvd_of_dvd h (hdvd m hkm) (hdvd n hkn)
    by_cases hle : k ≤ l
    · have hdiff : (k - l) + (l - k) = l - k := by omega
      rw [hdiff] at hmn
      rcases Nat.eq_zero_or_pos (l - k) with h0 | hpos
      · omega
      · have := Nat.le_of_dvd hpos hmn
        omega
    · have hdiff : (k - l) + (l - k) = k - l := by omega
      rw [hdiff] at hmn
      rcases Nat.eq_zero_or_pos (k - l) with h0 | hpos
      · omega
      · have := Nat.le_of_dvd hpos hmn
        omega
  · -- 滿射：中國剩餘定理（Bézout 構造）
    rintro ⟨a, b⟩ hab; rw [mem_prodList, mem_coprimeList, mem_coprimeList] at hab
    obtain ⟨⟨ham, hga⟩, ⟨hbn, hgb⟩⟩ := hab; obtain ⟨u, v, huv⟩ := bezout m n
    rw [h] at huv
    -- `x = a·v·n + b·u·m`，取 `k = x mod (mn)`
    obtain ⟨k, hk⟩ : ∃ k, k < m * n ∧ (k : Int) % m = a ∧ (k : Int) % n = b := by
      refine ⟨((a * v * n + b * u * m) % ((m * n : Nat) : Int)).toNat, ?_, ?_, ?_⟩
      · have h1 := Int.emod_nonneg (a * v * n + b * u * m)
          (show ((m * n : Nat) : Int) ≠ 0 by have hmn := Nat.mul_pos hm hn; omega)
        have h2 := Int.emod_lt_of_pos (a * v * n + b * u * m)
          (show (0 : Int) < ((m * n : Nat) : Int) by have hmn := Nat.mul_pos hm hn; omega)
        omega
      · have hcast : ((((a * v * n + b * u * m) % ((m * n : Nat) : Int)).toNat : Nat) : Int) =
            (a * v * n + b * u * m) % ((m * n : Nat) : Int) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ (by have hmn := Nat.mul_pos hm hn; omega))
        rw [hcast, Int.emod_emod_of_dvd _ (by exact ⟨(n : Int), by rw [Int.natCast_mul]⟩)]
        have h1 : (a * v * n + b * u * m : Int) % m = a % m := by
          have h2 : a * v * n + b * u * m = a + (b * u - a * u) * m := by
            have h3 : v * n = 1 - u * m := by omega
            calc a * v * n + b * u * m = a * (v * n) + b * u * m := by grind
             
              _ = a * (1 - u * m) + b * u * m := by rw [h3]
              _ = a + (b * u - a * u) * m := by grind
          rw [h2, Int.add_mul_emod_self_right]
        rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
      · have hcast : ((((a * v * n + b * u * m) % ((m * n : Nat) : Int)).toNat : Nat) : Int) =
            (a * v * n + b * u * m) % ((m * n : Nat) : Int) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ (by have hmn := Nat.mul_pos hm hn; omega))
        rw [hcast, Int.emod_emod_of_dvd _ (by exact ⟨(m : Int), by rw [Int.natCast_mul, Int.mul_comm]⟩)]
        have h1 : (a * v * n + b * u * m : Int) % n = b % n := by
          have h2 : a * v * n + b * u * m = b + (a * v - b * v) * n := by
            have h3 : u * m = 1 - v * n := by omega
            calc a * v * n + b * u * m = a * v * n + b * (u * m) := by grind
             
              _ = a * v * n + b * (1 - v * n) := by rw [h3]
              _ = b + (a * v - b * v) * n := by grind
          rw [h2, Int.add_mul_emod_self_right]
        rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
    obtain ⟨hklt, hkm, hkn⟩ := hk; have hmod : ∀ c a : Nat, 0 < a → (k : Int) % a = c → k % a = c := by
      intro c a ha hc; have h1 : ((k % a : Nat) : Int) = c := by
        rw [Int.natCast_emod, hc]
      omega
    refine ⟨k, ?_, ?_⟩
    · rw [mem_coprimeList]
      refine ⟨hklt, ?_⟩
      have hg1 : Nat.gcd k m = 1 := by
        have h1 : Nat.gcd (k % m) m = Nat.gcd k m := by
          calc Nat.gcd (k % m) m = Nat.gcd m k := (Nat.gcd_rec m k).symm
            _ = Nat.gcd k m := Nat.gcd_comm m k
        rw [hmod a m hm hkm] at h1
        rw [← h1, hga]
      have hg2 : Nat.gcd k n = 1 := by
        have h1 : Nat.gcd (k % n) n = Nat.gcd k n := by
          calc Nat.gcd (k % n) n = Nat.gcd n k := (Nat.gcd_rec n k).symm
            _ = Nat.gcd k n := Nat.gcd_comm n k
        rw [hmod b n hn hkn] at h1
        rw [← h1, hgb]
      exact Nat.Coprime.mul_right hg1 hg2
    · show (k % m, k % n) = (a, b)
      rw [hmod a m hm hkm, hmod b n hn hkn]

/-! ## `Σ_{d∣n} φ(d) = n` -/
/-- 長度的分割：依布林謂詞分成兩半。 -/
theorem length_filter_partition {β : Type} [DecidableEq β] (l : List Nat) (f : Nat → β) (b : β) :
    l.length = (l.filter fun x => decide (f x = b)).length +
      (l.filter fun x => !(decide (f x = b))).length := by
  induction l with
  | nil => rfl
  | cons x l ihl =>
    rw [List.filter_cons, List.filter_cons]
    by_cases hx : f x = b <;> simp [hx, List.length_cons] <;> omega
/-- 纖維計數：依 `f` 的值分類，串列長度是各纖維長度之和。 -/
theorem length_eq_sum_filter {β : Type} [DecidableEq β] (l : List Nat) (s : List β)
    (hs : s.Nodup) (f : Nat → β) (h : ∀ x ∈ l, f x ∈ s) :
    l.length = (s.map fun b => (l.filter fun x => decide (f x = b)).length).sum := by
  induction s generalizing l with
  | nil => cases l with
    | nil => rfl
    | cons x l =>
      have hx := h x List.mem_cons_self
      simp at hx
  | cons b s ih =>
    rw [List.nodup_cons] at hs
    have hpart := length_filter_partition l f b
    rw [hpart, ih (l.filter fun x => !(decide (f x = b))) hs.2
      (fun x hx => by
        rw [List.mem_filter] at hx
        have hfx := h x hx.1
        cases List.mem_cons.mp hfx with
        | inl hxb =>
          have : f x = b := hxb
          simp [this] at hx
        | inr hxs => exact hxs)]
    simp only [List.map_cons, List.sum_cons]
    congr 1
    refine congrArg List.sum (List.map_congr_left (fun b' hb' => ?_))
    congr 1
    rw [List.filter_filter]
    refine List.filter_congr (fun x _ => ?_)
    by_cases hx : f x = b'
    · have hb'b : b' ≠ b := fun h => hs.1 (h ▸ hb')
      simp [hx, hb'b]
    · simp [hx]
/-- **`Σ_{d∣n} φ(d) = n`**（`n ≥ 1`）：把 `[0, n)` 依 `gcd(k, n)` 分類， `gcd(k, n) = g` 的 `k` 有 `φ(n/g)` 個。 -/
theorem sum_totient_divisors {n : Nat} (hn : 0 < n) : ((divisors n).map totient).sum = n := by
  have hfiber : n = ((divisors n).map fun g =>
      ((List.range n).filter fun k => decide (Nat.gcd k n = g)).length).sum := by
    have h1 := length_eq_sum_filter (List.range n) (divisors n) (nodup_divisors n)
      (fun k => Nat.gcd k n) (fun k _ => (mem_divisors hn).mpr (Nat.gcd_dvd_right k n))
    rwa [List.length_range] at h1
  have hcount : ∀ g ∈ divisors n,
      ((List.range n).filter fun k => decide (Nat.gcd k n = g)).length = totient (n / g) := by
    intro g hg; rw [mem_divisors hn] at hg
    have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hg hn
    unfold totient
    have hlen : (coprimeList (n / g)).length =
        ((coprimeList (n / g)).map (fun k => g * k)).length := (List.length_map _).symm
    rw [hlen]
    refine List.Perm.length_eq ?_
    refine List.Perm.symm ?_
    refine perm_map_of_bijection (nodup_coprimeList (n / g))
      (List.Pairwise.filter _ List.nodup_range) ?_ ?_ ?_
    · intro k hk
      rw [mem_coprimeList] at hk
      rw [List.mem_filter, List.mem_range]
      refine ⟨?_, decide_eq_true ?_⟩
      · calc g * k < g * (n / g) := (Nat.mul_lt_mul_left hgpos).mpr hk.1
          _ = n := Nat.mul_div_cancel' hg
      · have h1 : Nat.gcd (g * k) n = g * Nat.gcd k (n / g) := by
          calc Nat.gcd (g * k) n = Nat.gcd (g * k) (g * (n / g)) := by
                rw [Nat.mul_div_cancel' hg]
                  _ = g * Nat.gcd k (n / g) := Nat.gcd_mul_left g k (n / g)
        rw [h1, hk.2, Nat.mul_one]
    · intro k _ l _ hkl
      exact Nat.mul_left_cancel hgpos hkl
    · intro k hk
      rw [List.mem_filter, List.mem_range] at hk
      have hgcd : Nat.gcd k n = g := of_decide_eq_true hk.2
      have hgk : g ∣ k := hgcd ▸ Nat.gcd_dvd_left k n
      obtain ⟨k', hk'⟩ := hgk; refine ⟨k', ?_, hk'.symm⟩
      rw [mem_coprimeList]
      have h1 : Nat.gcd (g * k') n = g * Nat.gcd k' (n / g) := by
        calc Nat.gcd (g * k') n = Nat.gcd (g * k') (g * (n / g)) := by
              rw [Nat.mul_div_cancel' hg]
                _ = g * Nat.gcd k' (n / g) := Nat.gcd_mul_left g k' (n / g)
      rw [← hk'] at h1
      rw [hgcd] at h1
      refine ⟨?_, Nat.mul_left_cancel hgpos (by rw [← h1, Nat.mul_one])⟩
      refine by_contra fun hle => ?_
      have : g * (n / g) ≤ g * k' := Nat.mul_le_mul_left g (by omega)
      rw [Nat.mul_div_cancel' hg] at this
      omega
  have hsum1 : n = ((divisors n).map fun g => totient (n / g)).sum :=
    hfiber.trans (congrArg List.sum (List.map_congr_left hcount))
  -- 補數重索引 `g ↦ n/g`
  have hperm : ((divisors n).map (fun g => n / g)).Perm (divisors n) := by
    have hcomp : ∀ d, d ∣ n → n / (n / d) = d := by
      intro d hd; have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
      obtain ⟨a, ha⟩ := hd; have hapos : 0 < a := by
        rcases Nat.eq_zero_or_pos a with h | h
        · rw [h] at ha
          simp at ha
          omega
        · exact h
      rw [ha, Nat.mul_div_cancel_left _ hdpos, Nat.mul_comm d a, Nat.mul_div_cancel_left _ hapos]
    refine perm_map_of_bijection (nodup_divisors n) (nodup_divisors n) ?_ ?_ ?_
    · intro d hd
      rw [mem_divisors hn] at hd ⊢
      exact Nat.div_dvd_of_dvd hd
    · intro d₁ hd₁ d₂ hd₂ h
      rw [mem_divisors hn] at hd₁ hd₂
      calc d₁ = n / (n / d₁) := (hcomp d₁ hd₁).symm
        _ = n / (n / d₂) := by rw [h]
        _ = d₂ := hcomp d₂ hd₂
    · intro e he
      rw [mem_divisors hn] at he
      exact ⟨n / e, (mem_divisors hn).mpr (Nat.div_dvd_of_dvd he), hcomp e he⟩
  calc ((divisors n).map totient).sum
      = ((divisors n).map fun g => totient (n / g)).sum :=
        (sum_map_reindex (f := fun g => totient (n / g)) (h := totient) hperm (fun g _ => rfl)).symm
   
    _ = n := hsum1.symm
/-- **`φ(n) = Σ_{d∣n} μ(d)·(n/d)`**（由 `sum_totient_divisors` 與 Möbius 反演）。 -/
theorem totient_eq_divSum_mobius {n : Nat} (hn : 0 < n) :
    (totient n : Int) = divSum (fun d => mobius d * (n / d : Nat)) n := by
  have h1 : divSum (fun d => mobius d * divSum (fun e => (totient e : Int)) (n / d)) n =
      (totient n : Int) := mobius_inversion hn
  rw [← h1]
  refine divSum_congr (fun d hd => ?_)
  congr 1
  have hdpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
  unfold divSum
  rw [sum_map_natCast]
  exact congrArg (fun x : Nat => (x : Int)) (sum_totient_divisors hdpos)

end NumberTheory

end Minilib