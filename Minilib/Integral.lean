/-
# Minilib.Integral

Riemann 積分（連續函數）。**本層零公理**。

**分割**以「起點 `a` ＋ 遞增的分割點串列 `ps`」表示，終點是 `lastPt a ps`；
**左端點 Riemann 和** `rsum f a ps = Σ f(xᵢ)(xᵢ₊₁ − xᵢ)`。

- **局部估計**（`rsum_local`）：所有分割點的函數值都在 `c ± ε` 內 ⇒ `|S − c·(b − a)| ≤ ε·(b − a)`。
- **加細估計**（`rsum_refine`）：`zs` 含有細分割 `ps`（每段長 `< δ`）的所有點 ⇒
  `|S(zs) − S(ps)| ≤ ε·(b − a)`（`ε`、`δ` 來自一致連續）。證明時在 `zs` 中找到下一個分割點，
  前段用局部估計、後段歸納。
- **兩個細分割的和很接近**（`rsum_close`）：用 core 的 `mergeSort` 取共同加細，誤差 `≤ 2ε·(b − a)`。
-/

import Minilib.RealAnalysis

set_option autoImplicit false

namespace Minilib

namespace Integral

open LinearOrderedField Ring CommRing Field Real RealAnalysis

/-! ## 分割與 Riemann 和 -/

/-- 左端點 Riemann 和：從 `a` 出發依序走過 `ps`。 -/
noncomputable def rsum (f : Real → Real) : Real → List Real → Real
  | _, [] => 0
  | a, y :: t => f a * (y - a) + rsum f y t

/-- 分割的終點。 -/
def lastPt : Real → List Real → Real
  | a, [] => a
  | _, y :: t => lastPt y t

/-- 每段長度 `< δ`。 -/
def Fine (δ : Real) : Real → List Real → Prop
  | _, [] => True
  | a, y :: t => y - a < δ ∧ Fine δ y t

theorem lastPt_mem : ∀ (a : Real) (ps : List Real), lastPt a ps ∈ a :: ps
  | _, [] => List.mem_cons_self
  | _, y :: t => List.mem_cons_of_mem _ (lastPt_mem y t)

/-- 遞增分割的每一點都 `≤` 終點。 -/
theorem le_lastPt : ∀ (a : Real) (ps : List Real), List.Pairwise (· ≤ ·) (a :: ps) →
    ∀ p, p ∈ a :: ps → p ≤ lastPt a ps
  | a, [], _, p, hp => by
    rw [List.mem_singleton] at hp; rw [hp]; exact le_refl a
  | a, y :: t, h, p, hp => by
    have h' := List.pairwise_cons.mp h
    show p ≤ lastPt y t
    rcases List.mem_cons.mp hp with e | hp'
    · rw [e]; exact le_trans _ _ _ (h'.1 y List.mem_cons_self)
        (le_lastPt y t h'.2 y List.mem_cons_self)
    · exact le_lastPt y t h'.2 p hp'

theorem lastPt_append (a y : Real) (l₁ l₂ : List Real) :
    lastPt a (l₁ ++ y :: l₂) = lastPt y l₂ := by
  induction l₁ generalizing a with
  | nil => rfl
  | cons z l ih => exact ih z

theorem rsum_append (f : Real → Real) (a y : Real) (l₁ l₂ : List Real) :
    rsum f a (l₁ ++ y :: l₂) = rsum f a (l₁ ++ [y]) + rsum f y l₂ := by
  induction l₁ generalizing a with
  | nil => show f a * (y - a) + rsum f y l₂ = f a * (y - a) + 0 + rsum f y l₂; rw [add_zero]
  | cons z l ih =>
    show f a * (z - a) + rsum f z (l ++ y :: l₂) = f a * (z - a) + rsum f z (l ++ [y]) + _
    rw [ih, add_assoc]

/-- **局部估計**：分割點上 `|f − c| ≤ ε` ⇒ `|S − c·(b − a)| ≤ ε·(b − a)`。 -/
theorem rsum_local (f : Real → Real) (c ε : Real) :
    ∀ (a : Real) (ps : List Real), List.Pairwise (· ≤ ·) (a :: ps) →
    (∀ p, p ∈ a :: ps → abs (f p - c) ≤ ε) →
    abs (rsum f a ps - c * (lastPt a ps - a)) ≤ ε * (lastPt a ps - a)
  | a, [], _, _ => by
    show abs (0 - c * (a - a)) ≤ ε * (a - a)
    rw [sub_self, mul_zero, mul_zero, sub_self, abs_of_nonneg (le_refl 0)]; exact le_refl 0
  | a, y :: t, h, hc => by
    have h' := List.pairwise_cons.mp h
    have ih := rsum_local f c ε y t h'.2 (fun p hp => hc p (List.mem_cons_of_mem _ hp))
    have hya : 0 ≤ y - a := sub_nonneg (h'.1 y List.mem_cons_self)
    show abs (f a * (y - a) + rsum f y t - c * (lastPt y t - a)) ≤ ε * (lastPt y t - a)
    have e : f a * (y - a) + rsum f y t - c * (lastPt y t - a)
        = (f a - c) * (y - a) + (rsum f y t - c * (lastPt y t - y)) := by
      ring_ac_cancel_left (c * y)
    have e2 : ε * (lastPt y t - a) = ε * (y - a) + ε * (lastPt y t - y) := by
      ring_ac_cancel_left (ε * y)
    rw [e, e2]
    refine le_trans _ _ _ (abs_triangle _ _) (add_le_add ?_ ih)
    rw [abs_mul, abs_of_nonneg hya]
    exact mul_le_mul_right (hc a List.mem_cons_self) hya

/-- **加細估計**：`f` 在 `[lo, hi]` 上「距離 `< δ` ⇒ 函數值差 `≤ ε`」，`ps` 每段 `< δ`，
    遞增串列 `zs` 含 `ps` 的所有點、終點相同 ⇒ `|S(zs) − S(ps)| ≤ ε·(b − a)`。 -/
theorem rsum_refine {f : Real → Real} {lo hi ε δ : Real} (hε : 0 ≤ ε)
    (hu : ∀ p q, lo ≤ p → p ≤ hi → lo ≤ q → q ≤ hi → abs (p - q) < δ → abs (f p - f q) ≤ ε) :
    ∀ (ps : List Real) (a : Real) (zs : List Real),
    List.Pairwise (· ≤ ·) (a :: ps) → List.Pairwise (· ≤ ·) (a :: zs) → Fine δ a ps →
    (∀ p, p ∈ ps → p ∈ a :: zs) → lastPt a zs = lastPt a ps →
    (∀ p, p ∈ a :: zs → lo ≤ p ∧ p ≤ hi) →
    abs (rsum f a zs - rsum f a ps) ≤ ε * (lastPt a ps - a)
  | [], a, zs, _, hz, _, _, hlast, _ => by
    -- 終點就是 `a`：`zs` 的點全等於 `a`，Riemann 和為 0
    have hlast' : lastPt a zs = a := hlast
    have hall : ∀ p, p ∈ a :: zs → abs (f p - f a) ≤ ε := fun p hp => by
      have h1 := le_lastPt a zs hz p hp
      rw [hlast'] at h1
      have h2 : a ≤ p := by
        rcases List.mem_cons.mp hp with e | hp'
        · rw [e]; exact le_refl a
        · exact (List.pairwise_cons.mp hz).1 p hp'
      rw [le_antisymm _ _ h1 h2, sub_self, abs_of_nonneg (le_refl 0)]; exact hε
    have h := rsum_local f (f a) ε a zs hz hall
    rw [hlast', sub_self, mul_zero, mul_zero] at h
    show abs (rsum f a zs - 0) ≤ ε * (a - a)
    rw [sub_self a, mul_zero]; exact h
  | x₁ :: rest, a, zs, hps, hz, hfine, hmem, hlast, hbd => by
    have hps' := List.pairwise_cons.mp hps
    have hax : a ≤ x₁ := hps'.1 x₁ List.mem_cons_self
    have hfine' : x₁ - a < δ ∧ Fine δ x₁ rest := hfine
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (hmem x₁ List.mem_cons_self)
    have hrestmem : ∀ p, p ∈ rest → p ∈ a :: zs := fun p hp => hmem p (List.mem_cons_of_mem _ hp)
    show abs (rsum f a zs - (f a * (x₁ - a) + rsum f x₁ rest)) ≤ ε * (lastPt x₁ rest - a)
    cases pre with
    | nil =>
      -- `x₁ = a`，`zs = post`
      simp only [List.nil_append, List.cons.injEq] at hsplit
      obtain ⟨hxa, hzs⟩ := hsplit
      subst hzs
      subst hxa
      rw [sub_self, mul_zero, zero_add]
      exact rsum_refine hε hu rest _ zs hps'.2 hz hfine'.2 hrestmem hlast hbd
    | cons a' pre' =>
      simp only [List.cons_append, List.cons.injEq] at hsplit
      obtain ⟨_, hzs⟩ := hsplit
      subst hzs
      have hz' := List.pairwise_cons.mp hz
      have hsplitP := List.pairwise_append.mp hz'.2
      have hpost : List.Pairwise (· ≤ ·) (x₁ :: post) := hsplitP.2.1
      -- 前段 `a :: pre' ++ [x₁]` 的點都在 `[a, x₁]` 內
      have hle1 : ∀ p, p ∈ pre' → p ≤ x₁ := fun p hp => hsplitP.2.2 p hp x₁ List.mem_cons_self
      have hchunkP : List.Pairwise (· ≤ ·) (a :: (pre' ++ [x₁])) := by
        refine List.pairwise_cons.mpr ⟨fun p hp => hz'.1 p (by
          rcases List.mem_append.mp hp with h | h
          · exact List.mem_append_left _ h
          · rw [List.mem_singleton] at h; rw [h]; exact List.mem_append_right _ List.mem_cons_self),
          List.pairwise_append.mpr ⟨hsplitP.1, List.pairwise_singleton _ _, fun p hp q hq => by
            rw [List.mem_singleton] at hq; rw [hq]; exact hle1 p hp⟩⟩
      have hchunk : ∀ p, p ∈ a :: (pre' ++ [x₁]) → abs (f p - f a) ≤ ε := fun p hp => by
        have hpz : p ∈ a :: (pre' ++ x₁ :: post) := by
          rcases List.mem_cons.mp hp with e | hp'
          · rw [e]; exact List.mem_cons_self
          · rcases List.mem_append.mp hp' with h | h
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
            · rw [List.mem_singleton] at h; rw [h]
              exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
        have hap : a ≤ p := by
          rcases List.mem_cons.mp hpz with e | h
          · rw [e]; exact le_refl a
          · exact hz'.1 p h
        have hpx : p ≤ x₁ := by
          rcases List.mem_cons.mp hp with e | hp'
          · rw [e]; exact hax
          · rcases List.mem_append.mp hp' with h | h
            · exact hle1 p h
            · rw [List.mem_singleton] at h; rw [h]; exact le_refl x₁
        refine hu p a (hbd p hpz).1 (hbd p hpz).2 (hbd a List.mem_cons_self).1
          (hbd a List.mem_cons_self).2 ?_
        rw [abs_of_nonneg (sub_nonneg hap)]
        exact lt_of_le_of_lt (add_le_add_right hpx (-a)) hfine'.1
      have hloc := rsum_local f (f a) ε a (pre' ++ [x₁]) hchunkP hchunk
      rw [show lastPt a (pre' ++ [x₁]) = x₁ from lastPt_append a x₁ pre' []] at hloc
      -- 後段歸納
      have hmem2 : ∀ p, p ∈ rest → p ∈ x₁ :: post := fun p hp => by
        have hp1 := hrestmem p hp
        have hxp : x₁ ≤ p := (List.pairwise_cons.mp hps'.2).1 p hp
        rcases List.mem_cons.mp hp1 with e | h
        · rw [e] at hxp ⊢; rw [le_antisymm _ _ hax hxp]; exact List.mem_cons_self
        · rcases List.mem_append.mp h with h | h
          · rw [le_antisymm _ _ (hle1 p h) hxp]; exact List.mem_cons_self
          · exact h
      have hlast2 : lastPt x₁ post = lastPt x₁ rest := by
        have := hlast; rw [lastPt_append] at this; exact this
      have hbd2 : ∀ p, p ∈ x₁ :: post → lo ≤ p ∧ p ≤ hi := fun p hp =>
        hbd p (List.mem_cons_of_mem _ (List.mem_append_right _ hp))
      have ih := rsum_refine hε hu rest x₁ post hps'.2 hpost hfine'.2 hmem2 hlast2 hbd2
      rw [rsum_append]
      have e : rsum f a (pre' ++ [x₁]) + rsum f x₁ post - (f a * (x₁ - a) + rsum f x₁ rest)
          = (rsum f a (pre' ++ [x₁]) - f a * (x₁ - a)) + (rsum f x₁ post - rsum f x₁ rest) := by
        ring_ac
      have e2 : ε * (lastPt x₁ rest - a) = ε * (x₁ - a) + ε * (lastPt x₁ rest - x₁) := by
        ring_ac_cancel_left (ε * x₁)
      rw [e, e2]
      exact le_trans _ _ _ (abs_triangle _ _) (add_le_add hloc ih)

open scoped Classical in
/-- **兩個細分割的 Riemann 和很接近**：`ps`、`qs` 都是 `[a, b]` 上每段 `< δ` 的分割 ⇒
    `|S(ps) − S(qs)| ≤ 2ε·(b − a)`。共同加細取 `mergeSort (ps ++ qs)`。 -/
theorem rsum_close {f : Real → Real} {a b ε δ : Real} (hε : 0 ≤ ε)
    (hu : ∀ p q, a ≤ p → p ≤ b → a ≤ q → q ≤ b → abs (p - q) < δ → abs (f p - f q) ≤ ε)
    {ps qs : List Real} (hp : List.Pairwise (· ≤ ·) (a :: ps)) (hq : List.Pairwise (· ≤ ·) (a :: qs))
    (hpf : Fine δ a ps) (hqf : Fine δ a qs) (hpl : lastPt a ps = b) (hql : lastPt a qs = b) :
    abs (rsum f a ps - rsum f a qs) ≤ (ε + ε) * (b - a) := by
  let le : Real → Real → Bool := fun x y => decide (x ≤ y)
  let zs := (ps ++ qs).mergeSort le
  have hmemz : ∀ p, p ∈ zs ↔ p ∈ ps ∨ p ∈ qs := fun p => by
    simp only [zs, List.mem_mergeSort, List.mem_append]
  have hge : ∀ p, p ∈ zs → a ≤ p := fun p hp' => by
    rcases (hmemz p).mp hp' with h | h
    · exact (List.pairwise_cons.mp hp).1 p h
    · exact (List.pairwise_cons.mp hq).1 p h
  have hle : ∀ p, p ∈ zs → p ≤ b := fun p hp' => by
    rcases (hmemz p).mp hp' with h | h
    · rw [← hpl]; exact le_lastPt a ps hp p (List.mem_cons_of_mem _ h)
    · rw [← hql]; exact le_lastPt a qs hq p (List.mem_cons_of_mem _ h)
  have hzsort : List.Pairwise (· ≤ ·) zs := by
    have h := List.pairwise_mergeSort (le := le)
      (fun x y z hxy hyz => by
        simp only [le, decide_eq_true_eq] at hxy hyz ⊢; exact le_trans _ _ _ hxy hyz)
      (fun x y => by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact le_total x y)
      (ps ++ qs)
    exact h.imp (fun hxy => by simpa [le] using hxy)
  have hz : List.Pairwise (· ≤ ·) (a :: zs) := List.pairwise_cons.mpr ⟨hge, hzsort⟩
  have hab : a ≤ b := by rw [← hpl]; exact le_lastPt a ps hp a List.mem_cons_self
  have hbd : ∀ p, p ∈ a :: zs → a ≤ p ∧ p ≤ b := fun p hp' => by
    rcases List.mem_cons.mp hp' with e | h
    · rw [e]; exact ⟨le_refl a, hab⟩
    · exact ⟨hge p h, hle p h⟩
  have hlastz : lastPt a zs = b := by
    refine le_antisymm _ _ (hbd _ (lastPt_mem a zs)).2 (le_lastPt a zs hz b ?_)
    have hb := lastPt_mem a ps
    rw [hpl] at hb
    rcases List.mem_cons.mp hb with e | h
    · rw [e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ((hmemz b).mpr (Or.inl h))
  have h1 := rsum_refine hε hu ps a zs hp hz hpf
    (fun p h => List.mem_cons_of_mem _ ((hmemz p).mpr (Or.inl h))) (by rw [hlastz, hpl]) hbd
  have h2 := rsum_refine hε hu qs a zs hq hz hqf
    (fun p h => List.mem_cons_of_mem _ ((hmemz p).mpr (Or.inr h))) (by rw [hlastz, hql]) hbd
  rw [hpl] at h1
  rw [hql] at h2
  have e : rsum f a ps - rsum f a qs
      = (rsum f a zs - rsum f a qs) + -(rsum f a zs - rsum f a ps) := by
    ring_ac_cancel_left (rsum f a zs)
  rw [e, right_distrib]
  refine le_trans _ _ _ (abs_triangle _ _) ?_
  rw [abs_neg, add_comm (ε * (b - a))]
  exact add_le_add h2 h1

end Integral

end Minilib
