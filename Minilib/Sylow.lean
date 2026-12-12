/-
# Minilib.Sylow

**Sylow 第一定理（Wielandt 證明）**。**本層零公理**
（計數用古典可判定性），依賴 `GroupAction`（軌道–穩定子、代表元）
與 `SylowPrep`（子集計數、二項式係數 mod `p`）。

- **Sylow 第一定理**（`sylow_first`）：有限群 `G`、`p` 質數、
  `p^a ∣ |G|` ⇒ **存在大小恰為 `p^a` 的子群**（對任意 `a`，不需 `a`
  最大）。Wielandt 證明：`G` 以左乘作用在大小為 `p^a` 的子集上；
  子集數 `C(|G|, p^a) = t·u`（`|G| = p^a·t`、`p ∤ u`，見
  `SylowPrep.choose_pow_mul_eq`），所以某條軌道的大小中 `p` 的冪次
  不超過 `t` 中 `p` 的冪次；該軌道的穩定子 `H` 滿足 `p^a ∣ |H|`
  （軌道–穩定子定理），又 `|H| ≤ p^a`（`h ↦ h·s₀` 是 `H` 到子集的
  單射），故 `|H| = p^a`。
- 推論（`sylow_maximal`）：**Sylow `p`-子群存在**——有 `b` 與子群
  `H`，`|H| = p^b` 且 `p^(b+1) ∤ |G|`。
- 子集以謂詞 `Set G` 表示；大小為 `m` 的子集列舉為 `subsetsOf elems m`
  （子串列的元素謂詞），其長度是 `C(|G|, m)`，且
  `S ∈ subsetsOf elems m ⇔ |S| = m`（`mem_subsetsOf`）。
-/

import Minilib.GroupAction
import Minilib.SylowPrep

set_option autoImplicit false

namespace Minilib

namespace Sylow

open Group Monoid GroupHom GroupAction NumberTheory Binomial

variable {G : Type} [Group G]

open scoped Classical

/-! ## 計數小工具 -/

omit [Group G] in
/-- 在串列上單射的映射保持不重複。 -/
theorem nodup_map_on {α β : Type} {f : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) →
      l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: l, hinj, hnd => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, nodup_map_on
      (fun y hy z hz h => hinj y (List.mem_cons_of_mem x hy) z
        (List.mem_cons_of_mem x hz) h) (List.nodup_cons.mp hnd).2⟩
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    exact (List.nodup_cons.mp hnd).1
      (hinj x (List.mem_cons_self) y (List.mem_cons_of_mem x hy) hfy.symm ▸ hy)

omit [Group G] in
/-- 單射計數：`f` 把 `P` 單射地送進 `Q` ⇒ `|P| ≤ |Q|`。 -/
theorem count_le_of_inj {α : Type} {elems : List α} (he : elems.Nodup)
    (hall : ∀ x, x ∈ elems) {P Q : Set α} {f : α → α}
    (hmap : ∀ x, P x → Q (f x))
    (hinj : ∀ x y, P x → P y → f x = f y → x = y) :
    count elems P ≤ count elems Q := by
  unfold count
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter,
    ← List.length_map (f := f)]
  refine List.Nodup.length_le_of_subset ?_ ?_
  · refine nodup_map_on (fun x hx y hy h => hinj x y ?_ ?_ h)
      (List.Pairwise.filter _ he)
    · exact of_decide_eq_true (List.mem_filter.mp hx).2
    · exact of_decide_eq_true (List.mem_filter.mp hy).2
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact List.mem_filter.mpr ⟨hall (f x),
      decide_eq_true (hmap x (of_decide_eq_true (List.mem_filter.mp hx).2))⟩

omit [Group G] in
/-- 和的每一項被 `p` 整除 ⇒ 和被 `p` 整除（串列版）。 -/
theorem dvd_sumOver {α : Type} {p : Nat} {f : α → Nat} :
    ∀ {l : List α}, (∀ x ∈ l, p ∣ f x) → p ∣ sumOver l f
  | [], _ => Nat.dvd_zero p
  | x :: l, h => by
    rw [sumOver_cons]
    exact Nat.dvd_add (h x (List.mem_cons_self))
      (dvd_sumOver (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-! ## 大小為 `m` 的子集 -/

/-- 大小為 `m` 的子集的列舉：長度 `m` 的子串列的元素謂詞。 -/
def subsetsOf (elems : List G) (m : Nat) : List (Set G) :=
  ((sublists elems).filter (fun s => s.length = m)).map (fun s x => x ∈ s)

omit [Group G] in
/-- 不重複串列的子串列列舉不重複。 -/
theorem nodup_sublists {α : Type} :
    ∀ {l : List α}, l.Nodup → (sublists l).Nodup
  | [], _ => by simp [sublists]
  | a :: l, hnd => by
    have ha : a ∉ l := (List.nodup_cons.mp hnd).1
    have ih := nodup_sublists (List.nodup_cons.mp hnd).2
    rw [sublists, List.nodup_append]
    refine ⟨ih, nodup_map_on (fun x _ y _ h => (List.cons.inj h).2) ih,
      fun s hs t ht hst => ?_⟩
    obtain ⟨t', -, rfl⟩ := List.mem_map.mp ht
    exact ha ((mem_sublists_iff.mp hs).subset (hst ▸ List.mem_cons_self))

omit [Group G] in
/-- `subsetsOf` 不重複：子串列由其元素謂詞決定。 -/
theorem nodup_subsetsOf {elems : List G} (he : FiniteGroup.IsEnum elems)
    (m : Nat) : (subsetsOf elems m).Nodup := by
  unfold subsetsOf
  refine nodup_map_on (fun s hs t ht hEq => ?_)
    (List.Pairwise.filter _ (nodup_sublists he.1))
  have hs' : List.Sublist s elems :=
    mem_sublists_iff.mp ((List.mem_filter.mp hs).1)
  have ht' : List.Sublist t elems :=
    mem_sublists_iff.mp ((List.mem_filter.mp ht).1)
  calc s = elems.filter (fun x => @decide (x ∈ s) (Classical.propDecidable _)) :=
        (filter_mem_eq_of_sublist he.1 hs').symm
    _ = elems.filter (fun x => @decide (x ∈ t) (Classical.propDecidable _)) := by
        apply List.filter_congr
        intro x _
        apply decide_eq_decide.mpr
        have hiff : (x ∈ s) ↔ (x ∈ t) := by rw [congrFun hEq x]
        exact hiff
    _ = t := filter_mem_eq_of_sublist he.1 ht'

omit [Group G] in
/-- **大小為 `m` 的子集恰有 `C(|G|, m)` 個**。 -/
theorem length_subsetsOf (elems : List G) (m : Nat) :
    (subsetsOf elems m).length = choose elems.length m := by
  unfold subsetsOf
  rw [List.length_map, length_filter_sublists]

omit [Group G] in
/-- `S` 在列舉中 ⇔ `|S| = m`。 -/
theorem mem_subsetsOf {elems : List G} (he : FiniteGroup.IsEnum elems)
    {S : Set G} {m : Nat} :
    S ∈ subsetsOf elems m ↔ FiniteGroup.card elems S = m := by
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    have hs' : List.Sublist s elems :=
      mem_sublists_iff.mp ((List.mem_filter.mp hs).1)
    have hlen : s.length = m := of_decide_eq_true (List.mem_filter.mp hs).2
    unfold FiniteGroup.card
    rw [List.countP_eq_length_filter]
    show (elems.filter (fun x => @decide (x ∈ s) (Classical.propDecidable _))).length = m
    rw [filter_mem_eq_of_sublist he.1 hs', hlen]
  · intro h
    refine List.mem_map.mpr ⟨elems.filter (fun x => decide (S x)), ?_, ?_⟩
    · refine List.mem_filter.mpr ⟨mem_sublists_iff.mpr List.filter_sublist, ?_⟩
      show decide ((elems.filter (fun x => decide (S x))).length = m) = true
      rw [decide_eq_true_eq, ← h]
      unfold FiniteGroup.card
      rw [List.countP_eq_length_filter]
    · apply Set.ext
      intro x
      constructor
      · intro hx
        exact of_decide_eq_true (List.mem_filter.mp hx).2
      · intro hx
        exact List.mem_filter.mpr ⟨he.2 x, decide_eq_true hx⟩

/-! ## 左乘作用在子集上 -/

/-- 左乘作用：`g·S = {g·x | x ∈ S}`。 -/
def actSub (g : G) (S : Set G) : Set G := fun y => ∃ x, S x ∧ g * x = y

/-- 左乘是群作用。 -/
theorem isAction_actSub : IsAction (actSub (G := G)) := by
  refine ⟨fun S => ?_, fun a b S => ?_⟩
  · apply Set.ext
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [Monoid.one_mul]
    · intro hy
      exact ⟨y, hy, Monoid.one_mul y⟩
  · apply Set.ext
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨b * x, ⟨x, hx, rfl⟩, by rw [Monoid.mul_assoc]⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by rw [Monoid.mul_assoc]⟩

/-- 左乘不改變子集大小。 -/
theorem card_actSub {elems : List G} (he : FiniteGroup.IsEnum elems)
    (g : G) (S : Set G) :
    FiniteGroup.card elems (actSub g S) = FiniteGroup.card elems S := by
  have hEq : actSub g S = fun y => S (inv g * y) := by
    apply Set.ext
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      show S (inv g * (g * x))
      rwa [← Monoid.mul_assoc, mul_left_inv, Monoid.one_mul]
    · intro hy
      exact ⟨inv g * y, hy, by
        rw [← Monoid.mul_assoc, mul_right_inv, Monoid.one_mul]⟩
  rw [hEq]
  exact FiniteGroup.card_translate he g S

/-- 大小為 `m` 的子集（子型別）。 -/
abbrev Subsets (elems : List G) (m : Nat) : Type :=
  {S : Set G // S ∈ subsetsOf elems m}

/-- 左乘作用在子型別上（大小不變，故留在子型別中）。 -/
def actSub' {elems : List G} (he : FiniteGroup.IsEnum elems) {m : Nat}
    (g : G) (S : Subsets elems m) : Subsets elems m :=
  ⟨actSub g S.1, by
    rw [mem_subsetsOf he, card_actSub he]
    exact (mem_subsetsOf he).mp S.2⟩

/-- 子型別上的作用是群作用。 -/
theorem isAction_actSub' {elems : List G} (he : FiniteGroup.IsEnum elems)
    {m : Nat} : IsAction (actSub' he (m := m)) := by
  refine ⟨fun S => Subtype.ext (isAction_actSub.1 S.1),
    fun a b S => Subtype.ext (isAction_actSub.2 a b S.1)⟩

omit [Group G] in
/-- 子型別的列舉：`subsetsOf` 的 `attach`。 -/
theorem isEnumOf_subsets {elems : List G} (he : FiniteGroup.IsEnum elems)
    (m : Nat) : IsEnumOf (subsetsOf elems m).attach := by
  refine ⟨?_, fun x => List.mem_attach _ x⟩
  have hmap : ((subsetsOf elems m).attach.map Subtype.val).Nodup := by
    rw [List.attach_map_subtype_val]
    exact nodup_subsetsOf he m
  exact List.Pairwise.imp (fun {x y} hval hxy => hval (congrArg Subtype.val hxy))
    (List.pairwise_map.mp hmap)

omit [Group G] in
/-- **軌道大小之和 = 點的總數**（代表元分割）。 -/
theorem sum_orbit_count {X : Type} {act : G → X → X}
    {elemsX : List X} {reps : List X} (hreps : IsReps act reps) :
    sumOver reps (fun r => count elemsX (orbit act r)) = elemsX.length := by
  calc sumOver reps (fun r => count elemsX (orbit act r))
      = sumOver reps (fun r => sumOver elemsX
          (fun x => if x ∈ orbit act r then 1 else 0)) := by
        apply sumOver_congr
        intro r
        rw [sumOver_indicator_const, Nat.mul_one]
        rfl
    _ = sumOver elemsX (fun x => sumOver reps
          (fun r => if x ∈ orbit act r then 1 else 0)) :=
        sumOver_swap reps elemsX (fun r x => if x ∈ orbit act r then 1 else 0)
    _ = sumOver elemsX (fun _ => 1) := by
        apply sumOver_congr
        intro x
        obtain ⟨r, hr, hxr, huniq⟩ := hreps.2 x
        exact sumOver_unique_indicator hreps.1 ⟨r, hr, hxr, huniq⟩
    _ = elemsX.length := by rw [sumOver_const, Nat.mul_one]

/-- **穩定子不比子集大**：`h ↦ h·s₀`（`s₀ ∈ S`）是單射。 -/
theorem stabilizer_card_le {elems : List G} (he : FiniteGroup.IsEnum elems)
    {S : Set G} {s0 : G} (hs0 : S s0) :
    FiniteGroup.card elems (stabilizer actSub S)
      ≤ FiniteGroup.card elems S := by
  rw [← count_eq_card, ← count_eq_card]
  refine count_le_of_inj he.1 he.2 (f := fun h => h * s0) ?_ ?_
  · intro h hh
    have hh' : actSub h S = S := hh
    have : h * s0 ∈ actSub h S := ⟨s0, hs0, rfl⟩
    rwa [hh'] at this
  · intro x y _ _ h
    exact mul_right_cancel x s0 y h

/-! ## Sylow 第一定理 -/

/-- **Sylow 第一定理**（Wielandt）：`p` 質數、`p^a ∣ |G|` ⇒
存在大小恰為 `p^a` 的子群。 -/
theorem sylow_first {elems : List G} (he : FiniteGroup.IsEnum elems)
    {p a : Nat} (hp : Prime p) (hdvd : p ^ a ∣ elems.length) :
    ∃ H : Set G, IsSubgroup H ∧ FiniteGroup.card elems H = p ^ a := by
  have hpa : 0 < p ^ a := Nat.pow_pos (by have := hp.1; omega)
  have hn : 0 < elems.length :=
    List.length_pos_of_mem (he.2 one)
  obtain ⟨t, ht⟩ := hdvd
  have ht0 : 0 < t := by
    cases Nat.eq_zero_or_pos t with
    | inl h0 => rw [h0, Nat.mul_zero] at ht; omega
    | inr h1 => exact h1
  -- 子集數 `C(|G|, p^a) = t · u`，`p ∤ u`
  let u := choose (p ^ a * t - 1) (p ^ a - 1)
  have hu' : ¬ p ∣ u := not_dvd_choose_pred hp t ht0
  have hchoose : choose elems.length (p ^ a) = t * u := by
    rw [ht]; exact choose_pow_mul_eq hp ht0
  -- `t = p^v · t'`，`p ∤ t'`
  obtain ⟨v, t', ht', hpt', ht'0⟩ := exists_pow_mul_not_dvd hp t ht0
  -- 軌道分割
  obtain ⟨reps, hreps⟩ := exists_reps (isAction_actSub' he)
    (isEnumOf_subsets he (p ^ a))
  have hsum : sumOver reps
        (fun r => count (subsetsOf elems (p ^ a)).attach
          (orbit (actSub' he) r))
      = p ^ v * (t' * u) := by
    rw [sum_orbit_count hreps, List.length_attach, length_subsetsOf,
      hchoose, ht']
    grind
  -- 某條軌道的大小不被 `p^(v+1)` 整除
  obtain ⟨r, hr, hnotdvd⟩ :
      ∃ r ∈ reps, ¬ p ^ (v + 1) ∣
        count (subsetsOf elems (p ^ a)).attach (orbit (actSub' he) r) := by
    cases em (∃ r ∈ reps, ¬ p ^ (v + 1) ∣
        count (subsetsOf elems (p ^ a)).attach (orbit (actSub' he) r)) with
    | inl h => exact h
    | inr h =>
      exfalso
      have hall : ∀ r ∈ reps, p ^ (v + 1) ∣
          count (subsetsOf elems (p ^ a)).attach (orbit (actSub' he) r) :=
        fun r hr => by_contra fun hnd => h ⟨r, hr, hnd⟩
      obtain ⟨c, hc⟩ := dvd_sumOver hall
      rw [hsum] at hc
      have hpc : p ∣ t' * u := by
        have h2 : p ^ v * (t' * u) = p ^ v * (p * c) := by
          rw [hc, Nat.pow_succ]; grind
        exact ⟨c, Nat.eq_of_mul_eq_mul_left
          (Nat.pow_pos (by have := hp.1; omega)) h2⟩
      cases euclid_lemma hp hpc with
      | inl h1 => exact hpt' h1
      | inr h1 => exact hu' h1
  -- 軌道–穩定子
  let O := count (subsetsOf elems (p ^ a)).attach (orbit (actSub' he) r)
  let St := count elems (stabilizer (actSub' he) r)
  have hOS : O * St = elems.length :=
    orbit_stabilizer (isAction_actSub' he) he (isEnumOf_subsets he _) r
  have hOpos : 0 < O :=
    count_pos_of_mem (List.mem_attach _ r)
      (mem_orbit_self (isAction_actSub' he) r)
  have hStpos : 0 < St :=
    count_pos_of_mem (P := stabilizer (actSub' he) r) (he.2 one) ((isAction_actSub' he).1 r)
  -- `O = p^w · o'`，`p ∤ o'`，且 `w ≤ v`
  obtain ⟨w, o', hOw, hpo', ho'0⟩ := exists_pow_mul_not_dvd hp O hOpos
  have hwv : w ≤ v := by
    by_cases hle : w ≤ v
    · exact hle
    · exfalso
      have hgt : v < w := Nat.lt_of_not_le hle
      exact hnotdvd ⟨p ^ (w - (v + 1)) * o', by
        show O = p ^ (v + 1) * (p ^ (w - (v + 1)) * o')
        have hpow : p ^ w = p ^ (v + 1) * p ^ (w - (v + 1)) := by
          rw [← Nat.pow_add, show v + 1 + (w - (v + 1)) = w by omega]
        rw [hOw, hpow]; grind⟩
  -- 故 `p^a ∣ St`
  have hpadvd : p ^ a ∣ St := by
    have heq : o' * St = p ^ (a + v - w) * t' := by
      have h1 : p ^ w * (o' * St) = p ^ w * (p ^ (a + v - w) * t') := by
        calc p ^ w * (o' * St) = O * St := by rw [hOw]; grind
          _ = p ^ (a + v) * t' := by rw [hOS, ht, ht', Nat.pow_add]; grind
          _ = p ^ w * (p ^ (a + v - w) * t') := by
              rw [← Nat.mul_assoc, ← Nat.pow_add,
                show w + (a + v - w) = a + v by omega]
      exact Nat.eq_of_mul_eq_mul_left
        (Nat.pow_pos (by have := hp.1; omega)) h1
    have h2 : p ^ (a + v - w) ∣ St :=
      pow_dvd_of_not_dvd_mul hp hpo' ⟨t', heq⟩
    refine Nat.dvd_trans ⟨p ^ (v - w), by
      rw [← Nat.pow_add, show a + (v - w) = a + v - w by omega]⟩ h2
  -- 穩定子（子集版）大小恰為 `p^a`
  let S := r.1
  have hScard : FiniteGroup.card elems S = p ^ a :=
    (mem_subsetsOf he).mp r.2
  obtain ⟨s0, hs0⟩ := FiniteGroup.exists_of_card_pos
    (show 0 < FiniteGroup.card elems S by rw [hScard]; exact hpa)
  have hStEq : St = FiniteGroup.card elems (stabilizer actSub S) := by
    rw [← count_eq_card]
    apply count_congr
    intro g
    constructor
    · intro hg
      have hg' : actSub' he g r = r := hg
      exact congrArg Subtype.val hg'
    · intro hg
      have hg' : actSub g S = S := hg
      exact Subtype.ext hg'
  have hle : St ≤ p ^ a := by
    rw [hStEq, ← hScard]
    exact stabilizer_card_le he hs0
  have hge : p ^ a ≤ St := Nat.le_of_dvd hStpos hpadvd
  exact ⟨stabilizer actSub S, stabilizer_isSubgroup isAction_actSub S,
    by rw [← hStEq]; omega⟩

/-- **Sylow `p`-子群存在**：有 `b` 與子群 `H`，`|H| = p^b`
且 `p^(b+1) ∤ |G|`。 -/
theorem sylow_maximal {elems : List G} (he : FiniteGroup.IsEnum elems)
    {p : Nat} (hp : Prime p) :
    ∃ (b : Nat) (H : Set G), IsSubgroup H ∧ FiniteGroup.card elems H = p ^ b
      ∧ ¬ p ^ (b + 1) ∣ elems.length := by
  have hn : 0 < elems.length := List.length_pos_of_mem (he.2 one)
  obtain ⟨b, t, ht, hpt, _⟩ := exists_pow_mul_not_dvd hp elems.length hn
  obtain ⟨H, hH, hcard⟩ := sylow_first he hp ⟨t, ht⟩
  refine ⟨b, H, hH, hcard, fun hdvd => hpt ?_⟩
  obtain ⟨c, hc⟩ := hdvd
  rw [ht, Nat.pow_succ] at hc
  have h2 : p ^ b * t = p ^ b * (p * c) := by rw [hc]; grind
  exact ⟨c, Nat.eq_of_mul_eq_mul_left
    (Nat.pow_pos (by have := hp.1; omega)) h2⟩

end Sylow

end Minilib
