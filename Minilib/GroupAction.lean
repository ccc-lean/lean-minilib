/-
# Minilib.GroupAction

**群論：群作用、軌道–穩定子定理、Burnside 引理**。**本層零公理**
（計數用古典可判定性），依賴 `FiniteGroup`。

有限群與有限集合都以「不重複且含全部元素的串列」列舉（同 `FiniteGroup`）；
子集大小是串列中滿足謂詞的個數（`count`，在群上即 `FiniteGroup.card`）。

- `IsAction act`：`act 1 x = x`、`act (ab) x = act a (act b x)`。
- **軌道** `orbit act x`、**穩定子** `stabilizer act x`（是子群，
  `stabilizer_isSubgroup`）、**不動點集** `fixed act g`。
- **軌道–穩定子定理**（`orbit_stabilizer`）：
  `|軌道 x| · |穩定子 x| = |G|`。證明是雙重計數：數滿足 `act g x = y`
  的 `(g, y)` 對，左邊每個 `g` 恰配一個 `y`，右邊每個軌道中的 `y`
  恰配 `|穩定子 x|` 個 `g`（纖維是穩定子的陪集）。
- **Burnside 引理**（`burnside`）：`|G| · 軌道數 = Σ_g |Fix(g)|`，
  其中軌道數以「代表元串列」`reps` 的長度表示（`IsReps`：每點恰在
  一個代表元的軌道中；存在性 `exists_reps`）。證明同樣雙重計數：
  `Σ_g |Fix(g)| = Σ_x |穩定子 x|`，再依軌道分組，每條軌道貢獻 `|G|`。
-/

import Minilib.FiniteGroup

set_option autoImplicit false

namespace Minilib

namespace GroupAction

open Group Monoid GroupHom

variable {G X : Type} [Group G]

open scoped Classical

/-! ## 群作用、軌道、穩定子、不動點 -/

/-- 群作用：單位元不動、乘法對應合成。 -/
def IsAction (act : G → X → X) : Prop :=
  (∀ x, act one x = x) ∧ ∀ a b x, act (a * b) x = act a (act b x)

/-- `x` 的軌道：`{act g x | g ∈ G}`。 -/
def orbit (act : G → X → X) (x : X) : Set X := fun y => ∃ g, act g x = y

/-- `x` 的穩定子：`{g | act g x = x}`。 -/
def stabilizer (act : G → X → X) (x : X) : Set G := fun g => act g x = x

/-- `g` 的不動點集：`{x | act g x = x}`。 -/
def fixed (act : G → X → X) (g : G) : Set X := fun x => act g x = x

/-- `act g⁻¹` 是 `act g` 的左逆。 -/
theorem act_inv_apply {act : G → X → X} (h : IsAction act) (g : G) (x : X) :
    act (inv g) (act g x) = x := by
  rw [← h.2, mul_left_inv, h.1]

/-- `act g⁻¹` 是 `act g` 的右逆。 -/
theorem act_apply_inv {act : G → X → X} (h : IsAction act) (g : G) (x : X) :
    act g (act (inv g) x) = x := by
  rw [← h.2, mul_right_inv, h.1]

/-- 每點都在自己的軌道中。 -/
theorem mem_orbit_self {act : G → X → X} (h : IsAction act) (x : X) :
    x ∈ orbit act x := ⟨one, h.1 x⟩

/-- **軌道相同或不交**：`y` 在 `x` 的軌道中 ⇒ 兩條軌道相等。 -/
theorem orbit_eq_of_mem {act : G → X → X} (h : IsAction act) {x y : X}
    (hy : y ∈ orbit act x) : orbit act y = orbit act x := by
  obtain ⟨g, hg⟩ := hy
  apply Set.ext
  intro z
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a * g, by rw [h.2, hg]; exact ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a * inv g, by rw [h.2, ← hg, act_inv_apply h]; exact ha⟩

/-- **穩定子是子群**。 -/
theorem stabilizer_isSubgroup {act : G → X → X} (h : IsAction act) (x : X) :
    IsSubgroup (stabilizer act x) := by
  refine ⟨h.1 x, fun a b ha hb => ?_, fun a ha => ?_⟩
  · show act (a * b) x = x
    have ha' : act a x = x := ha
    have hb' : act b x = x := hb
    rw [h.2, hb', ha']
  · show act (inv a) x = x
    have ha' : act a x = x := ha
    rw [← ha', act_inv_apply h, ha']

/-- 單位元的不動點是全部的點。 -/
theorem mem_fixed_one {act : G → X → X} (h : IsAction act) (x : X) :
    x ∈ fixed act one := h.1 x

/-! ## 計數：`count` 與 `sumOver` -/

/-- 串列中滿足謂詞 `P` 的元素個數（在群上即 `FiniteGroup.card`）。 -/
noncomputable def count {α : Type} (l : List α) (P : Set α) : Nat :=
  l.countP (fun x => decide (P x))

/-- 沿串列求和。 -/
def sumOver {α : Type} (l : List α) (f : α → Nat) : Nat := (l.map f).sum

/-- 串列列舉了整個型別：不重複、含所有元素（`FiniteGroup.IsEnum` 的一般版）。 -/
def IsEnumOf {α : Type} (l : List α) : Prop := l.Nodup ∧ ∀ x, x ∈ l

omit [Group G] in
/-- `count` 在群上就是 `FiniteGroup.card`。 -/
theorem count_eq_card (l : List G) (P : Set G) : count l P = FiniteGroup.card l P := rfl

theorem count_congr {α : Type} (l : List α) {P Q : Set α}
    (h : ∀ x, P x ↔ Q x) : count l P = count l Q :=
  List.countP_congr (fun x _ => by simp only [decide_eq_true_eq]; exact h x)

theorem count_eq_zero {α : Type} {l : List α} {P : Set α}
    (h : ∀ x, ¬ P x) : count l P = 0 :=
  List.countP_eq_zero.mpr (fun x _ hx => absurd (of_decide_eq_true hx) (h x))

theorem count_pos_of_mem {α : Type} {l : List α} {P : Set α} {a : α}
    (ha : a ∈ l) (hP : P a) : 0 < count l P :=
  List.countP_pos_iff.mpr ⟨a, ha, decide_eq_true hP⟩

/-- 列舉串列中單元集的計數是 1。 -/
theorem count_singleton {α : Type} {l : List α} (hl : IsEnumOf l) (a : α) :
    count l (fun x => a = x) = 1 := by
  have hperm : (l.filter (fun x => decide (a = x))).Perm [a] := by
    refine (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ hl.1) (by simp)).mpr
      fun x => ?_
    simp only [List.mem_filter, List.mem_singleton, decide_eq_true_eq]
    exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hl.2 a, h.symm⟩⟩
  unfold count
  rw [List.countP_eq_length_filter, hperm.length_eq]; rfl

theorem sumOver_cons {α : Type} (a : α) (l : List α) (f : α → Nat) :
    sumOver (a :: l) f = f a + sumOver l f := rfl

theorem sumOver_congr {α : Type} (l : List α) {f g : α → Nat}
    (h : ∀ x, f x = g x) : sumOver l f = sumOver l g := by
  unfold sumOver
  congr 1
  exact List.map_congr_left (fun x _ => h x)

theorem sumOver_add {α : Type} (l : List α) (f g : α → Nat) :
    sumOver l (fun x => f x + g x) = sumOver l f + sumOver l g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sumOver_cons, sumOver_cons, sumOver_cons, ih]; omega

theorem sumOver_eq_zero {α : Type} {l : List α} {f : α → Nat}
    (h : ∀ x ∈ l, f x = 0) : sumOver l f = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [sumOver_cons, h a (List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- **雙重求和交換**。 -/
theorem sumOver_swap {α β : Type} (l : List α) (m : List β) (f : α → β → Nat) :
    sumOver l (fun a => sumOver m (f a)) = sumOver m (fun b => sumOver l (fun a => f a b)) := by
  induction l with
  | nil =>
    exact (sumOver_eq_zero (fun b _ => rfl)).symm
  | cons a l ih =>
    rw [sumOver_cons, ih, ← sumOver_add]
    exact sumOver_congr m (fun b => by rw [sumOver_cons])

theorem sumOver_const {α : Type} (l : List α) (c : Nat) :
    sumOver l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumOver]
  | cons a l ih => rw [sumOver_cons, ih, List.length_cons, Nat.succ_mul]; omega

/-- 計數是示性函數的和。 -/
theorem count_eq_sumOver {α : Type} (l : List α) (P : Set α) :
    count l P = sumOver l (fun x => if P x then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold count at *
    rw [List.countP_cons, sumOver_cons, ← ih]
    by_cases hP : P a
    · rw [ite_eq_left (by simp [hP] : decide (P a) = true), ite_eq_left hP]; omega
    · rw [ite_eq_right (by simp [hP] : ¬ decide (P a) = true), ite_eq_right hP]; omega

/-- 在 `P` 上取常數 `c`、其餘為 0 的和是 `|P| · c`。 -/
theorem sumOver_indicator_const {α : Type} (l : List α) (P : Set α) (c : Nat) :
    sumOver l (fun x => if P x then c else 0) = count l P * c := by
  induction l with
  | nil => simp [sumOver, count]
  | cons a l ih =>
    rw [sumOver_cons, ih]
    unfold count at ⊢
    rw [List.countP_cons]
    by_cases hP : P a <;> simp [hP, Nat.add_mul, Nat.one_mul] <;> omega

/-- **雙重計數**：數滿足 `Q a b` 的 `(a, b)` 對，兩種數法相同。 -/
theorem double_count {α β : Type} (l : List α) (m : List β) (Q : α → β → Prop) :
    sumOver l (fun a => count m (Q a)) = sumOver m (fun b => count l (fun a => Q a b)) := by
  rw [sumOver_congr l (fun a => count_eq_sumOver m (Q a)), sumOver_swap,
    sumOver_congr m (fun b => (count_eq_sumOver l (fun a => Q a b)).symm)]

/-- 示性函數在唯一滿足的代表元處取值：和就是該常數。 -/
theorem sumOver_unique_indicator {α : Type} {l : List α} (hl : l.Nodup)
    {P : α → Prop} {c : Nat}
    (h : ∃ r, r ∈ l ∧ P r ∧ ∀ r', r' ∈ l → P r' → r' = r) :
    sumOver l (fun r => if P r then c else 0) = c := by
  induction l with
  | nil => obtain ⟨r, hr, -, -⟩ := h; exact absurd hr (by simp)
  | cons a l ih =>
    obtain ⟨r, hr, hPr, huniq⟩ := h
    rw [sumOver_cons]
    by_cases hPa : P a
    · have hra : r = a := (huniq a (List.mem_cons_self) hPa).symm
      rw [ite_eq_left hPa]
      have hzero : sumOver l (fun r => if P r then c else 0) = 0 := by
        apply sumOver_eq_zero
        intro x hx
        apply ite_eq_right
        intro hPx
        have hxa : x = a := (huniq x (List.mem_cons_of_mem a hx) hPx).trans hra
        exact (List.nodup_cons.mp hl).1 (hxa ▸ hx)
      omega
    · rw [ite_eq_right hPa, Nat.zero_add]
      apply ih (List.nodup_cons.mp hl).2
      refine ⟨r, ?_, hPr, fun r' hr' hPr' => huniq r' (List.mem_cons_of_mem a hr') hPr'⟩
      cases List.mem_cons.mp hr with
      | inl h' => exact absurd (h' ▸ hPr) hPa
      | inr h' => exact h'

/-! ## 軌道–穩定子定理 -/

variable {act : G → X → X} {elemsG : List G} {elemsX : List X}

/-- 纖維 `{g | act g x = y}`（`y` 在軌道中）是穩定子的陪集，
所以大小等於穩定子。 -/
theorem fiber_eq_stabilizer (h : IsAction act) (heG : FiniteGroup.IsEnum elemsG)
    {x y : X} (hy : y ∈ orbit act x) :
    count elemsG (fun g => act g x = y) = count elemsG (stabilizer act x) := by
  obtain ⟨g0, hg0⟩ := hy
  have hiff : ∀ g, (act g x = y) ↔ FiniteGroup.coset g0 (stabilizer act x) g := by
    intro g
    constructor
    · intro hg
      show act (inv g0 * g) x = x
      rw [h.2, hg, ← hg0, act_inv_apply h]
    · intro hg
      have hg' : act (inv g0 * g) x = x := hg
      have e : g = g0 * (inv g0 * g) := by
        rw [← Monoid.mul_assoc, mul_right_inv, Monoid.one_mul]
      rw [e, h.2, hg', hg0]
  rw [count_congr elemsG hiff, count_eq_card, FiniteGroup.card_coset heG,
    ← count_eq_card]

/-- **軌道–穩定子定理**：`|軌道 x| · |穩定子 x| = |G|`。 -/
theorem orbit_stabilizer (h : IsAction act) (heG : FiniteGroup.IsEnum elemsG)
    (heX : IsEnumOf elemsX) (x : X) :
    count elemsX (orbit act x) * count elemsG (stabilizer act x) = elemsG.length := by
  calc count elemsX (orbit act x) * count elemsG (stabilizer act x)
      = sumOver elemsX (fun y => if y ∈ orbit act x
          then count elemsG (stabilizer act x) else 0) :=
        (sumOver_indicator_const elemsX (orbit act x) _).symm
    _ = sumOver elemsX (fun y => count elemsG (fun g => act g x = y)) := by
        apply sumOver_congr
        intro y
        by_cases hy : y ∈ orbit act x
        · rw [ite_eq_left hy, fiber_eq_stabilizer h heG hy]
        · rw [ite_eq_right hy]
          exact (count_eq_zero (fun g hg => hy ⟨g, hg⟩)).symm
    _ = sumOver elemsG (fun g => count elemsX (fun y => act g x = y)) :=
        (double_count elemsG elemsX (fun g y => act g x = y)).symm
    _ = sumOver elemsG (fun _ => 1) :=
        sumOver_congr elemsG (fun g => count_singleton heX (act g x))
    _ = elemsG.length := by rw [sumOver_const, Nat.mul_one]

/-- 同一軌道中各點的穩定子一樣大（由軌道–穩定子定理消去軌道大小）。 -/
theorem stabilizer_count_eq_of_mem_orbit (h : IsAction act)
    (heG : FiniteGroup.IsEnum elemsG) (heX : IsEnumOf elemsX)
    {x y : X} (hy : y ∈ orbit act x) :
    count elemsG (stabilizer act y) = count elemsG (stabilizer act x) := by
  have hpos : 0 < count elemsX (orbit act x) :=
    count_pos_of_mem (heX.2 x) (mem_orbit_self h x)
  have e1 := orbit_stabilizer h heG heX x
  have e2 := orbit_stabilizer h heG heX y
  rw [orbit_eq_of_mem h hy] at e2
  exact Nat.mul_left_cancel hpos (by rw [e1, e2])

/-! ## Burnside 引理 -/

/-- 代表元串列：不重複，且每點恰在一個代表元的軌道中。
其長度就是軌道數。 -/
def IsReps (act : G → X → X) (reps : List X) : Prop :=
  reps.Nodup ∧ ∀ x, ∃ r, r ∈ reps ∧ x ∈ orbit act r ∧
    ∀ r', r' ∈ reps → x ∈ orbit act r' → r' = r

/-- **代表元串列存在**（對列舉串列歸納：新點不在已有軌道中就加入）。 -/
theorem exists_reps (h : IsAction act) (heX : IsEnumOf elemsX) :
    ∃ reps, IsReps act reps := by
  have aux : ∀ l : List X, ∃ reps : List X, reps.Nodup ∧
      (∀ r r', r ∈ reps → r' ∈ reps → r ∈ orbit act r' → r = r') ∧
      ∀ x ∈ l, ∃ r, r ∈ reps ∧ x ∈ orbit act r ∧
        ∀ r', r' ∈ reps → x ∈ orbit act r' → r' = r := by
    intro l
    induction l with
    | nil =>
      exact ⟨[], List.nodup_nil, fun r _ hr => absurd hr (by simp),
        fun x hx => absurd hx (by simp)⟩
    | cons a l ih =>
      obtain ⟨reps, hnd, hpair, hcov⟩ := ih
      by_cases hex : ∃ r, r ∈ reps ∧ a ∈ orbit act r
      · obtain ⟨r, hr, ha⟩ := hex
        refine ⟨reps, hnd, hpair, fun x hx => ?_⟩
        cases List.mem_cons.mp hx with
        | inl hxa =>
          subst hxa
          exact ⟨r, hr, ha, fun r' hr' hr'x =>
            hpair r' r hr' hr (by
              have e : orbit act r' = orbit act r :=
                (orbit_eq_of_mem h hr'x).symm.trans (orbit_eq_of_mem h ha)
              rw [← e]; exact mem_orbit_self h r')⟩
        | inr hx => exact hcov x hx
      · refine ⟨a :: reps, List.nodup_cons.mpr ⟨?_, hnd⟩, ?_, fun x hx => ?_⟩
        · intro ha
          exact hex ⟨a, ha, mem_orbit_self h a⟩
        · intro r r' hr hr' hrr'
          cases List.mem_cons.mp hr with
          | inl hra =>
            cases List.mem_cons.mp hr' with
            | inl hr'a => exact hra.trans hr'a.symm
            | inr hr' =>
              exact absurd ⟨r', hr', by rw [← hra]; exact hrr'⟩ hex
          | inr hr =>
            cases List.mem_cons.mp hr' with
            | inl hr'a =>
              exact absurd ⟨r, hr, by
                have hrr'' : r ∈ orbit act a := by rw [← hr'a]; exact hrr'
                have e : orbit act a = orbit act r :=
                  (orbit_eq_of_mem h hrr'').symm
                rw [← e]; exact mem_orbit_self h a⟩ hex
            | inr hr' => exact hpair r r' hr hr' hrr'
        · cases List.mem_cons.mp hx with
          | inl hxa =>
            refine ⟨a, List.mem_cons_self, by rw [hxa]; exact mem_orbit_self h a,
              fun r' hr' hr'x => ?_⟩
            cases List.mem_cons.mp hr' with
            | inl hr'a => exact hr'a
            | inr hr' =>
              exact absurd ⟨r', hr', by rw [← hxa]; exact hr'x⟩ hex
          | inr hx =>
            obtain ⟨r, hr, hxr, huniq⟩ := hcov x hx
            refine ⟨r, List.mem_cons_of_mem a hr, hxr, fun r' hr' hr'x => ?_⟩
            cases List.mem_cons.mp hr' with
            | inl hr'a =>
              exact absurd ⟨r, hr, by
                have hr'x' : x ∈ orbit act a := by rw [← hr'a]; exact hr'x
                have e : orbit act a = orbit act r :=
                  (orbit_eq_of_mem h hr'x').symm.trans (orbit_eq_of_mem h hxr)
                rw [← e]; exact mem_orbit_self h a⟩ hex
            | inr hr' => exact huniq r' hr' hr'x
  obtain ⟨reps, hnd, -, hcov⟩ := aux elemsX
  exact ⟨reps, hnd, fun x => hcov x (heX.2 x)⟩

/-- **Burnside 引理**：`|G| · 軌道數 = Σ_g |Fix(g)|`
（乘法形式，避免除法；軌道數是代表元串列的長度）。 -/
theorem burnside (h : IsAction act) (heG : FiniteGroup.IsEnum elemsG)
    (heX : IsEnumOf elemsX) {reps : List X} (hreps : IsReps act reps) :
    elemsG.length * reps.length
      = sumOver elemsG (fun g => count elemsX (fixed act g)) := by
  have step1 : sumOver elemsG (fun g => count elemsX (fixed act g))
      = sumOver elemsX (fun x => count elemsG (stabilizer act x)) :=
    double_count elemsG elemsX (fun g x => act g x = x)
  have step2 : sumOver elemsX (fun x => count elemsG (stabilizer act x))
      = sumOver reps (fun r => sumOver elemsX (fun x =>
          if x ∈ orbit act r then count elemsG (stabilizer act x) else 0)) := by
    rw [sumOver_swap]
    apply sumOver_congr
    intro x
    obtain ⟨r, hr, hxr, huniq⟩ := hreps.2 x
    exact (sumOver_unique_indicator hreps.1
      ⟨r, hr, hxr, fun r' hr' hr'x => huniq r' hr' hr'x⟩).symm
  have step3 : ∀ r, sumOver elemsX (fun x =>
        if x ∈ orbit act r then count elemsG (stabilizer act x) else 0)
      = elemsG.length := by
    intro r
    calc sumOver elemsX (fun x =>
            if x ∈ orbit act r then count elemsG (stabilizer act x) else 0)
        = sumOver elemsX (fun x =>
            if x ∈ orbit act r then count elemsG (stabilizer act r) else 0) := by
          apply sumOver_congr
          intro x
          by_cases hx : x ∈ orbit act r
          · rw [ite_eq_left hx, ite_eq_left hx]
            rw [stabilizer_count_eq_of_mem_orbit h heG heX hx]
          · rw [ite_eq_right hx, ite_eq_right hx]
      _ = count elemsX (orbit act r) * count elemsG (stabilizer act r) :=
          sumOver_indicator_const elemsX (orbit act r) _
      _ = elemsG.length := orbit_stabilizer h heG heX r
  rw [step1, step2, sumOver_congr reps step3, sumOver_const, Nat.mul_comm]

/-- **Burnside 引理（存在形式）**：有自然數 `k`（軌道數）使
`|G| · k = Σ_g |Fix(g)|`。 -/
theorem burnside_exists (h : IsAction act) (heG : FiniteGroup.IsEnum elemsG)
    (heX : IsEnumOf elemsX) :
    ∃ k, elemsG.length * k
      = sumOver elemsG (fun g => count elemsX (fixed act g)) := by
  obtain ⟨reps, hreps⟩ := exists_reps h heX
  exact ⟨reps.length, burnside h heG heX hreps⟩

end GroupAction

end Minilib

