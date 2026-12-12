/-
# Minilib.ConstructiblePrep

**尺規作圖數的前置基礎**（主定理在 `Constructible`）。**本層零新公理**，
依賴 `FieldExt`（塔律）、`Sqrt`、`RationalRoot`。

- **有理數子域** `ratSubfield`：`ℚ ⊆ ℝ`，載體以「`x·b = ±a`（`a b : Nat`、
  `b ≠ 0`）」呈現，避免先建 `Rat` 型別與嵌入。附**最低項表示**
  `exists_lowest`（分子分母互質，供有理根定理使用）。
- **廣義塔律** `tower_law_gen`：`FieldExt.tower_law` 只處理塔頂為全體 `L`
  的情形；這裡推廣到三個子域 `F ⊆ K ⊆ G`：`[K:F] = n`、`[G:K] = m`
  ⇒ **`[G:F] = n * m`**。
- **二次擴張** `quadExt F hxF hx`：`F(√x)`，載體 `{a + b√x | a b ∈ F}`，
  次數為 1 或 2（`quadExt_degree`）。
- **基底抽取** `exists_basis_of_spans`：張成族中可抽出基底
  （極大獨立子族的歸納版本），供「`[F:ℚ]` 有限 ⇒ `[F:K]` 有限」使用。
-/

import Minilib.FieldExt
import Minilib.Sqrt
import Minilib.RationalRoot

set_option autoImplicit false

namespace Minilib

namespace Constructible

open Ring CommRing Field Real FieldExt Matrix LinearOrderedField

attribute [local instance] Classical.propDecidable

/-! ## 有理數子域 `ℚ ⊆ ℝ` -/

/-- `natCast n ≠ 0`（`n ≠ 0`）。 -/
theorem natCast_ne_zero {n : Nat} (hn : n ≠ 0) : natCast n ≠ 0 := by
  intro h
  have hpos := natCast_pos n (Nat.pos_of_ne_zero hn)
  rw [h] at hpos
  exact lt_irrefl 0 hpos

/-- **有理數的載體**：`x·b = a` 或 `x·b = -a`（`a b : Nat`、`b ≠ 0`）。 -/
def ratCarrier : Set Real :=
  fun x => ∃ a b : Nat, b ≠ 0 ∧ (x * natCast b = natCast a ∨ x * natCast b = -natCast a)

/-- `x·b = ±a` 形式的加法封閉（符號分案，混合符號時比較分子大小）。 -/
theorem ratCarrier_add {x y : Real} (hx : x ∈ ratCarrier) (hy : y ∈ ratCarrier) :
    x + y ∈ ratCarrier := by
  obtain ⟨a, b, hb, hxb⟩ := hx
  obtain ⟨c, d, hd, hyd⟩ := hy
  have hbd : b * d ≠ 0 := Nat.mul_ne_zero hb hd
  have key : (x + y) * natCast (b * d)
      = (x * natCast b) * natCast d + natCast b * (y * natCast d) := by
    rw [natCast_mul]; grind
  cases hxb with
  | inl hxb =>
    cases hyd with
    | inl hyd =>
      refine ⟨a * d + b * c, b * d, hbd, Or.inl ?_⟩
      rw [key, hxb, hyd, natCast_add, natCast_mul, natCast_mul]
    | inr hyd =>
      -- (x+y)·bd = ad - bc，依大小取符號
      have hval : (x + y) * natCast (b * d) = natCast (a * d) - natCast (b * c) := by
        rw [key, hxb, hyd, natCast_mul, natCast_mul]; grind
      cases em (b * c ≤ a * d) with
      | inl hle =>
        refine ⟨a * d - b * c, b * d, hbd, Or.inl ?_⟩
        rw [hval]
        have hsub : natCast (a * d - b * c) + natCast (b * c) = natCast (a * d) := by
          rw [← natCast_add, Nat.sub_add_cancel hle]
        grind
      | inr hle =>
        refine ⟨b * c - a * d, b * d, hbd, Or.inr ?_⟩
        rw [hval]
        have hsub : natCast (b * c - a * d) + natCast (a * d) = natCast (b * c) := by
          rw [← natCast_add, Nat.sub_add_cancel (Nat.le_of_not_le hle)]
        grind
  | inr hxb =>
    cases hyd with
    | inl hyd =>
      have hval : (x + y) * natCast (b * d) = natCast (b * c) - natCast (a * d) := by
        rw [key, hxb, hyd, natCast_mul, natCast_mul]; grind
      cases em (a * d ≤ b * c) with
      | inl hle =>
        refine ⟨b * c - a * d, b * d, hbd, Or.inl ?_⟩
        rw [hval]
        have hsub : natCast (b * c - a * d) + natCast (a * d) = natCast (b * c) := by
          rw [← natCast_add, Nat.sub_add_cancel hle]
        grind
      | inr hle =>
        refine ⟨a * d - b * c, b * d, hbd, Or.inr ?_⟩
        rw [hval]
        have hsub : natCast (a * d - b * c) + natCast (b * c) = natCast (a * d) := by
          rw [← natCast_add, Nat.sub_add_cancel (Nat.le_of_not_le hle)]
        grind
    | inr hyd =>
      refine ⟨a * d + b * c, b * d, hbd, Or.inr ?_⟩
      rw [key, hxb, hyd, natCast_add, natCast_mul, natCast_mul]; grind

/-- **有理數子域 `ℚ ⊆ ℝ`**。 -/
def ratSubfield : Subfield Real where
  carrier := ratCarrier
  zero_mem := ⟨0, 1, (by decide : (1 : Nat) ≠ 0), Or.inl (zero_mul _)⟩
  one_mem := ⟨1, 1, (by decide : (1 : Nat) ≠ 0), Or.inl (by rw [natCast_one]; grind)⟩
  add_mem := ratCarrier_add
  neg_mem := by
    rintro x ⟨a, b, hb, hx⟩
    cases hx with
    | inl hx => exact ⟨a, b, hb, Or.inr (by grind)⟩
    | inr hx => exact ⟨a, b, hb, Or.inl (by grind)⟩
  mul_mem := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨c, d, hd, hy⟩
    have key : (x * y) * natCast (b * d) = (x * natCast b) * (y * natCast d) := by
      rw [natCast_mul]; grind
    cases hx with
    | inl hx =>
      cases hy with
      | inl hy =>
        exact ⟨a * c, b * d, Nat.mul_ne_zero hb hd,
          Or.inl (by rw [key, hx, hy, natCast_mul])⟩
      | inr hy =>
        exact ⟨a * c, b * d, Nat.mul_ne_zero hb hd,
          Or.inr (by rw [key, hx, hy, natCast_mul]; grind)⟩
    | inr hx =>
      cases hy with
      | inl hy =>
        exact ⟨a * c, b * d, Nat.mul_ne_zero hb hd,
          Or.inr (by rw [key, hx, hy, natCast_mul]; grind)⟩
      | inr hy =>
        exact ⟨a * c, b * d, Nat.mul_ne_zero hb hd,
          Or.inl (by rw [key, hx, hy, natCast_mul]; grind)⟩
  inv_mem := by
    rintro x ⟨a, b, hb, hx⟩ hx0
    have ha : a ≠ 0 := by
      intro ha
      subst ha
      cases hx with
      | inl hx =>
        rw [show natCast 0 = (0 : Real) from rfl] at hx
        exact hx0 ((Field.mul_eq_zero x (natCast b) hx).elim id
          (fun h => absurd h (natCast_ne_zero hb)))
      | inr hx =>
        rw [show natCast 0 = (0 : Real) from rfl] at hx
        have hx' : x * natCast b = 0 := by grind
        exact hx0 ((Field.mul_eq_zero x (natCast b) hx').elim id
          (fun h => absurd h (natCast_ne_zero hb)))
    have hinv : Field.inv x * x = 1 := Field.inv_mul_cancel x hx0
    cases hx with
    | inl hx =>
      exact ⟨b, a, ha, Or.inl (by
        have h := congrArg (fun z => Field.inv x * z) hx
        grind)⟩
    | inr hx =>
      exact ⟨b, a, ha, Or.inr (by
        have h := congrArg (fun z => Field.inv x * z) hx
        grind)⟩

/-- 自然數嵌入在 `ℚ` 中。 -/
theorem natCast_mem_rat (n : Nat) : natCast n ∈ ratSubfield :=
  ⟨n, 1, (by decide : (1 : Nat) ≠ 0), Or.inl (by rw [natCast_one]; grind)⟩

/-- 整數字面值在 `ℚ` 中（`0, 1, 2, 3` 等由 `natCast` 呈現者）。 -/
theorem two_mem_rat : (2 : Real) ∈ ratSubfield := natCast_mem_rat 2

/-- `3 ∈ ℚ`。 -/
theorem three_mem_rat : (3 : Real) ∈ ratSubfield := natCast_mem_rat 3

/-- **最低項表示**：有理數可寫成互質的 `p/q`（`x·q = ±|p|`，符號由 `p` 決定）。
供有理根定理（`NumberTheory.rational_root`）使用。 -/
theorem exists_lowest {x : Real} (hx : x ∈ ratSubfield) :
    ∃ p : Int, ∃ q : Nat, q ≠ 0 ∧ Int.gcd p q = 1 ∧
      x * natCast q = (if 0 ≤ p then natCast p.natAbs else -natCast p.natAbs) := by
  obtain ⟨a, b, hb, hx⟩ := hx
  -- 約分：g = gcd a b，a = g·a'，b = g·b'，gcd a' b' = 1
  obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right a b
  have hg : Nat.gcd a b ≠ 0 := by
    intro h
    rw [h, Nat.zero_mul] at hb'
    exact hb hb'
  have hb'0 : b' ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at hb'
    exact hb hb'
  have hcop : Nat.gcd a' b' = 1 := by
    have h1 : a / Nat.gcd a b = a' :=
      (congrArg (· / Nat.gcd a b) ha').trans
        (Nat.mul_div_cancel_left a' (Nat.pos_of_ne_zero hg))
    have h2 : b / Nat.gcd a b = b' :=
      (congrArg (· / Nat.gcd a b) hb').trans
        (Nat.mul_div_cancel_left b' (Nat.pos_of_ne_zero hg))
    have h3 := Nat.coprime_div_gcd_div_gcd
      (m := a) (n := b) (Nat.pos_of_ne_zero hg)
    rw [h1, h2] at h3
    exact h3
  -- 消去公因子 g
  have hcancel : x * natCast b' = natCast a' ∨ x * natCast b' = -natCast a' := by
    have hfac : natCast (Nat.gcd a b) * (x * natCast b')
        = natCast (Nat.gcd a b) * natCast a'
          ∨ natCast (Nat.gcd a b) * (x * natCast b')
            = natCast (Nat.gcd a b) * (-natCast a') := by
      cases hx with
      | inl hx =>
        refine Or.inl ?_
        have h1 : x * natCast b = natCast (Nat.gcd a b) * natCast a' := by
          rw [hx, congrArg natCast ha', natCast_mul]
        have h2 : x * natCast b
            = natCast (Nat.gcd a b) * (x * natCast b') := by
          rw [congrArg natCast hb', natCast_mul]; grind
        rw [← h2, h1]
      | inr hx =>
        refine Or.inr ?_
        have h1 : x * natCast b = natCast (Nat.gcd a b) * (-natCast a') := by
          rw [hx, congrArg natCast ha', natCast_mul]; grind
        have h2 : x * natCast b
            = natCast (Nat.gcd a b) * (x * natCast b') := by
          rw [congrArg natCast hb', natCast_mul]; grind
        rw [← h2, h1]
    cases hfac with
    | inl h =>
      exact Or.inl (Field.mul_left_cancel _ (natCast_ne_zero hg) _ _ h)
    | inr h =>
      exact Or.inr (Field.mul_left_cancel _ (natCast_ne_zero hg) _ _ h)
  cases hcancel with
  | inl h =>
    refine ⟨(a' : Int), b', hb'0, ?_, ?_⟩
    · show Nat.gcd (a' : Int).natAbs (b' : Int).natAbs = 1
      simp only [Int.natAbs_natCast]
      exact hcop
    · rw [ite_eq_left (by omega : (0 : Int) ≤ (a' : Int))]
      simpa using h
  | inr h =>
    refine ⟨-(a' : Int), b', hb'0, ?_, ?_⟩
    · show Nat.gcd (-(a' : Int)).natAbs (b' : Int).natAbs = 1
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      exact hcop
    · by_cases ha'0 : a' = 0
      · subst ha'0
        rw [ite_eq_left (by omega : (0 : Int) ≤ -((0 : Nat) : Int))]
        rw [show natCast 0 = (0 : Real) from rfl, neg_zero] at h
        exact h
      · rw [ite_eq_right (by omega : ¬ (0 : Int) ≤ -(a' : Int))]
        simp only [Int.natAbs_neg, Int.natAbs_natCast]
        exact h

/-! ## 廣義塔律：三個子域 `F ⊆ K ⊆ G` -/

section TowerGen

variable {L : Type} [Field L]

/-- **乘積族張成（廣義）**：`e` 張成 `K`（在 `F` 上）、`f` 張成 `G`（在 `K` 上）
⇒ `{eᵢfⱼ}` 張成 `G`（在 `F` 上）。 -/
theorem spans_product_gen {F K G : Subfield L} {n m : Nat}
    {e : Fin n → L} {f : Fin m → L}
    (he : Spans F e K.carrier) (hf : Spans K f G.carrier) :
    ∀ x ∈ G.carrier, ∃ c : Fin n → Fin m → L, (∀ i j, c i j ∈ F) ∧
      sumFin n (fun i => sumFin m (fun j => c i j * (e i * f j))) = x := by
  intro x hx
  obtain ⟨d, hdK, hd⟩ := hf x hx
  have hex : ∀ j, ∃ c : Fin n → L, (∀ i, c i ∈ F) ∧ combo e c = d j :=
    fun j => he (d j) (hdK j)
  let c' : Fin m → Fin n → L := fun j => Classical.choose (hex j)
  have hc'F : ∀ j i, c' j i ∈ F :=
    fun j => (Classical.choose_spec (hex j)).1
  have hc' : ∀ j, combo e (c' j) = d j :=
    fun j => (Classical.choose_spec (hex j)).2
  refine ⟨fun i j => c' j i, fun i j => hc'F j i, ?_⟩
  calc sumFin n (fun i => sumFin m (fun j => c' j i * (e i * f j)))
      = sumFin m (fun j => sumFin n (fun i => c' j i * (e i * f j))) :=
        sumFin_comm n m _
    _ = sumFin m (fun j => (sumFin n (fun i => c' j i * e i)) * f j) := by
        apply sumFin_congr
        intro j
        rw [sumFin_mul]
        apply sumFin_congr
        intro i
        grind
    _ = combo f d := by
        apply sumFin_congr
        intro j
        rw [← hc' j]
        rfl
    _ = x := hd

/-- 張成子域載體的族非空（`1` 必須被張成）。 -/
theorem spans_carrier_pos {K G : Subfield L} {m : Nat} {f : Fin m → L}
    (h : Spans K f G.carrier) : 0 < m := by
  cases m with
  | zero =>
    obtain ⟨c, -, hc⟩ := h 1 G.one_mem
    exact False.elim (zero_ne_one hc)
  | succ m => exact Nat.succ_pos m

/-- **乘積基底（廣義）**：`e` 是 `K/F` 的基底、`f` 是 `G/K` 的基底
⇒ `prodVec e f` 是 `G/F` 的基底（`n * m` 個元素）。 -/
def basis_product_gen {F K G : Subfield L}
    (hFK : ∀ a, a ∈ F → a ∈ K) (hKG : ∀ a, a ∈ K → a ∈ G)
    {n m : Nat} (b₁ : Basis F K.carrier n) (b₂ : Basis K G.carrier m) :
    Basis F G.carrier (n * m) where
  vec := prodVec (spans_carrier_pos b₂.spans) b₁.vec b₂.vec
  mem k := by
    show prodVec (spans_carrier_pos b₂.spans) b₁.vec b₂.vec k ∈ G.carrier
    unfold prodVec
    exact G.mul_mem (hKG _ (b₁.mem _)) (b₂.mem _)
  indep c hcF hc k := by
    have hm : 0 < m := spans_carrier_pos b₂.spans
    have hsum : sumFin n (fun i => sumFin m (fun j =>
        c ⟨i.val * m + j.val, mul_add_lt i j⟩
        * (b₁.vec i * b₂.vec j))) = 0 := by
      have h := combo_prodVec hm b₁.vec b₂.vec
        (fun i j => c ⟨i.val * m + j.val, mul_add_lt i j⟩)
      rw [← h]
      have hcoeff : (fun k => c ⟨(k.val / m) * m + k.val % m,
          div_mul_add_mod_lt k⟩) = c := by
        funext k
        congr 1
        apply Fin.ext
        show (k.val / m) * m + k.val % m = k.val
        rw [Nat.mul_comm]
        exact Nat.div_add_mod k.val m
      exact (congrArg (combo (prodVec hm b₁.vec b₂.vec)) hcoeff).trans hc
    have hzero := indep_product hFK b₁.mem b₁.indep b₂.indep
      (fun i j => c ⟨i.val * m + j.val, mul_add_lt i j⟩)
      (fun i j => hcF _) hsum
      ⟨k.val / m, (Nat.div_lt_iff_lt_mul hm).mpr k.isLt⟩
      ⟨k.val % m, Nat.mod_lt k.val hm⟩
    have hk : (⟨(k.val / m) * m + k.val % m,
        div_mul_add_mod_lt k⟩ : Fin (n * m)) = k :=
      Fin.ext (by
        show (k.val / m) * m + k.val % m = k.val
        rw [Nat.mul_comm]
        exact Nat.div_add_mod k.val m)
    rw [← hk]
    exact hzero
  spans x hx := by
    have hm : 0 < m := spans_carrier_pos b₂.spans
    obtain ⟨c, hcF, hc⟩ := spans_product_gen b₁.spans b₂.spans x hx
    refine ⟨fun k => c ⟨k.val / m, (Nat.div_lt_iff_lt_mul hm).mpr k.isLt⟩
      ⟨k.val % m, Nat.mod_lt k.val hm⟩, fun k => hcF _ _, ?_⟩
    rw [combo_prodVec hm]
    exact hc

/-- **廣義塔律**：`F ⊆ K ⊆ G`，`[K:F] = n`、`[G:K] = m` ⇒ `[G:F] = n * m`。 -/
theorem tower_law_gen {F K G : Subfield L}
    (hFK : ∀ a, a ∈ F → a ∈ K) (hKG : ∀ a, a ∈ K → a ∈ G)
    {n m : Nat} (hn : HasDegree F K.carrier n)
    (hm : HasDegree K G.carrier m) : HasDegree F G.carrier (n * m) :=
  ⟨basis_product_gen hFK hKG (Classical.choice hn) (Classical.choice hm)⟩

end TowerGen

/-! ## 二次擴張 `F(√x)` -/

/-- **二次擴張** `F(√x)`（`x ∈ F`、`0 ≤ x`）：載體 `{a + b√x | a b ∈ F}`。 -/
def quadExt (F : Subfield Real) {x : Real} (hxF : x ∈ F) (hx : 0 ≤ x) :
    Subfield Real where
  carrier := fun y => ∃ a b : Real, a ∈ F ∧ b ∈ F ∧ y = a + b * sqrt x
  zero_mem := ⟨0, 0, F.zero_mem, F.zero_mem, by grind⟩
  one_mem := ⟨1, 0, F.one_mem, F.zero_mem, by grind⟩
  add_mem := by
    rintro y z ⟨a, b, ha, hb, rfl⟩ ⟨c, d, hc, hd, rfl⟩
    exact ⟨a + c, b + d, F.add_mem ha hc, F.add_mem hb hd, by grind⟩
  neg_mem := by
    rintro y ⟨a, b, ha, hb, rfl⟩
    exact ⟨-a, -b, F.neg_mem ha, F.neg_mem hb, by grind⟩
  mul_mem := by
    rintro y z ⟨a, b, ha, hb, rfl⟩ ⟨c, d, hc, hd, rfl⟩
    refine ⟨a * c + b * d * x, a * d + b * c,
      F.add_mem (F.mul_mem ha hc) (F.mul_mem (F.mul_mem hb hd) hxF),
      F.add_mem (F.mul_mem ha hd) (F.mul_mem hb hc), ?_⟩
    have hsqrt : sqrt x * sqrt x = x := mul_self_sqrt hx
    grind
  inv_mem := by
    rintro y ⟨a, b, ha, hb, rfl⟩ hy0
    cases em (sqrt x ∈ F) with
    | inl hs =>
      -- √x ∈ F 時 y ∈ F，逆元也在 F 中
      have hyF : a + b * sqrt x ∈ F :=
        F.add_mem ha (F.mul_mem hb hs)
      exact ⟨Field.inv (a + b * sqrt x), 0, F.inv_mem hyF hy0, F.zero_mem,
        by grind⟩
    | inr hs =>
      -- 共軛乘積 d = a² - b²x ≠ 0，逆元為 (a - b√x)/d
      have hd : a * a - b * b * x ≠ 0 := by
        intro hd
        have hsqrt : sqrt x * sqrt x = x := mul_self_sqrt hx
        cases em (b = 0) with
        | inl hb0 =>
          subst hb0
          apply hy0
          have ha0 : a = 0 := by
            have h : a * a = 0 := by grind
            exact (Field.mul_eq_zero a a h).elim id id
          grind
        | inr hb0 =>
          apply hs
          -- x = (a/b)²，故 √x = |a/b| ∈ F
          have hbx : x = (a * Field.inv b) * (a * Field.inv b) := by
            have hbb : b * Field.inv b = 1 := Field.mul_inv_cancel b hb0
            have hbb2 : (b * b) * (Field.inv b * Field.inv b) = 1 := by grind
            grind
          have hsqrt_eq : sqrt x = abs (a * Field.inv b) := by
            rw [hbx]
            exact sqrt_mul_self_eq_abs _
          rw [hsqrt_eq]
          have hab : a * Field.inv b ∈ F :=
            F.mul_mem ha (F.inv_mem hb hb0)
          unfold abs
          split
          · exact hab
          · exact F.neg_mem hab
      refine ⟨a * Field.inv (a * a - b * b * x),
        -b * Field.inv (a * a - b * b * x),
        F.mul_mem ha (F.inv_mem (F.sub_mem (F.mul_mem ha ha)
          (F.mul_mem (F.mul_mem hb hb) hxF)) hd),
        F.mul_mem (F.neg_mem hb) (F.inv_mem (F.sub_mem (F.mul_mem ha ha)
          (F.mul_mem (F.mul_mem hb hb) hxF)) hd), ?_⟩
      have hsqrt : sqrt x * sqrt x = x := mul_self_sqrt hx
      have hdd : (a * a - b * b * x) * Field.inv (a * a - b * b * x) = 1 :=
        Field.mul_inv_cancel _ hd
      apply Field.inv_eq_of_mul_eq_one
      grind

/-- `F ⊆ F(√x)`。 -/
theorem subset_quadExt (F : Subfield Real) {x : Real} (hxF : x ∈ F)
    (hx : 0 ≤ x) : ∀ a, a ∈ F → a ∈ quadExt F hxF hx :=
  fun a ha => ⟨a, 0, ha, F.zero_mem, by grind⟩

/-- `√x ∈ F(√x)`。 -/
theorem sqrt_mem_quadExt (F : Subfield Real) {x : Real} (hxF : x ∈ F)
    (hx : 0 ≤ x) : sqrt x ∈ quadExt F hxF hx :=
  ⟨0, 1, F.zero_mem, F.one_mem, by grind⟩

/-- **二次擴張單調性**：`F ⊆ G` ⇒ `F(√x) ⊆ G(√x)`（載體層面）。 -/
theorem quadExt_mono {F G : Subfield Real} (hFG : ∀ a, a ∈ F → a ∈ G)
    {x : Real} (hxF : x ∈ F) (hxG : x ∈ G) (hx : 0 ≤ x) :
    ∀ a, a ∈ quadExt F hxF hx → a ∈ quadExt G hxG hx := by
  rintro a ⟨u, v, hu, hv, rfl⟩
  exact ⟨u, v, hFG u hu, hFG v hv, rfl⟩

/-- **二次擴張的次數為 1 或 2**：`√x ∈ F` 時次數 1，否則 `{1, √x}` 為基底。 -/
theorem quadExt_degree (F : Subfield Real) {x : Real} (hxF : x ∈ F)
    (hx : 0 ≤ x) :
    HasDegree F (quadExt F hxF hx).carrier 1
      ∨ HasDegree F (quadExt F hxF hx).carrier 2 := by
  cases em (sqrt x ∈ F) with
  | inl hs =>
    refine Or.inl ⟨{
      vec := fun _ => 1
      mem := fun _ => subset_quadExt F hxF hx 1 F.one_mem
      indep := (basis_one F).indep
      spans := by
        rintro y ⟨a, b, ha, hb, rfl⟩
        exact ⟨fun _ => a + b * sqrt x,
          fun _ => F.add_mem ha (F.mul_mem hb hs), by
          rw [combo_one]; grind⟩ }⟩
  | inr hs =>
    refine Or.inr ⟨{
      vec := fun i => if i = 0 then 1 else sqrt x
      mem := by
        intro i
        by_cases hi : i = 0
        · rw [ite_eq_left hi]
          exact subset_quadExt F hxF hx 1 F.one_mem
        · rw [ite_eq_right hi]
          exact sqrt_mem_quadExt F hxF hx
      indep := by
        intro c hcF hc i
        have hcombo : c 0 + c 1 * sqrt x = 0 := by
          have h := hc
          unfold combo at h
          rw [sumFin_two] at h
          simp only [ite_eq_left,
            ite_eq_right (show ¬((1 : Fin 2) = 0) by decide)] at h
          grind
        have hc1 : c 1 = 0 := by
          cases em (c 1 = 0) with
          | inl h => exact h
          | inr h =>
            exfalso
            apply hs
            have hsqrt_eq : sqrt x = -c 0 * Field.inv (c 1) := by
              have hcc : c 1 * Field.inv (c 1) = 1 :=
                Field.mul_inv_cancel _ h
              grind
            rw [hsqrt_eq]
            exact F.mul_mem (F.neg_mem (hcF 0))
              (F.inv_mem (hcF 1) h)
        have hc0 : c 0 = 0 := by grind
        have hi : i = 0 ∨ i = 1 := by
          have hv : i.val = 0 ∨ i.val = 1 := by
            have h := i.isLt
            omega
          cases hv with
          | inl h => exact Or.inl (Fin.ext h)
          | inr h => exact Or.inr (Fin.ext h)
        cases hi with
        | inl h => rw [h]; exact hc0
        | inr h => rw [h]; exact hc1
      spans := by
        rintro y ⟨a, b, ha, hb, rfl⟩
        refine ⟨fun i => if i = 0 then a else b, fun i => by
          show (if i = 0 then a else b) ∈ F
          by_cases hi : i = 0
          · rw [ite_eq_left hi]; exact ha
          · rw [ite_eq_right hi]; exact hb, ?_⟩
        unfold combo
        rw [sumFin_two]
        simp only [ite_eq_left,
          ite_eq_right (show ¬((1 : Fin 2) = 0) by decide)]
        grind }⟩

/-! ## 基底抽取：張成族中抽出基底 -/

section BasisExtraction

variable {L : Type} [Field L]

/-- 在族尾端附加一個元素。 -/
def snoc {m : Nat} (f : Fin m → L) (z : L) : Fin (m + 1) → L :=
  fun i => if h : i.val < m then f ⟨i.val, h⟩ else z

omit [Field L] in
/-- `snoc` 在前 `m` 個指標上就是 `f`。 -/
theorem snoc_castSucc {m : Nat} (f : Fin m → L) (z : L) (i : Fin m) :
    snoc f z i.castSucc = f i := by
  unfold snoc
  rw [dite_eq_left (show i.castSucc.val < m from i.isLt)]
  exact congrArg f (Fin.ext rfl)

omit [Field L] in
/-- `snoc` 在最後一個指標上是 `z`。 -/
theorem snoc_last {m : Nat} (f : Fin m → L) (z : L) :
    snoc f z (Fin.last m) = z := by
  unfold snoc
  rw [dite_eq_right (by simp [Fin.last])]

/-- `snoc` 族的組合分解。 -/
theorem combo_snoc {m : Nat} (f : Fin m → L) (z : L) (c : Fin (m + 1) → L) :
    combo (snoc f z) c
      = combo f (fun i => c i.castSucc) + c (Fin.last m) * z := by
  unfold combo
  show sumFin m (fun i => c i.castSucc * snoc f z i.castSucc)
      + c (Fin.last m) * snoc f z (Fin.last m) = _
  rw [snoc_last]
  congr 1
  apply sumFin_congr
  intro i
  rw [snoc_castSucc]

/-- 組合對係數加法線性。 -/
theorem combo_add {m : Nat} (f a b : Fin m → L) :
    combo f (fun i => a i + b i) = combo f a + combo f b := by
  unfold combo
  show sumFin m (fun i => (a i + b i) * f i)
      = sumFin m (fun i => a i * f i) + sumFin m (fun i => b i * f i)
  rw [← sumFin_add]
  apply sumFin_congr
  intro i
  grind

/-- 組合對係數純量乘法線性。 -/
theorem combo_mul_left {m : Nat} (f a : Fin m → L) (k : L) :
    combo f (fun i => k * a i) = k * combo f a := by
  unfold combo
  show sumFin m (fun i => (k * a i) * f i)
      = k * sumFin m (fun i => a i * f i)
  rw [mul_sumFin]
  apply sumFin_congr
  intro i
  grind

/-- 組合按最後一項拆分。 -/
theorem combo_last_split {n : Nat} (e : Fin (n + 1) → L)
    (c : Fin (n + 1) → L) :
    combo e c = combo (fun i => e i.castSucc) (fun i => c i.castSucc)
      + c (Fin.last n) * e (Fin.last n) := rfl

/-- 係數補零嵌入：前 `n` 個係數給定、最後一個為 0。 -/
theorem combo_pad_zero {n : Nat} (e : Fin (n + 1) → L) (c : Fin n → L) :
    combo e (fun j => if h : j.val < n then c ⟨j.val, h⟩ else 0)
      = combo (fun i => e i.castSucc) c := by
  rw [combo_last_split]
  have h1 : combo (fun i => e i.castSucc)
      (fun i => (if h : i.castSucc.val < n
        then c ⟨i.castSucc.val, h⟩ else 0)) = combo
        (fun i => e i.castSucc) c := by
    apply sumFin_congr
    intro i
    show (if h : i.castSucc.val < n then c ⟨i.castSucc.val, h⟩
        else 0) * e i.castSucc = c i * e i.castSucc
    rw [dite_eq_left (show i.castSucc.val < n from i.isLt),
      congrArg c (Fin.ext rfl : (⟨i.castSucc.val, i.isLt⟩ : Fin n) = i)]
  rw [h1]
  have h2 : (if h : (Fin.last n).val < n
      then c ⟨(Fin.last n).val, h⟩ else 0) = 0 := by
    rw [dite_eq_right (by simp [Fin.last])]
  rw [h2]
  grind

/-- 補零係數仍在子域中。 -/
theorem pad_zero_mem {F : Subfield L} {n : Nat} {c : Fin n → L}
    (hcF : ∀ j, c j ∈ F) :
    ∀ j : Fin (n + 1), (if h : j.val < n then c ⟨j.val, h⟩ else 0) ∈ F := by
  intro j
  show (if h : j.val < n then c ⟨j.val, h⟩ else 0) ∈ F
  by_cases hj : j.val < n
  · rw [dite_eq_left hj]; exact hcF _
  · rw [dite_eq_right hj]; exact F.zero_mem

/-- **附加獨立性**：`z` 不在 `f` 的張成中且 `f` 獨立
⇒ `snoc f z` 獨立。 -/
theorem snoc_indep {F : Subfield L} {m : Nat} {f : Fin m → L} {z : L}
    (hindep : LinIndep F f)
    (hz : ¬ ∃ c, (∀ j, c j ∈ F) ∧ combo f c = z) :
    LinIndep F (snoc f z) := by
  intro c hcF hc i
  rw [combo_snoc] at hc
  have hlast0 : c (Fin.last m) = 0 := by
    cases em (c (Fin.last m) = 0) with
    | inl h => exact h
    | inr h =>
      exfalso
      apply hz
      refine ⟨fun j => -c j.castSucc * Field.inv (c (Fin.last m)),
        fun j => F.mul_mem (F.neg_mem (hcF _))
          (F.inv_mem (hcF _) h), ?_⟩
      have hcc : c (Fin.last m) * Field.inv (c (Fin.last m)) = 1 :=
        Field.mul_inv_cancel _ h
      have hcombo : combo f
          (fun j => -c j.castSucc * Field.inv (c (Fin.last m)))
          = -combo f (fun j : Fin m => c j.castSucc)
            * Field.inv (c (Fin.last m)) := by
        have hcoeff : (fun j : Fin m => -c j.castSucc
              * Field.inv (c (Fin.last m)))
            = fun j : Fin m => (-Field.inv (c (Fin.last m)))
              * c j.castSucc := by
          funext j
          grind
        rw [hcoeff, combo_mul_left]
        grind
      rw [hcombo]
      grind
  have hpre : ∀ j : Fin m, c j.castSucc = 0 := by
    apply hindep (fun j => c j.castSucc) (fun j => hcF _)
    grind
  by_cases hi : i.val < m
  · have hieq : i = (⟨i.val, hi⟩ : Fin m).castSucc := Fin.ext rfl
    rw [hieq]
    exact hpre _
  · have hieq : i = Fin.last m := Fin.ext (by
      have h := i.isLt
      simp only [Fin.last]
      omega)
    rw [hieq]
    exact hlast0

/-- **基底抽取**：任意族 `e` 的張成空間有基底 `f`，
且 `f` 的元素都在 `e` 的張成空間中。
對 `e` 的元素個數歸納：新元素已在舊基底張成中則不加，
否則附加之（附加後仍獨立）。 -/
theorem exists_basis_of_spans (F : Subfield L) :
    ∀ (n : Nat) (e : Fin n → L), ∃ (m : Nat) (f : Fin m → L),
      LinIndep F f
        ∧ (∀ i, ∃ c, (∀ j, c j ∈ F) ∧ combo e c = f i)
        ∧ ∀ x, (∃ c, (∀ j, c j ∈ F) ∧ combo e c = x)
            → ∃ c, (∀ j, c j ∈ F) ∧ combo f c = x
  | 0, e => ⟨0, fun i => i.elim0, fun c _ _ i => i.elim0,
      fun i => i.elim0,
      fun x ⟨c, hcF, hc⟩ => ⟨fun i => i.elim0, fun i => i.elim0, hc⟩⟩
  | n + 1, e => by
    obtain ⟨m, f, hindep, hfmem, hfspan⟩ :=
      exists_basis_of_spans F n (fun i => e i.castSucc)
    cases em (∃ c, (∀ j, c j ∈ F) ∧ combo f c = e (Fin.last n)) with
    | inl hlast =>
      -- 最後一個元素已在張成中：沿用 f
      refine ⟨m, f, hindep, ?_, ?_⟩
      · intro i
        obtain ⟨c, hcF, hc⟩ := hfmem i
        exact ⟨fun j => if h : j.val < n then c ⟨j.val, h⟩ else 0,
          pad_zero_mem hcF, by rw [combo_pad_zero, hc]⟩
      · intro x ⟨c, hcF, hc⟩
        obtain ⟨d, hdF, hd⟩ := hfspan _
          ⟨fun i => c i.castSucc, fun i => hcF _, rfl⟩
        obtain ⟨g, hgF, hg⟩ := hlast
        refine ⟨fun i => d i + c (Fin.last n) * g i,
          fun i => F.add_mem (hdF i) (F.mul_mem (hcF _) (hgF i)), ?_⟩
        rw [combo_add, combo_mul_left, hd, hg, ← hc, combo_last_split]
    | inr hlast =>
      -- 附加最後一個元素
      refine ⟨m + 1, snoc f (e (Fin.last n)),
        snoc_indep hindep hlast, ?_, ?_⟩
      · intro i
        by_cases hi : i.val < m
        · obtain ⟨c, hcF, hc⟩ := hfmem ⟨i.val, hi⟩
          refine ⟨fun j => if h : j.val < n then c ⟨j.val, h⟩ else 0,
            pad_zero_mem hcF, ?_⟩
          rw [combo_pad_zero, hc]
          show f ⟨i.val, hi⟩ = snoc f (e (Fin.last n)) i
          unfold snoc
          rw [dite_eq_left hi]
        · refine ⟨fun j => if j = Fin.last n then 1 else 0,
            fun j => by
              show (if j = Fin.last n then (1 : L) else 0) ∈ F
              by_cases hj : j = Fin.last n
              · rw [ite_eq_left hj]; exact F.one_mem
              · rw [ite_eq_right hj]; exact F.zero_mem, ?_⟩
          rw [combo_last_split]
          have h1 : combo (fun i => e i.castSucc)
              (fun i => if i.castSucc = Fin.last n then 1 else 0) = 0 := by
            unfold combo
            have hzero : sumFin n (fun i =>
                  (if i.castSucc = Fin.last n then (1 : L) else 0)
                    * e i.castSucc)
                = sumFin n (fun _ => (0 : L)) := by
              apply sumFin_congr
              intro j
              show (if j.castSucc = Fin.last n then (1 : L) else 0)
                  * e j.castSucc = 0
              rw [ite_eq_right (by
                intro hcon
                have hj := j.isLt
                have h2 := congrArg Fin.val hcon
                change j.val = n at h2
                omega)]
              grind
            rw [hzero, sumFin_zero]
          rw [h1, ite_eq_left rfl]
          show 0 + 1 * e (Fin.last n) = snoc f (e (Fin.last n)) i
          unfold snoc
          rw [dite_eq_right hi]
          grind
      · intro x ⟨c, hcF, hc⟩
        obtain ⟨d, hdF, hd⟩ := hfspan _
          ⟨fun i => c i.castSucc, fun i => hcF _, rfl⟩
        refine ⟨snoc d (c (Fin.last n)), fun i => by
          by_cases hi : i.val < m
          · show snoc d (c (Fin.last n)) i ∈ F
            unfold snoc
            rw [dite_eq_left hi]
            exact hdF _
          · show snoc d (c (Fin.last n)) i ∈ F
            unfold snoc
            rw [dite_eq_right hi]
            exact hcF _, ?_⟩
        rw [combo_snoc, snoc_last]
        have hpre : (fun i => snoc d (c (Fin.last n)) i.castSucc) = d := by
          funext i
          exact snoc_castSucc d _ i
        rw [hpre, hd, ← hc, combo_last_split]

end BasisExtraction

end Constructible

end Minilib
