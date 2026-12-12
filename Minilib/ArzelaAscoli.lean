/-
# Minilib.ArzelaAscoli

**Arzelà–Ascoli 定理**：`[a, b]` 上等度連續且逐點有界的函數列
有子列在 `[a, b]` 上一致收斂，極限函數連續。
依賴 `Sequence`（Bolzano–Weierstrass、Cauchy 判準）與 `Limits`
（連續性）；公理不超出既有白名單（實數公理與完備性，經 BW）。

證明走「有限 `δ`-網 + 巢狀子列對角線」，不需要枚舉有理數：
- `StrictInc φ`：子列指標（逐步嚴格遞增）；`exists_subseq_tendsTo_of_bounded`
  把 BW 的聚點形式升級成**收斂子列**形式。
- `exists_subseq_tendsTo_list`：有限個點上同時收斂的子列（對點表歸納）。
- `exists_net`：`[a, b]` 有有限 `δ`-網（取整引理 `exists_natCast_le_lt`）。
- 第 `m` 層用 `1/(m+1)`-網抽子列，巢狀複合得 `nestedSubseq`；
  對角線 `d n = Φ n n` 由等度連續性是**一致 Cauchy** 的，
  逐點取極限再升級成一致收斂。
- `EquicontinuousOn` 是**一致**等度連續（`δ` 與 `n` 和點都無關）；
  在緊區間上與逐點等度連續等價，本庫直接以此形式陳述。
  注意不需要假設每個 `F n` 連續；極限函數以 clamp 延拓到全直線，
  故在端點也（全域意義下）連續。
-/

import Minilib.Sequence
import Minilib.Limits

set_option autoImplicit false

namespace Minilib

namespace ArzelaAscoli

open Ring CommRing Field LinearOrderedField Real RealAnalysis

attribute [local instance] Classical.propDecidable

/-! ### 子列指標 -/

/-- 子列指標：逐步嚴格遞增的 `φ : Nat → Nat`。 -/
def StrictInc (φ : Nat → Nat) : Prop := ∀ n, φ n < φ (n + 1)

/-- 恆等指標是子列指標。 -/
theorem strictInc_id : StrictInc id := fun n => Nat.lt_succ_self n

/-- **子列指標單調**：`m ≤ n ⇒ φ m ≤ φ n`。 -/
theorem StrictInc.le_of_le {φ : Nat → Nat} (hφ : StrictInc φ) :
    ∀ {m n : Nat}, m ≤ n → φ m ≤ φ n := by
  intro m n hmn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have e : m + (k + 1) = (m + k) + 1 := by omega
    rw [e]
    exact Nat.le_trans ih (Nat.le_of_lt (hφ (m + k)))

/-- **子列指標嚴格單調**：`m < n ⇒ φ m < φ n`。 -/
theorem StrictInc.lt_of_lt {φ : Nat → Nat} (hφ : StrictInc φ) {m n : Nat}
    (hmn : m < n) : φ m < φ n :=
  Nat.lt_of_lt_of_le (hφ m) (hφ.le_of_le hmn)

/-- **子列指標不小於恆等**：`n ≤ φ n`。 -/
theorem StrictInc.le_apply {φ : Nat → Nat} (hφ : StrictInc φ) :
    ∀ n, n ≤ φ n := by
  intro n
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (hφ n))

/-- 子列指標的複合仍是子列指標。 -/
theorem StrictInc.comp {φ ψ : Nat → Nat} (hφ : StrictInc φ)
    (hψ : StrictInc ψ) : StrictInc (fun n => φ (ψ n)) :=
  fun n => hφ.lt_of_lt (hψ n)

/-- **收斂數列的子列收斂到同一極限**。 -/
theorem seqTendsTo_comp_inc {u : Nat → Real} {L : Real}
    (hu : SeqTendsTo u L) {ψ : Nat → Nat} (hψ : StrictInc ψ) :
    SeqTendsTo (fun n => u (ψ n)) L := by
  intro ε hε
  obtain ⟨N, hN⟩ := hu ε hε
  exact ⟨N, fun n hn => hN (ψ n) (Nat.le_trans hn (hψ.le_apply n))⟩

/-! ### 從聚點抽收斂子列 -/

/-- 依「下一步」函數遞迴造子列指標：`φ 0 = next 0 0`，
    `φ (n+1) = next (n+1) (φ n)`。 -/
noncomputable def subseqOf (next : Nat → Nat → Nat) : Nat → Nat
  | 0 => next 0 0
  | n + 1 => next (n + 1) (subseqOf next n)

/-- **有界數列有收斂子列**（Bolzano–Weierstrass 的子列形式）：
    由聚點 `L` 逐項挑 `|u (φ n) − L| < 1/(n+1)` 且 `φ` 嚴格遞增。 -/
theorem exists_subseq_tendsTo_of_bounded {u : Nat → Real} {B : Real}
    (hB : ∀ n, abs (u n) ≤ B) :
    ∃ φ, StrictInc φ ∧ ∃ L, SeqTendsTo (fun n => u (φ n)) L := by
  obtain ⟨L, hL⟩ := bolzano_weierstrass hB
  have hex : ∀ n k : Nat, ∃ m, k < m ∧
      abs (u m - L) < inv (natCast n + 1) := by
    intro n k
    have hpos : (0 : Real) < natCast n + 1 := by
      have := natCast_nonneg n; grind
    obtain ⟨m, hm, hclose⟩ := hL _ (inv_pos hpos) (k + 1)
    exact ⟨m, hm, hclose⟩
  let next : Nat → Nat → Nat := fun n k => Classical.choose (hex n k)
  have hnext : ∀ n k, k < next n k ∧
      abs (u (next n k) - L) < inv (natCast n + 1) :=
    fun n k => Classical.choose_spec (hex n k)
  refine ⟨subseqOf next, fun n => (hnext (n + 1) _).1, L, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := seq_inv_nat ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hclose : abs (u (subseqOf next n) - L) < inv (natCast n + 1) := by
    cases n with
    | zero => exact (hnext 0 0).2
    | succ n => exact (hnext (n + 1) _).2
  have hinv := hN n hn
  have hpos : (0 : Real) < inv (natCast n + 1) :=
    inv_pos (by have := natCast_nonneg n; grind)
  grind [abs]

/-- **有限個點上同時收斂的子列**：`F` 在點表 `pts` 的每點逐點有界，
    則有子列在每點都收斂（對點表歸納，逐點用 BW 抽子列再複合）。 -/
theorem exists_subseq_tendsTo_list (F : Nat → Real → Real) :
    ∀ pts : List Real, (∀ x ∈ pts, ∃ B, ∀ n, abs (F n x) ≤ B) →
    ∃ φ, StrictInc φ ∧ ∀ x ∈ pts, ∃ L, SeqTendsTo (fun n => F (φ n) x) L := by
  intro pts
  induction pts with
  | nil => exact fun _ => ⟨id, strictInc_id, fun x hx => (List.not_mem_nil hx).elim⟩
  | cons x pts ih =>
    intro hbd
    obtain ⟨φ, hφ, hconv⟩ := ih (fun y hy => hbd y (List.mem_cons_of_mem x hy))
    obtain ⟨B, hB⟩ := hbd x List.mem_cons_self
    obtain ⟨ψ, hψ, L, hL⟩ :=
      exists_subseq_tendsTo_of_bounded (u := fun n => F (φ n) x) (fun n => hB (φ n))
    refine ⟨fun n => φ (ψ n), hφ.comp hψ, fun y hy => ?_⟩
    cases List.mem_cons.mp hy with
    | inl h => subst h; exact ⟨L, hL⟩
    | inr hy =>
      obtain ⟨M, hM⟩ := hconv y hy
      exact ⟨M, seqTendsTo_comp_inc hM hψ⟩

/-! ### 有限 δ-網 -/

/-- **取整**：`0 ≤ y` 時有自然數 `k` 使 `k ≤ y < k + 1`。 -/
theorem exists_natCast_le_lt {y : Real} (hy : 0 ≤ y) :
    ∃ k : Nat, natCast k ≤ y ∧ y < natCast k + 1 := by
  obtain ⟨N, hN⟩ := archimedean y
  induction N with
  | zero =>
    exfalso
    have : natCast 0 = 0 := rfl
    grind
  | succ N ih =>
    cases em (y < natCast N) with
    | inl hlt => exact ih hlt
    | inr hge =>
      refine ⟨N, by grind, ?_⟩
      have hsucc : natCast (N + 1) = natCast N + 1 := rfl
      grind

/-- **`[a, b]` 的有限 `δ`-網**：有限點表，點都在 `[a, b]` 內，
    且 `[a, b]` 中每點與某網點距離 `< δ`。 -/
theorem exists_net {a b : Real} (hab : a ≤ b) {δ : Real} (hδ : 0 < δ) :
    ∃ pts : List Real, (∀ pt ∈ pts, a ≤ pt ∧ pt ≤ b) ∧
      ∀ x, a ≤ x → x ≤ b → ∃ pt ∈ pts, abs (x - pt) < δ := by
  obtain ⟨N, hN⟩ := archimedean ((b - a) * inv δ)
  refine ⟨(List.range N).map
    (fun k => if a + natCast k * δ ≤ b then a + natCast k * δ else b), ?_, ?_⟩
  · intro pt hpt
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hpt
    have hkδ : (0 : Real) ≤ natCast k * δ :=
      mul_nonneg (natCast_nonneg k) (le_of_lt hδ)
    by_cases hle : a + natCast k * δ ≤ b
    · rw [ite_eq_left hle]; constructor <;> grind
    · rw [ite_eq_right hle]; exact ⟨hab, le_refl b⟩
  · intro x hax hxb
    have hy : (0 : Real) ≤ (x - a) * inv δ :=
      mul_nonneg (by grind) (le_of_lt (inv_pos hδ))
    obtain ⟨k, hklo, hkhi⟩ := exists_natCast_le_lt hy
    have hkN : k < N := by
      have h1 : natCast k ≤ (b - a) * inv δ := by
        have h2 : (x - a) * inv δ ≤ (b - a) * inv δ :=
          mul_le_mul_right (by grind) (le_of_lt (inv_pos hδ))
        grind
      have h2 : natCast k < natCast N := lt_of_le_of_lt h1 hN
      cases em (k < N) with
      | inl h => exact h
      | inr h =>
        exfalso
        have := natCast_le_natCast (Nat.le_of_not_lt h)
        grind
    have hne : δ ≠ 0 := Ne.symm hδ.right
    have hlo : natCast k * δ ≤ x - a := by
      have h := mul_le_mul_right hklo (le_of_lt hδ)
      have h4 : (x - a) * inv δ * δ = x - a := by grind [Field.mul_inv_cancel]
      grind
    have hhi : x - a < (natCast k + 1) * δ := by
      have h := mul_lt_mul_right hkhi hδ
      have h4 : (x - a) * inv δ * δ = x - a := by grind [Field.mul_inv_cancel]
      grind
    have hδ' : (natCast k + 1) * δ = natCast k * δ + δ := by grind
    refine ⟨a + natCast k * δ, List.mem_map.mpr ⟨k, List.mem_range.mpr hkN, ?_⟩, ?_⟩
    · rw [ite_eq_left (by grind)]
    · grind [abs]

/-! ### 等度連續與一致收斂（區間版） -/

/-- **一致等度連續**：`δ` 與 `n` 及點都無關。 -/
def EquicontinuousOn (F : Nat → Real → Real) (a b : Real) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ n, ∀ x y, a ≤ x → x ≤ b → a ≤ y → y ≤ b →
    abs (x - y) < δ → abs (F n x - F n y) < ε

/-- **逐點有界**：每點 `x ∈ [a, b]` 處數列 `F n x` 有界（界可依賴 `x`）。 -/
def PointwiseBoundedOn (F : Nat → Real → Real) (a b : Real) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ B, ∀ n, abs (F n x) ≤ B

/-- **在 `[a, b]` 上一致收斂**。 -/
def UnifConvOn (G : Nat → Real → Real) (f : Real → Real) (a b : Real) : Prop :=
  ∀ ε, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → ∀ x, a ≤ x → x ≤ b →
    abs (G n x - f x) < ε

/-- 把 `x` 夾進 `[a, b]`（極限函數的延拓用）。 -/
noncomputable def clamp (a b x : Real) : Real :=
  if x < a then a else if b < x then b else x

/-- **clamp 的值落在 `[a, b]`**。 -/
theorem clamp_mem {a b : Real} (hab : a ≤ b) (x : Real) :
    a ≤ clamp a b x ∧ clamp a b x ≤ b := by
  unfold clamp
  by_cases h1 : x < a
  · rw [ite_eq_left h1]; exact ⟨le_refl a, hab⟩
  · rw [ite_eq_right h1]
    by_cases h2 : b < x
    · rw [ite_eq_left h2]; exact ⟨hab, le_refl b⟩
    · rw [ite_eq_right h2]; constructor <;> grind

/-- **區間內的點 clamp 後不變**。 -/
theorem clamp_eq_of_mem {a b x : Real} (h1 : a ≤ x) (h2 : x ≤ b) :
    clamp a b x = x := by
  unfold clamp
  rw [ite_eq_right (by grind), ite_eq_right (by grind)]

/-- **clamp 不放大到區間內點的距離**：`x₀ ∈ [a, b]` 時
    `|clamp y − x₀| ≤ |y − x₀|`。 -/
theorem abs_clamp_sub_le {a b x0 : Real} (h1 : a ≤ x0) (h2 : x0 ≤ b)
    (y : Real) : abs (clamp a b y - x0) ≤ abs (y - x0) := by
  unfold clamp
  by_cases hy1 : y < a
  · rw [ite_eq_left hy1]; grind [abs]
  · rw [ite_eq_right hy1]
    by_cases hy2 : b < y
    · rw [ite_eq_left hy2]; grind [abs]
    · rw [ite_eq_right hy2]
      exact le_refl _

/-! ### 巢狀子列與對角線 -/

/-- 第 `m` 層的 `1/(m+1)`-網（由 `exists_net` 選定）。 -/
noncomputable def netPts (a b : Real) (hab : a ≤ b) (m : Nat) : List Real :=
  Classical.choose (exists_net hab (δ := inv (natCast m + 1))
    (inv_pos (lt_of_le_of_lt (natCast_nonneg m) (lt_add_one _))))

/-- **`netPts` 是 `1/(m+1)`-網**。 -/
theorem netPts_spec (a b : Real) (hab : a ≤ b) (m : Nat) :
    (∀ pt ∈ netPts a b hab m, a ≤ pt ∧ pt ≤ b) ∧
    ∀ x, a ≤ x → x ≤ b → ∃ pt ∈ netPts a b hab m,
      abs (x - pt) < inv (natCast m + 1) := by
  unfold netPts
  exact Classical.choose_spec (exists_net hab (δ := inv (natCast m + 1))
    (inv_pos (lt_of_le_of_lt (natCast_nonneg m) (lt_add_one _))))

/-- 巢狀子列：第 `m+1` 層是第 `m` 層再複合 `step` 選出的子列。 -/
noncomputable def nestedSubseq (step : (Nat → Nat) → Nat → (Nat → Nat)) :
    Nat → (Nat → Nat)
  | 0 => id
  | m + 1 => fun n => nestedSubseq step m (step (nestedSubseq step m) m n)

/-- **巢狀子列每層都是子列指標**（若 `step` 選出的都是）。 -/
theorem nestedSubseq_inc {step : (Nat → Nat) → Nat → (Nat → Nat)}
    (hstep : ∀ φ m, StrictInc (step φ m)) :
    ∀ m, StrictInc (nestedSubseq step m) := by
  intro m
  induction m with
  | zero => exact strictInc_id
  | succ m ih => exact ih.comp (hstep _ m)

/-- **深層是淺層的子列**：`m ≤ k` 時 `Φ k = Φ m ∘ θ`，`θ` 為子列指標。 -/
theorem nestedSubseq_factor {step : (Nat → Nat) → Nat → (Nat → Nat)}
    (hstep : ∀ φ m, StrictInc (step φ m)) :
    ∀ {m k : Nat}, m ≤ k → ∃ θ, StrictInc θ ∧
      nestedSubseq step k = fun n => nestedSubseq step m (θ n) := by
  intro m k hmk
  induction k with
  | zero =>
    have : m = 0 := Nat.eq_zero_of_le_zero hmk
    subst this
    exact ⟨id, strictInc_id, rfl⟩
  | succ k ih =>
    cases em (m = k + 1) with
    | inl h =>
      subst h
      exact ⟨id, strictInc_id, rfl⟩
    | inr h =>
      obtain ⟨θ, hθ, hfact⟩ := ih (by omega)
      refine ⟨fun n => θ (step (nestedSubseq step k) k n),
        hθ.comp (hstep _ k), ?_⟩
      funext n
      show nestedSubseq step k (step (nestedSubseq step k) k n) = _
      rw [hfact]

/-- **有限點表上一致 Cauchy 的門檻**：在每點收斂 ⇒ 有共同的 `N`
    使所有網點處 `i, j ≥ N` 時函數值差 `< ε`。 -/
theorem exists_N_cauchy_list (G : Nat → Real → Real) :
    ∀ pts : List Real, (∀ x ∈ pts, ∃ L, SeqTendsTo (fun n => G n x) L) →
    ∀ ε, 0 < ε → ∃ N : Nat, ∀ x ∈ pts, ∀ i j, N ≤ i → N ≤ j →
      abs (G i x - G j x) < ε := by
  intro pts
  induction pts with
  | nil =>
    exact fun _ ε _ => ⟨0, fun x hx => (List.not_mem_nil hx).elim⟩
  | cons x pts ih =>
    intro hconv ε hε
    obtain ⟨N1, hN1⟩ := ih (fun y hy => hconv y (List.mem_cons_of_mem x hy)) ε hε
    obtain ⟨L, hL⟩ := hconv x List.mem_cons_self
    obtain ⟨N2, hN2⟩ := cauchy_of_tendsTo hL ε hε
    refine ⟨N1 + N2, fun y hy i j hi hj => ?_⟩
    cases List.mem_cons.mp hy with
    | inl h => subst h; exact hN2 i j (by omega) (by omega)
    | inr hy => exact hN1 y hy i j (by omega) (by omega)

/-- **一致 Cauchy 子列存在**（Arzelà–Ascoli 的核心）：
    等度連續 + 逐點有界 ⇒ 有子列在 `[a, b]` 上一致 Cauchy。 -/
theorem exists_unifCauchy_subseq {F : Nat → Real → Real} {a b : Real}
    (hab : a ≤ b) (heq : EquicontinuousOn F a b)
    (hbd : PointwiseBoundedOn F a b) :
    ∃ φ, StrictInc φ ∧ ∀ ε, 0 < ε → ∃ N : Nat, ∀ i j, N ≤ i → N ≤ j →
      ∀ x, a ≤ x → x ≤ b → abs (F (φ i) x - F (φ j) x) < ε := by
  -- 每層：在該層網點上收斂的子列
  have stepEx : ∀ (φ : Nat → Nat) (m : Nat), ∃ ψ, StrictInc ψ ∧
      ∀ x ∈ netPts a b hab m, ∃ L, SeqTendsTo (fun n => F (φ (ψ n)) x) L := by
    intro φ m
    refine exists_subseq_tendsTo_list (fun n x => F (φ n) x) _ (fun x hx => ?_)
    obtain ⟨hpt1, hpt2⟩ := (netPts_spec a b hab m).1 x hx
    obtain ⟨B, hB⟩ := hbd x hpt1 hpt2
    exact ⟨B, fun n => hB (φ n)⟩
  let step : (Nat → Nat) → Nat → (Nat → Nat) :=
    fun φ m => Classical.choose (stepEx φ m)
  have hstep : ∀ φ m, StrictInc (step φ m) ∧
      ∀ x ∈ netPts a b hab m, ∃ L,
        SeqTendsTo (fun n => F (φ (step φ m n)) x) L :=
    fun φ m => Classical.choose_spec (stepEx φ m)
  have hstepInc : ∀ φ m, StrictInc (step φ m) := fun φ m => (hstep φ m).1
  -- 對角線
  refine ⟨fun n => nestedSubseq step n n, ?_, ?_⟩
  · intro n
    have hΦ := nestedSubseq_inc hstepInc n
    have hle : nestedSubseq step n (n + 1) ≤ nestedSubseq step (n + 1) (n + 1) := by
      show nestedSubseq step n (n + 1) ≤
        nestedSubseq step n (step (nestedSubseq step n) n (n + 1))
      exact hΦ.le_of_le ((hstepInc _ n).le_apply (n + 1))
    exact Nat.lt_of_lt_of_le (hΦ n) hle
  · intro ε hε
    -- 等度連續給 δ，取夠細的網
    obtain ⟨δ, hδ, heqδ⟩ := heq (half (half ε)) (half_pos (half_pos hε))
    obtain ⟨m, hm⟩ := seq_inv_nat δ hδ
    have hmesh : inv (natCast m + 1) < δ := by
      have h := hm m (Nat.le_refl m)
      have hpos : (0 : Real) < inv (natCast m + 1) :=
        inv_pos (lt_of_le_of_lt (natCast_nonneg m) (lt_add_one _))
      grind [abs]
    -- 第 m+1 層在網點上收斂 ⇒ 共同 Cauchy 門檻
    obtain ⟨N0, hN0⟩ := exists_N_cauchy_list
      (fun n x => F (nestedSubseq step (m + 1) n) x) (netPts a b hab m)
      (hstep (nestedSubseq step m) m).2 (half (half ε)) (half_pos (half_pos hε))
    refine ⟨(m + 1) + N0, fun i j hi hj x hax hxb => ?_⟩
    obtain ⟨θi, hθi, hfacti⟩ := nestedSubseq_factor hstepInc (m := m + 1) (k := i) (by omega)
    obtain ⟨θj, hθj, hfactj⟩ := nestedSubseq_factor hstepInc (m := m + 1) (k := j) (by omega)
    have hdi : nestedSubseq step i i = nestedSubseq step (m + 1) (θi i) := by
      rw [hfacti]
    have hdj : nestedSubseq step j j = nestedSubseq step (m + 1) (θj j) := by
      rw [hfactj]
    obtain ⟨pt, hptmem, hptclose⟩ := (netPts_spec a b hab m).2 x hax hxb
    obtain ⟨hpt1, hpt2⟩ := (netPts_spec a b hab m).1 pt hptmem
    have hclose : abs (x - pt) < δ := lt_trans hptclose hmesh
    have e1 := heqδ (nestedSubseq step i i) x pt hax hxb hpt1 hpt2 hclose
    have e2 := hN0 pt hptmem (θi i) (θj j)
      (Nat.le_trans (by omega) (hθi.le_apply i))
      (Nat.le_trans (by omega) (hθj.le_apply j))
    rw [← hdi, ← hdj] at e2
    have e3 := heqδ (nestedSubseq step j j) pt x hpt1 hpt2 hax hxb
      (by rw [show pt - x = -(x - pt) by grind, abs_neg]; exact hclose)
    have t1 := abs_triangle (F (nestedSubseq step i i) x - F (nestedSubseq step i i) pt)
      (F (nestedSubseq step i i) pt - F (nestedSubseq step j j) x)
    have t2 := abs_triangle (F (nestedSubseq step i i) pt - F (nestedSubseq step j j) pt)
      (F (nestedSubseq step j j) pt - F (nestedSubseq step j j) x)
    have hh1 := half_add (half ε)
    have hh2 := half_add ε
    have hq : (0 : Real) < half (half ε) := half_pos (half_pos hε)
    grind [abs]

/-- **Arzelà–Ascoli 定理**：`[a, b]` 上一致等度連續且逐點有界的函數列
    有子列在 `[a, b]` 上一致收斂，極限函數在 `[a, b]` 上連續
    （以 clamp 延拓到全直線）。 -/
theorem arzela_ascoli {F : Nat → Real → Real} {a b : Real}
    (hab : a ≤ b) (heq : EquicontinuousOn F a b)
    (hbd : PointwiseBoundedOn F a b) :
    ∃ φ, StrictInc φ ∧ ∃ f, UnifConvOn (fun n x => F (φ n) x) f a b ∧
      ContinuousOn f a b := by
  obtain ⟨φ, hφ, hcauchy⟩ := exists_unifCauchy_subseq hab heq hbd
  -- 逐點極限（區間外任意取 0，之後 clamp 延拓）
  have hex : ∀ x, ∃ L, a ≤ x → x ≤ b → SeqTendsTo (fun n => F (φ n) x) L := by
    intro x
    cases em (a ≤ x ∧ x ≤ b) with
    | inl h =>
      obtain ⟨L, hL⟩ := tendsTo_of_cauchy (u := fun n => F (φ n) x) (by
        intro ε hε
        obtain ⟨N, hN⟩ := hcauchy ε hε
        exact ⟨N, fun i j hi hj => hN i j hi hj x h.1 h.2⟩)
      exact ⟨L, fun _ _ => hL⟩
    | inr h =>
      exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  let g : Real → Real := fun x => Classical.choose (hex x)
  have hg : ∀ x, a ≤ x → x ≤ b → SeqTendsTo (fun n => F (φ n) x) (g x) :=
    fun x => Classical.choose_spec (hex x)
  refine ⟨φ, hφ, fun x => g (clamp a b x), ?_, ?_⟩
  · -- 一致收斂：一致 Cauchy + 逐點極限
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (half ε) (half_pos hε)
    refine ⟨N, fun i hi x hax hxb => ?_⟩
    show abs (F (φ i) x - g (clamp a b x)) < ε
    rw [clamp_eq_of_mem hax hxb]
    obtain ⟨N', hN'⟩ := hg x hax hxb (half ε) (half_pos hε)
    have e1 := hN i (N + N') hi (Nat.le_add_right N N') x hax hxb
    have e2 := hN' (N + N') (Nat.le_add_left N' N)
    have t := abs_triangle (F (φ i) x - F (φ (N + N')) x) (F (φ (N + N')) x - g x)
    have hh := half_add ε
    grind [abs]
  · -- 極限連續：等度連續傳到極限（ε/4 論證，clamp 處理區間外）
    intro x0 hx01 hx02
    intro ε hε
    obtain ⟨δ, hδ, heqδ⟩ := heq (half (half ε)) (half_pos (half_pos hε))
    obtain ⟨N, hN⟩ := hcauchy (half (half ε)) (half_pos (half_pos hε))
    refine ⟨δ, hδ, fun y _ hy => ?_⟩
    have hdist : abs (y - x0) < δ := hy
    obtain ⟨hc1, hc2⟩ := clamp_mem hab y
    -- 在 clamp y 與 x0 處用逐點極限把 F (φ j) 換成 g
    obtain ⟨N1, hN1⟩ := hg (clamp a b y) hc1 hc2 (half (half ε)) (half_pos (half_pos hε))
    obtain ⟨N2, hN2⟩ := hg x0 hx01 hx02 (half (half ε)) (half_pos (half_pos hε))
    have hj : N ≤ N + N1 + N2 := by omega
    have e1 := hN1 (N + N1 + N2) (by omega)
    have e2 := hN2 (N + N1 + N2) (by omega)
    have e3 := heqδ (φ (N + N1 + N2)) (clamp a b y) x0 hc1 hc2 hx01 hx02
      (lt_of_le_of_lt (abs_clamp_sub_le hx01 hx02 y) hdist)
    have t1 := abs_triangle (g (clamp a b y) - F (φ (N + N1 + N2)) (clamp a b y))
      (F (φ (N + N1 + N2)) (clamp a b y) - g x0)
    have t2 := abs_triangle (F (φ (N + N1 + N2)) (clamp a b y) - F (φ (N + N1 + N2)) x0)
      (F (φ (N + N1 + N2)) x0 - g x0)
    have s1 : abs (g (clamp a b y) - F (φ (N + N1 + N2)) (clamp a b y)) =
        abs (F (φ (N + N1 + N2)) (clamp a b y) - g (clamp a b y)) := by
      rw [show g (clamp a b y) - F (φ (N + N1 + N2)) (clamp a b y) =
        -(F (φ (N + N1 + N2)) (clamp a b y) - g (clamp a b y)) by grind, abs_neg]
    have hh1 := half_add (half ε)
    have hh2 := half_add ε
    have hq : (0 : Real) < half (half ε) := half_pos (half_pos hε)
    have hgoal : abs (g (clamp a b y) - g x0) < ε := by grind [abs]
    have hfx0 : g (clamp a b x0) = g x0 := by rw [clamp_eq_of_mem hx01 hx02]
    show abs (g (clamp a b y) - g (clamp a b x0)) < ε
    rw [hfx0]
    exact hgoal

#print axioms arzela_ascoli
#print axioms exists_unifCauchy_subseq
#print axioms exists_subseq_tendsTo_of_bounded

end ArzelaAscoli

end Minilib
