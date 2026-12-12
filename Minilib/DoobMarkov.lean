/-
# Minilib.DoobMarkov

**Doob 極大不等式**（有限模型鞅）與 **2×2 Markov 鏈收斂到穩態分布**。
**本層零公理**（只用 `Real` 與有序域結構；Markov 收斂用到 `Series` 的
幾何衰減 `npow_tendsto_zero`，其完備性依賴同 `Sequence`），
依賴 `OptStop` 與 `Series`。

- **`hitTime X λ N x`**：首次擊中時間——最小的 `k ≤ N` 使 `λ ≤ Xₖ(x)`，
  不存在時為 `N`。濾過巢狀＋鞅適應 ⇒ 它是**停時**
  （`hitTime_isStoppingTime`）：`{τ ≤ n}` 只由 `cₙ` 格決定。
- **`doob_maximal`**：鞅 `X`（濾過巢狀）滿足
  **`λ·P(∃ k ≤ N, λ ≤ Xₖ) ≤ E[(X_N)⁺]`**，
  其中 `(t)⁺ = max(t, 0)`（`posPart`）。證明走選擇停止定理：
  `A = {max_{k≤N} Xₖ ≥ λ}` 上 `X_τ ≥ λ`，且
  `E[X_τ·1_A] = E[X_N·1_A]`（`A` 外 `τ = N`，兩邊期望都等於 `E[X₀]`），
  再用 `X_N·1_A ≤ (X_N)⁺`。推論 `doob_maximal_abs`：
  **`λ·P(max_{k≤N} Xₖ ≥ λ) ≤ E|X_N|`**。
  注意本形式對任意實數 `λ` 都成立（`λ ≤ 0` 時左邊非正、右邊非負，
  但證明不需要分案）。
- **2 狀態 Markov 鏈**：轉移矩陣 `[[1−a, a], [b, 1−b]]`
  （列向量約定：`markov2Step` 把分布 `p` 送到 `p·P` 的分量式）。
  `a + b ≠ 0` 時**穩態分布** `π = (b/(a+b), a/(a+b))` 是不動點
  （`markov2Step_stationary`）；分布迭代有**顯式公式**
  `pₙ = π + (1−a−b)ⁿ·(p₀ − π)`（`markov2Dist_explicit`，
  需 `p₀` 分量和為 1），誤差逐分量以 `|1−a−b|ⁿ` 幾何衰減
  （`markov2Dist_error`）；`|1−a−b| < 1` 時 **`pₙ → π`**
  （`markov2Dist_tendsTo_fst`／`_snd`）。

誠實的範圍：Doob 不等式是鞅版（下鞅版需要下鞅的選擇停止，
本庫尚無下鞅定義）；Markov 鏈只做 2 狀態顯式公式，
一般有限狀態的 Perron–Frobenius 不在此列。`a, b ∈ [0, 1]` 時
迭代保持分布（分量非負、和為 1，`markov2Dist_nonneg`／`_sum`），
但顯式公式與收斂本身只需要 `a + b ≠ 0` 與 `|1−a−b| < 1`。
-/

import Minilib.OptStop
import Minilib.Series

set_option autoImplicit false

namespace Minilib

open Set Ring CommRing Field LinearOrderedField Real Stats Binomial

attribute [local instance] Classical.propDecidable

variable {Ω : Type}

/-! ## 期望的單調性 -/

/-- 列表總和的單調性（逐項 `≤`）。 -/
theorem listSum_map_le {xs : List Ω} {f g : Ω → Real}
    (h : ∀ x ∈ xs, f x ≤ g x) :
    listSum (xs.map f) ≤ listSum (xs.map g) := by
  induction xs with
  | nil => exact le_refl 0
  | cons a xs ih =>
    show f a + listSum (xs.map f) ≤ g a + listSum (xs.map g)
    have h1 := h a (List.Mem.head xs)
    have h2 := ih (fun x hx => h x (List.Mem.tail a hx))
    grind

/-- **期望的單調性**：權重非負、逐點 `Y ≤ Z`（在 `xs` 上）
    ⇒ `E[Y] ≤ E[Z]`。 -/
theorem wExpect_mono {xs : List Ω} {w : Ω → Real} {Y Z : Ω → Real}
    (hw : ∀ x ∈ xs, 0 ≤ w x) (h : ∀ x ∈ xs, Y x ≤ Z x) :
    wExpect xs w Y ≤ wExpect xs w Z := by
  unfold wExpect
  apply listSum_map_le
  intro x hx
  exact mul_le_mul_left (h x hx) (w x) (hw x hx)

/-- **正部** `(t)⁺ = max(t, 0)`。 -/
noncomputable def posPart (t : Real) : Real := if 0 ≤ t then t else 0

theorem le_posPart (t : Real) : t ≤ posPart t := by
  unfold posPart
  by_cases h : 0 ≤ t
  · rw [ite_eq_left h]; exact le_refl t
  · rw [ite_eq_right h]; grind

theorem posPart_nonneg (t : Real) : 0 ≤ posPart t := by
  unfold posPart
  by_cases h : 0 ≤ t
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]; exact le_refl 0

theorem posPart_le_abs (t : Real) : posPart t ≤ abs t := by
  unfold posPart
  by_cases h : 0 ≤ t
  · rw [ite_eq_left h, abs_of_nonneg h]; exact le_refl t
  · rw [ite_eq_right h]; exact abs_nonneg t

/-! ## 首次擊中時間是停時 -/

/-- **首次擊中時間**：最小的 `k ≤ N` 使 `λ ≤ Xₖ(x)`，不存在時為 `N`
    （對 `N` 遞迴定義：`N+1` 時先看 `N` 之前是否已擊中）。 -/
noncomputable def hitTime (X : Nat → Ω → Real) (lam : Real) : Nat → Ω → Nat
  | 0, _ => 0
  | N + 1, x => if ∃ k, k ≤ N ∧ lam ≤ X k x then hitTime X lam N x else N + 1

theorem hitTime_le (X : Nat → Ω → Real) (lam : Real) : ∀ (N : Nat) (x : Ω),
    hitTime X lam N x ≤ N
  | 0, _ => Nat.le_refl 0
  | N + 1, x => by
    show (if ∃ k, k ≤ N ∧ lam ≤ X k x then hitTime X lam N x else N + 1) ≤ N + 1
    by_cases h : ∃ k, k ≤ N ∧ lam ≤ X k x
    · rw [ite_eq_left h]
      exact Nat.le_trans (hitTime_le X lam N x) (by omega)
    · rw [ite_eq_right h]; exact Nat.le_refl (N + 1)

/-- 擊中存在時，`τ` 處真的擊中：`λ ≤ X_τ`。 -/
theorem le_hitTime_value {X : Nat → Ω → Real} {lam : Real} :
    ∀ {N : Nat} {x : Ω}, (∃ k, k ≤ N ∧ lam ≤ X k x) →
      lam ≤ X (hitTime X lam N x) x
  | 0, x, h => by
    cases h with
    | intro k hk =>
      have hk0 : k = 0 := by omega
      show lam ≤ X 0 x
      rw [← hk0]; exact hk.right
  | N + 1, x, h => by
    show lam ≤ X (if ∃ k, k ≤ N ∧ lam ≤ X k x
      then hitTime X lam N x else N + 1) x
    by_cases hN : ∃ k, k ≤ N ∧ lam ≤ X k x
    · rw [ite_eq_left hN]; exact le_hitTime_value hN
    · rw [ite_eq_right hN]
      cases h with
      | intro k hk =>
        have hkN : k = N + 1 := by
          by_cases hle : k ≤ N
          · exact absurd ⟨k, hle, hk.right⟩ hN
          · omega
        rw [← hkN]; exact hk.right

/-- 擊中不存在時，`τ = N`。 -/
theorem hitTime_eq_of_not {X : Nat → Ω → Real} {lam : Real} :
    ∀ {N : Nat} {x : Ω}, (¬ ∃ k, k ≤ N ∧ lam ≤ X k x) →
      hitTime X lam N x = N
  | 0, _, _ => rfl
  | N + 1, x, h => by
    show (if ∃ k, k ≤ N ∧ lam ≤ X k x then hitTime X lam N x else N + 1) = N + 1
    rw [ite_eq_right (fun hN => h (by
      cases hN with
      | intro k hk => exact ⟨k, by omega, hk.right⟩))]

/-- `n` 之前已擊中（`n ≤ N`）⇒ `τ ≤ n`。 -/
theorem hitTime_le_of_hit {X : Nat → Ω → Real} {lam : Real} :
    ∀ {N n : Nat} {x : Ω}, n ≤ N → (∃ k, k ≤ n ∧ lam ≤ X k x) →
      hitTime X lam N x ≤ n
  | 0, n, x, hn, _ => Nat.zero_le n
  | N + 1, n, x, hn, h => by
    show (if ∃ k, k ≤ N ∧ lam ≤ X k x then hitTime X lam N x else N + 1) ≤ n
    by_cases hN : ∃ k, k ≤ N ∧ lam ≤ X k x
    · rw [ite_eq_left hN]
      by_cases hnN : n ≤ N
      · exact hitTime_le_of_hit hnN h
      · exact Nat.le_trans (hitTime_le X lam N x) (by omega)
    · rw [ite_eq_right hN]
      cases h with
      | intro k hk =>
        have : n = N + 1 := by
          by_cases hle : k ≤ N
          · exact absurd ⟨k, hle, hk.right⟩ hN
          · omega
        omega

/-- `τ ≤ n`（`n < N`）⇔ `n` 之前已擊中。 -/
theorem hitTime_le_iff {X : Nat → Ω → Real} {lam : Real} {N n : Nat}
    (hn : n < N) (x : Ω) :
    hitTime X lam N x ≤ n ↔ ∃ k, k ≤ n ∧ lam ≤ X k x := by
  constructor
  · intro hle
    by_cases h : ∃ k, k ≤ N ∧ lam ≤ X k x
    · exact ⟨hitTime X lam N x, hle, le_hitTime_value h⟩
    · rw [hitTime_eq_of_not h] at hle; omega
  · intro h
    exact hitTime_le_of_hit (by omega) h

/-- 適應＋巢狀：同 `cₙ` 格的兩點，`k ≤ n` 時 `Xₖ` 取值相同。 -/
theorem adapted_eq_of_cell_eq {xs : List Ω} {w : Ω → Real}
    {c : Nat → Ω → Nat} {bnd : Nat → Nat} {X : Nat → Ω → Real}
    (hF : IsFiltration xs c) (hM : IsMartingale xs w c bnd X)
    {k n : Nat} (hk : k ≤ n) {x y : Ω} (hx : x ∈ xs) (hy : y ∈ xs)
    (hcell : c n x = c n y) : X k x = X k y := by
  cases hM.right.left k with
  | intro h hh =>
    rw [hh x hx, hh y hy]
    congr 1
    cases hF k n hk with
    | intro φ hφ => rw [hφ x hx, hφ y hy, hcell]

/-- **首次擊中時間是停時**。 -/
theorem hitTime_isStoppingTime {xs : List Ω} {w : Ω → Real}
    {c : Nat → Ω → Nat} {bnd : Nat → Nat} {X : Nat → Ω → Real}
    (hF : IsFiltration xs c) (hM : IsMartingale xs w c bnd X)
    (lam : Real) (N : Nat) :
    IsStoppingTime xs c (hitTime X lam N) := by
  intro n x y hx hy hcell
  by_cases hn : n < N
  · rw [hitTime_le_iff hn x, hitTime_le_iff hn y]
    constructor
    · rintro ⟨k, hk, hhit⟩
      exact ⟨k, hk, by
        have := adapted_eq_of_cell_eq hF hM (Nat.le_trans hk (by omega))
          hx hy hcell
        rw [← this]; exact hhit⟩
    · rintro ⟨k, hk, hhit⟩
      exact ⟨k, hk, by
        have := adapted_eq_of_cell_eq hF hM (Nat.le_trans hk (by omega))
          hx hy hcell
        rw [this]; exact hhit⟩
  · have hxle : hitTime X lam N x ≤ n :=
      Nat.le_trans (hitTime_le X lam N x) (by omega)
    have hyle : hitTime X lam N y ≤ n :=
      Nat.le_trans (hitTime_le X lam N y) (by omega)
    exact ⟨fun _ => hyle, fun _ => hxle⟩

/-! ## Doob 極大不等式 -/

/-- **Doob 極大不等式**（有限模型鞅）：濾過巢狀時
    **`λ·P(∃ k ≤ N, λ ≤ Xₖ) ≤ E[(X_N)⁺]`**。 -/
theorem doob_maximal {xs : List Ω} {w : Ω → Real}
    {c : Nat → Ω → Nat} {bnd : Nat → Nat} {X : Nat → Ω → Real}
    (hw : ∀ x ∈ xs, 0 ≤ w x)
    (hF : IsFiltration xs c) (hM : IsMartingale xs w c bnd X)
    (lam : Real) (N : Nat) :
    lam * prob xs w (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x)
      ≤ wExpect xs w (fun x => posPart (X N x)) := by
  -- 以下 A 為擊中事件、τ 為首次擊中時間（直接展開寫）
  -- (1) λ·P(A) = E[λ·1_A] ≤ E[X_τ·1_A]
  have step1 : lam * prob xs w (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x)
      ≤ wExpect xs w (fun x => stoppedValue X (hitTime X lam N) x * indicator (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x) x) := by
    have heq : lam * prob xs w (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x)
        = wExpect xs w (fun x => lam * indicator (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x) x) := by
      unfold prob
      rw [wExpect_smul]
    rw [heq]
    apply wExpect_mono hw
    intro x _
    by_cases hxA : x ∈ (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x)
    · have h1 : indicator (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x) x = 1 := by
        unfold indicator; rw [ite_eq_left hxA]
      rw [h1, mul_one, mul_one]
      exact le_hitTime_value hxA
    · have h0 : indicator (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x) x = 0 := by
        unfold indicator; rw [ite_eq_right hxA]
      rw [h0, mul_zero, mul_zero]; exact le_refl 0
  -- (2) E[X_τ·1_A] = E[X_N·1_A]（選擇停止 + A 外 τ = N）
  have step2 : wExpect xs w (fun x => stoppedValue X (hitTime X lam N) x * indicator (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x) x)
      = wExpect xs w (fun x => X N x * indicator (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x) x) := by
    have hτstop : IsStoppingTime xs c (hitTime X lam N) :=
      hitTime_isStoppingTime hF hM lam N
    have hOST : wExpect xs w (stoppedValue X (hitTime X lam N)) = wExpect xs w (X 0) :=
      optional_stopping hw hF hτstop hM (fun x _ => hitTime_le X lam N x)
    have hEN : wExpect xs w (X N) = wExpect xs w (X 0) :=
      martingale_expect_const hw hM N
    -- 逐點分解：X_τ = X_τ·1_A + X_N·(1−1_A)，X_N = X_N·1_A + X_N·(1−1_A)
    have hdecompτ : wExpect xs w (stoppedValue X (hitTime X lam N))
        = wExpect xs w (fun x => stoppedValue X (hitTime X lam N) x * indicator (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x) x)
          + wExpect xs w (fun x => X N x * (1 - indicator (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x) x)) := by
      rw [← wExpect_add]
      apply wExpect_congr_support
      intro x _ _
      by_cases hxA : x ∈ (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x)
      · have h1 : indicator (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x) x = 1 := by
          unfold indicator; rw [ite_eq_left hxA]
        rw [h1]; grind
      · have h0 : indicator (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x) x = 0 := by
          unfold indicator; rw [ite_eq_right hxA]
        have hτN : hitTime X lam N x = N := hitTime_eq_of_not hxA
        show stoppedValue X (hitTime X lam N) x
          = stoppedValue X (hitTime X lam N) x * indicator (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x) x + X N x * (1 - indicator (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x) x)
        rw [h0]
        show X (hitTime X lam N x) x = X (hitTime X lam N x) x * 0 + X N x * (1 - 0)
        rw [hτN]; grind
    have hdecompN : wExpect xs w (X N)
        = wExpect xs w (fun x => X N x * indicator (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x) x)
          + wExpect xs w (fun x => X N x * (1 - indicator (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x) x)) := by
      rw [← wExpect_add]
      apply wExpect_congr_support
      intro x _ _
      grind
    grind
  -- (3) E[X_N·1_A] ≤ E[(X_N)⁺]
  have step3 : wExpect xs w (fun x => X N x * indicator (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x) x)
      ≤ wExpect xs w (fun x => posPart (X N x)) := by
    apply wExpect_mono hw
    intro x _
    by_cases hxA : x ∈ (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x)
    · have h1 : indicator (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x) x = 1 := by
        unfold indicator; rw [ite_eq_left hxA]
      rw [h1, mul_one]
      exact le_posPart (X N x)
    · have h0 : indicator (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x) x = 0 := by
        unfold indicator; rw [ite_eq_right hxA]
      rw [h0, mul_zero]
      exact posPart_nonneg (X N x)
  have h1 := step1; have h2 := step2; have h3 := step3; grind

/-- **Doob 極大不等式（絕對值形式）**：
    **`λ·P(∃ k ≤ N, λ ≤ Xₖ) ≤ E|X_N|`**。 -/
theorem doob_maximal_abs {xs : List Ω} {w : Ω → Real}
    {c : Nat → Ω → Nat} {bnd : Nat → Nat} {X : Nat → Ω → Real}
    (hw : ∀ x ∈ xs, 0 ≤ w x)
    (hF : IsFiltration xs c) (hM : IsMartingale xs w c bnd X)
    (lam : Real) (N : Nat) :
    lam * prob xs w (fun x => ∃ k, k ≤ N ∧ lam ≤ X k x)
      ≤ wExpect xs w (fun x => abs (X N x)) :=
  by
    have h1 := doob_maximal hw hF hM lam N
    have h2 := wExpect_mono hw (fun x _ => posPart_le_abs (X N x))
    grind

/-! ## 2 狀態 Markov 鏈 -/

/-- **一步轉移**：分布 `p` 經轉移矩陣 `[[1−a, a], [b, 1−b]]`
    （列向量約定 `p ↦ p·P`）。 -/
noncomputable def markov2Step (a b : Real) (p : Real × Real) : Real × Real :=
  ((1 - a) * p.1 + b * p.2, a * p.1 + (1 - b) * p.2)

/-- **分布迭代** `pₙ`：`p₀ = p`，`pₙ₊₁ = markov2Step a b pₙ`。 -/
noncomputable def markov2Dist (a b : Real) (p : Real × Real) :
    Nat → Real × Real
  | 0 => p
  | n + 1 => markov2Step a b (markov2Dist a b p n)

/-- **穩態分布** `π = (b/(a+b), a/(a+b))`。 -/
noncomputable def markov2Stationary (a b : Real) : Real × Real :=
  (b / (a + b), a / (a + b))

theorem markov2Step_sum (a b : Real) (p : Real × Real) :
    (markov2Step a b p).1 + (markov2Step a b p).2 = p.1 + p.2 := by
  show (1 - a) * p.1 + b * p.2 + (a * p.1 + (1 - b) * p.2) = p.1 + p.2
  grind

/-- 迭代保持分量和。 -/
theorem markov2Dist_sum {a b : Real} {p : Real × Real}
    (hp : p.1 + p.2 = 1) : ∀ n,
    (markov2Dist a b p n).1 + (markov2Dist a b p n).2 = 1
  | 0 => hp
  | n + 1 => by
    show (markov2Step a b (markov2Dist a b p n)).1
        + (markov2Step a b (markov2Dist a b p n)).2 = 1
    rw [markov2Step_sum]
    exact markov2Dist_sum hp n

/-- `a, b ∈ [0, 1]` 時迭代保持分量非負。 -/
theorem markov2Dist_nonneg {a b : Real} {p : Real × Real}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2) : ∀ n,
    0 ≤ (markov2Dist a b p n).1 ∧ 0 ≤ (markov2Dist a b p n).2
  | 0 => ⟨hp1, hp2⟩
  | n + 1 => by
    cases markov2Dist_nonneg ha0 ha1 hb0 hb1 hp1 hp2 n with
    | intro h1 h2 =>
      constructor
      · show 0 ≤ (1 - a) * (markov2Dist a b p n).1
            + b * (markov2Dist a b p n).2
        exact add_nonneg (mul_nonneg (by grind) h1) (mul_nonneg hb0 h2)
      · show 0 ≤ a * (markov2Dist a b p n).1
            + (1 - b) * (markov2Dist a b p n).2
        exact add_nonneg (mul_nonneg ha0 h1) (mul_nonneg (by grind) h2)

/-- 穩態分布的分量和為 1（`a + b ≠ 0`）。 -/
theorem markov2Stationary_sum {a b : Real} (hs : a + b ≠ 0) :
    (markov2Stationary a b).1 + (markov2Stationary a b).2 = 1 := by
  show b / (a + b) + a / (a + b) = 1
  simp only [div_eq_mul_inv]
  have h : (a + b) * inv (a + b) = 1 := mul_inv_cancel _ hs
  grind

/-- `a, b ≥ 0`、`a + b > 0` 時穩態分布分量非負。 -/
theorem markov2Stationary_nonneg {a b : Real}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a + b) :
    0 ≤ (markov2Stationary a b).1 ∧ 0 ≤ (markov2Stationary a b).2 := by
  constructor
  · show 0 ≤ b / (a + b)
    by_cases hb0 : b = 0
    · rw [hb0]; simp only [div_eq_mul_inv, zero_mul]; exact le_refl 0
    · exact le_of_lt (div_pos (by grind) hs)
  · show 0 ≤ a / (a + b)
    by_cases ha0 : a = 0
    · rw [ha0]; simp only [div_eq_mul_inv, zero_mul]; exact le_refl 0
    · exact le_of_lt (div_pos (by grind) hs)

/-- **穩態分布是不動點**：`markov2Step a b π = π`（`a + b ≠ 0`）。 -/
theorem markov2Step_stationary {a b : Real} (hs : a + b ≠ 0) :
    markov2Step a b (markov2Stationary a b) = markov2Stationary a b := by
  have h : (a + b) * inv (a + b) = 1 := mul_inv_cancel _ hs
  apply Prod.ext
  · show (1 - a) * (b / (a + b)) + b * (a / (a + b)) = b / (a + b)
    simp only [div_eq_mul_inv]; grind
  · show a * (b / (a + b)) + (1 - b) * (a / (a + b)) = a / (a + b)
    simp only [div_eq_mul_inv]; grind

/-- **顯式公式**：`p₀` 分量和為 1、`a + b ≠ 0` 時
    **`pₙ = π + (1−a−b)ⁿ·(p₀ − π)`**（逐分量）。 -/
theorem markov2Dist_explicit {a b : Real} {p : Real × Real}
    (hs : a + b ≠ 0) (hp : p.1 + p.2 = 1) : ∀ n,
    markov2Dist a b p n
      = ((markov2Stationary a b).1
          + npow (1 - a - b) n * (p.1 - (markov2Stationary a b).1),
        (markov2Stationary a b).2
          + npow (1 - a - b) n * (p.2 - (markov2Stationary a b).2))
  | 0 => by
    apply Prod.ext
    · show p.1 = (markov2Stationary a b).1
        + npow (1 - a - b) 0 * (p.1 - (markov2Stationary a b).1)
      have h0 : npow (1 - a - b) 0 = 1 := rfl
      grind
    · show p.2 = (markov2Stationary a b).2
        + npow (1 - a - b) 0 * (p.2 - (markov2Stationary a b).2)
      have h0 : npow (1 - a - b) 0 = 1 := rfl
      grind
  | n + 1 => by
    have ih := markov2Dist_explicit hs hp n
    have hπ := markov2Step_stationary hs
    have hπ1 : (1 - a) * (markov2Stationary a b).1
        + b * (markov2Stationary a b).2 = (markov2Stationary a b).1 :=
      congrArg Prod.fst hπ
    have hπ2 : a * (markov2Stationary a b).1
        + (1 - b) * (markov2Stationary a b).2 = (markov2Stationary a b).2 :=
      congrArg Prod.snd hπ
    have hd : p.2 - (markov2Stationary a b).2
        = -(p.1 - (markov2Stationary a b).1) := by
      have hsum := markov2Stationary_sum hs
      grind
    show markov2Step a b (markov2Dist a b p n) = _
    rw [ih]
    apply Prod.ext
    · show (1 - a) * ((markov2Stationary a b).1
            + npow (1 - a - b) n * (p.1 - (markov2Stationary a b).1))
          + b * ((markov2Stationary a b).2
            + npow (1 - a - b) n * (p.2 - (markov2Stationary a b).2))
        = (markov2Stationary a b).1
          + npow (1 - a - b) (n + 1) * (p.1 - (markov2Stationary a b).1)
      rw [npow_succ]
      grind
    · show a * ((markov2Stationary a b).1
            + npow (1 - a - b) n * (p.1 - (markov2Stationary a b).1))
          + (1 - b) * ((markov2Stationary a b).2
            + npow (1 - a - b) n * (p.2 - (markov2Stationary a b).2))
        = (markov2Stationary a b).2
          + npow (1 - a - b) (n + 1) * (p.2 - (markov2Stationary a b).2)
      rw [npow_succ]
      grind

/-- **誤差的幾何衰減**（第一分量）：
    `|pₙ,₁ − π₁| = |1−a−b|ⁿ·|p₀,₁ − π₁|`。 -/
theorem markov2Dist_error_fst {a b : Real} {p : Real × Real}
    (hs : a + b ≠ 0) (hp : p.1 + p.2 = 1) (n : Nat) :
    abs ((markov2Dist a b p n).1 - (markov2Stationary a b).1)
      = npow (abs (1 - a - b)) n * abs (p.1 - (markov2Stationary a b).1) := by
  have h := congrArg Prod.fst (markov2Dist_explicit hs hp n)
  rw [h]
  show abs ((markov2Stationary a b).1
      + npow (1 - a - b) n * (p.1 - (markov2Stationary a b).1)
      - (markov2Stationary a b).1)
    = npow (abs (1 - a - b)) n * abs (p.1 - (markov2Stationary a b).1)
  have heq : (markov2Stationary a b).1
        + npow (1 - a - b) n * (p.1 - (markov2Stationary a b).1)
        - (markov2Stationary a b).1
      = npow (1 - a - b) n * (p.1 - (markov2Stationary a b).1) := by grind
  rw [heq, abs_mul, Series.abs_npow]

/-- **誤差的幾何衰減**（第二分量）。 -/
theorem markov2Dist_error_snd {a b : Real} {p : Real × Real}
    (hs : a + b ≠ 0) (hp : p.1 + p.2 = 1) (n : Nat) :
    abs ((markov2Dist a b p n).2 - (markov2Stationary a b).2)
      = npow (abs (1 - a - b)) n * abs (p.2 - (markov2Stationary a b).2) := by
  have h := congrArg Prod.snd (markov2Dist_explicit hs hp n)
  rw [h]
  show abs ((markov2Stationary a b).2
      + npow (1 - a - b) n * (p.2 - (markov2Stationary a b).2)
      - (markov2Stationary a b).2)
    = npow (abs (1 - a - b)) n * abs (p.2 - (markov2Stationary a b).2)
  have heq : (markov2Stationary a b).2
        + npow (1 - a - b) n * (p.2 - (markov2Stationary a b).2)
        - (markov2Stationary a b).2
      = npow (1 - a - b) n * (p.2 - (markov2Stationary a b).2) := by grind
  rw [heq, abs_mul, Series.abs_npow]

/-- `|r| < 1` ⇒ `rⁿ → 0`（幾何衰減）。 -/
theorem npow_tendsto_zero_of_abs_lt {r : Real} (hr : abs r < 1) :
    SeqTendsTo (fun n => npow r n) 0 := by
  intro ε hε
  cases Series.npow_tendsto_zero (abs_nonneg r) hr ε hε with
  | intro N hN =>
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    show abs (npow r n - 0) < ε
    rw [sub_zero, Series.abs_npow]
    rwa [sub_zero, abs_of_nonneg (npow_nonneg (abs_nonneg r) n)] at h

/-- **收斂到穩態**（第一分量）：`|1−a−b| < 1` 時 `pₙ,₁ → b/(a+b)`。 -/
theorem markov2Dist_tendsTo_fst {a b : Real} {p : Real × Real}
    (hs : a + b ≠ 0) (hp : p.1 + p.2 = 1)
    (hr : abs (1 - a - b) < 1) :
    SeqTendsTo (fun n => (markov2Dist a b p n).1)
      (markov2Stationary a b).1 := by
  have hfun : (fun n => (markov2Dist a b p n).1)
      = fun n => (markov2Stationary a b).1
        + (p.1 - (markov2Stationary a b).1) * npow (1 - a - b) n := by
    funext n
    have h := congrArg Prod.fst (markov2Dist_explicit hs hp n)
    rw [h]
    show (markov2Stationary a b).1
        + npow (1 - a - b) n * (p.1 - (markov2Stationary a b).1)
      = (markov2Stationary a b).1
        + (p.1 - (markov2Stationary a b).1) * npow (1 - a - b) n
    grind
  rw [hfun]
  have hlim := seq_add (seq_const (markov2Stationary a b).1)
    (seq_const_mul (p.1 - (markov2Stationary a b).1)
      (npow_tendsto_zero_of_abs_lt hr))
  have heq : (markov2Stationary a b).1
      + (p.1 - (markov2Stationary a b).1) * 0 = (markov2Stationary a b).1 := by
    grind
  rwa [heq] at hlim

/-- **收斂到穩態**（第二分量）：`|1−a−b| < 1` 時 `pₙ,₂ → a/(a+b)`。 -/
theorem markov2Dist_tendsTo_snd {a b : Real} {p : Real × Real}
    (hs : a + b ≠ 0) (hp : p.1 + p.2 = 1)
    (hr : abs (1 - a - b) < 1) :
    SeqTendsTo (fun n => (markov2Dist a b p n).2)
      (markov2Stationary a b).2 := by
  have hfun : (fun n => (markov2Dist a b p n).2)
      = fun n => (markov2Stationary a b).2
        + (p.2 - (markov2Stationary a b).2) * npow (1 - a - b) n := by
    funext n
    have h := congrArg Prod.snd (markov2Dist_explicit hs hp n)
    rw [h]
    show (markov2Stationary a b).2
        + npow (1 - a - b) n * (p.2 - (markov2Stationary a b).2)
      = (markov2Stationary a b).2
        + (p.2 - (markov2Stationary a b).2) * npow (1 - a - b) n
    grind
  rw [hfun]
  have hlim := seq_add (seq_const (markov2Stationary a b).2)
    (seq_const_mul (p.2 - (markov2Stationary a b).2)
      (npow_tendsto_zero_of_abs_lt hr))
  have heq : (markov2Stationary a b).2
      + (p.2 - (markov2Stationary a b).2) * 0 = (markov2Stationary a b).2 := by
    grind
  rwa [heq] at hlim


end Minilib

#print axioms Minilib.doob_maximal
#print axioms Minilib.doob_maximal_abs
#print axioms Minilib.markov2Dist_explicit
#print axioms Minilib.markov2Dist_tendsTo_fst
#print axioms Minilib.markov2Dist_tendsTo_snd
