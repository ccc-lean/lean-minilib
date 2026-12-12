/-
# Minilib.OptStop

**選擇停止定理（有界停時）**與**賭徒破產機率**，在 `CondExp` 的有限模型上。
**本層零公理**（只用 `Real` 與有序域結構，不用完備性），依賴 `CondExp`。

有限模型同 `CondExp`：樣本點串列 `xs`、權重 `w`、分割濾過 `cₙ`
（標籤函數，格 = 子 σ-代數的原子）、鞅 `X`（`IsMartingale`）。

- **`IsFiltration`**：濾過巢狀——`m ≤ n` 時粗分割 `cₘ` 由細分割 `cₙ` 決定
  （`cₘ = φ ∘ cₙ`）。`IsMartingale` 本身不含此條件，停止過程需要它。
- **`IsStoppingTime τ`**：`{τ ≤ n}` 對每個 `n` 都是 `cₙ` 格的聯集
  （同格的點對「是否已停止」意見一致）。
- **`stopped X τ n = X_{τ∧n}`**：停止過程；**停止鞅仍是鞅**
  （`stopped_martingale`），關鍵恆等式
  `X_{τ∧(n+1)} = X_{τ∧n} + 1_{τ>n}·(Xₙ₊₁ − Xₙ)`，
  其中指標 `1_{τ>n}` 對 `cₙ` 可測、可以從條件期望提出。
- **`optional_stopping`**：`τ ≤ N`（有界）時 **`E[X_τ] = E[X₀]`**。
- **`gamblers_ruin`**：機率模型（總權重 1）中，鞅由 `s` 出發、
  在有界停時 `τ` 處幾乎必然落在雙邊界 `{lo, hi}` 上，則
  **`P(X_τ = hi) = (s − lo)/(hi − lo)`**；特別地由 0 出發、
  邊界 `−a` 與 `b`（`a, b > 0`）時先到 `b` 的機率是 **`a/(a+b)`**
  （`gamblers_ruin_symmetric`）。

誠實的範圍：有限模型裡「有界」與「在 `τ` 處已被邊界吸收」都是假設，
不是結論。簡單隨機漫步先到 `b` 或 `−a` 的停時幾乎必然有限、但無界，
要從本定理推出它需要 `N → ∞` 的極限論證（一致可積），不在有限模型內。
`a = b = 1` 時一步就被吸收，`Examples.OptStop` 給了完整實例。
-/

import Minilib.CondExp

set_option autoImplicit false

namespace Minilib

open Set Ring CommRing Field LinearOrderedField Real Stats Binomial

attribute [local instance] Classical.propDecidable

variable {Ω : Type}

/-! ## 濾過與停時 -/

/-- **濾過巢狀**：`m ≤ n` 時粗分割 `cₘ` 由細分割 `cₙ` 決定
    （存在 `φ` 使 `cₘ = φ ∘ cₙ`，在 `xs` 上）。 -/
def IsFiltration (xs : List Ω) (c : Nat → Ω → Nat) : Prop :=
  ∀ m n, m ≤ n → ∃ φ : Nat → Nat, ∀ x ∈ xs, c m x = φ (c n x)

/-- **停時**：每個 `{τ ≤ n}` 都是 `cₙ` 格的聯集——
    同格的兩點對「`τ ≤ n` 是否成立」意見一致。 -/
def IsStoppingTime (xs : List Ω) (c : Nat → Ω → Nat) (τ : Ω → Nat) : Prop :=
  ∀ n x y, x ∈ xs → y ∈ xs → c n x = c n y → (τ x ≤ n ↔ τ y ≤ n)

/-- **停止過程** `X_{τ∧n}`。 -/
noncomputable def stopped (X : Nat → Ω → Real) (τ : Ω → Nat)
    (n : Nat) (x : Ω) : Real :=
  X (min (τ x) n) x

/-- **停止值** `X_τ`。 -/
noncomputable def stoppedValue (X : Nat → Ω → Real) (τ : Ω → Nat)
    (x : Ω) : Real :=
  X (τ x) x

/-- 常數停時是停時。 -/
theorem isStoppingTime_const (xs : List Ω) (c : Nat → Ω → Nat) (k : Nat) :
    IsStoppingTime xs c (fun _ => k) :=
  fun _ _ _ _ _ _ => Iff.rfl

/-! ## 格上常數函數的表示與條件期望 -/

/-- 在 `xs` 上同格取值相同 ⇒ 存在標籤函數 `h` 使 `Y = h ∘ c`（在 `xs` 上）。 -/
theorem exists_label_of_cell_const {xs : List Ω} {c : Ω → Nat} {Y : Ω → Real}
    (hY : ∀ x y, x ∈ xs → y ∈ xs → c x = c y → Y x = Y y) :
    ∃ h : Nat → Real, ∀ x ∈ xs, Y x = h (c x) := by
  refine ⟨fun k => if h : ∃ x, x ∈ xs ∧ c x = k then Y (Classical.choose h) else 0, ?_⟩
  intro x hx
  have hex : ∃ y, y ∈ xs ∧ c y = c x := ⟨x, hx, rfl⟩
  show Y x = if h : ∃ y, y ∈ xs ∧ c y = c x then Y (Classical.choose h) else 0
  rw [dite_eq_left hex]
  exact hY x (Classical.choose hex) hx (Classical.choose_spec hex).left
    (Classical.choose_spec hex).right.symm

/-- **適應函數的條件期望是自己**：`Y` 在格上常數時 `E[Y|c] = Y`
    （在支撐點上）。 -/
theorem condExp_adapted {xs : List Ω} {w : Ω → Real} {c : Ω → Nat}
    {Y : Ω → Real} {h : Nat → Real}
    (hw : ∀ x ∈ xs, 0 ≤ w x) (hY : ∀ y ∈ xs, Y y = h (c y))
    {x : Ω} (hx : x ∈ xs) (hwx : w x ≠ 0) :
    condExp xs w c Y x = Y x := by
  have hpos : 0 < w x := by
    have hle := hw x hx
    grind
  have hp : cellProb xs w c (c x) ≠ 0 := by
    have hgt : 0 < cellProb xs w c (c x) := cellProb_pos_of_mem hw hx hpos
    grind
  have h1 : condExp xs w c Y x = condExp xs w c (fun y => Y y * 1) x :=
    condExp_congr (fun y _ => by rw [mul_one]) x
  rw [h1, @condExp_pull_out Ω xs w c Y (fun _ => 1) h hY x,
    condExp_const 1 hp, mul_one, hY x hx]

/-- 條件期望的差：`E[Y − Z|c] = E[Y|c] − E[Z|c]`。 -/
theorem condExp_sub (xs : List Ω) (w : Ω → Real) (c : Ω → Nat)
    (Y Z : Ω → Real) (x : Ω) :
    condExp xs w c (fun y => Y y - Z y) x
      = condExp xs w c Y x - condExp xs w c Z x := by
  have h1 : condExp xs w c (fun y => Y y - Z y) x
      = condExp xs w c (fun y => Y y + (-1) * Z y) x :=
    condExp_congr (fun y _ => by grind) x
  rw [h1, condExp_add, condExp_smul]; grind

/-! ## 停止過程是鞅 -/

/-- 同 `cₙ` 格的兩點，`τ∧n` 相同（濾過巢狀＋停時）。 -/
theorem min_stop_eq_of_cell_eq {xs : List Ω} {c : Nat → Ω → Nat}
    {τ : Ω → Nat} (hF : IsFiltration xs c) (hτ : IsStoppingTime xs c τ)
    {n : Nat} {x y : Ω} (hx : x ∈ xs) (hy : y ∈ xs)
    (hcell : c n x = c n y) :
    min (τ x) n = min (τ y) n := by
  -- 同 cₙ 格 ⇒ 同 cₖ 格（k ≤ n）
  have hcellk : ∀ k, k ≤ n → c k x = c k y := by
    intro k hk
    cases hF k n hk with
    | intro φ hφ => rw [hφ x hx, hφ y hy, hcell]
  by_cases hxn : τ x < n
  · have hle : τ y ≤ τ x :=
      (hτ (τ x) x y hx hy (hcellk (τ x) (by omega))).mp (Nat.le_refl _)
    have hyn : τ y < n := by omega
    have hle' : τ x ≤ τ y :=
      (hτ (τ y) y x hy hx (hcellk (τ y) (by omega)).symm).mp (Nat.le_refl _)
    have : τ x = τ y := by omega
    rw [this]
  · by_cases hyn : τ y < n
    · have hle : τ x ≤ τ y :=
        (hτ (τ y) y x hy hx (hcellk (τ y) (by omega)).symm).mp (Nat.le_refl _)
      exact absurd (by omega : τ x < n) hxn
    · have h1 : min (τ x) n = n := Nat.min_eq_right (by omega)
      have h2 : min (τ y) n = n := Nat.min_eq_right (by omega)
      rw [h1, h2]

/-- **停止過程適應**：`X_{τ∧n}` 在 `cₙ` 格上常數。 -/
theorem stopped_cell_const {xs : List Ω} {w : Ω → Real}
    {c : Nat → Ω → Nat} {bnd : Nat → Nat} {X : Nat → Ω → Real}
    {τ : Ω → Nat} (hF : IsFiltration xs c) (hτ : IsStoppingTime xs c τ)
    (hM : IsMartingale xs w c bnd X) (n : Nat) :
    ∀ x y, x ∈ xs → y ∈ xs → c n x = c n y →
      stopped X τ n x = stopped X τ n y := by
  intro x y hx hy hcell
  have hmin : min (τ x) n = min (τ y) n :=
    min_stop_eq_of_cell_eq hF hτ hx hy hcell
  cases hM.right.left (min (τ x) n) with
  | intro h hh =>
    show X (min (τ x) n) x = X (min (τ y) n) y
    rw [← hmin, hh x hx, hh y hy]
    congr 1
    -- 同 cₙ 格 ⇒ 同 c_{τ∧n} 格
    cases hF (min (τ x) n) n (Nat.min_le_right _ _) with
    | intro φ hφ => rw [hφ x hx, hφ y hy, hcell]

/-- **停止一步的分解**（逐路徑）：
    `X_{τ∧(n+1)} = X_{τ∧n} + 1_{τ>n}·(Xₙ₊₁ − Xₙ)`。 -/
theorem stopped_succ (X : Nat → Ω → Real) (τ : Ω → Nat) (n : Nat) (x : Ω) :
    stopped X τ (n + 1) x
      = stopped X τ n x
        + indicator (fun y => n < τ y) x * (X (n + 1) x - X n x) := by
  unfold stopped indicator
  by_cases h : x ∈ (fun y => n < τ y)
  · have h' : n < τ x := h
    rw [ite_eq_left h]
    have h := h'
    have h1 : min (τ x) (n + 1) = n + 1 := Nat.min_eq_right h
    have h2 : min (τ x) n = n := Nat.min_eq_right (by omega)
    rw [h1, h2]; grind
  · rw [ite_eq_right h, zero_mul, add_zero]
    have hle : τ x ≤ n := by
      have h' : ¬ n < τ x := h
      omega
    rw [Nat.min_eq_left (by omega : τ x ≤ n + 1), Nat.min_eq_left hle]

/-- **停止鞅仍是鞅**：`X` 是鞅、濾過巢狀、`τ` 是停時
    ⇒ `X_{τ∧n}` 是鞅。 -/
theorem stopped_martingale {xs : List Ω} {w : Ω → Real}
    {c : Nat → Ω → Nat} {bnd : Nat → Nat} {X : Nat → Ω → Real}
    {τ : Ω → Nat} (hw : ∀ x ∈ xs, 0 ≤ w x)
    (hF : IsFiltration xs c) (hτ : IsStoppingTime xs c τ)
    (hM : IsMartingale xs w c bnd X) :
    IsMartingale xs w c bnd (stopped X τ) := by
  refine ⟨hM.left, fun n => exists_label_of_cell_const
    (stopped_cell_const hF hτ hM n), ?_⟩
  intro n x hx hwx
  -- 指標 1_{τ>n} 對 cₙ 可測
  have hind : ∃ h : Nat → Real,
      ∀ y ∈ xs, indicator (fun z => n < τ z) y = h (c n y) := by
    apply exists_label_of_cell_const
    intro y z hy hz hcell
    unfold indicator
    by_cases h1 : y ∈ (fun z => n < τ z)
    · have h1' : n < τ y := h1
      have h2' : n < τ z := by
        by_cases hcon : τ z ≤ n
        · have := (hτ n z y hz hy hcell.symm).mp hcon
          omega
        · omega
      have h2 : z ∈ (fun z => n < τ z) := h2'
      rw [ite_eq_left h1, ite_eq_left h2]
    · have h1' : ¬ n < τ y := h1
      have h2' : ¬ n < τ z := by
        intro hcon
        have hle : τ y ≤ n := by omega
        have := (hτ n y z hy hz hcell).mp hle
        omega
      have h2 : ¬ z ∈ (fun z => n < τ z) := h2'
      rw [ite_eq_right h1, ite_eq_right h2]
  cases hind with
  | intro h hh =>
    have hdecomp : condExp xs w (c n) (stopped X τ (n + 1)) x
        = condExp xs w (c n)
            (fun y => stopped X τ n y
              + indicator (fun z => n < τ z) y * (X (n + 1) y - X n y)) x :=
      condExp_congr (fun y _ => stopped_succ X τ n y) x
    rw [hdecomp, condExp_add,
      @condExp_pull_out Ω xs w (c n) (indicator (fun z => n < τ z))
        (fun y => X (n + 1) y - X n y) h hh x,
      condExp_sub]
    -- E[Xₙ₊₁|cₙ] = Xₙ（鞅），E[Xₙ|cₙ] = Xₙ（適應）
    cases hM.right.left n with
    | intro hn hhn =>
      rw [hM.right.right n x hx hwx,
        condExp_adapted hw hhn hx hwx]
      have hstop : condExp xs w (c n) (stopped X τ n) x = stopped X τ n x := by
        cases exists_label_of_cell_const (stopped_cell_const hF hτ hM n) with
        | intro hs hhs => exact condExp_adapted hw hhs hx hwx
      rw [hstop]; grind

/-! ## 選擇停止定理 -/

/-- **選擇停止定理（有界停時）**：`τ ≤ N` 時 `E[X_τ] = E[X₀]`。 -/
theorem optional_stopping {xs : List Ω} {w : Ω → Real}
    {c : Nat → Ω → Nat} {bnd : Nat → Nat} {X : Nat → Ω → Real}
    {τ : Ω → Nat} {N : Nat} (hw : ∀ x ∈ xs, 0 ≤ w x)
    (hF : IsFiltration xs c) (hτ : IsStoppingTime xs c τ)
    (hM : IsMartingale xs w c bnd X) (hbound : ∀ x ∈ xs, τ x ≤ N) :
    wExpect xs w (stoppedValue X τ) = wExpect xs w (X 0) := by
  have hconst := martingale_expect_const hw
    (stopped_martingale hw hF hτ hM) N
  have hN : wExpect xs w (stopped X τ N) = wExpect xs w (stoppedValue X τ) :=
    wExpect_congr_support (fun x hx _ => by
      show X (min (τ x) N) x = X (τ x) x
      rw [Nat.min_eq_left (hbound x hx)])
  have h0 : wExpect xs w (stopped X τ 0) = wExpect xs w (X 0) :=
    wExpect_congr_support (fun x _ _ => by
      show X (min (τ x) 0) x = X 0 x
      rw [Nat.min_zero])
  rw [← hN, hconst, h0]

/-- 停止過程的期望恆定：`E[X_{τ∧n}] = E[X₀]`（不需 `τ` 有界）。 -/
theorem stopped_expect_const {xs : List Ω} {w : Ω → Real}
    {c : Nat → Ω → Nat} {bnd : Nat → Nat} {X : Nat → Ω → Real}
    {τ : Ω → Nat} (hw : ∀ x ∈ xs, 0 ≤ w x)
    (hF : IsFiltration xs c) (hτ : IsStoppingTime xs c τ)
    (hM : IsMartingale xs w c bnd X) (n : Nat) :
    wExpect xs w (stopped X τ n) = wExpect xs w (X 0) := by
  have hconst := martingale_expect_const hw
    (stopped_martingale hw hF hτ hM) n
  have h0 : wExpect xs w (stopped X τ 0) = wExpect xs w (X 0) :=
    wExpect_congr_support (fun x _ _ => by
      show X (min (τ x) 0) x = X 0 x
      rw [Nat.min_zero])
  rw [hconst, h0]

/-! ## 賭徒破產 -/

/-- 事件的機率（加權）：`P(A) = E[1_A]`。 -/
noncomputable def prob (xs : List Ω) (w : Ω → Real) (A : Set Ω) : Real :=
  wExpect xs w (indicator A)

/-- 期望的線性性（加法）。 -/
theorem wExpect_add (xs : List Ω) (w : Ω → Real) (Y Z : Ω → Real) :
    wExpect xs w (fun x => Y x + Z x) = wExpect xs w Y + wExpect xs w Z := by
  unfold wExpect
  rw [← listSum_map_add]
  apply listSum_map_congr
  intro x _
  grind

/-- 期望的線性性（常數倍）。 -/
theorem wExpect_smul (xs : List Ω) (w : Ω → Real) (a : Real) (Y : Ω → Real) :
    wExpect xs w (fun x => a * Y x) = a * wExpect xs w Y := by
  unfold wExpect
  rw [← listSum_map_const_mul]
  apply listSum_map_congr
  intro x _
  grind

/-- **賭徒破產（雙邊界）**：機率模型（總權重 1）中鞅由常數 `s` 出發，
    有界停時 `τ` 處落在 `{lo, hi}` 上（`lo ≠ hi`），則
    **`P(X_τ = hi) = (s − lo)/(hi − lo)`**。 -/
theorem gamblers_ruin {xs : List Ω} {w : Ω → Real}
    {c : Nat → Ω → Nat} {bnd : Nat → Nat} {X : Nat → Ω → Real}
    {τ : Ω → Nat} {N : Nat} {s lo hi : Real}
    (hw : ∀ x ∈ xs, 0 ≤ w x)
    (hprob : wExpect xs w (fun _ => 1) = 1)
    (hF : IsFiltration xs c) (hτ : IsStoppingTime xs c τ)
    (hM : IsMartingale xs w c bnd X) (hbound : ∀ x ∈ xs, τ x ≤ N)
    (hstart : ∀ x ∈ xs, X 0 x = s)
    (habsorb : ∀ x ∈ xs, stoppedValue X τ x = lo ∨ stoppedValue X τ x = hi)
    (hne : hi ≠ lo) :
    prob xs w (fun x => stoppedValue X τ x = hi) = (s - lo) / (hi - lo) := by
  -- X_τ = lo + (hi − lo)·1_{X_τ = hi}（逐點）
  have hdecomp : ∀ x ∈ xs, stoppedValue X τ x
      = lo + (hi - lo) * indicator (fun y => stoppedValue X τ y = hi) x := by
    intro x hx
    show stoppedValue X τ x
      = lo + (hi - lo) * (if stoppedValue X τ x = hi then 1 else 0)
    cases habsorb x hx with
    | inl h =>
      rw [ite_eq_right (fun he => hne ((show stoppedValue X τ x = hi from he).symm.trans h)), mul_zero, add_zero, h]
    | inr h =>
      rw [ite_eq_left h, mul_one]; grind
  have hE : wExpect xs w (stoppedValue X τ)
      = lo + (hi - lo) * prob xs w (fun x => stoppedValue X τ x = hi) := by
    have h1 : wExpect xs w (stoppedValue X τ)
        = wExpect xs w (fun x => lo
            + (hi - lo) * indicator (fun y => stoppedValue X τ y = hi) x) :=
      wExpect_congr_support (fun x hx _ => hdecomp x hx)
    rw [h1, wExpect_add, wExpect_smul]
    have hconst : wExpect xs w (fun _ => lo) = lo := by
      have h2 : wExpect xs w (fun _ => lo)
          = wExpect xs w (fun x => lo * 1) :=
        wExpect_congr_support (fun x _ _ => by grind)
      rw [h2, wExpect_smul, hprob, mul_one]
    rw [hconst]
    rfl
  have hstartE : wExpect xs w (X 0) = s := by
    have h2 : wExpect xs w (X 0) = wExpect xs w (fun x => s * 1) :=
      wExpect_congr_support (fun x hx _ => by rw [hstart x hx]; grind)
    rw [h2, wExpect_smul, hprob, mul_one]
  have hOST := optional_stopping hw hF hτ hM hbound
  rw [hE, hstartE] at hOST
  -- lo + (hi − lo)·p = s ⇒ p = (s − lo)/(hi − lo)
  have hne' : hi - lo ≠ 0 := by intro hcon; apply hne; grind
  rw [div_eq_mul_inv]
  have hp_eq : (hi - lo)
      * prob xs w (fun x => stoppedValue X τ x = hi) = s - lo := by
    have h := hOST
    grind
  calc prob xs w (fun x => stoppedValue X τ x = hi)
      = inv (hi - lo) * ((hi - lo)
          * prob xs w (fun x => stoppedValue X τ x = hi)) := by
        rw [← mul_assoc, inv_mul_cancel _ hne', one_mul]
    _ = inv (hi - lo) * (s - lo) := by rw [hp_eq]
    _ = (s - lo) * inv (hi - lo) := mul_comm _ _

/-- **賭徒破產（對稱邊界）**：由 0 出發、邊界 `−a` 與 `b`（`a, b > 0`），
    先到 `b` 的機率是 **`a/(a+b)`**。 -/
theorem gamblers_ruin_symmetric {xs : List Ω} {w : Ω → Real}
    {c : Nat → Ω → Nat} {bnd : Nat → Nat} {X : Nat → Ω → Real}
    {τ : Ω → Nat} {N : Nat} {a b : Real}
    (hw : ∀ x ∈ xs, 0 ≤ w x)
    (hprob : wExpect xs w (fun _ => 1) = 1)
    (hF : IsFiltration xs c) (hτ : IsStoppingTime xs c τ)
    (hM : IsMartingale xs w c bnd X) (hbound : ∀ x ∈ xs, τ x ≤ N)
    (hstart : ∀ x ∈ xs, X 0 x = 0)
    (habsorb : ∀ x ∈ xs, stoppedValue X τ x = -a ∨ stoppedValue X τ x = b)
    (ha : 0 < a) (hb : 0 < b) :
    prob xs w (fun x => stoppedValue X τ x = b) = a / (a + b) := by
  have h := gamblers_ruin hw hprob hF hτ hM hbound hstart habsorb
    (show b ≠ -a by
      intro he
      have : (0 : Real) < b + a := add_pos hb ha
      rw [he] at this
      grind)
  rw [h]
  congr 1 <;> grind

end Minilib

#print axioms Minilib.stopped_martingale
#print axioms Minilib.optional_stopping
#print axioms Minilib.gamblers_ruin
#print axioms Minilib.gamblers_ruin_symmetric
