/-
# Minilib.SymGroup

**群論：對稱群、置換的符號是同態、交錯群**。**本層零新公理**
（符號相關定理只依賴 Lean 核心三公理；對換生成用到既有的排中律 `em`），
依賴 `QuotGroup`（核的正規性）與
`DetMul`／`Transpose`（行列式乘法性、`det Aᵀ = det A`）。

- `Perm n`：`Fin n` 的置換（雙射，連同反函數一起打包），合成為乘法，
  構成群——即**對稱群** `Sₙ`。
- `swap a b`：對換（交換 `a`、`b`，其餘不動）。
  **每個置換都是對換的乘積**（`exists_prod_transpositions`）：
  對「被移動的點數」歸納——`σ a = b ≠ a` 時 `σ ∘ (a b)` 固定 `b`
  且不移動新的點。
- **符號** `sign σ` 定義為置換矩陣的行列式（整數矩陣，
  `permMatrix σ i j = [i = σ j]`）。於是乘法性幾乎免費：
  `permMatrix (σ τ) = permMatrix σ · permMatrix τ` 加上既有的
  `det_mul` 直接給出 **`sign (σ τ) = sign σ · sign τ`**
  （`sign_mul`）；`permMatrix σ⁻¹ = (permMatrix σ)ᵀ` 與
  `det_transpose` 給出 `sign σ · sign σ = 1`，故
  **`sign σ = ±1`**（`sign_eq_one_or_neg_one`）。
  這避開了逆序數奇偶性的組合論證。
- **對換的符號是 `-1`**（`sign_swap`）：對換的置換矩陣是單位矩陣
  交換兩列，用既有的 `det_swapRows`。
- 輪換 `cycleOf [a₀, a₁, …, aₖ₋₁]`（`a₀ ↦ a₁ ↦ ⋯ ↦ aₖ₋₁ ↦ a₀`）
  是 `k − 1` 個對換的乘積，故 **`sign = (-1)^(k-1)`**
  （`sign_cycleOf`）。
- **交錯群** `altGroup n` 是符號同態 `signHom : Sₙ → {±1}` 的核，
  由 `ker_normal` 是**正規子群**（`altGroup_normal`）。
-/

import Minilib.QuotGroup
import Minilib.DetMul
import Minilib.Transpose

set_option autoImplicit false

namespace Minilib

namespace SymGroup

open Group Monoid GroupHom

variable {n : Nat}

open scoped Classical

/-! ## 整數的交換環結構（供置換矩陣的行列式使用） -/

/-- `Int` 是交換環（欄位皆由核心的整數算術直接證明）。 -/
instance : CommRing Int where
  add_assoc a b c := by omega
  add_comm a b := by omega
  add_zero a := by omega
  add_left_neg a := by omega
  mul_assoc a b c := by grind
  one_mul a := by grind
  mul_one a := by grind
  left_distrib a b c := by grind
  right_distrib a b c := by grind
  zero_ne_one := by decide
  mul_comm a b := by grind

/-! ## 置換與對稱群 -/

/-- `Fin n` 的置換：雙射，連同反函數一起打包。 -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

instance : CoeFun (Perm n) (fun _ => Fin n → Fin n) := ⟨Perm.toFun⟩

/-- 置換由其作用決定。 -/
theorem Perm.ext {σ τ : Perm n} (h : ∀ i, σ i = τ i) : σ = τ := by
  obtain ⟨f, fi, hl, hr⟩ := σ
  obtain ⟨g, gi, hl', hr'⟩ := τ
  have hfg : f = g := funext fun i => h i
  subst hfg
  have hgi : fi = gi := by
    funext i
    calc fi i = fi (f (gi i)) := by rw [hr']
      _ = gi i := hl _
  subst hgi
  rfl

/-- 置換是單射。 -/
theorem Perm.injective (σ : Perm n) : Function.Injective σ :=
  fun i j hij => by
    have h := congrArg σ.invFun hij
    rwa [σ.left_inv, σ.left_inv] at h

/-- 置換是滿射。 -/
theorem Perm.surjective (σ : Perm n) : Function.Surjective σ :=
  fun j => ⟨σ.invFun j, σ.right_inv j⟩

/-- 合成：`(σ * τ) i = σ (τ i)`（先 `τ` 後 `σ`）。 -/
def mulPerm (σ τ : Perm n) : Perm n where
  toFun := σ.toFun ∘ τ.toFun
  invFun := τ.invFun ∘ σ.invFun
  left_inv i := by
    show τ.invFun (σ.invFun (σ.toFun (τ.toFun i))) = i
    rw [σ.left_inv, τ.left_inv]
  right_inv i := by
    show σ.toFun (τ.toFun (τ.invFun (σ.invFun i))) = i
    rw [τ.right_inv, σ.right_inv]

instance : Mul (Perm n) := ⟨mulPerm⟩

theorem mul_apply (σ τ : Perm n) (i : Fin n) : (σ * τ) i = σ (τ i) := rfl

/-- 恆等置換。 -/
def onePerm : Perm n where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

theorem onePerm_apply (i : Fin n) : onePerm i = i := rfl

/-- 反置換。 -/
def invPerm (σ : Perm n) : Perm n where
  toFun := σ.invFun
  invFun := σ.toFun
  left_inv := σ.right_inv
  right_inv := σ.left_inv

theorem invPerm_apply (σ : Perm n) (i : Fin n) : invPerm σ i = σ.invFun i := rfl

/-- **對稱群** `Sₙ` 的群結構：乘法是合成，單位元是恆等置換，
反元素是反置換。 -/
instance : Monoid (Perm n) where
  one := onePerm
  mul_assoc _σ _τ _ρ := Perm.ext fun _ => rfl
  one_mul _σ := Perm.ext fun _ => rfl
  mul_one _σ := Perm.ext fun _ => rfl

instance : Group (Perm n) where
  inv := invPerm
  mul_left_inv σ := Perm.ext fun i => σ.left_inv i

theorem one_apply (i : Fin n) : (one : Perm n) i = i := rfl

theorem inv_apply (σ : Perm n) (i : Fin n) : inv σ i = σ.invFun i := rfl

/-- `σ (σ⁻¹ i) = i`。 -/
theorem apply_inv_apply (σ : Perm n) (i : Fin n) : σ (inv σ i) = i :=
  σ.right_inv i

/-- `σ⁻¹ (σ i) = i`。 -/
theorem inv_apply_apply (σ : Perm n) (i : Fin n) : inv σ (σ i) = i :=
  σ.left_inv i

/-! ## 對換 -/

/-- 交換 `a`、`b` 的函數，其餘不動。 -/
def swapFun (a b : Fin n) (i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

theorem swapFun_apply_left (a b : Fin n) : swapFun a b a = b := ite_eq_left rfl

theorem swapFun_apply_right {a b : Fin n} (h : b ≠ a) : swapFun a b b = a := by
  unfold swapFun
  rw [ite_eq_right h, ite_eq_left rfl]

theorem swapFun_apply_of_ne {a b i : Fin n} (ha : i ≠ a) (hb : i ≠ b) :
    swapFun a b i = i := by
  unfold swapFun
  rw [ite_eq_right ha, ite_eq_right hb]

/-- `swapFun a b b = a`（無條件版：`a = b` 時也成立）。 -/
theorem swapFun_apply_right' (a b : Fin n) : swapFun a b b = a := by
  by_cases h : b = a
  · rw [h]; exact swapFun_apply_left a a
  · exact swapFun_apply_right h

/-- 交換兩次回到原點。 -/
theorem swapFun_involutive (a b : Fin n) (i : Fin n) :
    swapFun a b (swapFun a b i) = i := by
  by_cases ha : i = a
  · rw [ha, swapFun_apply_left, swapFun_apply_right']
  · by_cases hb : i = b
    · rw [hb, swapFun_apply_right', swapFun_apply_left]
    · rw [swapFun_apply_of_ne ha hb, swapFun_apply_of_ne ha hb]

/-- **對換** `(a b)`：交換 `a`、`b` 的置換。 -/
def swap (a b : Fin n) : Perm n where
  toFun := swapFun a b
  invFun := swapFun a b
  left_inv := swapFun_involutive a b
  right_inv := swapFun_involutive a b

theorem swap_apply_left (a b : Fin n) : swap a b a = b := swapFun_apply_left a b

theorem swap_apply_right {a b : Fin n} (h : b ≠ a) : swap a b b = a :=
  swapFun_apply_right h

theorem swap_apply_of_ne {a b i : Fin n} (ha : i ≠ a) (hb : i ≠ b) :
    swap a b i = i :=
  swapFun_apply_of_ne ha hb

/-- `swap a b b = a`（無條件版）。 -/
theorem swap_apply_right' (a b : Fin n) : swap a b b = a :=
  swapFun_apply_right' a b

/-- `(a a)` 是恆等置換。 -/
theorem swap_self (a : Fin n) : swap a a = one :=
  Perm.ext fun i => by
    by_cases hi : i = a
    · rw [hi, swap_apply_left, one_apply]
    · rw [swap_apply_of_ne hi hi, one_apply]

/-- `(a b) = (b a)`。 -/
theorem swap_comm (a b : Fin n) : swap a b = swap b a :=
  Perm.ext fun i => by
    by_cases ha : i = a
    · rw [ha]
      by_cases hb : a = b
      · rw [hb]
      · rw [swap_apply_left, swap_apply_right hb]
    · by_cases hb : i = b
      · rw [hb, swap_apply_right', swap_apply_left]
      · rw [swap_apply_of_ne ha hb, swap_apply_of_ne hb ha]

/-- 對換的平方是單位元。 -/
theorem swap_mul_self (a b : Fin n) : swap a b * swap a b = one :=
  Perm.ext fun i => swapFun_involutive a b i

/-- 對換的反元素是自己。 -/
theorem inv_swap (a b : Fin n) : inv (swap a b) = swap a b := rfl

/-- 是對換：等於某個 `(a b)`，`a ≠ b`。 -/
def IsTransposition (σ : Perm n) : Prop :=
  ∃ a b, a ≠ b ∧ σ = swap a b

/-! ## 每個置換都是對換的乘積 -/

/-- 串列中置換的乘積（左邊的因子最後作用）。 -/
def prodList : List (Perm n) → Perm n
  | [] => one
  | σ :: l => σ * prodList l

theorem prodList_nil : prodList ([] : List (Perm n)) = one := rfl

theorem prodList_cons (σ : Perm n) (l : List (Perm n)) :
    prodList (σ :: l) = σ * prodList l := rfl

/-- 乘積與串接相容。 -/
theorem prodList_append (l₁ l₂ : List (Perm n)) :
    prodList (l₁ ++ l₂) = prodList l₁ * prodList l₂ := by
  induction l₁ with
  | nil => show prodList l₂ = one * prodList l₂; rw [one_mul]
  | cons σ l ih =>
    show σ * prodList (l ++ l₂) = σ * prodList l * prodList l₂
    rw [ih, mul_assoc]

/-- 被 `σ` 移動的點數。 -/
def support (σ : Perm n) : Nat :=
  (List.finRange n).countP (fun i => decide (σ i ≠ i))

/-- 子集計數的單調性。 -/
theorem countP_le_of_subset {α : Type} (l : List α) {p q : α → Bool}
    (hsub : ∀ x, p x = true → q x = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    simp only [List.countP_cons]
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

/-- 真子集計數嚴格變小：`b` 被 `q` 數到但不被 `p` 數到，
且 `p` 數到的 `q` 都數到，則 `countP p < countP q`。 -/
theorem countP_lt_of_subset {α : Type} {l : List α} (hl : l.Nodup)
    {p q : α → Bool} (hsub : ∀ x, p x = true → q x = true)
    {b : α} (hb : b ∈ l) (hq : q b = true) (hp : p b = false) :
    l.countP p < l.countP q := by
  induction l with
  | nil => cases hb
  | cons x l ih =>
    simp only [List.countP_cons]
    by_cases hxb : x = b
    · rw [hxb, hp, hq]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      have := countP_le_of_subset l hsub
      omega
    · have hb' : b ∈ l := by
        cases hb with
        | head => exact absurd rfl hxb
        | tail _ h => exact h
      have hl' : l.Nodup := (List.nodup_cons.mp hl).2
      have := ih hl' hb'
      cases hpx : p x <;> cases hqx : q x <;> simp_all <;> omega

/-- **每個置換都是對換的乘積**。
對被移動的點數做強歸納：若 `σ a = b ≠ a`，則 `τ = σ ∘ (a b)`
固定 `b`，且 `τ` 移動的點都是 `σ` 移動的點（`x = a` 時 `σ` 本來
就移動 `a`；`x = b` 時 `τ` 不移動；其餘 `τ x = σ x`），
所以 `τ` 移動的點嚴格更少；由歸納假設 `τ` 是對換的乘積，
而 `σ = τ ∘ (a b)`。 -/
theorem exists_prod_transpositions (σ : Perm n) :
    ∃ l : List (Perm n), (∀ τ ∈ l, IsTransposition τ) ∧ prodList l = σ := by
  have key : ∀ k (σ : Perm n), support σ = k →
      ∃ l : List (Perm n), (∀ τ ∈ l, IsTransposition τ) ∧ prodList l = σ := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro σ hk
      by_cases hfix : ∀ i, σ i = i
      · exact ⟨[], (fun τ hτ => by cases hτ),
          Perm.ext fun i => by rw [prodList_nil, one_apply]; exact (hfix i).symm⟩
      · -- 取一個被移動的點 `a`，令 `b = σ a`
        obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a :=
          by_contra fun h => hfix fun i => by_contra fun hi => h ⟨i, hi⟩
        obtain ⟨b, hb⟩ : ∃ b, b = σ a := ⟨σ a, rfl⟩
        have hab : a ≠ b := fun h => ha (by rw [← hb, ← h])
        -- `σ` 也移動 `b`（否則 `σ b = b = σ a` 與單射矛盾）
        have hσb : σ b ≠ b := by
          intro h
          have hinj := σ.injective (a₁ := b) (a₂ := a) (by rw [h, hb])
          exact hab hinj.symm
        -- `τ = σ ∘ (a b)` 固定 `b`，移動的點嚴格更少
        obtain ⟨τ, hτ⟩ : ∃ τ, τ = σ * swap a b := ⟨σ * swap a b, rfl⟩
        have hτb : τ b = b := by
          rw [hτ]
          show σ (swap a b b) = b
          rw [swap_apply_right', ← hb]
        have hsub : ∀ x, decide (τ x ≠ x) = true → decide (σ x ≠ x) = true := by
          intro x hx
          rw [decide_eq_true_eq] at hx ⊢
          by_cases hxa : x = a
          · subst hxa; exact ha
          · by_cases hxb : x = b
            · subst hxb; exact absurd hτb hx
            · have hτx : τ x = σ x := by
                rw [hτ]
                show σ (swap a b x) = σ x
                rw [swap_apply_of_ne hxa hxb]
              rw [hτx] at hx; exact hx
        have hlt : support τ < k := by
          rw [← hk]
          exact countP_lt_of_subset (List.nodup_finRange n) hsub
            (List.mem_finRange b)
            (decide_eq_true hσb)
            (by rw [decide_eq_false_iff_not]; exact not_not_intro hτb)
        obtain ⟨l, hl, hprod⟩ := ih _ hlt τ rfl
        refine ⟨l ++ [swap a b], fun ρ hρ => ?_, ?_⟩
        · cases List.mem_append.mp hρ with
          | inl h => exact hl ρ h
          | inr h =>
            cases h with
            | head => exact ⟨a, b, hab, rfl⟩
            | tail _ h => cases h
        · rw [prodList_append, hprod, hτ]
          show σ * swap a b * (swap a b * one) = σ
          rw [mul_one, mul_assoc, swap_mul_self, mul_one]
  exact key _ σ rfl

/-! ## 符號：置換矩陣的行列式 -/

/-- 置換矩陣：`(permMatrix σ) i j = [i = σ j]`（第 `j` 行在第 `σ j` 列是 `1`）。 -/
def permMatrix (σ : Perm n) : Matrix.Mat n Int :=
  fun i j => if i = σ j then 1 else 0

/-- **置換矩陣把合成送到矩陣乘法**：
`permMatrix (σ τ) = permMatrix σ · permMatrix τ`。 -/
theorem permMatrix_mul (σ τ : Perm n) :
    permMatrix (σ * τ) = permMatrix σ * permMatrix τ := by
  apply Matrix.ext
  intro i j
  show (if i = σ (τ j) then (1 : Int) else 0)
    = Matrix.sumFin n (fun k => (if i = σ k then (1 : Int) else 0)
        * (if k = τ j then 1 else 0))
  have hsum : (fun k => (if i = σ k then (1 : Int) else 0)
        * (if k = τ j then 1 else 0))
      = (fun k => if τ j = k then (if i = σ k then (1 : Int) else 0) else 0) := by
    funext k
    by_cases hk : k = τ j
    · rw [hk]
      by_cases hi : i = σ (τ j) <;> simp [hi]
    · have hk' : τ j ≠ k := fun h => hk h.symm
      simp [hk, hk']
  rw [hsum, Matrix.sumFin_ite]

/-- 恆等置換的置換矩陣是單位矩陣。 -/
theorem permMatrix_one : permMatrix (one : Perm n) = Matrix.one := by
  apply Matrix.ext
  intro i j
  show (if i = (one : Perm n) j then (1 : Int) else 0)
    = (if i = j then (1 : Int) else 0)
  rw [one_apply]

/-- 反置換的置換矩陣是轉置：`permMatrix σ⁻¹ = (permMatrix σ)ᵀ`。 -/
theorem permMatrix_inv (σ : Perm n) :
    permMatrix (inv σ) = Matrix.transpose (permMatrix σ) := by
  apply Matrix.ext
  intro i j
  show (if i = inv σ j then (1 : Int) else 0)
    = (if j = σ i then (1 : Int) else 0)
  by_cases h : i = inv σ j
  · rw [ite_eq_left h, ite_eq_left]
    show j = σ i
    rw [h, inv_apply, σ.right_inv]
  · rw [ite_eq_right h, ite_eq_right]
    intro hj
    apply h
    show i = inv σ j
    rw [hj, inv_apply_apply]

/-- **符號**：置換矩陣的行列式。 -/
def sign (σ : Perm n) : Int := Matrix.det n (permMatrix σ)

/-- **`sign 1 = 1`**。 -/
theorem sign_one : sign (one : Perm n) = 1 := by
  unfold sign
  rw [permMatrix_one, Matrix.det_one]

/-- **符號是乘法性的**：`sign (σ τ) = sign σ · sign τ`
（置換矩陣的乘法性 + 行列式乘法性 `det_mul`）。 -/
theorem sign_mul (σ τ : Perm n) : sign (σ * τ) = sign σ * sign τ := by
  unfold sign
  rw [permMatrix_mul, Matrix.det_mul]

/-- **`sign σ⁻¹ = sign σ`**（轉置不改變行列式）。 -/
theorem sign_inv (σ : Perm n) : sign (inv σ) = sign σ := by
  unfold sign
  rw [permMatrix_inv, Matrix.det_transpose]

/-- `sign σ · sign σ = 1`。 -/
theorem sign_mul_self (σ : Perm n) : sign σ * sign σ = 1 := by
  have h : sign (σ * inv σ) = 1 := by rw [mul_right_inv, sign_one]
  rwa [sign_mul, sign_inv] at h

/-- **符號是 `±1`**：`sign σ = 1 ∨ sign σ = -1`。 -/
theorem sign_eq_one_or_neg_one (σ : Perm n) :
    sign σ = 1 ∨ sign σ = -1 := by
  have h := sign_mul_self σ
  have h1 : (sign σ).natAbs * (sign σ).natAbs = 1 := by
    have hc := congrArg Int.natAbs h
    rwa [Int.natAbs_mul] at hc
  have h2 : (sign σ).natAbs = 1 := by
    cases hs : (sign σ).natAbs with
    | zero => rw [hs] at h1; exact absurd h1 (by decide)
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        rw [hs] at h1
        have hge : (k + 1 + 1) * (k + 1 + 1) ≥ 4 := by
          have h3 : (k + 1 + 1) * (k + 1 + 1) ≥ 2 * (k + 1 + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        exact absurd h1 (by omega)
  cases Int.natAbs_eq (sign σ) with
  | inl h3 => exact Or.inl (by rw [h3, h2]; rfl)
  | inr h3 => exact Or.inr (by rw [h3, h2]; rfl)

/-- 對換的置換矩陣是單位矩陣交換第 `a`、`b` 列。 -/
theorem permMatrix_swap (a b : Fin n) :
    permMatrix (swap a b) = Matrix.swapRows Matrix.one a b := by
  apply Matrix.ext
  intro i j
  -- `i = swap a b j ⇔ swap a b i = j`（對換是對合）
  have hiff : (i = swap a b j) ↔ (swap a b i = j) := by
    constructor
    · intro h
      have hc := congrArg (swap a b) h
      rwa [show swap a b (swap a b j) = j from swapFun_involutive a b j] at hc
    · intro h
      have hc := congrArg (swap a b) h
      rwa [show swap a b (swap a b i) = i from swapFun_involutive a b i] at hc
  show (if i = swap a b j then (1 : Int) else 0)
    = Matrix.swapRows Matrix.one a b i j
  unfold Matrix.swapRows Matrix.one
  by_cases hia : i = a
  · rw [hia] at hiff
    rw [hia, ite_eq_left rfl]
    by_cases hj : swap a b a = j
    · rw [ite_eq_left (hiff.mpr hj), ite_eq_left]
      rw [swap_apply_left] at hj; exact hj
    · rw [ite_eq_right (fun h => hj (hiff.mp h)), ite_eq_right]
      intro hbj
      apply hj
      rw [swap_apply_left, hbj]
  · rw [ite_eq_right hia]
    by_cases hib : i = b
    · rw [hib] at hiff
      rw [hib, ite_eq_left rfl]
      by_cases hj : swap a b b = j
      · rw [ite_eq_left (hiff.mpr hj), ite_eq_left]
        rw [swap_apply_right'] at hj; exact hj
      · rw [ite_eq_right (fun h => hj (hiff.mp h)), ite_eq_right]
        intro haj
        apply hj
        rw [swap_apply_right', haj]
    · rw [ite_eq_right hib]
      rw [swap_apply_of_ne hia hib] at hiff
      by_cases hj : i = j
      · rw [ite_eq_left (hiff.mpr hj), ite_eq_left hj]
      · rw [ite_eq_right (fun h => hj (hiff.mp h)), ite_eq_right hj]

/-- **對換的符號是 `-1`**（`a ≠ b`）：置換矩陣是單位矩陣交換兩列，
行列式變號（`det_swapRows`）。 -/
theorem sign_swap {a b : Fin n} (h : a ≠ b) : sign (swap a b) = -1 := by
  unfold sign
  rw [permMatrix_swap, Matrix.det_swapRows n Matrix.one h, Matrix.det_one]

/-- 對換乘積的符號是 `(-1)^(對換個數)`。 -/
theorem sign_prodList_transpositions {l : List (Perm n)}
    (hl : ∀ τ ∈ l, IsTransposition τ) :
    sign (prodList l) = (-1 : Int) ^ l.length := by
  induction l with
  | nil => rw [prodList_nil, sign_one]; rfl
  | cons σ l ih =>
    obtain ⟨a, b, hab, rfl⟩ := hl σ (by simp)
    rw [prodList_cons, sign_mul, sign_swap hab,
      ih (fun τ hτ => hl τ (by simp [hτ])), List.length_cons]
    grind

/-! ## 輪換 -/

/-- 從 `a` 出發的輪換尾巴：`cycleFrom a [b, c, d] = (a b)(b c)(c d)`，
把 `a ↦ b ↦ c ↦ d ↦ a`。 -/
def cycleFrom (a : Fin n) : List (Fin n) → Perm n
  | [] => one
  | b :: l => swap a b * cycleFrom b l

/-- **輪換** `cycleOf [a₀, a₁, …, aₖ₋₁]`：`a₀ ↦ a₁ ↦ ⋯ ↦ aₖ₋₁ ↦ a₀`，
是 `k − 1` 個對換的乘積 `(a₀ a₁)(a₁ a₂)⋯(aₖ₋₂ aₖ₋₁)`。 -/
def cycleOf : List (Fin n) → Perm n
  | [] => one
  | a :: l => cycleFrom a l

/-- 輪換尾巴固定不在串列中的點。 -/
theorem cycleFrom_apply_of_not_mem {a b : Fin n} {l : List (Fin n)}
    (hab : a ≠ b) (ha : a ∉ l) : cycleFrom b l a = a := by
  induction l generalizing b with
  | nil => exact one_apply a
  | cons c l ih =>
    have hac : a ≠ c := fun h => ha (by rw [h]; exact List.mem_cons_self)
    have ha' : a ∉ l := fun h => ha (List.mem_cons_of_mem c h)
    show swap b c (cycleFrom c l a) = a
    rw [ih hac ha', swap_apply_of_ne hab hac]

/-- 輪換把第一個元素送到第二個（元素互異時）。 -/
theorem cycleOf_apply_head {a b : Fin n} {l : List (Fin n)}
    (hl : (a :: b :: l).Nodup) : cycleOf (a :: b :: l) a = b := by
  have hab : a ≠ b := by
    intro h
    have hmem : a ∈ b :: l := by rw [h]; exact List.mem_cons_self
    exact (List.nodup_cons.mp hl).1 hmem
  have ha : a ∉ l := fun h =>
    (List.nodup_cons.mp hl).1 (List.mem_cons_of_mem b h)
  show swap a b (cycleFrom b l a) = b
  rw [cycleFrom_apply_of_not_mem hab ha, swap_apply_left]

/-- 輪換尾巴的符號：`sign (cycleFrom a l) = (-1)^|l|`（元素互異時）。 -/
theorem sign_cycleFrom {a : Fin n} {l : List (Fin n)}
    (hl : (a :: l).Nodup) : sign (cycleFrom a l) = (-1 : Int) ^ l.length := by
  induction l generalizing a with
  | nil => exact sign_one
  | cons b l ih =>
    have hab : a ≠ b := by
      intro h
      have hmem : a ∈ b :: l := by rw [h]; exact List.mem_cons_self
      exact (List.nodup_cons.mp hl).1 hmem
    have hl' : (b :: l).Nodup := (List.nodup_cons.mp hl).2
    show sign (swap a b * cycleFrom b l) = (-1 : Int) ^ (b :: l).length
    rw [sign_mul, sign_swap hab, ih hl', List.length_cons]
    grind

/-- **長度 `k` 的輪換符號是 `(-1)^(k-1)`**（元素互異、`k ≥ 1`）。 -/
theorem sign_cycleOf {l : List (Fin n)} (hl : l.Nodup) (hne : l ≠ []) :
    sign (cycleOf l) = (-1 : Int) ^ (l.length - 1) := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a l => exact sign_cycleFrom hl

/-! ## 符號同態與交錯群 -/

/-- 二元群 `{±1}`（乘法）。 -/
def Sign1 : Type := {x : Int // x = 1 ∨ x = -1}

instance : Mul Sign1 :=
  ⟨fun x y => ⟨x.1 * y.1, by
    cases x.2 with
    | inl hx => cases y.2 with
      | inl hy => exact Or.inl (by rw [hx, hy]; rfl)
      | inr hy => exact Or.inr (by rw [hx, hy]; rfl)
    | inr hx => cases y.2 with
      | inl hy => exact Or.inr (by rw [hx, hy]; rfl)
      | inr hy => exact Or.inl (by rw [hx, hy]; rfl)⟩⟩

instance : Monoid Sign1 where
  one := ⟨1, Or.inl rfl⟩
  mul_assoc x y z := Subtype.ext (by show (x.1 * y.1) * z.1 = x.1 * (y.1 * z.1); grind)
  one_mul x := Subtype.ext (by show (1 : Int) * x.1 = x.1; grind)
  mul_one x := Subtype.ext (by show x.1 * (1 : Int) = x.1; grind)

instance : Group Sign1 where
  inv x := x
  mul_left_inv x := Subtype.ext (by
    show x.1 * x.1 = (1 : Int)
    cases x.2 with
    | inl hx => rw [hx]; rfl
    | inr hx => rw [hx]; rfl)

/-- **符號同態** `signHom : Sₙ → {±1}`。 -/
def signHom (σ : Perm n) : Sign1 := ⟨sign σ, sign_eq_one_or_neg_one σ⟩

/-- **符號是群同態**：`signHom (σ τ) = signHom σ · signHom τ`。 -/
theorem signHom_hom : IsHom (signHom (n := n)) :=
  fun σ τ => Subtype.ext (sign_mul σ τ)

/-- **交錯群** `Aₙ`：符號同態的核（偶置換）。 -/
def altGroup (n : Nat) : Set (Perm n) := ker signHom

/-- **交錯群是正規子群**（核的正規性 `ker_normal`）。 -/
theorem altGroup_normal : IsNormal (altGroup n) :=
  ker_normal signHom_hom

/-- 交錯群的元素恰是符號為 `1` 的置換。 -/
theorem mem_altGroup_iff (σ : Perm n) : σ ∈ altGroup n ↔ sign σ = 1 := by
  constructor
  · intro h
    have h' : signHom σ = one := h
    exact congrArg Subtype.val h'
  · intro h
    show signHom σ = one
    exact Subtype.ext h

/-- 偶置換：符號為 `1`。 -/
def IsEven (σ : Perm n) : Prop := sign σ = 1

/-- 奇置換：符號為 `-1`。 -/
def IsOdd (σ : Perm n) : Prop := sign σ = -1

/-- 每個置換不是偶就是奇。 -/
theorem even_or_odd (σ : Perm n) : IsEven σ ∨ IsOdd σ :=
  sign_eq_one_or_neg_one σ

/-- 對換是奇置換。 -/
theorem swap_isOdd {a b : Fin n} (h : a ≠ b) : IsOdd (swap a b) :=
  sign_swap h

/-- `n ≥ 2` 時符號同態是滿射（對換送到 `-1`）。 -/
theorem signHom_surjective {a b : Fin n} (h : a ≠ b) :
    Function.Surjective (signHom (n := n)) := by
  intro y
  cases y.2 with
  | inl hy =>
    exact ⟨one, Subtype.ext (by show sign (one : Perm n) = y.1; rw [sign_one, hy])⟩
  | inr hy =>
    exact ⟨swap a b, Subtype.ext (by show sign (swap a b) = y.1; rw [sign_swap h, hy])⟩

#print axioms sign_mul
#print axioms sign_swap
#print axioms exists_prod_transpositions
#print axioms sign_cycleOf
#print axioms altGroup_normal

end SymGroup

end Minilib
