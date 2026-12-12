/-
# Minilib.PiIrrational

**`π` 是無理數**（Niven 證明）。**本層零公理**，依賴 `Polar`（`π` 與 `sin` 在
`[0, π]` 的性質）、`FTC`（微積分基本定理）、`PolyCalculus`（多項式形式導數）
與 `NumberTheory`（階乘）。

- 假設 `π = a / b`（`a b : Nat`，`b ≥ 1`），取
  `f(x) = xⁿ(a − bx)ⁿ / n!` 與 `F = f − f″ + f⁽⁴⁾ − … + (−1)ⁿf⁽²ⁿ⁾`
  （`altDeriv`）。`f` 次數 `2n`，故 `F + F″ = f`，而
  `(F′·sin − F·cos)′ = (F + F″)·sin = f·sin`。
- 由 FTC，`∫₀^π f·sin = F(π) + F(0)`。`f` 的各階導數在 `0` 是整數
  （係數論證：`f⁽ᵏ⁾(0) = k!·[xᵏ]f`，`k < n` 時係數為 `0`，`k ≥ n` 時
  `k!/n!` 是整數），由對稱性 `f(π − x) = f(x)` 在 `π` 也是整數，
  故積分是整數（`integral_isInt`）。
- 但 `0 < ∫₀^π f·sin`（被積函數非負且在 `π/2` 為正），且
  `∫₀^π f·sin ≤ π·(πa)ⁿ/n!`，`n` 夠大時 `< 1`，矛盾（`pi_irrational`）。
-/

import Minilib.Polar
import Minilib.TrigIneq
import Minilib.FTC
import Minilib.PolyCalculus
import Minilib.NumberTheory

set_option autoImplicit false

namespace Minilib

namespace PiIrrational

open LinearOrderedField Ring CommRing Field Real RealAnalysis Integral FTC Poly Trig
  NumberTheory Series

/-! ## 整數值 -/

/-- 實數是整數值：等於某個自然數或其負數。 -/
def IsInt (x : Real) : Prop := ∃ m : Nat, x = natCast m ∨ x = -natCast m

theorem isInt_natCast (m : Nat) : IsInt (natCast m) := ⟨m, Or.inl rfl⟩

theorem isInt_zero : IsInt 0 := ⟨0, Or.inl rfl⟩

theorem isInt_neg {x : Real} (h : IsInt x) : IsInt (-x) := by
  obtain ⟨m, rfl | rfl⟩ := h
  · exact ⟨m, Or.inr rfl⟩
  · exact ⟨m, Or.inl (by rw [neg_neg])⟩

/-- `natCast (m − n) = natCast m − natCast n`（`n ≤ m`）。 -/
theorem natCast_sub {m n : Nat} (h : n ≤ m) : natCast (m - n) = natCast m - natCast n := by
  have e : natCast (m - n) + natCast n = natCast m := by
    rw [← natCast_add, Nat.sub_add_cancel h]
  grind

theorem isInt_add {x y : Real} (hx : IsInt x) (hy : IsInt y) : IsInt (x + y) := by
  obtain ⟨m, rfl | rfl⟩ := hx <;> obtain ⟨n, rfl | rfl⟩ := hy
  · exact ⟨m + n, Or.inl (natCast_add m n).symm⟩
  · rcases Nat.le_total n m with h | h
    · exact ⟨m - n, Or.inl (by rw [natCast_sub h]; grind)⟩
    · exact ⟨n - m, Or.inr (by rw [natCast_sub h]; grind)⟩
  · rcases Nat.le_total m n with h | h
    · exact ⟨n - m, Or.inl (by rw [natCast_sub h]; grind)⟩
    · exact ⟨m - n, Or.inr (by rw [natCast_sub h]; grind)⟩
  · exact ⟨m + n, Or.inr (by rw [natCast_add]; grind)⟩

theorem isInt_mul {x y : Real} (hx : IsInt x) (hy : IsInt y) : IsInt (x * y) := by
  obtain ⟨m, rfl | rfl⟩ := hx <;> obtain ⟨n, rfl | rfl⟩ := hy
  · exact ⟨m * n, Or.inl (natCast_mul m n).symm⟩
  · exact ⟨m * n, Or.inr (by rw [natCast_mul]; grind)⟩
  · exact ⟨m * n, Or.inr (by rw [natCast_mul]; grind)⟩
  · exact ⟨m * n, Or.inl (by rw [natCast_mul]; grind)⟩

/-- 整數值落在 `(0, 1)` 之外：`0 < x < 1` 且整數值 ⇒ 矛盾。 -/
theorem isInt_not_mem {x : Real} (h : IsInt x) (h0 : 0 < x) (h1 : x < 1) : False := by
  obtain ⟨m, rfl | rfl⟩ := h
  · cases m with
    | zero => exact absurd h0 (by simp [natCast]; grind)
    | succ m =>
      have := natCast_le_natCast (show 1 ≤ m + 1 by omega)
      rw [natCast_one] at this; grind
  · have := natCast_nonneg m; grind

/-! ## 多項式係數與形式導數 -/

/-- 第 `k` 個係數（超出長度為 `0`）。 -/
noncomputable def coeff (p : Poly Real) (k : Nat) : Real := p.getD k 0

theorem coeff_nil (k : Nat) : coeff ([] : Poly Real) k = 0 := by
  cases k <;> rfl

theorem coeff_cons_zero (a : Real) (p : Poly Real) : coeff (a :: p) 0 = a := rfl

theorem coeff_cons_succ (a : Real) (p : Poly Real) (k : Nat) :
    coeff (a :: p) (k + 1) = coeff p k := rfl

theorem coeff_add (p q : Poly Real) (k : Nat) :
    coeff (Poly.add p q) k = coeff p k + coeff q k := by
  induction p generalizing q k with
  | nil => show coeff q k = 0 + coeff q k; rw [zero_add]
  | cons a p ih =>
    cases q with
    | nil => show coeff (a :: p) k = coeff (a :: p) k + 0; rw [add_zero]
    | cons b q =>
      cases k with
      | zero => rfl
      | succ k => exact ih q k

theorem coeff_smul (c : Real) (p : Poly Real) (k : Nat) :
    coeff (Poly.smul c p) k = c * coeff p k := by
  induction p generalizing k with
  | nil => show (0 : Real) = c * 0; rw [mul_zero]
  | cons a p ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

/-- 形式導數的係數：`[xʲ]p′ = (j+1)·[xʲ⁺¹]p`。 -/
theorem coeff_derivPoly (p : Poly Real) (j : Nat) :
    coeff (derivPoly p) j = (natCast j + 1) * coeff p (j + 1) := by
  induction p generalizing j with
  | nil => show (0 : Real) = (natCast j + 1) * 0; rw [mul_zero]
  | cons a p ih =>
    show coeff (Poly.add p ((0 : Real) :: derivPoly p)) j = _
    rw [coeff_add]
    cases j with
    | zero => show coeff p 0 + 0 = (0 + 1) * coeff p 0; grind
    | succ j =>
      show coeff p (j + 1) + coeff (derivPoly p) j
        = (natCast (j + 1) + 1) * coeff p (j + 1)
      rw [ih j, show natCast (j + 1) = natCast j + 1 from rfl]; grind

/-- 迭代形式導數 `p⁽ᵏ⁾`。 -/
noncomputable def dpow : Nat → Poly Real → Poly Real
  | 0, p => p
  | k + 1, p => dpow k (derivPoly p)

theorem eval_zero_eq_coeff_zero (p : Poly Real) : eval p 0 = coeff p 0 := by
  cases p with
  | nil => rfl
  | cons a p => show a + 0 * eval p 0 = a; grind

/-- **`p⁽ᵏ⁾(0) = k!·[xᵏ]p`**。 -/
theorem eval_dpow_zero (k : Nat) (p : Poly Real) :
    eval (dpow k p) 0 = natCast (fact k) * coeff p k := by
  induction k generalizing p with
  | zero =>
    show eval p 0 = natCast (fact 0) * coeff p 0
    rw [eval_zero_eq_coeff_zero, show natCast (fact 0) = (1 : Real) from natCast_one, one_mul]
  | succ k ih =>
    show eval (dpow k (derivPoly p)) 0 = _
    rw [ih, coeff_derivPoly]
    have hf : fact (k + 1) = (k + 1) * fact k := rfl
    rw [hf, natCast_mul]
    show natCast (fact k) * ((natCast k + 1) * coeff p (k + 1))
      = natCast (k + 1) * natCast (fact k) * coeff p (k + 1)
    rw [show natCast (k + 1) = natCast k + 1 from rfl]; grind

/-- 多項式的冪（`ppow p n = pⁿ`）。 -/
noncomputable def ppow (p : Poly Real) : Nat → Poly Real
  | 0 => [1]
  | n + 1 => Poly.mul (ppow p n) p

theorem eval_ppow (p : Poly Real) (n : Nat) (x : Real) :
    eval (ppow p n) x = npow (eval p x) n := by
  induction n with
  | zero => show eval ([1] : Poly Real) x = 1; simp [eval_cons, eval_nil]
  | succ n ih =>
    show eval (Poly.mul (ppow p n) p) x = npow (eval p x) n * eval p x
    rw [eval_mul, ih]

/-- 係數皆為整數值的多項式。 -/
def IntCoeff (p : Poly Real) : Prop := ∀ k, IsInt (coeff p k)

theorem intCoeff_add {p q : Poly Real} (hp : IntCoeff p) (hq : IntCoeff q) :
    IntCoeff (Poly.add p q) := fun k => by
  rw [coeff_add]; exact isInt_add (hp k) (hq k)

theorem intCoeff_smul_int {c : Real} (hc : IsInt c) {p : Poly Real} (hp : IntCoeff p) :
    IntCoeff (Poly.smul c p) := fun k => by
  rw [coeff_smul]; exact isInt_mul hc (hp k)

theorem intCoeff_cons {a : Real} (ha : IsInt a) {p : Poly Real} (hp : IntCoeff p) :
    IntCoeff (a :: p) := by
  intro k; cases k with
  | zero => exact ha
  | succ k => exact hp k

theorem intCoeff_mul {p q : Poly Real} (hp : IntCoeff p) (hq : IntCoeff q) :
    IntCoeff (Poly.mul p q) := by
  induction p with
  | nil => intro k; exact isInt_zero
  | cons a p ih =>
    have hp' : IntCoeff p := fun k => hp (k + 1)
    have ha : IsInt a := hp 0
    show IntCoeff (Poly.add (Poly.smul a q) ((0 : Real) :: Poly.mul p q))
    exact intCoeff_add (intCoeff_smul_int ha hq)
      (intCoeff_cons isInt_zero (ih hp'))

theorem intCoeff_ppow {p : Poly Real} (hp : IntCoeff p) (n : Nat) :
    IntCoeff (ppow p n) := by
  induction n with
  | zero =>
    intro k; cases k with
    | zero => exact ⟨1, Or.inl natCast_one.symm⟩
    | succ k => exact isInt_zero
  | succ n ih => exact intCoeff_mul ih hp

/-! ## 迭代導數的線性與交錯和 -/

theorem deriv_unique' {f : Real → Real} {a d d' : Real}
    (h : HasDerivAt f a d) (h' : HasDerivAt f a d') : d = d' :=
  lim_unique h h'

/-- 函數相等的多項式，形式導數的函數也相等。 -/
theorem eval_derivPoly_eq_of_eval_eq {p q : Poly Real}
    (h : ∀ x, eval p x = eval q x) (x : Real) :
    eval (derivPoly p) x = eval (derivPoly q) x := by
  have hq := deriv_eval q x
  rw [← funext h] at hq
  exact deriv_unique' (deriv_eval p x) hq

theorem eval_dpow_eq_of_eval_eq {p q : Poly Real}
    (h : ∀ x, eval p x = eval q x) :
    ∀ k x, eval (dpow k p) x = eval (dpow k q) x
  | 0, x => h x
  | k + 1, x =>
    eval_dpow_eq_of_eval_eq (fun y => eval_derivPoly_eq_of_eval_eq h y) k x

theorem eval_derivPoly_add (p q : Poly Real) (x : Real) :
    eval (derivPoly (Poly.add p q)) x
      = eval (derivPoly p) x + eval (derivPoly q) x := by
  have h := deriv_add (deriv_eval p x) (deriv_eval q x)
  have hfun : (fun t => eval p t + eval q t) = fun t => eval (Poly.add p q) t :=
    funext fun t => (eval_add p q t).symm
  rw [hfun] at h
  exact deriv_unique' (deriv_eval (Poly.add p q) x) h

/-- **`dpow` 對多項式加法線性**（函數意義）。 -/
theorem eval_dpow_add (k : Nat) (p q : Poly Real) (x : Real) :
    eval (dpow k (Poly.add p q)) x = eval (dpow k p) x + eval (dpow k q) x := by
  induction k generalizing p q with
  | zero => exact eval_add p q x
  | succ k ih =>
    show eval (dpow k (derivPoly (Poly.add p q))) x = _
    rw [eval_dpow_eq_of_eval_eq
      (p := derivPoly (Poly.add p q))
      (q := Poly.add (derivPoly p) (derivPoly q))
      (fun y => by rw [eval_derivPoly_add, eval_add]) k x, ih]
    rfl

theorem eval_derivPoly_smul (c : Real) (p : Poly Real) (x : Real) :
    eval (derivPoly (Poly.smul c p)) x = c * eval (derivPoly p) x := by
  have h := deriv_const_mul c (deriv_eval p x)
  have hfun : (fun t => c * eval p t) = fun t => eval (Poly.smul c p) t :=
    funext fun t => (eval_smul c p t).symm
  rw [hfun] at h
  exact deriv_unique' (deriv_eval (Poly.smul c p) x) h

/-- **`dpow` 對純量乘線性**（函數意義）。 -/
theorem eval_dpow_smul (k : Nat) (c : Real) (p : Poly Real) (x : Real) :
    eval (dpow k (Poly.smul c p)) x = c * eval (dpow k p) x := by
  induction k generalizing p with
  | zero => exact eval_smul c p x
  | succ k ih =>
    show eval (dpow k (derivPoly (Poly.smul c p))) x = _
    rw [eval_dpow_eq_of_eval_eq
      (p := derivPoly (Poly.smul c p)) (q := Poly.smul c (derivPoly p))
      (fun y => by rw [eval_derivPoly_smul, eval_smul]) k x, ih]
    rfl

theorem dpow_succ_derivPoly (k : Nat) (p : Poly Real) :
    dpow k (derivPoly p) = derivPoly (dpow k p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => exact ih (derivPoly p)

/-- `dpow (a + b) = dpow a ∘ dpow b`。 -/
theorem dpow_add (a b : Nat) (p : Poly Real) :
    dpow (a + b) p = dpow a (dpow b p) := by
  induction a generalizing p with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show dpow (a + b) (derivPoly p) = dpow a (derivPoly (dpow b p))
    rw [ih, dpow_succ_derivPoly]

/-- 交錯和 `F = f − f″ + f⁽⁴⁾ − … + (−1)ᵐf⁽²ᵐ⁾`（遞迴：`Fₘ₊₁ = f − Fₘ″`）。 -/
noncomputable def altDeriv (f : Poly Real) : Nat → Poly Real
  | 0 => f
  | m + 1 => Poly.add f (Poly.smul (-1) (dpow 2 (altDeriv f m)))

/-- **`F + F″ = f + (−1)ᵐf⁽²ᵐ⁺²⁾`**；`f` 次數 `≤ 2m` 時右端第二項為零。 -/
theorem eval_altDeriv_add (f : Poly Real) (m : Nat) (x : Real) :
    eval (altDeriv f m) x + eval (dpow 2 (altDeriv f m)) x
      = eval f x + npow (-1) m * eval (dpow (2 * m + 2) f) x := by
  induction m generalizing x with
  | zero =>
    show eval f x + eval (dpow 2 f) x = eval f x + 1 * eval (dpow 2 f) x
    rw [one_mul]
  | succ m ih =>
    -- 對 `ih`（作為函數恆等式）取兩次導數
    have hdiff : eval (dpow 2 (altDeriv f m)) x + eval (dpow 4 (altDeriv f m)) x
        = eval (dpow 2 f) x + npow (-1) m * eval (dpow (2 * m + 4) f) x := by
      have heq := eval_dpow_eq_of_eval_eq
        (p := Poly.add (altDeriv f m) (dpow 2 (altDeriv f m)))
        (q := Poly.add f (Poly.smul (npow (-1) m) (dpow (2 * m + 2) f)))
        (fun y => by rw [eval_add, eval_add, eval_smul]; exact ih y) 2 x
      rw [eval_dpow_add, eval_dpow_add, eval_dpow_smul] at heq
      have e1 : dpow 2 (dpow 2 (altDeriv f m)) = dpow 4 (altDeriv f m) := by
        rw [← dpow_add]
      have e2 : dpow 2 (dpow (2 * m + 2) f) = dpow (2 * m + 4) f := by
        rw [← dpow_add]; congr 1; omega
      rw [e1, e2] at heq
      exact heq
    show eval (Poly.add f (Poly.smul (-1) (dpow 2 (altDeriv f m)))) x
        + eval (dpow 2 (Poly.add f (Poly.smul (-1) (dpow 2 (altDeriv f m))))) x = _
    rw [eval_add, eval_smul, eval_dpow_add, eval_dpow_smul]
    have e3 : dpow 2 (dpow 2 (altDeriv f m)) = dpow 4 (altDeriv f m) := by
      rw [← dpow_add]
    rw [e3]
    have hsign : npow (-1 : Real) (m + 1) = -npow (-1) m := by
      show npow (-1 : Real) m * -1 = -npow (-1) m; grind
    have e4 : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
    rw [hsign, e4]
    grind

/-- `f` 的各階導數在 `t` 整數值 ⇒ `F` 的各階導數在 `t` 整數值。 -/
theorem isInt_eval_dpow_altDeriv {f : Poly Real} {t : Real}
    (hf : ∀ k, IsInt (eval (dpow k f) t)) (m k : Nat) :
    IsInt (eval (dpow k (altDeriv f m)) t) := by
  induction m generalizing k with
  | zero => exact hf k
  | succ m ih =>
    show IsInt (eval (dpow k (Poly.add f (Poly.smul (-1) (dpow 2 (altDeriv f m))))) t)
    rw [eval_dpow_add, eval_dpow_smul, ← dpow_add]
    exact isInt_add (hf k)
      (isInt_mul ⟨1, Or.inr (by rw [natCast_one])⟩ (ih (k + 2)))

/-! ## 高階導數消失 -/

theorem coeff_eq_zero_of_length_le {p : Poly Real} {k : Nat} (h : p.length ≤ k) :
    coeff p k = 0 := by
  unfold coeff
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

theorem eval_eq_zero_of_coeff {p : Poly Real} (h : ∀ k, coeff p k = 0) (x : Real) :
    eval p x = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ha : a = 0 := h 0
    have hp : ∀ k, coeff p k = 0 := fun k => h (k + 1)
    show a + x * eval p x = 0
    rw [ha, ih hp]; grind

theorem coeff_dpow_eq_zero {p : Poly Real} :
    ∀ (k j : Nat), coeff p (j + k) = 0 → coeff (dpow k p) j = 0
  | 0, j, h => by
    show coeff p j = 0
    rwa [Nat.add_zero] at h
  | k + 1, j, h => by
    apply coeff_dpow_eq_zero k j
    rw [coeff_derivPoly, show j + k + 1 = j + (k + 1) by omega, h, mul_zero]

/-- 係數在 `N` 之後全為零 ⇒ `N` 階以上導數恆為零。 -/
theorem eval_dpow_eq_zero_of_coeff {p : Poly Real} {N k : Nat}
    (h : ∀ i, N ≤ i → coeff p i = 0) (hk : N ≤ k) (x : Real) :
    eval (dpow k p) x = 0 :=
  eval_eq_zero_of_coeff (fun j => coeff_dpow_eq_zero k j (h (j + k) (by omega))) x

theorem length_add_le (p q : Poly Real) :
    (Poly.add p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => exact Nat.le_max_right _ _
  | cons a p ih =>
    cases q with
    | nil => exact Nat.le_max_left _ _
    | cons b q =>
      show (Poly.add p q).length + 1 ≤ max (p.length + 1) (q.length + 1)
      have := ih q
      omega

theorem length_smul (c : Real) (p : Poly Real) :
    (Poly.smul c p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => show (Poly.smul c p).length + 1 = p.length + 1; rw [ih]

/-- `length (p·q) ≤ length p + length q − 1`（`q` 非空）。 -/
theorem length_mul_le {p q : Poly Real} (hq : q ≠ []) :
    (Poly.mul p q).length + 1 ≤ p.length + q.length := by
  induction p with
  | nil =>
    show 0 + 1 ≤ 0 + q.length
    cases q with
    | nil => exact absurd rfl hq
    | cons b q => show 0 + 1 ≤ 0 + (q.length + 1); omega
  | cons a p ih =>
    show (Poly.add (Poly.smul a q) ((0 : Real) :: Poly.mul p q)).length + 1
      ≤ (p.length + 1) + q.length
    have h1 := length_add_le (Poly.smul a q) ((0 : Real) :: Poly.mul p q)
    rw [length_smul] at h1
    have h2 : ((0 : Real) :: Poly.mul p q).length = (Poly.mul p q).length + 1 := rfl
    omega

theorem length_ppow_linear (a b : Real) (n : Nat) :
    (ppow [a, b] n).length ≤ n + 1 := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    show (Poly.mul (ppow [a, b] n) [a, b]).length ≤ n + 1 + 1
    have h := length_mul_le (p := ppow [a, b] n) (q := [a, b]) (by simp)
    have h2 : ([a, b] : Poly Real).length = 2 := rfl
    omega


/-! ## Niven 多項式 -/

/-- `f(x) = xⁿ(a − bx)ⁿ / n!`（係數串列形式：前 `n` 個係數為 `0`）。 -/
noncomputable def nivenPoly (a b n : Nat) : Poly Real :=
  Poly.smul (inv (natCast (fact n)))
    (List.replicate n 0 ++ ppow [natCast a, -natCast b] n)

theorem eval_replicate_append (n : Nat) (q : Poly Real) (x : Real) :
    eval (List.replicate n 0 ++ q) x = npow x n * eval q x := by
  induction n with
  | zero => show eval q x = 1 * eval q x; rw [one_mul]
  | succ n ih =>
    show (0 : Real) + x * eval (List.replicate n 0 ++ q) x
      = npow x n * x * eval q x
    rw [ih]; grind

/-- **`f(x) = (1/n!)·xⁿ(a − bx)ⁿ`**。 -/
theorem eval_nivenPoly (a b n : Nat) (x : Real) :
    eval (nivenPoly a b n) x
      = inv (natCast (fact n)) * (npow x n * npow (natCast a - natCast b * x) n) := by
  unfold nivenPoly
  rw [eval_smul, eval_replicate_append, eval_ppow]
  have hlin : eval ([natCast a, -natCast b] : Poly Real) x
      = natCast a - natCast b * x := by
    show natCast a + x * (-natCast b + x * 0) = natCast a - natCast b * x
    grind
  rw [hlin]

theorem coeff_replicate_append_lt {n k : Nat} (h : k < n) (q : Poly Real) :
    coeff (List.replicate n 0 ++ q) k = 0 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih (by omega)

theorem coeff_replicate_append_add (n j : Nat) (q : Poly Real) :
    coeff (List.replicate n 0 ++ q) (n + j) = coeff q j := by
  induction n with
  | zero => rw [Nat.zero_add]; show coeff q j = coeff q j; rfl
  | succ n ih =>
    rw [show n + 1 + j = (n + j) + 1 by omega]
    exact ih

theorem intCoeff_linear (a b : Nat) :
    IntCoeff ([natCast a, -natCast b] : Poly Real) := by
  intro k
  cases k with
  | zero => exact isInt_natCast a
  | succ k =>
    cases k with
    | zero => exact ⟨b, Or.inr rfl⟩
    | succ k => exact isInt_zero

theorem intCoeff_nivenBase (a b n : Nat) :
    IntCoeff (List.replicate n 0 ++ ppow [natCast a, -natCast b] n) := by
  intro k
  rcases Nat.lt_or_ge k n with h | h
  · rw [coeff_replicate_append_lt h]; exact isInt_zero
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [coeff_replicate_append_add]
    exact intCoeff_ppow (intCoeff_linear a b) n j

theorem fact_dvd_fact_of_le {n k : Nat} (h : n ≤ k) :
    ∃ c : Nat, fact k = fact n * c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact ⟨1, by rw [Nat.add_zero, Nat.mul_one]⟩
  | succ d ih =>
    obtain ⟨c, hc⟩ := ih (by omega)
    refine ⟨c * (n + d + 1), ?_⟩
    have e1 : fact (n + (d + 1)) = (n + d + 1) * fact (n + d) := by
      rw [show n + (d + 1) = (n + d) + 1 by omega]; rfl
    rw [e1, hc]; grind

/-- **`f` 的各階導數在 `0` 是整數值**。 -/
theorem isInt_eval_dpow_niven_zero (a b n k : Nat) :
    IsInt (eval (dpow k (nivenPoly a b n)) 0) := by
  rw [eval_dpow_zero]
  unfold nivenPoly
  rw [coeff_smul]
  rcases Nat.lt_or_ge k n with h | h
  · rw [coeff_replicate_append_lt h, mul_zero, mul_zero]; exact isInt_zero
  · obtain ⟨c, hc⟩ := fact_dvd_fact_of_le h
    have hfact : natCast (fact n) ≠ 0 :=
      Ne.symm (natCast_pos _ (fact_pos n)).right
    have hk := Field.mul_inv_cancel (natCast (fact n)) hfact
    have e : natCast (fact k)
        * (inv (natCast (fact n))
          * coeff (List.replicate n 0 ++ ppow [natCast a, -natCast b] n) k)
        = natCast c
          * coeff (List.replicate n 0 ++ ppow [natCast a, -natCast b] n) k := by
      rw [hc, natCast_mul]; grind
    rw [e]
    exact isInt_mul (isInt_natCast c) (intCoeff_nivenBase a b n k)

theorem length_nivenPoly (a b n : Nat) : (nivenPoly a b n).length ≤ 2 * n + 1 := by
  unfold nivenPoly
  rw [length_smul, List.length_append, List.length_replicate]
  have := length_ppow_linear (natCast a) (-natCast b) n
  omega

theorem npow_mul (u v : Real) (n : Nat) : npow (u * v) n = npow u n * npow v n := by
  induction n with
  | zero => show (1 : Real) = 1 * 1; rw [mul_one]
  | succ n ih =>
    show npow (u * v) n * (u * v) = (npow u n * u) * (npow v n * v)
    rw [ih]; grind

/-- 對稱性：`bπ = a` 時 `f(π − x) = f(x)`。 -/
theorem eval_nivenPoly_symm {a b n : Nat} (hpi : natCast b * pi = natCast a)
    (x : Real) :
    eval (nivenPoly a b n) (pi - x) = eval (nivenPoly a b n) x := by
  rw [eval_nivenPoly, eval_nivenPoly]
  have e1 : natCast a - natCast b * (pi - x) = natCast b * x := by grind
  have e2 : natCast a - natCast b * x = natCast b * (pi - x) := by grind
  rw [e1, e2, npow_mul, npow_mul]
  grind

/-- 反射公式：`f⁽ᵏ⁾(π − x) = (−1)ᵏf⁽ᵏ⁾(x)`。 -/
theorem eval_dpow_niven_reflect {a b n : Nat} (hpi : natCast b * pi = natCast a) :
    ∀ k x, eval (dpow k (nivenPoly a b n)) (pi - x)
      = npow (-1) k * eval (dpow k (nivenPoly a b n)) x
  | 0, x => by
    show eval (nivenPoly a b n) (pi - x) = 1 * eval (nivenPoly a b n) x
    rw [one_mul]; exact eval_nivenPoly_symm hpi x
  | k + 1, x => by
    show eval (dpow k (derivPoly (nivenPoly a b n))) (pi - x)
      = npow (-1) (k + 1) * eval (dpow k (derivPoly (nivenPoly a b n))) x
    rw [dpow_succ_derivPoly]
    have ih := eval_dpow_niven_reflect (n := n) hpi k
    -- 左邊函數的導數（鏈式法則）
    have hinner : HasDerivAt (fun t => pi - t) x (0 - 1) :=
      deriv_sub (deriv_const pi x) (deriv_id x)
    have h1 : HasDerivAt (fun t => eval (dpow k (nivenPoly a b n)) (pi - t)) x
        (-(eval (derivPoly (dpow k (nivenPoly a b n))) (pi - x))) := by
      have h := deriv_comp hinner (deriv_eval (dpow k (nivenPoly a b n)) (pi - x))
      refine deriv_eq_of h ?_; grind
    -- 右邊函數的導數（常數倍）
    have h2 : HasDerivAt (fun t => eval (dpow k (nivenPoly a b n)) (pi - t)) x
        (npow (-1) k * eval (derivPoly (dpow k (nivenPoly a b n))) x) := by
      have hfun : (fun t => eval (dpow k (nivenPoly a b n)) (pi - t))
          = fun t => npow (-1) k * eval (dpow k (nivenPoly a b n)) t :=
        funext ih
      rw [hfun]
      exact deriv_const_mul _ (deriv_eval _ x)
    have heq := deriv_unique' h1 h2
    show eval (derivPoly (dpow k (nivenPoly a b n))) (pi - x)
      = npow (-1) k * -1 * eval (derivPoly (dpow k (nivenPoly a b n))) x
    grind

theorem isInt_npow_neg_one (k : Nat) : IsInt (npow (-1 : Real) k) := by
  induction k with
  | zero => exact ⟨1, Or.inl natCast_one.symm⟩
  | succ k ih =>
    show IsInt (npow (-1 : Real) k * -1)
    exact isInt_mul ih ⟨1, Or.inr (by rw [natCast_one])⟩

/-- **`f` 的各階導數在 `π` 是整數值**（由反射公式與 `0` 處的整數值）。 -/
theorem isInt_eval_dpow_niven_pi {a b n : Nat} (hpi : natCast b * pi = natCast a)
    (k : Nat) :
    IsInt (eval (dpow k (nivenPoly a b n)) pi) := by
  have h := eval_dpow_niven_reflect (n := n) hpi k 0
  rw [show pi - 0 = pi by grind] at h
  rw [h]
  exact isInt_mul (isInt_npow_neg_one k) (isInt_eval_dpow_niven_zero a b n k)

/-! ## 積分是整數 -/

/-- **Niven 積分是整數值**：`∫₀^π f·sin = F(π) + F(0)`。 -/
theorem integral_niven_isInt {a b n : Nat} (hpi : natCast b * pi = natCast a) :
    IsInt (integral (fun x => eval (nivenPoly a b n) x * sin x) 0 pi) := by
  -- `F + F″ = f`（`f⁽²ⁿ⁺²⁾ = 0`）
  have hFF : ∀ t, eval (altDeriv (nivenPoly a b n) n) t + eval (dpow 2 (altDeriv (nivenPoly a b n) n)) t = eval (nivenPoly a b n) t := by
    intro t
    rw [eval_altDeriv_add]
    have hvan : eval (dpow (2 * n + 2) (nivenPoly a b n)) t = 0 := by
      apply eval_dpow_eq_zero_of_coeff (N := 2 * n + 1) _ (by omega)
      intro i hi
      apply coeff_eq_zero_of_length_le
      have := length_nivenPoly a b n
      omega
    rw [hvan]; grind
  -- 原函數 `H = F′·sin − F·cos`，`H′ = f·sin`
  have hderiv : ∀ t, HasDerivAt
      (fun x => eval (derivPoly (altDeriv (nivenPoly a b n) n)) x * sin x - eval (altDeriv (nivenPoly a b n) n) x * cos x) t
      (eval (nivenPoly a b n) t * sin t) := by
    intro t
    have h := deriv_sub
      (deriv_mul (deriv_eval (derivPoly (altDeriv (nivenPoly a b n) n)) t) (deriv_sin t))
      (deriv_mul (deriv_eval (altDeriv (nivenPoly a b n) n) t) (deriv_cos t))
    refine deriv_eq_of h ?_
    have e : derivPoly (derivPoly (altDeriv (nivenPoly a b n) n)) = dpow 2 (altDeriv (nivenPoly a b n) n) := rfl
    rw [e]
    have := hFF t
    grind
  have hcontH : ContinuousOn
      (fun x => eval (derivPoly (altDeriv (nivenPoly a b n) n)) x * sin x
        - eval (altDeriv (nivenPoly a b n) n) x * cos x) 0 pi :=
    fun t _ _ => continuousAt_of_deriv (hderiv t)
  have hcontf : ContinuousOn (fun x => eval (nivenPoly a b n) x * sin x) 0 pi :=
    fun t _ _ => continuousAt_mul (continuousAt_eval (nivenPoly a b n) t)
      (continuousAt_of_deriv (deriv_sin t))
  have hint := ftc2 (le_of_lt pi_pos) hcontH
    (fun t _ _ => hderiv t) hcontf
  rw [hint]
  have hend : (eval (derivPoly (altDeriv (nivenPoly a b n) n)) pi * sin pi
        - eval (altDeriv (nivenPoly a b n) n) pi * cos pi)
      - (eval (derivPoly (altDeriv (nivenPoly a b n) n)) 0 * sin 0
        - eval (altDeriv (nivenPoly a b n) n) 0 * cos 0)
      = eval (altDeriv (nivenPoly a b n) n) pi
        + eval (altDeriv (nivenPoly a b n) n) 0 := by
    rw [sin_pi, cos_pi, sin_zero, cos_zero]; grind
  rw [hend]
  exact isInt_add
    (isInt_eval_dpow_altDeriv (isInt_eval_dpow_niven_pi hpi) n 0)
    (isInt_eval_dpow_altDeriv (isInt_eval_dpow_niven_zero a b n) n 0)


/-! ## 積分的上下界 -/

theorem npow_le_npow' {u v : Real} (hu : 0 ≤ u) (huv : u ≤ v) (n : Nat) :
    npow u n ≤ npow v n := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih =>
    show npow u n * u ≤ npow v n * v
    exact le_trans _ _ _ (mul_le_mul_right ih hu)
      (mul_le_mul_left huv (npow v n) (npow_nonneg (le_trans _ _ _ hu huv) n))

theorem npow_pos' {u : Real} (hu : 0 < u) (n : Nat) : 0 < npow u n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos ih hu

/-- 被積函數在 `[0, π]` 非負。 -/
theorem niven_integrand_nonneg {a b n : Nat} (hpi : natCast b * pi = natCast a)
    {x : Real} (hx0 : 0 ≤ x) (hx1 : x ≤ pi) :
    0 ≤ eval (nivenPoly a b n) x * sin x := by
  rw [eval_nivenPoly]
  have hbx : 0 ≤ natCast a - natCast b * x := by
    have e : natCast a - natCast b * x = natCast b * (pi - x) := by grind
    rw [e]
    exact mul_nonneg (natCast_nonneg b) (sub_nonneg hx1)
  exact mul_nonneg
    (mul_nonneg (le_of_lt (inv_pos (natCast_pos _ (fact_pos n))))
      (mul_nonneg (npow_nonneg hx0 n) (npow_nonneg hbx n)))
    (sin_nonneg_of_le_pi hx0 hx1)

theorem continuousOn_niven_integrand (a b n : Nat) :
    ContinuousOn (fun x => eval (nivenPoly a b n) x * sin x) 0 pi :=
  fun t _ _ => continuousAt_mul (continuousAt_eval _ t)
    (continuousAt_of_deriv (deriv_sin t))

/-- **積分為正**：被積函數非負且在 `π/2` 為正。 -/
theorem integral_niven_pos {a b n : Nat} (hpi : natCast b * pi = natCast a)
    (hb : 0 < b) (_hn : 1 ≤ n) :
    0 < integral (fun x => eval (nivenPoly a b n) x * sin x) 0 pi := by
  have hcont := continuousOn_niven_integrand a b n
  have hhalf : halfPi ≤ pi := by unfold pi; have := halfPi_pos; grind
  -- `π/2` 處被積函數為正
  have hpos : 0 < eval (nivenPoly a b n) halfPi * sin halfPi := by
    rw [sin_halfPi, mul_one, eval_nivenPoly]
    have hbx : 0 < natCast a - natCast b * halfPi := by
      have e : natCast a - natCast b * halfPi = natCast b * halfPi := by
        unfold pi at hpi; grind
      rw [e]
      exact mul_pos (natCast_pos b hb) halfPi_pos
    exact mul_pos (inv_pos (natCast_pos _ (fact_pos n)))
      (mul_pos (npow_pos' halfPi_pos n) (npow_pos' hbx n))
  -- 連續性給出 `π/2` 右側一小段下界
  obtain ⟨δ, hδ, hd⟩ := hcont halfPi (le_of_lt halfPi_pos) hhalf
    (half (eval (nivenPoly a b n) halfPi * sin halfPi)) (half_pos hpos)
  obtain ⟨r, hr⟩ : ∃ r, r = half (min δ halfPi) := ⟨_, rfl⟩
  have hrpos : 0 < r := by
    rw [hr]; exact half_pos (lt_min hδ halfPi_pos)
  have hrδ : r < δ := by
    rw [hr]
    exact lt_of_le_of_lt (by
      have := min_le_left δ halfPi
      have h2 : half (min δ halfPi) + half (min δ halfPi) = min δ halfPi :=
        half_add _
      have h3 : half δ + half δ = δ := half_add δ
      grind) (half_lt_self hδ)
  have hrpi : halfPi + r ≤ pi := by
    have h1 : r ≤ halfPi := by
      rw [hr]
      have := min_le_right δ halfPi
      have h2 : half (min δ halfPi) + half (min δ halfPi) = min δ halfPi :=
        half_add _
      have := halfPi_pos
      grind
    unfold pi; grind
  -- 三段積分：中段有正下界，兩側非負
  have hrestrict : ∀ u v, 0 ≤ u → v ≤ pi →
      ContinuousOn (fun x => eval (nivenPoly a b n) x * sin x) u v :=
    fun u v hu hv t h1 h2 => hcont t (le_trans _ _ _ hu h1) (le_trans _ _ _ h2 hv)
  have hnonneg_int : ∀ u v, 0 ≤ u → u ≤ v → v ≤ pi →
      0 ≤ integral (fun x => eval (nivenPoly a b n) x * sin x) u v := by
    intro u v hu huv hv
    have h := integral_mono huv
      (fun t _ _ => continuousAt_const 0 t) (hrestrict u v hu hv)
      (fun t h1 h2 => niven_integrand_nonneg hpi
        (le_trans _ _ _ hu h1) (le_trans _ _ _ h2 hv))
    rwa [integral_const, zero_mul] at h
  have hmid : half (eval (nivenPoly a b n) halfPi * sin halfPi) * r
      ≤ integral (fun x => eval (nivenPoly a b n) x * sin x) halfPi (halfPi + r) := by
    have h := integral_mono (show halfPi ≤ halfPi + r by grind)
      (fun t _ _ => continuousAt_const
        (half (eval (nivenPoly a b n) halfPi * sin halfPi)) t)
      (hrestrict halfPi (halfPi + r) (le_of_lt halfPi_pos) hrpi)
      (fun t ht0 ht1 => ?_)
    · rwa [integral_const, show halfPi + r - halfPi = r by grind] at h
    · by_cases ht : t = halfPi
      · rw [ht]
        have := half_add (eval (nivenPoly a b n) halfPi * sin halfPi)
        grind
      · have hdist : DistSpace.dist t halfPi < δ := by
          show abs (t - halfPi) < δ
          rw [abs_of_nonneg (sub_nonneg ht0)]
          grind
        have habs := hd t ht hdist
        have h2 : half (eval (nivenPoly a b n) halfPi * sin halfPi)
            + half (eval (nivenPoly a b n) halfPi * sin halfPi)
            = eval (nivenPoly a b n) halfPi * sin halfPi := half_add _
        grind [abs]
  have hsplit1 := integral_add_interval (le_of_lt halfPi_pos) hhalf hcont
  have hsplit2 := integral_add_interval (show halfPi ≤ halfPi + r by grind) hrpi
    (hrestrict halfPi pi (le_of_lt halfPi_pos) (le_refl pi))
  have hleft := hnonneg_int 0 halfPi (le_refl 0) (le_of_lt halfPi_pos) hhalf
  have hright := hnonneg_int (halfPi + r) pi (by have := halfPi_pos; grind) hrpi
    (le_refl pi)
  have hmidpos : 0 < half (eval (nivenPoly a b n) halfPi * sin halfPi) * r :=
    mul_pos (half_pos hpos) hrpos
  grind

theorem inv_mul' {u v : Real} (hu : u ≠ 0) (hv : v ≠ 0) :
    inv (u * v) = inv u * inv v := by
  have h1 := Field.mul_inv_cancel (u * v)
    (fun h => hu (by
      cases mul_eq_zero u v h with
      | inl h0 => exact h0
      | inr h0 => exact absurd h0 hv))
  have h2 := Field.mul_inv_cancel u hu
  have h3 := Field.mul_inv_cancel v hv
  have he : (u * v) * inv (u * v) = (u * v) * (inv u * inv v) := by grind
  exact Field.mul_left_cancel _ (fun h => hu (by
    cases mul_eq_zero u v h with
    | inl h0 => exact h0
    | inr h0 => exact absurd h0 hv)) _ _ he

theorem expTerm_eq (y : Real) (n : Nat) :
    expTerm y n = npow y n * inv (natCast (fact n)) := by
  induction n with
  | zero =>
    show (1 : Real) = 1 * inv (natCast (fact 0))
    rw [show natCast (fact 0) = (1 : Real) from natCast_one, inv_one, mul_one]
  | succ n ih =>
    show expTerm y n * y * inv (natCast n + 1)
      = npow y n * y * inv (natCast (fact (n + 1)))
    rw [ih]
    have hf : fact (n + 1) = (n + 1) * fact n := rfl
    have h1 : natCast (fact n) ≠ 0 := Ne.symm (natCast_pos _ (fact_pos n)).right
    have h2 : (natCast n + 1 : Real) ≠ 0 := Ne.symm (Series.natCast_succ_pos n).right
    have hk1 := Field.mul_inv_cancel (natCast (fact n)) h1
    have hk2 := Field.mul_inv_cancel (natCast n + 1) h2
    rw [hf, natCast_mul, show natCast (n + 1) = natCast n + 1 from rfl,
      inv_mul' h2 h1]
    grind

/-- **積分上界**：`∫₀^π f·sin ≤ π·(πa)ⁿ/n!`。 -/
theorem integral_niven_le {a b n : Nat} (hpi : natCast b * pi = natCast a) :
    integral (fun x => eval (nivenPoly a b n) x * sin x) 0 pi
      ≤ pi * expTerm (pi * natCast a) n := by
  have hbound : ∀ x, 0 ≤ x → x ≤ pi →
      eval (nivenPoly a b n) x * sin x
        ≤ inv (natCast (fact n)) * (npow pi n * npow (natCast a) n) := by
    intro x hx0 hx1
    have hbx0 : 0 ≤ natCast a - natCast b * x := by
      have e : natCast a - natCast b * x = natCast b * (pi - x) := by grind
      rw [e]
      exact mul_nonneg (natCast_nonneg b) (sub_nonneg hx1)
    have hbx1 : natCast a - natCast b * x ≤ natCast a := by
      have : 0 ≤ natCast b * x := mul_nonneg (natCast_nonneg b) hx0
      grind
    have hf0 : 0 ≤ eval (nivenPoly a b n) x := by
      rw [eval_nivenPoly]
      exact mul_nonneg (le_of_lt (inv_pos (natCast_pos _ (fact_pos n))))
        (mul_nonneg (npow_nonneg hx0 n) (npow_nonneg hbx0 n))
    have hsin : sin x ≤ 1 :=
      le_trans _ _ _ (le_abs_self (sin x)) (abs_sin_le_one x)
    have h1 : eval (nivenPoly a b n) x * sin x ≤ eval (nivenPoly a b n) x := by
      have := mul_le_mul_left hsin (eval (nivenPoly a b n) x) hf0
      rwa [mul_one] at this
    refine le_trans _ _ _ h1 ?_
    rw [eval_nivenPoly]
    apply mul_le_mul_left _ _ (le_of_lt (inv_pos (natCast_pos _ (fact_pos n))))
    exact le_trans _ _ _
      (mul_le_mul_right (npow_le_npow' hx0 hx1 n) (npow_nonneg hbx0 n))
      (mul_le_mul_left (npow_le_npow' hbx0 hbx1 n) (npow pi n)
        (npow_nonneg (le_of_lt pi_pos) n))
  have h := integral_mono (le_of_lt pi_pos)
    (continuousOn_niven_integrand a b n)
    (fun t _ _ => continuousAt_const _ t) hbound
  rw [integral_const] at h
  rw [expTerm_eq, npow_mul]
  grind

theorem one_le_npow_two (m : Nat) : (1 : Real) ≤ npow 2 m := by
  induction m with
  | zero => exact le_refl 1
  | succ m ih =>
    show (1 : Real) ≤ npow 2 m * 2
    have := npow_nonneg (show (0 : Real) ≤ 2 by grind) m
    grind

theorem natCast_le_npow_two (m : Nat) : natCast m ≤ npow 2 m := by
  induction m with
  | zero => show (0 : Real) ≤ 1; exact zero_le_one
  | succ m ih =>
    show natCast (m + 1) ≤ npow 2 m * 2
    rw [show natCast (m + 1) = natCast m + 1 from rfl]
    have := one_le_npow_two m
    grind

/-- `n` 夠大時 `π·(πa)ⁿ/n! < 1`（且 `n ≥ 1`）。 -/
theorem exists_pi_mul_expTerm_lt_one (a : Nat) :
    ∃ n, 1 ≤ n ∧ pi * expTerm (pi * natCast a) n < 1 := by
  obtain ⟨N, hN⟩ := expTerm_ratio (y := pi * natCast a)
    (mul_nonneg (le_of_lt pi_pos) (natCast_nonneg a))
  -- 從 `N` 起每步至少減半
  have hhalf : ∀ k, expTerm (pi * natCast a) (N + k)
      ≤ expTerm (pi * natCast a) N * inv (npow 2 k) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.add_zero, show npow (2 : Real) 0 = 1 from rfl, inv_one, mul_one]
      exact le_refl _
    | succ k ih =>
      have hratio := hN (N + k) (Nat.le_add_right N k)
      have hstep : expTerm (pi * natCast a) (N + k + 1)
          ≤ expTerm (pi * natCast a) (N + k) * inv 2 := by
        have h2 : (0 : Real) < 2 := by grind
        have hk := Field.mul_inv_cancel (2 : Real) (Ne.symm h2.right)
        have := mul_le_mul_right hratio (le_of_lt (inv_pos h2))
        grind
      rw [show N + (k + 1) = N + k + 1 by omega]
      refine le_trans _ _ _ hstep ?_
      have hpow : (0 : Real) < npow 2 k := npow_pos' (by grind) k
      have hk1 := Field.mul_inv_cancel (npow 2 k) (Ne.symm hpow.right)
      have hk2 := Field.mul_inv_cancel (2 : Real) (by grind)
      have := mul_le_mul_right ih (le_of_lt (inv_pos (show (0 : Real) < 2 by grind)))
      show expTerm (pi * natCast a) (N + k) * inv 2
        ≤ expTerm (pi * natCast a) N * inv (npow 2 k * 2)
      rw [inv_mul' (Ne.symm hpow.right) (by grind)]
      grind
  obtain ⟨m, hm⟩ := archimedean (pi * expTerm (pi * natCast a) N)
  refine ⟨N + (m + 1), by omega, ?_⟩
  have hpow : (0 : Real) < npow 2 (m + 1) := npow_pos' (by grind) (m + 1)
  have hk := Field.mul_inv_cancel (npow 2 (m + 1)) (Ne.symm hpow.right)
  have hle := hhalf (m + 1)
  have hpi0 : 0 ≤ pi := le_of_lt pi_pos
  have h1 : pi * expTerm (pi * natCast a) (N + (m + 1))
      ≤ pi * (expTerm (pi * natCast a) N * inv (npow 2 (m + 1))) :=
    mul_le_mul_left hle pi hpi0
  refine lt_of_le_of_lt h1 ?_
  have h2 : pi * expTerm (pi * natCast a) N < npow 2 (m + 1) := by
    refine lt_of_lt_of_le hm ?_
    have h3 := natCast_le_npow_two m
    have h4 := one_le_npow_two m
    show natCast m ≤ npow 2 m * 2
    grind
  have h3 := mul_lt_mul_right h2 (inv_pos hpow)
  grind

/-! ## 主定理 -/

/-- **`π` 是無理數**：對任何自然數 `p` 與 `q ≥ 1`，`q·π ≠ p`。 -/
theorem pi_irrational (p q : Nat) (hq : 0 < q) : natCast q * pi ≠ natCast p := by
  intro hpi
  obtain ⟨n, hn, hsmall⟩ := exists_pi_mul_expTerm_lt_one p
  have hint := integral_niven_isInt (a := p) (b := q) (n := n) hpi
  have hpos := integral_niven_pos hpi hq hn
  have hle := integral_niven_le (a := p) (b := q) (n := n) hpi
  exact isInt_not_mem hint hpos (lt_of_le_of_lt hle hsmall)


end PiIrrational

#print axioms PiIrrational.pi_irrational

end Minilib
