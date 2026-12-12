/-
# Minilib.FourSquares

**Lagrange 四平方和定理**：每個自然數都是四個平方數的和。**不新增公理**
（依賴 `Logic` 的排中律 `em` 與 Lean core 的三個公理，見檔尾 `#print axioms`），
建立在 `TwoSquares`（`NumberTheory` 與 `Finite` 的鴿籠原理）之上。

證明是經典的下降法：

- **Euler 四平方恆等式**（`euler_four_sq`）：兩個四平方和的乘積仍是四平方和，
  所以只要證質數的情形。
- **質數的倍數**（`exists_multiple_prime`）：`p` 是奇質數時，
  `x²`（`0 ≤ x ≤ (p−1)/2`）給出 `(p+1)/2` 個不同餘數，`−1 − y²` 也給出
  `(p+1)/2` 個；兩組共 `p+1` 個數放進 `p` 個餘數必碰撞，
  得 `x² + y² + 1 = m·p`，其中 `0 < m < p`。
- **下降**（`prime_of_multiple`）：`m·p` 是四平方和、`1 < m < p` 時，
  取每個分量模 `m` 的最小殘差 `yᵢ`（`|yᵢ| ≤ m/2`），`Σyᵢ² = r·m`、`r ≤ m`；
  Euler 恆等式把兩組相乘，每個新分量都被 `m` 整除，除以 `m²` 得
  `r·p` 是四平方和。`r = 0` 與 `m ∣ p` 矛盾；`r = m` 迫使 `m ∣ 4`，
  即 `m = 2` 或 `4`，此時直接造出 `p` 的表示；其餘 `0 < r < m` 對 `m` 強歸納。
- **一般自然數**（`four_squares`）：對 `n` 強歸納，拆出一個質因數，
  用 Euler 恆等式把質數與商的表示相乘。
-/

import Minilib.TwoSquares

set_option autoImplicit false

namespace Minilib

namespace NumberTheory

/-- `n` 是四個自然數平方的和。 -/
def IsSumFourSquares (n : Nat) : Prop :=
  ∃ a b c d : Nat, a * a + b * b + c * c + d * d = n

/-- `n` 是四個整數平方的和（下降法的內部形式）。 -/
def IsSumFourSquaresInt (n : Int) : Prop :=
  ∃ a b c d : Int, a * a + b * b + c * c + d * d = n

/-- 整數平方非負。 -/
theorem sq_nonneg_int (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h2 := Int.mul_nonneg (show (0 : Int) ≤ -a by omega) (show (0 : Int) ≤ -a by omega)
    grind

/-- 整除對加法封閉（整數）。 -/
theorem dvd_add_int {m a b : Int} (h1 : m ∣ a) (h2 : m ∣ b) : m ∣ a + b := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  exact ⟨k + l, by grind⟩

/-- 整除對減法封閉（整數）。 -/
theorem dvd_sub_int {m a b : Int} (h1 : m ∣ a) (h2 : m ∣ b) : m ∣ a - b := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  exact ⟨k - l, by grind⟩

/-- `m ∣ a` ⇒ `m ∣ b * a`（整數）。 -/
theorem dvd_mul_left_int {m a : Int} (h : m ∣ a) (b : Int) : m ∣ b * a := by
  obtain ⟨k, hk⟩ := h
  exact ⟨b * k, by grind⟩

/-- **Euler 四平方恆等式**：兩個四平方和的乘積是四平方和。 -/
theorem euler_four_sq (x1 x2 x3 x4 y1 y2 y3 y4 : Int) :
    (x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4) * (x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4)
      + (x1 * y2 - x2 * y1 + x3 * y4 - x4 * y3) * (x1 * y2 - x2 * y1 + x3 * y4 - x4 * y3)
      + (x1 * y3 - x3 * y1 + x4 * y2 - x2 * y4) * (x1 * y3 - x3 * y1 + x4 * y2 - x2 * y4)
      + (x1 * y4 - x4 * y1 + x2 * y3 - x3 * y2) * (x1 * y4 - x4 * y1 + x2 * y3 - x3 * y2)
    = (x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4) * (y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4) := by
  grind

/-- 四平方和對乘法封閉（整數版）。 -/
theorem IsSumFourSquaresInt.mul {m n : Int} (hm : IsSumFourSquaresInt m)
    (hn : IsSumFourSquaresInt n) : IsSumFourSquaresInt (m * n) := by
  obtain ⟨x1, x2, x3, x4, hx⟩ := hm
  obtain ⟨y1, y2, y3, y4, hy⟩ := hn
  exact ⟨x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4, x1 * y2 - x2 * y1 + x3 * y4 - x4 * y3,
    x1 * y3 - x3 * y1 + x4 * y2 - x2 * y4, x1 * y4 - x4 * y1 + x2 * y3 - x3 * y2,
    by rw [euler_four_sq, hx, hy]⟩

/-- 整數版轉自然數版（取絕對值）。 -/
theorem IsSumFourSquaresInt.toNat {n : Nat} (h : IsSumFourSquaresInt (n : Int)) :
    IsSumFourSquares n := by
  obtain ⟨a, b, c, d, habcd⟩ := h
  refine ⟨a.natAbs, b.natAbs, c.natAbs, d.natAbs, ?_⟩
  have e : ((a.natAbs * a.natAbs + b.natAbs * b.natAbs + c.natAbs * c.natAbs
      + d.natAbs * d.natAbs : Nat) : Int) = (n : Int) := by
    push_cast
    rw [Int.natAbs_mul_self' a, Int.natAbs_mul_self' b, Int.natAbs_mul_self' c,
      Int.natAbs_mul_self' d]
    exact habcd
  exact Int.ofNat.inj e

/-- 最小殘差：模 `m` 的每個整數都有代表元 `y` 使 `|2y| ≤ m`。 -/
theorem exists_residue {m : Nat} (hm : 0 < m) (x : Int) :
    ∃ y : Int, -(m : Int) ≤ 2 * y ∧ 2 * y ≤ (m : Int) ∧ (m : Int) ∣ x - y := by
  have hr0 : 0 ≤ x % (m : Int) := Int.emod_nonneg x (by omega)
  have hr1 : x % (m : Int) < (m : Int) := Int.emod_lt_of_pos x (by omega)
  have hdecomp : x % (m : Int) + (m : Int) * (x / (m : Int)) = x :=
    Int.emod_add_mul_ediv x (m : Int)
  by_cases h : 2 * (x % (m : Int)) ≤ (m : Int)
  · exact ⟨x % (m : Int), by omega, h, ⟨x / (m : Int), by grind⟩⟩
  · refine ⟨x % (m : Int) - (m : Int), by omega, by omega, ⟨x / (m : Int) + 1, ?_⟩⟩
    grind

/-- `|2y| ≤ m` ⇒ `4y² ≤ m²`。 -/
theorem four_mul_sq_le {m : Nat} {y : Int} (h1 : -(m : Int) ≤ 2 * y)
    (h2 : 2 * y ≤ (m : Int)) : 4 * (y * y) ≤ (m : Int) * m := by
  have h := Int.mul_nonneg (show (0 : Int) ≤ (m : Int) - 2 * y by omega)
    (show (0 : Int) ≤ (m : Int) + 2 * y by omega)
  grind

/-! ## 質數的倍數：鴿籠原理 -/

/-- `0 ≤ x, y`、`x + y < p`、`x² ≡ y² (mod p)`（`p` 質數）⇒ `x = y`：
`p ∣ (y − x)(y + x)`，兩個因數都小於 `p`。 -/
theorem eq_of_sq_mod_eq {p x y : Nat} (hp : Prime p) (hxy : x + y < p)
    (h : (x * x) % p = (y * y) % p) : x = y := by
  rcases Nat.lt_trichotomy x y with hlt | heq | hgt
  · exfalso
    have hdvd : p ∣ (y - x) * (y + x) := by
      have h1 : (p : Int) ∣ (y * y : Nat) - (x * x : Nat) := dvd_sub_of_mod_eq h.symm
      have h2 : ((y * y : Nat) : Int) - ((x * x : Nat) : Int) = ((y - x) * (y + x) : Nat) := by
        obtain ⟨k, rfl⟩ := Nat.le.dest (Nat.le_of_lt hlt)
        push_cast
        grind
      rw [h2] at h1
      exact Int.natCast_dvd_natCast.mp h1
    rcases euclid_lemma hp hdvd with hd | hd
    · have := Nat.le_of_dvd (by omega) hd; omega
    · have := Nat.le_of_dvd (by omega) hd; omega
  · exact heq
  · exfalso
    have hdvd : p ∣ (x - y) * (x + y) := by
      have h1 : (p : Int) ∣ (x * x : Nat) - (y * y : Nat) := dvd_sub_of_mod_eq h
      have h2 : ((x * x : Nat) : Int) - ((y * y : Nat) : Int) = ((x - y) * (x + y) : Nat) := by
        obtain ⟨k, rfl⟩ := Nat.le.dest (Nat.le_of_lt hgt)
        push_cast
        grind
      rw [h2] at h1
      exact Int.natCast_dvd_natCast.mp h1
    rcases euclid_lemma hp hdvd with hd | hd
    · have := Nat.le_of_dvd (by omega) hd; omega
    · have := Nat.le_of_dvd (by omega) hd; omega

/-- 碰撞的交叉情形：`x² ≡ −1 − y² (mod p)`、`x, y ≤ (p−1)/2` ⇒
某個 `0 < m < p` 使 `m·p` 是四平方和。 -/
theorem multiple_of_cross {p k x y : Nat} (hp3 : 3 ≤ p)
    (hph : 2 * k + 1 = p) (hx : x ≤ k) (hy : y ≤ k)
    (h : (x * x) % p = p - 1 - (y * y) % p) :
    ∃ m, 0 < m ∧ m < p ∧ IsSumFourSquaresInt ((m * p : Nat) : Int) := by
  have hB : (y * y) % p < p := Nat.mod_lt _ (by omega)
  have hA : (x * x) % p < p := Nat.mod_lt _ (by omega)
  -- `p ∣ x² + y² + 1`
  have hdvd : p ∣ x * x + y * y + 1 := by
    have h1 : (p : Int) ∣ (x * x : Nat) - ((x * x) % p : Nat) :=
      dvd_sub_of_mod_eq (by rw [Nat.mod_mod])
    have h2 : (p : Int) ∣ (y * y : Nat) - ((y * y) % p : Nat) :=
      dvd_sub_of_mod_eq (by rw [Nat.mod_mod])
    have h3 : (p : Int) ∣ ((x * x + y * y + 1 : Nat) : Int) := by
      have e : ((x * x + y * y + 1 : Nat) : Int)
          = ((x * x : Nat) - ((x * x) % p : Nat)) + ((y * y : Nat) - ((y * y) % p : Nat))
            + (p : Int) := by
        have hAB : ((x * x) % p : Int) + ((y * y) % p : Int) + 1 = (p : Int) := by
          have hABn : (x * x) % p + (y * y) % p + 1 = p := by omega
          exact_mod_cast hABn
        push_cast
        omega
      rw [e]
      exact dvd_add_int (dvd_add_int h1 h2) ⟨1, by grind⟩
    exact Int.natCast_dvd_natCast.mp h3
  obtain ⟨m, hm⟩ := hdvd
  have hSpos : 0 < x * x + y * y + 1 := by omega
  have hSlt : x * x + y * y + 1 < p * p := by
    have hxx : x * x ≤ k * k := Nat.mul_le_mul hx hx
    have hyy : y * y ≤ k * k := Nat.mul_le_mul hy hy
    have hhh : k * k ≤ k * (2 * k + 1) := Nat.mul_le_mul_left k (by omega)
    have h2 : 2 * (k * k) + 1 < p * p := by
      rw [← hph]
      grind
    omega
  have hmpos : 0 < m := by
    rcases m with _ | m
    · simp at hm
    · omega
  refine ⟨m, hmpos, ?_, (x : Int), (y : Int), 1, 0, ?_⟩
  · refine by_contra fun hge => ?_
    have hge' : p ≤ m := by omega
    have : p * p ≤ p * m := Nat.mul_le_mul_left p hge'
    omega
  · have e : ((m * p : Nat) : Int) = (x : Int) * x + (y : Int) * y + 1 := by
      have hm' : m * p = x * x + y * y + 1 := by rw [Nat.mul_comm]; exact hm.symm
      rw [hm']; push_cast; grind
    rw [e]; grind

/-- **質數有小倍數是四平方和**：`p` 質數 ⇒ 存在 `0 < m < p` 使 `m·p`
是四平方和。奇質數用鴿籠原理：`x²` 與 `−1 − y²`（`x, y ≤ (p−1)/2`）
共 `p + 1` 個值放進 `p` 個餘數必碰撞，同側碰撞被平方餘數相異排除。 -/
theorem exists_multiple_prime {p : Nat} (hp : Prime p) :
    ∃ m, 0 < m ∧ m < p ∧ IsSumFourSquaresInt ((m * p : Nat) : Int) := by
  rcases Nat.lt_or_ge p 3 with hp3 | hp3
  · -- `p = 2`：`1·2 = 1² + 1²`
    have hp2 : p = 2 := by have := hp.left; omega
    subst hp2
    exact ⟨1, by decide, by decide, 1, 1, 0, 0, by decide⟩
  · -- `p` 是奇數：`p = 2h + 1`
    have hodd : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h | h
      · exfalso
        have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
        rcases hp.right 2 hdvd with h2 | h2 <;> omega
      · exact h
    obtain ⟨h, hph⟩ : ∃ h, 2 * h + 1 = p := ⟨(p - 1) / 2, by omega⟩
    -- 鴿籠：`f` 把 `[0, p+1)` 送進 `[0, p)`
    let f : Nat → Nat := fun i =>
      if i ≤ h then (i * i) % p else p - 1 - ((i - h - 1) * (i - h - 1)) % p
    have hf_lt : ∀ i, i < p + 1 → f i < p := by
      intro i _
      show (if i ≤ h then (i * i) % p else p - 1 - ((i - h - 1) * (i - h - 1)) % p) < p
      split
      · exact Nat.mod_lt _ (by omega)
      · have := Nat.mod_lt ((i - h - 1) * (i - h - 1)) (show 0 < p by omega)
        omega
    have hcoll : ¬ ∀ i j, i < p + 1 → j < p + 1 → f i = f j → i = j := fun hinj =>
      absurd (pigeonhole_nat p (p + 1) f hf_lt hinj) (by omega)
    obtain ⟨i, j, hi, hj, hfij, hne⟩ :
        ∃ i j, i < p + 1 ∧ j < p + 1 ∧ f i = f j ∧ i ≠ j := by
      refine by_contra fun hno => hcoll fun i j hi hj hf =>
        by_contra fun hne => hno ⟨i, j, hi, hj, hf, hne⟩
    have hfi : f i = if i ≤ h then (i * i) % p
        else p - 1 - ((i - h - 1) * (i - h - 1)) % p := rfl
    have hfj : f j = if j ≤ h then (j * j) % p
        else p - 1 - ((j - h - 1) * (j - h - 1)) % p := rfl
    rw [hfi, hfj] at hfij
    by_cases hih : i ≤ h <;> by_cases hjh : j ≤ h
    · -- 同側（平方）：平方餘數相異 ⇒ `i = j`，矛盾
      rw [ite_eq_left hih, ite_eq_left hjh] at hfij
      exact absurd (eq_of_sq_mod_eq hp (by omega) hfij) hne
    · -- 交叉：`i² ≡ −1 − (j−h−1)²`
      rw [ite_eq_left hih, ite_eq_right hjh] at hfij
      exact multiple_of_cross hp3 hph hih (by omega) hfij
    · -- 交叉（對調）
      rw [ite_eq_right hih, ite_eq_left hjh] at hfij
      exact multiple_of_cross hp3 hph hjh (by omega) hfij.symm
    · -- 同側（負平方）：同理 `i − h − 1 = j − h − 1` ⇒ `i = j`，矛盾
      rw [ite_eq_right hih, ite_eq_right hjh] at hfij
      have hB1 : ((i - h - 1) * (i - h - 1)) % p < p := Nat.mod_lt _ (by omega)
      have hB2 : ((j - h - 1) * (j - h - 1)) % p < p := Nat.mod_lt _ (by omega)
      have heq : ((i - h - 1) * (i - h - 1)) % p = ((j - h - 1) * (j - h - 1)) % p := by omega
      have := eq_of_sq_mod_eq hp (show (i - h - 1) + (j - h - 1) < p by omega) heq
      omega

/-! ## 下降法 -/

/-- `2y = ±m` 且 `x ≡ y (mod m)` ⇒ `2x = m·(奇數)`。 -/
theorem exists_odd_mul {m : Nat} {x y : Int} (h2y : 2 * y = (m : Int) ∨ 2 * y = -(m : Int))
    (hdvd : (m : Int) ∣ x - y) : ∃ k : Int, 2 * x = (m : Int) * (2 * k + 1) := by
  obtain ⟨t, ht⟩ := hdvd
  rcases h2y with h | h
  · exact ⟨t, by grind⟩
  · exact ⟨t - 1, by grind⟩

/-- 下降的 `r = m` 情形：殘差平方和恰為 `m²` 時每個 `|2yᵢ| = m`，
於是 `2xᵢ = m·uᵢ`（`uᵢ` 奇數）、`m·Σuᵢ² = 4p`，故 `m ∣ 4`；
`m = 4` 時 `Σuᵢ² = p`，`m = 2` 時把奇數兩兩配對取半和與半差。 -/
theorem four_sq_of_r_eq_m {p m : Nat} (hp : Prime p) (hm1 : 1 < m) (hmp : m < p)
    {x1 x2 x3 x4 y1 y2 y3 y4 : Int}
    (hx : x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 = (m : Int) * p)
    (hb1 : -(m : Int) ≤ 2 * y1 ∧ 2 * y1 ≤ (m : Int))
    (hb2 : -(m : Int) ≤ 2 * y2 ∧ 2 * y2 ≤ (m : Int))
    (hb3 : -(m : Int) ≤ 2 * y3 ∧ 2 * y3 ≤ (m : Int))
    (hb4 : -(m : Int) ≤ 2 * y4 ∧ 2 * y4 ≤ (m : Int))
    (hd1 : (m : Int) ∣ x1 - y1) (hd2 : (m : Int) ∣ x2 - y2)
    (hd3 : (m : Int) ∣ x3 - y3) (hd4 : (m : Int) ∣ x4 - y4)
    (hr : y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 = (m : Int) * m) :
    IsSumFourSquaresInt (p : Int) := by
  -- 每個 `4yᵢ² = m²`，故 `2yᵢ = ±m`
  have e1 : 4 * (y1 * y1) = (m : Int) * m := by
    have h1 := four_mul_sq_le hb1.left hb1.right
    have h2 := four_mul_sq_le hb2.left hb2.right
    have h3 := four_mul_sq_le hb3.left hb3.right
    have h4 := four_mul_sq_le hb4.left hb4.right
    omega
  have e2 : 4 * (y2 * y2) = (m : Int) * m := by
    have h1 := four_mul_sq_le hb1.left hb1.right
    have h2 := four_mul_sq_le hb2.left hb2.right
    have h3 := four_mul_sq_le hb3.left hb3.right
    have h4 := four_mul_sq_le hb4.left hb4.right
    omega
  have e3 : 4 * (y3 * y3) = (m : Int) * m := by
    have h1 := four_mul_sq_le hb1.left hb1.right
    have h2 := four_mul_sq_le hb2.left hb2.right
    have h3 := four_mul_sq_le hb3.left hb3.right
    have h4 := four_mul_sq_le hb4.left hb4.right
    omega
  have e4 : 4 * (y4 * y4) = (m : Int) * m := by
    have h1 := four_mul_sq_le hb1.left hb1.right
    have h2 := four_mul_sq_le hb2.left hb2.right
    have h3 := four_mul_sq_le hb3.left hb3.right
    have h4 := four_mul_sq_le hb4.left hb4.right
    omega
  have sign : ∀ y : Int, 4 * (y * y) = (m : Int) * m → 2 * y = (m : Int) ∨ 2 * y = -(m : Int) := by
    intro y hy
    have hfact : (2 * y - (m : Int)) * (2 * y + (m : Int)) = 0 := by grind
    rcases Int.mul_eq_zero.mp hfact with h | h <;> omega
  obtain ⟨k1, hk1⟩ := exists_odd_mul (sign y1 e1) hd1
  obtain ⟨k2, hk2⟩ := exists_odd_mul (sign y2 e2) hd2
  obtain ⟨k3, hk3⟩ := exists_odd_mul (sign y3 e3) hd3
  obtain ⟨k4, hk4⟩ := exists_odd_mul (sign y4 e4) hd4
  -- `m · Σ(2kᵢ+1)² = 4p`
  obtain ⟨S, hSdef⟩ : ∃ S : Int, S = (2 * k1 + 1) * (2 * k1 + 1) + (2 * k2 + 1) * (2 * k2 + 1)
    + (2 * k3 + 1) * (2 * k3 + 1) + (2 * k4 + 1) * (2 * k4 + 1) := ⟨_, rfl⟩
  have hSnn : 0 ≤ S := by
    have h1 := sq_nonneg_int (2 * k1 + 1)
    have h2 := sq_nonneg_int (2 * k2 + 1)
    have h3 := sq_nonneg_int (2 * k3 + 1)
    have h4 := sq_nonneg_int (2 * k4 + 1)
    omega
  have hmS : (m : Int) * S = 4 * (p : Int) := by
    have hmul : (m : Int) * ((m : Int) * S) = (m : Int) * (4 * (p : Int)) := by
      have e : (m : Int) * ((m : Int) * S)
          = (2 * x1) * (2 * x1) + (2 * x2) * (2 * x2) + (2 * x3) * (2 * x3)
            + (2 * x4) * (2 * x4) := by
        rw [hk1, hk2, hk3, hk4]; grind
      rw [e]; grind
    exact Int.eq_of_mul_eq_mul_left (by omega) hmul
  -- `m ∣ 4p` 且 `gcd(m, p) = 1` ⇒ `m ∣ 4`
  have hdvd4p : m ∣ 4 * p := by
    have e : ((m * S.toNat : Nat) : Int) = ((4 * p : Nat) : Int) := by
      push_cast
      rw [Int.toNat_of_nonneg hSnn]
      exact hmS
    have e2 : m * S.toNat = 4 * p := by exact_mod_cast e
    exact ⟨S.toNat, e2.symm⟩
  have hgcd : Nat.gcd m p = 1 := by
    rcases hp.right (Nat.gcd m p) (Nat.gcd_dvd_right m p) with h | h
    · exact h
    · have hle := Nat.gcd_le_left p (show 0 < m by omega)
      omega
  have hdvd4 : m ∣ 4 := by
    obtain ⟨a, b, hab⟩ := bezout m p
    rw [hgcd] at hab
    have h4 : (4 : Int) = (m : Int) * (4 * a + b * S) := by
      have e1 : (4 : Int) = 4 * (a * (m : Int) + b * (p : Int)) := by
        have hab' : a * (m : Int) + b * (p : Int) = 1 := by exact_mod_cast hab
        omega
      rw [e1]; grind
    have hdvd : (m : Int) ∣ ((4 : Nat) : Int) := ⟨4 * a + b * S, by push_cast; exact h4⟩
    exact Int.natCast_dvd_natCast.mp hdvd
  have hm24 : m = 2 ∨ m = 4 := by
    have hle : m ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
    obtain ⟨t, ht⟩ := hdvd4
    have hm234 : m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hm234 with h | h | h
    · exact Or.inl h
    · subst h; omega
    · exact Or.inr h
  rcases hm24 with rfl | rfl
  · -- `m = 2`：`Σ(2kᵢ+1)² = 2p`，奇數兩兩配對
    refine ⟨k1 + k2 + 1, k1 - k2, k3 + k4 + 1, k3 - k4, ?_⟩
    have hS2 : S = 2 * (p : Int) := by omega
    rw [hSdef] at hS2
    grind
  · -- `m = 4`：`Σ(2kᵢ+1)² = p`
    refine ⟨2 * k1 + 1, 2 * k2 + 1, 2 * k3 + 1, 2 * k4 + 1, ?_⟩
    have hS4 : S = (p : Int) := by omega
    rw [hSdef] at hS4
    grind

/-- `m ∣ a` ⇒ `m ∣ −a`（整數）。 -/
theorem dvd_neg_int {m a : Int} (h : m ∣ a) : m ∣ -a := by
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by grind⟩

/-- Euler 恆等式的四個分量都被 `m` 整除：`yᵢ ≡ xᵢ (mod m)` 且
`m ∣ Σxᵢ²` 時，每個分量模 `m` 都化成 0。 -/
theorem dvd_euler_components {m x1 x2 x3 x4 y1 y2 y3 y4 : Int}
    (hd1 : m ∣ x1 - y1) (hd2 : m ∣ x2 - y2) (hd3 : m ∣ x3 - y3) (hd4 : m ∣ x4 - y4)
    (hsum : m ∣ x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4) :
    m ∣ x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4
    ∧ m ∣ x1 * y2 - x2 * y1 + x3 * y4 - x4 * y3
    ∧ m ∣ x1 * y3 - x3 * y1 + x4 * y2 - x2 * y4
    ∧ m ∣ x1 * y4 - x4 * y1 + x2 * y3 - x3 * y2 := by
  have hn1 : m ∣ y1 - x1 := by
    obtain ⟨k, hk⟩ := hd1
    exact ⟨-k, by grind⟩
  have hn2 : m ∣ y2 - x2 := by
    obtain ⟨k, hk⟩ := hd2
    exact ⟨-k, by grind⟩
  have hn3 : m ∣ y3 - x3 := by
    obtain ⟨k, hk⟩ := hd3
    exact ⟨-k, by grind⟩
  have hn4 : m ∣ y4 - x4 := by
    obtain ⟨k, hk⟩ := hd4
    exact ⟨-k, by grind⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4
        = ((x1 * (y1 - x1) + x2 * (y2 - x2)) + (x3 * (y3 - x3) + x4 * (y4 - x4)))
          + (x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4) := by grind
    rw [e]
    exact dvd_add_int (dvd_add_int (dvd_add_int (dvd_mul_left_int hn1 x1)
      (dvd_mul_left_int hn2 x2)) (dvd_add_int (dvd_mul_left_int hn3 x3)
      (dvd_mul_left_int hn4 x4))) hsum
  · have e : x1 * y2 - x2 * y1 + x3 * y4 - x4 * y3
        = (x1 * (y2 - x2) + x2 * (x1 - y1)) + (x3 * (y4 - x4) + x4 * (x3 - y3)) := by grind
    rw [e]
    exact dvd_add_int (dvd_add_int (dvd_mul_left_int hn2 x1) (dvd_mul_left_int hd1 x2))
      (dvd_add_int (dvd_mul_left_int hn4 x3) (dvd_mul_left_int hd3 x4))
  · have e : x1 * y3 - x3 * y1 + x4 * y2 - x2 * y4
        = (x1 * (y3 - x3) + x3 * (x1 - y1)) + (x4 * (y2 - x2) + x2 * (x4 - y4)) := by grind
    rw [e]
    exact dvd_add_int (dvd_add_int (dvd_mul_left_int hn3 x1) (dvd_mul_left_int hd1 x3))
      (dvd_add_int (dvd_mul_left_int hn2 x4) (dvd_mul_left_int hd4 x2))
  · have e : x1 * y4 - x4 * y1 + x2 * y3 - x3 * y2
        = (x1 * (y4 - x4) + x4 * (x1 - y1)) + (x2 * (y3 - x3) + x3 * (x2 - y2)) := by grind
    rw [e]
    exact dvd_add_int (dvd_add_int (dvd_mul_left_int hn4 x1) (dvd_mul_left_int hd1 x4))
      (dvd_add_int (dvd_mul_left_int hn3 x2) (dvd_mul_left_int hd2 x3))

/-- 下降的 `r = 0` 情形不可能（除非 `m ∣ p`）：殘差全為 0 時每個 `m ∣ xᵢ`，
於是 `p = m·Σkᵢ²`。 -/
theorem dvd_prime_of_residues_zero {p m : Nat} (hm : 0 < m)
    {x1 x2 x3 x4 y1 y2 y3 y4 : Int}
    (hx : x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 = (m : Int) * p)
    (hd1 : (m : Int) ∣ x1 - y1) (hd2 : (m : Int) ∣ x2 - y2)
    (hd3 : (m : Int) ∣ x3 - y3) (hd4 : (m : Int) ∣ x4 - y4)
    (hsumY0 : y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 = 0) : m ∣ p := by
  have hy : ∀ y : Int, y * y = 0 → y = 0 := by
    intro y hy
    rcases Int.mul_eq_zero.mp hy with h | h <;> exact h
  have hy1 : y1 = 0 := hy y1 (by
    have h1 := sq_nonneg_int y1
    have h2 := sq_nonneg_int y2
    have h3 := sq_nonneg_int y3
    have h4 := sq_nonneg_int y4
    omega)
  have hy2 : y2 = 0 := hy y2 (by
    have h1 := sq_nonneg_int y1
    have h2 := sq_nonneg_int y2
    have h3 := sq_nonneg_int y3
    have h4 := sq_nonneg_int y4
    omega)
  have hy3 : y3 = 0 := hy y3 (by
    have h1 := sq_nonneg_int y1
    have h2 := sq_nonneg_int y2
    have h3 := sq_nonneg_int y3
    have h4 := sq_nonneg_int y4
    omega)
  have hy4 : y4 = 0 := hy y4 (by
    have h1 := sq_nonneg_int y1
    have h2 := sq_nonneg_int y2
    have h3 := sq_nonneg_int y3
    have h4 := sq_nonneg_int y4
    omega)
  rw [hy1] at hd1
  rw [hy2] at hd2
  rw [hy3] at hd3
  rw [hy4] at hd4
  obtain ⟨k1, hk1⟩ := hd1
  obtain ⟨k2, hk2⟩ := hd2
  obtain ⟨k3, hk3⟩ := hd3
  obtain ⟨k4, hk4⟩ := hd4
  -- `p = m · Σkᵢ²`，故 `m ∣ p`
  have hpk : (p : Int) = (m : Int)
      * (k1 * k1 + k2 * k2 + k3 * k3 + k4 * k4) := by
    have hmul : (m : Int) * (p : Int) = (m : Int)
        * ((m : Int) * (k1 * k1 + k2 * k2 + k3 * k3 + k4 * k4)) := by
      have e : (m : Int) * ((m : Int) * (k1 * k1 + k2 * k2 + k3 * k3 + k4 * k4))
          = x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 := by
        have e1 : x1 = (m : Int) * k1 := by grind
        have e2 : x2 = (m : Int) * k2 := by grind
        have e3 : x3 = (m : Int) * k3 := by grind
        have e4 : x4 = (m : Int) * k4 := by grind
        rw [e1, e2, e3, e4]; grind
      rw [e, hx]
    have := Int.eq_of_mul_eq_mul_left (show (m : Int) ≠ 0 by omega) hmul
    omega
  have hknn : 0 ≤ k1 * k1 + k2 * k2 + k3 * k3 + k4 * k4 := by
    have h1 := sq_nonneg_int k1
    have h2 := sq_nonneg_int k2
    have h3 := sq_nonneg_int k3
    have h4 := sq_nonneg_int k4
    omega
  have hdvd : m ∣ p := by
    have e : ((m * (k1 * k1 + k2 * k2 + k3 * k3 + k4 * k4).toNat : Nat) : Int)
        = ((p : Nat) : Int) := by
      push_cast
      rw [Int.toNat_of_nonneg hknn]
      exact hpk.symm
    have e2 : m * (k1 * k1 + k2 * k2 + k3 * k3 + k4 * k4).toNat = p := by
      exact_mod_cast e
    exact ⟨(k1 * k1 + k2 * k2 + k3 * k3 + k4 * k4).toNat, e2.symm⟩
  exact hdvd

/-- **下降一步**：`1 < m < p`、`m·p` 是四平方和 ⇒ `p` 是四平方和，
或某個更小的 `0 < r < m` 使 `r·p` 是四平方和。 -/
theorem descent_step {p m : Nat} (hp : Prime p) (hm1 : 1 < m) (hmp : m < p)
    (h : IsSumFourSquaresInt ((m * p : Nat) : Int)) :
    IsSumFourSquaresInt (p : Int)
    ∨ ∃ r, 0 < r ∧ r < m ∧ IsSumFourSquaresInt ((r * p : Nat) : Int) := by
  obtain ⟨x1, x2, x3, x4, hx⟩ := h
  have hx' : x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 = (m : Int) * p := by
    push_cast at hx; exact hx
  obtain ⟨y1, hb1a, hb1b, hd1⟩ := exists_residue (show 0 < m by omega) x1
  obtain ⟨y2, hb2a, hb2b, hd2⟩ := exists_residue (show 0 < m by omega) x2
  obtain ⟨y3, hb3a, hb3b, hd3⟩ := exists_residue (show 0 < m by omega) x3
  obtain ⟨y4, hb4a, hb4b, hd4⟩ := exists_residue (show 0 < m by omega) x4
  -- `Σyᵢ² = r·m`，`0 ≤ r ≤ m`
  have hdvd_sumY : (m : Int) ∣ y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 := by
    have hsq : ∀ x y : Int, (m : Int) ∣ x - y → (m : Int) ∣ x * x - y * y := by
      intro x y hd
      obtain ⟨k, hk⟩ := hd
      exact ⟨k * (x + y), by grind⟩
    have e : y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4
        = (x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4)
          - (((x1 * x1 - y1 * y1) + (x2 * x2 - y2 * y2))
            + ((x3 * x3 - y3 * y3) + (x4 * x4 - y4 * y4))) := by grind
    rw [e]
    refine dvd_sub_int ⟨(p : Int), by rw [hx']⟩ ?_
    exact dvd_add_int (dvd_add_int (hsq x1 y1 hd1) (hsq x2 y2 hd2))
      (dvd_add_int (hsq x3 y3 hd3) (hsq x4 y4 hd4))
  obtain ⟨r, hr⟩ := hdvd_sumY
  have hsumYnn : 0 ≤ y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 := by
    have h1 := sq_nonneg_int y1
    have h2 := sq_nonneg_int y2
    have h3 := sq_nonneg_int y3
    have h4 := sq_nonneg_int y4
    omega
  have hr0 : 0 ≤ r := by
    refine by_contra fun hlt => ?_
    have hlt' : r < 0 := by omega
    have := Int.mul_neg_of_pos_of_neg (show (0 : Int) < m by omega) hlt'
    omega
  have hrm : r ≤ (m : Int) := by
    have h1 := four_mul_sq_le hb1a hb1b
    have h2 := four_mul_sq_le hb2a hb2b
    have h3 := four_mul_sq_le hb3a hb3b
    have h4 := four_mul_sq_le hb4a hb4b
    have hsum_le : 4 * (y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4)
        ≤ 4 * ((m : Int) * m) := by
      have hadd := Int.add_le_add (Int.add_le_add h1 h2) (Int.add_le_add h3 h4)
      grind
    rw [hr] at hsum_le
    have hle : (m : Int) * r ≤ (m : Int) * m :=
      Int.le_of_mul_le_mul_left hsum_le (by decide)
    exact Int.le_of_mul_le_mul_left hle (by omega)
  rcases Int.lt_trichotomy r 0 with hlt | hr0' | hpos
  · omega
  · -- `r = 0`：所有 `yᵢ = 0`，故 `m ∣ p`，與 `1 < m < p` 矛盾
    exfalso
    have hsumY0 : y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 = 0 := by
      rw [hr0'] at hr
      simpa using hr
    have hdvd := dvd_prime_of_residues_zero (by omega) hx' hd1 hd2 hd3 hd4 hsumY0
    rcases hp.right m hdvd with h1 | h1 <;> omega
  · rcases Int.lt_trichotomy r (m : Int) with hlt | hreq | hgt
    · -- `0 < r < m`：Euler 恆等式下降
      right
      obtain ⟨hz1, hz2, hz3, hz4⟩ := dvd_euler_components hd1 hd2 hd3 hd4
        ⟨(p : Int), by rw [hx']⟩
      obtain ⟨w1, hw1⟩ := hz1
      obtain ⟨w2, hw2⟩ := hz2
      obtain ⟨w3, hw3⟩ := hz3
      obtain ⟨w4, hw4⟩ := hz4
      have hsumW : w1 * w1 + w2 * w2 + w3 * w3 + w4 * w4 = r * (p : Int) := by
        have hmul : ((m : Int) * m) * (w1 * w1 + w2 * w2 + w3 * w3 + w4 * w4)
            = ((m : Int) * m) * (r * (p : Int)) := by
          have e : ((m : Int) * m) * (w1 * w1 + w2 * w2 + w3 * w3 + w4 * w4)
              = (x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4)
                * (y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4) := by
            rw [← euler_four_sq x1 x2 x3 x4 y1 y2 y3 y4, hw1, hw2, hw3, hw4]
            grind
          rw [e, hx', hr]; grind
        exact Int.eq_of_mul_eq_mul_left
          (by have hpos : (0 : Int) < (m : Int) * m :=
            Int.mul_pos (by omega) (by omega); omega) hmul
      have hrN : (r.toNat : Int) = r := Int.toNat_of_nonneg hr0
      refine ⟨r.toNat, Int.ofNat_lt.mp (show ((0 : Nat) : Int) < (r.toNat : Int) by rw [hrN]; exact hpos),
        Int.ofNat_lt.mp (by rw [hrN]; exact hlt), w1, w2, w3, w4, ?_⟩
      have e : ((r.toNat * p : Nat) : Int) = r * (p : Int) := by
        push_cast
        rw [Int.toNat_of_nonneg hr0]
      rw [e]; exact hsumW
    · -- `r = m`：特殊情形直接造出 `p` 的表示
      left
      exact four_sq_of_r_eq_m hp hm1 hmp hx' ⟨hb1a, hb1b⟩ ⟨hb2a, hb2b⟩
        ⟨hb3a, hb3b⟩ ⟨hb4a, hb4b⟩ hd1 hd2 hd3 hd4 (by rw [hreq] at hr; exact hr)
    · omega

/-- **下降法**：`0 < m < p`、`m·p` 是四平方和 ⇒ `p` 是四平方和
（對 `m` 強歸納，每步用 `descent_step` 把倍數變小）。 -/
theorem prime_of_multiple {p : Nat} (hp : Prime p) :
    ∀ m, 0 < m → m < p → IsSumFourSquaresInt ((m * p : Nat) : Int) →
      IsSumFourSquaresInt (p : Int) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro hm0 hmp h
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · have hm1 : m = 1 := by omega
      subst hm1
      simpa using h
    · rcases descent_step hp (by omega) hmp h with hdone | ⟨r, hr0, hrm, hr⟩
      · exact hdone
      · exact ih r hrm hr0 (by omega) hr

/-- **質數是四平方和**（整數版）。 -/
theorem prime_four_squares_int {p : Nat} (hp : Prime p) :
    IsSumFourSquaresInt (p : Int) := by
  obtain ⟨m, hm0, hmp, hm⟩ := exists_multiple_prime hp
  exact prime_of_multiple hp m hm0 hmp hm

/-- **質數是四平方和**：質數 `p` 可寫成四個自然數平方的和。 -/
theorem prime_four_squares {p : Nat} (hp : Prime p) : IsSumFourSquares p :=
  (prime_four_squares_int hp).toNat

/-- **Lagrange 四平方和定理**：每個自然數都是四個平方數的和。 -/
theorem four_squares : ∀ n : Nat, IsSumFourSquares n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl
      · exact ⟨0, 0, 0, 0, by decide⟩
      · exact ⟨1, 0, 0, 0, by decide⟩
    · obtain ⟨p, hp, hpdvd⟩ := exists_prime_dvd n hn
      obtain ⟨q, hq⟩ := hpdvd
      have hq_lt : q < n := by
        rcases Nat.eq_zero_or_pos q with hq0 | hq0
        · omega
        · have hple : p * q ≤ n := by omega
          have hp2 : 2 ≤ p := hp.left
          have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
          omega
      -- 質數與商的表示相乘（Euler 恆等式）
      have hprod := (prime_four_squares_int hp).mul
        (show IsSumFourSquaresInt (q : Int) from by
          obtain ⟨a, b, c, d, habcd⟩ := ih q hq_lt
          refine ⟨a, b, c, d, ?_⟩
          have e : ((a * a + b * b + c * c + d * d : Nat) : Int) = (q : Int) := by
            rw [habcd]
          push_cast at e
          exact e)
      have hcast : ((p : Int) * q) = (n : Int) := by
        have e : ((p * q : Nat) : Int) = (n : Int) := by rw [← hq]
        push_cast at e
        exact e
      rw [hcast] at hprod
      exact hprod.toNat

#print axioms Minilib.NumberTheory.four_squares
#print axioms Minilib.NumberTheory.prime_four_squares

end NumberTheory

end Minilib
