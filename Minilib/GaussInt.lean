/-
# Minilib.GaussInt

**Gaussian 整數 `ℤ[i]` 是歐幾里得環，故每個理想都是主理想（PID），
任意兩元素有最大公因數**。**不新增公理**（用到既有的排中律 `em` 與 Lean core 三公理），依賴 `QuotRing`
（理想、主理想 `span` 的語言）。

- `GaussInt`：`re + im·i`（`re, im : ℤ`），逐分量加法、複數乘法，
  構成交換環（`instCommRingGaussInt`）。
- 共軛 `conj` 與範數 `norm z = re² + im²`（自然數）；
  **範數乘法性** `norm (z·w) = norm z · norm w`（`norm_mul`）。
- **歐幾里得除法**（`euclidean_div`）：`w ≠ 0` ⇒ 存在 `q, r` 使
  `z = q·w + r` 且 `r = 0` 或 `norm r < norm w`。
  證明不用四捨五入：取使 `norm (z − q·w)` 最小的 `q`（自然數良序），
  若餘數範數不小於 `norm w`，則 `r ± w`、`r ± i·w` 之一範數更小，矛盾。
- **每個理想都是主理想**（`ideal_principal`）：取理想中範數最小的非零元
  為生成元，歐幾里得除法給出其餘元素都是它的倍數。
- **最大公因數存在**（`exists_gcd`）：`a, b` 生成的理想是主理想，
  其生成元整除 `a, b` 且被任何公因數整除。
  （UFD 的唯一分解不在本模組範圍：需要再證不可約元是質元。）
-/

import Minilib.QuotRing

set_option autoImplicit false

namespace Minilib

open Ring CommRing RingHom

/-- **Gaussian 整數** `re + im·i`。 -/
structure GaussInt where
  re : Int
  im : Int
deriving DecidableEq

namespace GaussInt

instance : Add GaussInt := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Mul GaussInt := ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : Zero GaussInt := ⟨⟨0, 0⟩⟩
instance : One GaussInt := ⟨⟨1, 0⟩⟩
instance : Neg GaussInt := ⟨fun a => ⟨-a.re, -a.im⟩⟩

@[simp] theorem add_re (a b : GaussInt) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : GaussInt) : (a + b).im = a.im + b.im := rfl
@[simp] theorem mul_re (a b : GaussInt) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem mul_im (a b : GaussInt) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem neg_re (a : GaussInt) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : GaussInt) : (-a).im = -a.im := rfl
@[simp] theorem zero_re : (0 : GaussInt).re = 0 := rfl
@[simp] theorem zero_im : (0 : GaussInt).im = 0 := rfl
@[simp] theorem one_re : (1 : GaussInt).re = 1 := rfl
@[simp] theorem one_im : (1 : GaussInt).im = 0 := rfl

/-- 兩 Gaussian 整數相等 ⇔ 實部、虛部分別相等。 -/
theorem ext' {a b : GaussInt} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; simp_all

/-- 虛數單位 `i`。 -/
def i : GaussInt := ⟨0, 1⟩

@[simp] theorem i_re : i.re = 0 := rfl
@[simp] theorem i_im : i.im = 1 := rfl

/-- `i² = −1`。 -/
theorem i_mul_i : i * i = -1 := by apply ext' <;> simp

/-- **Gaussian 整數是交換環**。 -/
instance : CommRing GaussInt where
  add_assoc := by intro a b c; apply ext' <;> simp <;> omega
  add_comm := by intro a b; apply ext' <;> simp <;> omega
  add_zero := by intro a; apply ext' <;> simp
  add_left_neg := by intro a; apply ext' <;> simp <;> omega
  mul_assoc := by intro a b c; apply ext' <;> simp <;> grind
  one_mul := by intro a; apply ext' <;> simp
  mul_one := by intro a; apply ext' <;> simp
  left_distrib := by intro a b c; apply ext' <;> simp <;> grind
  right_distrib := by intro a b c; apply ext' <;> simp <;> grind
  zero_ne_one := by intro h; have := congrArg GaussInt.re h; simp at this
  mul_comm := by intro a b; apply ext' <;> simp <;> grind

@[simp] theorem sub_re (a b : GaussInt) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : GaussInt) : (a - b).im = a.im - b.im := rfl

/-- 整數平方非負。 -/
theorem sq_nonneg_int (a : Int) : 0 ≤ a * a := by
  cases em (0 ≤ a) with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h' : 0 ≤ -a := by omega
    have he : a * a = (-a) * (-a) := by grind
    rw [he]; exact Int.mul_nonneg h' h'

/-- 非零整數平方為正。 -/
theorem sq_pos_int {a : Int} (h : a ≠ 0) : 0 < a * a := by
  have h1 := sq_nonneg_int a
  refine by_contra fun hle => h ?_
  have h2 : a * a = 0 := by omega
  cases Int.mul_eq_zero.mp h2 with
  | inl hh => exact hh
  | inr hh => exact hh

/-- 共軛：`conj (a + bi) = a − bi`。 -/
def conj (z : GaussInt) : GaussInt := ⟨z.re, -z.im⟩

@[simp] theorem conj_re (z : GaussInt) : (conj z).re = z.re := rfl
@[simp] theorem conj_im (z : GaussInt) : (conj z).im = -z.im := rfl

/-- 範數平方（整數版）：`re² + im²`。 -/
def normSq (z : GaussInt) : Int := z.re * z.re + z.im * z.im

/-- **範數** `N(z) = re² + im²`（自然數）。 -/
def norm (z : GaussInt) : Nat := (normSq z).toNat

theorem normSq_nonneg (z : GaussInt) : 0 ≤ normSq z := by
  unfold normSq
  have h1 : 0 ≤ z.re * z.re := sq_nonneg_int _
  have h2 : 0 ≤ z.im * z.im := sq_nonneg_int _
  omega

/-- `normSq z = 0 ⇔ z = 0`。 -/
theorem normSq_eq_zero {z : GaussInt} : normSq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    unfold normSq at h
    have h1 : 0 ≤ z.re * z.re := sq_nonneg_int _
    have h2 : 0 ≤ z.im * z.im := sq_nonneg_int _
    have hre : z.re = 0 := by
      refine by_contra fun hne => ?_
      have : 0 < z.re * z.re := sq_pos_int hne
      omega
    have him : z.im = 0 := by
      refine by_contra fun hne => ?_
      have : 0 < z.im * z.im := sq_pos_int hne
      omega
    apply ext' <;> simp [hre, him]
  · intro h; rw [h]; rfl

/-- `norm z = 0 ⇔ z = 0`。 -/
theorem norm_eq_zero {z : GaussInt} : norm z = 0 ↔ z = 0 := by
  unfold norm
  rw [Int.toNat_eq_zero]
  constructor
  · intro h
    have h0 := normSq_nonneg z
    exact normSq_eq_zero.mp (by omega)
  · intro h; rw [normSq_eq_zero.mpr h]; exact Int.le_refl 0

/-- 非零元範數為正。 -/
theorem norm_pos {z : GaussInt} (hz : z ≠ 0) : 0 < norm z :=
  Nat.pos_of_ne_zero (fun h => hz (norm_eq_zero.mp h))

/-- `z · conj z = N(z)`（看成 Gaussian 整數 `⟨normSq z, 0⟩`）。 -/
theorem mul_conj (z : GaussInt) : z * conj z = ⟨normSq z, 0⟩ := by
  apply ext' <;> simp [normSq] <;> grind

/-- **範數乘法性**：`N(z·w) = N(z)·N(w)`。 -/
theorem norm_mul (z w : GaussInt) : norm (z * w) = norm z * norm w := by
  have h : normSq (z * w) = normSq z * normSq w := by
    simp only [normSq, mul_re, mul_im]; grind
  unfold norm
  rw [h, Int.toNat_mul (normSq_nonneg z) (normSq_nonneg w)]

theorem norm_conj (z : GaussInt) : norm (conj z) = norm z := by
  unfold norm normSq
  congr 1
  simp only [conj_re, conj_im]
  grind

theorem norm_one : norm 1 = 1 := rfl

theorem norm_i : norm i = 1 := rfl

/-! ## 歐幾里得除法 -/

/-- 非空集合有範數最小的元素（對範數強歸納，即自然數良序）。 -/
theorem exists_min_norm (s : Set GaussInt) (hne : ∃ z, z ∈ s) :
    ∃ d, d ∈ s ∧ ∀ z, z ∈ s → norm d ≤ norm z := by
  have aux : ∀ n : Nat, ∀ z, z ∈ s → norm z ≤ n →
      ∃ d, d ∈ s ∧ ∀ y, y ∈ s → norm d ≤ norm y := by
    intro n
    induction n with
    | zero =>
      intro z hz hzn
      exact ⟨z, hz, fun y _ => by omega⟩
    | succ n ih =>
      intro z hz hzn
      cases em (∃ y, y ∈ s ∧ norm y < norm z) with
      | inl hlt =>
        obtain ⟨y, hy, hylt⟩ := hlt
        exact ih y hy (by omega)
      | inr hnone =>
        exact ⟨z, hz, fun y hy =>
          Nat.le_of_not_lt (fun h => hnone ⟨y, hy, h⟩)⟩
  obtain ⟨z0, hz0⟩ := hne
  exact aux (norm z0) z0 hz0 (Nat.le_refl _)

/-- 範數比較的整數版：`norm a ≤ norm b ⇒ normSq a ≤ normSq b`。 -/
theorem normSq_le_of_norm_le {a b : GaussInt} (h : norm a ≤ norm b) :
    normSq a ≤ normSq b := by
  have h' : ((norm a : Nat) : Int) ≤ ((norm b : Nat) : Int) := by exact_mod_cast h
  unfold norm at h'
  rwa [Int.toNat_of_nonneg (normSq_nonneg a),
    Int.toNat_of_nonneg (normSq_nonneg b)] at h'

/-- **歐幾里得除法**：`w ≠ 0` ⇒ 存在 `q, r` 使 `z = q·w + r`
且 `r = 0` 或 `norm r < norm w`。 -/
theorem euclidean_div (z w : GaussInt) (hw : w ≠ 0) :
    ∃ q r, z = q * w + r ∧ (r = 0 ∨ norm r < norm w) := by
  obtain ⟨r, ⟨q, hrq⟩, hmin⟩ := exists_min_norm
    (fun r => ∃ q, r = z - q * w) ⟨z, 0, by simp [Ring.sub_zero]⟩
  refine ⟨q, r, by rw [hrq]; apply ext' <;> simp <;> grind, ?_⟩
  cases em (r = 0) with
  | inl h => exact Or.inl h
  | inr hr0 =>
    refine Or.inr ?_
    refine by_contra fun hge => ?_
    have hge : norm w ≤ norm r := Nat.le_of_not_lt hge
    -- `norm w ≤ norm r` 將與 `r` 的極小性矛盾
    have hmem : ∀ q' : GaussInt, z - q' * w ∈ (fun r => ∃ q, r = z - q * w) :=
      fun q' => ⟨q', rfl⟩
    have key : ∀ t : GaussInt, normSq r ≤ normSq (z - t * w) :=
      fun t => normSq_le_of_norm_le (hmin _ (hmem t))
    have e1 : z - (q + 1) * w = r - w := by
      rw [hrq]; apply ext' <;> simp <;> grind
    have e2 : z - (q - 1) * w = r + w := by
      rw [hrq]; apply ext' <;> simp <;> grind
    have e3 : z - (q + i) * w = r - i * w := by
      rw [hrq]; apply ext' <;> simp <;> grind
    have e4 : z - (q - i) * w = r + i * w := by
      rw [hrq]; apply ext' <;> simp <;> grind
    -- 四個鄰居的範數平方展開
    generalize ha : r.re * w.re + r.im * w.im = a
    generalize hb : r.im * w.re - r.re * w.im = b
    have h1 : normSq (r - w) = normSq r - 2 * a + normSq w := by
      simp only [normSq, sub_re, sub_im]; rw [← ha]; grind
    have h2 : normSq (r + w) = normSq r + 2 * a + normSq w := by
      simp only [normSq, add_re, add_im]; rw [← ha]; grind
    have h3 : normSq (r - i * w) = normSq r - 2 * b + normSq w := by
      simp only [normSq, sub_re, sub_im, mul_re, mul_im, i_re, i_im]; rw [← hb]; grind
    have h4 : normSq (r + i * w) = normSq r + 2 * b + normSq w := by
      simp only [normSq, add_re, add_im, mul_re, mul_im, i_re, i_im]; rw [← hb]; grind
    have k1 := key (q + 1)
    rw [e1] at k1
    have k2 := key (q - 1)
    have k3 := key (q + i)
    have k4 := key (q - i)
    rw [e2] at k2
    rw [e3] at k3
    rw [e4] at k4
    rw [h1] at k1
    rw [h2] at k2
    rw [h3] at k3
    rw [h4] at k4
    -- 於是 `2|a| ≤ normSq w`、`2|b| ≤ normSq w`
    have hwpos : 0 < normSq w := by
      have h := normSq_nonneg w
      have hne : normSq w ≠ 0 := fun hh => hw (normSq_eq_zero.mp hh)
      omega
    have hrw : normSq w ≤ normSq r :=
      normSq_le_of_norm_le hge
    have hab : a * a + b * b = normSq r * normSq w := by
      simp only [normSq]; rw [← ha, ← hb]; grind
    have hsq1 : 4 * (a * a) ≤ normSq w * normSq w := by
      have hp : 0 ≤ (normSq w - 2 * a) * (normSq w + 2 * a) :=
        Int.mul_nonneg (by omega) (by omega)
      have he : (normSq w - 2 * a) * (normSq w + 2 * a)
          = normSq w * normSq w - 4 * (a * a) := by grind
      omega
    have hsq2 : 4 * (b * b) ≤ normSq w * normSq w := by
      have hp : 0 ≤ (normSq w - 2 * b) * (normSq w + 2 * b) :=
        Int.mul_nonneg (by omega) (by omega)
      have he : (normSq w - 2 * b) * (normSq w + 2 * b)
          = normSq w * normSq w - 4 * (b * b) := by grind
      omega
    have hge2 : normSq w * normSq w ≤ normSq r * normSq w :=
      Int.mul_le_mul_of_nonneg_right hrw (by omega)
    have hpos2 : 0 < normSq w * normSq w := Int.mul_pos hwpos hwpos
    omega

/-! ## 每個理想都是主理想、最大公因數 -/

/-- **每個理想都是主理想**（`ℤ[i]` 是 PID）：
取理想中範數最小的非零元 `d`，歐幾里得除法顯示每個元素都是 `d` 的倍數。 -/
theorem ideal_principal (I : Set GaussInt) (hI : IsIdeal I) :
    ∃ d, ∀ x, x ∈ I ↔ x ∈ span d := by
  cases em (∃ z, z ∈ I ∧ z ≠ 0) with
  | inl hsome =>
    obtain ⟨d, ⟨hdI, hd0⟩, hmin⟩ := exists_min_norm
      (fun z => z ∈ I ∧ z ≠ 0) hsome
    refine ⟨d, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · obtain ⟨q, r, hxr, hr⟩ := euclidean_div x d hd0
      have hrI : r ∈ I := by
        have hreq : r = x - q * d := by
          rw [hxr]; apply ext' <;> simp <;> grind
        rw [hreq]
        exact ideal_sub hI hx (hI.right.right q d hdI)
      have hr0 : r = 0 := by
        cases hr with
        | inl h => exact h
        | inr hlt =>
          refine by_contra fun hne => ?_
          have hle := hmin r ⟨hrI, hne⟩
          omega
      exact ⟨q, by rw [hxr, hr0, Ring.add_zero]⟩
    · obtain ⟨r, hr⟩ := hx
      rw [hr]
      exact hI.right.right r d hdI
  | inr hnone =>
    refine ⟨0, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · have hx0 : x = 0 := by
        refine by_contra fun hne => hnone ⟨x, hx, hne⟩
      exact ⟨0, by rw [hx0, Ring.mul_zero]⟩
    · obtain ⟨r, hr⟩ := hx
      rw [hr, Ring.mul_zero]
      exact hI.left

instance : Dvd GaussInt := ⟨fun a b => ∃ c, b = a * c⟩

/-- **最大公因數存在**：存在 `d` 整除 `a`、`b`，
且任何公因數都整除 `d`（`a, b` 生成的理想的主生成元）。 -/
theorem exists_gcd (a b : GaussInt) :
    ∃ d, d ∣ a ∧ d ∣ b ∧ ∀ c, c ∣ a → c ∣ b → c ∣ d := by
  have hJ : IsIdeal (fun x : GaussInt => ∃ u v, x = u * a + v * b) := by
    refine ⟨⟨0, 0, by simp⟩, fun x y hx hy => ?_, fun r x hx => ?_⟩
    · obtain ⟨u, v, rfl⟩ := hx
      obtain ⟨u', v', rfl⟩ := hy
      exact ⟨u + u', v + v', by ring_ac⟩
    · obtain ⟨u, v, rfl⟩ := hx
      exact ⟨r * u, r * v, by ring_ac⟩
  obtain ⟨d, hd⟩ := ideal_principal _ hJ
  have haJ : a ∈ (fun x : GaussInt => ∃ u v, x = u * a + v * b) :=
    ⟨1, 0, by simp⟩
  have hbJ : b ∈ (fun x : GaussInt => ∃ u v, x = u * a + v * b) :=
    ⟨0, 1, by simp⟩
  obtain ⟨ra, hra⟩ := (hd a).mp haJ
  obtain ⟨rb, hrb⟩ := (hd b).mp hbJ
  obtain ⟨u, v, huv⟩ := (hd d).mpr (span_isIdeal d).right
  refine ⟨d, ⟨ra, by rw [hra, mul_comm]⟩, ⟨rb, by rw [hrb, mul_comm]⟩,
    fun c hca hcb => ?_⟩
  obtain ⟨s, hs⟩ := hca
  obtain ⟨t, ht⟩ := hcb
  refine ⟨u * s + v * t, ?_⟩
  rw [huv, hs, ht]
  ring_ac

end GaussInt

end Minilib
