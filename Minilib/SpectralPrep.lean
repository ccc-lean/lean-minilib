/-
# Minilib.SpectralPrep

**譜定理的準備：`ℝⁿ` 的序列緊緻與 Rayleigh 商的最大值存在**（線性代數）。
依賴 `GramSchmidt`（向量、內積、範數）、`Sequence`
（Bolzano–Weierstrass 聚點形式、數列極限代數）、`FieldExt`
（`rank_le_length`：秩不超過方程個數）；公理不超出既有白名單
（實數公理、完備性、排中律）。

- `mulVec`／`quad`／`Symm`：矩陣乘向量、二次型 `⟨x, Ax⟩`、對稱矩陣；
  **對稱矩陣自伴**（`dot_mulVec_symm`）。
- `seq_mul`：收斂數列的乘積收斂（`Sequence` 只有和與常數倍，此處補上）。
- `exists_subseq_tendsTo`：有界實數列有收斂子數列
  （由聚點形式逐項挑選）；`vec_seqCompact`：**`ℝⁿ` 中座標有界的
  向量序列有逐座標收斂的子數列**（對維度歸納的對角論證）。
- `exists_unit_orth`：`m < n` 時存在與給定 `m` 個向量都正交的單位向量
  （齊次方程組自由變數個數 `≥ 1`）。
- **`rayleigh_max`**：對稱矩陣的 Rayleigh 商在
  「單位球面 ∩ 給定向量的正交補」上取得最大值。
-/

import Minilib.GramSchmidt
import Minilib.Sequence
import Minilib.FieldExt

set_option autoImplicit false

namespace Minilib

namespace Spectral

open Ring CommRing Field LinearOrderedField Matrix GaussElim GramSchmidt
  RealAnalysis

variable {n : Nat}

/-- 矩陣乘向量：`(A x)ᵢ = Σⱼ Aᵢⱼ xⱼ`。 -/
noncomputable def mulVec (A : Fin n → Fin n → Real) (x : Vec n) : Vec n :=
  fun i => sumFin n (fun j => A i j * x j)

/-- 二次型（Rayleigh 商的分子）：`⟨x, Ax⟩`。 -/
noncomputable def quad (A : Fin n → Fin n → Real) (x : Vec n) : Real :=
  dot x (mulVec A x)

/-- 對稱矩陣。 -/
def Symm (A : Fin n → Fin n → Real) : Prop :=
  ∀ i j, A i j = A j i

/-- `mulVec` 對向量可加。 -/
theorem mulVec_vadd (A : Fin n → Fin n → Real) (x y : Vec n) :
    mulVec A (vadd x y) = vadd (mulVec A x) (mulVec A y) := by
  funext i
  show sumFin n (fun j => A i j * (x j + y j))
      = sumFin n (fun j => A i j * x j) + sumFin n (fun j => A i j * y j)
  rw [← sumFin_add]
  apply sumFin_congr; intro j; grind

/-- `mulVec` 對向量齊次。 -/
theorem mulVec_vsmul (A : Fin n → Fin n → Real) (c : Real) (x : Vec n) :
    mulVec A (vsmul c x) = vsmul c (mulVec A x) := by
  funext i
  show sumFin n (fun j => A i j * (c * x j)) = c * sumFin n (fun j => A i j * x j)
  rw [mul_sumFin]
  apply sumFin_congr; intro j; grind

/-- `mulVec` 把零向量送到零向量。 -/
theorem mulVec_vzero (A : Fin n → Fin n → Real) :
    mulVec A (vzero : Vec n) = vzero := by
  funext i
  show sumFin n (fun j => A i j * (0 : Real)) = 0
  have he : (fun j => A i j * (0 : Real)) = (fun _ => (0 : Real)) :=
    funext fun j => by grind
  rw [he, sumFin_zero]

/-- **對稱矩陣自伴**：`⟨x, Ay⟩ = ⟨y, Ax⟩`。 -/
theorem dot_mulVec_symm {A : Fin n → Fin n → Real} (hA : Symm A)
    (x y : Vec n) : dot x (mulVec A y) = dot y (mulVec A x) := by
  unfold dot mulVec
  have step1 : sumFin n (fun i => x i * sumFin n (fun j => A i j * y j))
      = sumFin n (fun i => sumFin n (fun j => x i * (A i j * y j))) := by
    apply sumFin_congr; intro i; rw [mul_sumFin]
  have step2 : sumFin n (fun j => y j * sumFin n (fun i => A j i * x i))
      = sumFin n (fun j => sumFin n (fun i => y j * (A j i * x i))) := by
    apply sumFin_congr; intro j; rw [mul_sumFin]
  rw [step1, step2, sumFin_comm n n (fun i j => x i * (A i j * y j))]
  apply sumFin_congr; intro j
  apply sumFin_congr; intro i
  rw [hA i j]; grind

/-! ## 數列極限的補充：乘積與子數列 -/

/-- **收斂數列的乘積收斂**。 -/
theorem seq_mul {u v : Nat → Real} {L M : Real}
    (hu : SeqTendsTo u L) (hv : SeqTendsTo v M) :
    SeqTendsTo (fun k => u k * v k) (L * M) := by
  intro ε hε
  -- 先把 `u` 控制在 `|L| + 1` 內
  obtain ⟨N₀, hN₀⟩ := hu 1 zero_lt_one
  have hub : ∀ k, N₀ ≤ k → abs (u k) ≤ abs L + 1 := by
    intro k hk
    have h := hN₀ k hk
    have h1 : abs (u k) ≤ abs (u k - L) + abs L := by
      have := abs_triangle (u k - L) L
      have he : u k - L + L = u k := by grind
      rw [he] at this; exact this
    grind [abs_nonneg L]
  obtain ⟨D, hD⟩ : ∃ D : Real, D = abs L + abs M + 1 := ⟨_, rfl⟩
  have hDpos : 0 < D := by
    have h1 := abs_nonneg L; have h2 := abs_nonneg M; grind
  obtain ⟨η, hη⟩ : ∃ η : Real, η = half ε * inv D := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; exact mul_pos (half_pos hε) (inv_pos hDpos)
  obtain ⟨N₁, hN₁⟩ := hu η hηpos
  obtain ⟨N₂, hN₂⟩ := hv η hηpos
  refine ⟨N₀ + N₁ + N₂, fun k hk => ?_⟩
  have hku := hN₁ k (by omega)
  have hkv := hN₂ k (by omega)
  have hkB := hub k (by omega)
  have hηD : η * D = half ε := by
    rw [hη]; have e : inv D * D = 1 := inv_mul_cancel D (Ne.symm hDpos.right)
    grind
  have hbound : abs (u k * v k - L * M)
      ≤ abs (u k) * abs (v k - M) + abs M * abs (u k - L) := by
    have he : u k * v k - L * M = u k * (v k - M) + M * (u k - L) := by grind
    rw [he]
    refine le_trans _ _ _ (abs_triangle _ _) ?_
    rw [abs_mul, abs_mul]; exact le_refl _
  have hterm1 : abs (u k) * abs (v k - M) ≤ (abs L + 1) * η := by
    have s1 : abs (u k) * abs (v k - M) ≤ abs (u k) * η := by
      rw [mul_comm (abs (u k)) (abs (v k - M)), mul_comm (abs (u k)) η]
      exact mul_le_mul_right (le_of_lt hkv) (abs_nonneg _)
    have s2 : abs (u k) * η ≤ (abs L + 1) * η :=
      mul_le_mul_right hkB (le_of_lt hηpos)
    exact le_trans _ _ _ s1 s2
  have hterm2 : abs M * abs (u k - L) ≤ abs M * η := by
    rw [mul_comm (abs M) (abs (u k - L)), mul_comm (abs M) η]
    exact mul_le_mul_right (le_of_lt hku) (abs_nonneg _)
  have hsum : (abs L + 1) * η + abs M * η = half ε := by
    have : (abs L + 1) * η + abs M * η = η * D := by rw [hD]; grind
    rw [this, hηD]
  have := half_add ε
  grind

/-- 子數列保持收斂（`φ` 嚴格遞增）。 -/
theorem seq_comp_strictMono {u : Nat → Real} {L : Real}
    (hu : SeqTendsTo u L) {φ : Nat → Nat}
    (hφ : ∀ k, φ k < φ (k + 1)) :
    SeqTendsTo (fun k => u (φ k)) L := by
  intro ε hε
  obtain ⟨N, hN⟩ := hu ε hε
  refine ⟨N, fun k hk => hN (φ k) ?_⟩
  have hge : ∀ k, k ≤ φ k := by
    intro k; induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => have := hφ k; omega
  exact Nat.le_trans hk (hge k)

/-- 子數列指標的遞迴挑選：`next k N` 在 `N` 之後挑第 `k` 項。 -/
def subseqIdx (next : Nat → Nat → Nat) : Nat → Nat
  | 0 => next 0 0
  | k + 1 => next (k + 1) (subseqIdx next k + 1)

/-- **有界實數列有收斂子數列**（Bolzano–Weierstrass 的子數列形式，
由聚點形式逐項挑選指標）。 -/
theorem exists_subseq_tendsTo {u : Nat → Real} {B : Real}
    (hB : ∀ k, abs (u k) ≤ B) :
    ∃ φ : Nat → Nat, (∀ k, φ k < φ (k + 1)) ∧
      ∃ L, SeqTendsTo (fun k => u (φ k)) L := by
  obtain ⟨L, hL⟩ := bolzano_weierstrass hB
  -- `next k N`：在 `N` 之後挑一項與 `L` 距離 `< 1/(k+1)`
  have hex : ∀ k N : Nat, ∃ m, N ≤ m ∧
      abs (u m - L) < inv (natCast k + 1) := by
    intro k N
    have hpos : 0 < inv (natCast k + 1) :=
      inv_pos (by have := Real.natCast_nonneg k; grind)
    exact hL _ hpos N
  let next : Nat → Nat → Nat := fun k N => Classical.choose (hex k N)
  have hnext : ∀ k N, N ≤ next k N ∧
      abs (u (next k N) - L) < inv (natCast k + 1) :=
    fun k N => Classical.choose_spec (hex k N)
  -- 遞迴定義指標序列
  let φ : Nat → Nat := subseqIdx next
  have hφspec : ∀ k, abs (u (φ k) - L) < inv (natCast k + 1) := by
    intro k; cases k with
    | zero => exact (hnext 0 0).2
    | succ k => exact (hnext (k + 1) (φ k + 1)).2
  have hφmono : ∀ k, φ k < φ (k + 1) := by
    intro k
    have h := (hnext (k + 1) (φ k + 1)).1
    show φ k < next (k + 1) (φ k + 1); omega
  refine ⟨φ, hφmono, L, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := seq_inv_nat ε hε
  refine ⟨N, fun k hk => ?_⟩
  have h1 := hφspec k
  have h2 := hN k hk
  have h3 : abs (inv (natCast k + 1) - 0) = inv (natCast k + 1) := by
    have hpos : 0 < inv (natCast k + 1) :=
      inv_pos (by have := Real.natCast_nonneg k; grind)
    grind [abs_of_nonneg (le_of_lt hpos)]
  grind

/-- 有限和的極限：逐項收斂 ⇒ 和收斂。 -/
theorem seq_sumFin {m : Nat} {g : Nat → Fin m → Real} {L : Fin m → Real}
    (h : ∀ i, SeqTendsTo (fun k => g k i) (L i)) :
    SeqTendsTo (fun k => sumFin m (g k)) (sumFin m L) := by
  induction m with
  | zero =>
    show SeqTendsTo (fun _ => (0 : Real)) 0
    exact seq_const 0
  | succ m ih =>
    have htail : SeqTendsTo (fun k => sumFin m (fun i => g k i.castSucc))
        (sumFin m (fun i => L i.castSucc)) :=
      ih (fun i => h i.castSucc)
    have hlast := h (Fin.last m)
    have := seq_add htail hlast
    exact this

/-- **內積的連續性**（逐座標收斂形式）。 -/
theorem seq_dot {x : Nat → Vec n} {u v : Vec n}
    (hx : ∀ i, SeqTendsTo (fun k => x k i) (u i)) :
    SeqTendsTo (fun k => dot (x k) v) (dot u v) := by
  unfold dot
  apply seq_sumFin
  intro i
  have := seq_mul (hx i) (seq_const (v i))
  exact this

/-- **二次型的連續性**（逐座標收斂形式）。 -/
theorem seq_quad (A : Fin n → Fin n → Real) {x : Nat → Vec n} {u : Vec n}
    (hx : ∀ i, SeqTendsTo (fun k => x k i) (u i)) :
    SeqTendsTo (fun k => quad A (x k)) (quad A u) := by
  unfold quad dot mulVec
  apply seq_sumFin
  intro i
  apply seq_mul (hx i)
  apply seq_sumFin
  intro j
  have := seq_mul (seq_const (A i j)) (hx j)
  exact this

/-- 嚴格遞增指標的單調性：`a < b ⇒ φ a < φ b`。 -/
theorem strictMono_lt {φ : Nat → Nat} (hφ : ∀ k, φ k < φ (k + 1)) :
    ∀ {a b : Nat}, a < b → φ a < φ b := by
  intro a b hab
  induction b with
  | zero => omega
  | succ b ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hab) with
    | inl heq => subst heq; exact hφ a
    | inr hlt => exact Nat.lt_trans (ih hlt) (hφ b)

/-- **`ℝⁿ` 的序列緊緻**：座標有界的向量序列有逐座標收斂的子數列
（對維度歸納的對角論證）。 -/
theorem vec_seqCompact : ∀ {m : Nat} (x : Nat → Vec m) {B : Real},
    (∀ k i, abs (x k i) ≤ B) →
    ∃ φ : Nat → Nat, (∀ k, φ k < φ (k + 1)) ∧
      ∃ u : Vec m, ∀ i, SeqTendsTo (fun k => x (φ k) i) (u i)
  | 0, _, _, _ => ⟨fun k => k, fun k => Nat.lt_succ_self k, vzero,
      fun i => i.elim0⟩
  | m + 1, x, B, hB => by
    -- 先對前 `m` 個座標取子數列
    obtain ⟨φ₁, hφ₁, u', hu'⟩ := vec_seqCompact
      (fun k i => x k i.castSucc) (fun k i => hB k i.castSucc)
    -- 再對最後一個座標取子數列
    obtain ⟨φ₂, hφ₂, L, hL⟩ := exists_subseq_tendsTo
      (u := fun k => x (φ₁ k) (Fin.last m)) (fun k => hB _ _)
    refine ⟨fun k => φ₁ (φ₂ k),
      fun k => strictMono_lt hφ₁ (hφ₂ k),
      fun i => if h : i.val < m then u' ⟨i.val, h⟩ else L, fun i => ?_⟩
    cases em (i.val < m) with
    | inl hi =>
      have hcast : (⟨i.val, hi⟩ : Fin m).castSucc = i := Fin.ext rfl
      have hconv := seq_comp_strictMono (hu' ⟨i.val, hi⟩) hφ₂
      have heq : (fun k => x (φ₁ (φ₂ k)) i)
          = (fun k => x (φ₁ (φ₂ k)) (⟨i.val, hi⟩ : Fin m).castSucc) := by
        funext k; rw [hcast]
      rw [heq]
      show SeqTendsTo (fun k => x (φ₁ (φ₂ k)) (⟨i.val, hi⟩ : Fin m).castSucc)
        (if h : i.val < m then u' ⟨i.val, h⟩ else L)
      have hui : (if h : i.val < m then u' ⟨i.val, h⟩ else L)
          = u' ⟨i.val, hi⟩ := dite_eq_left hi
      rw [hui]; exact hconv
    | inr hi =>
      have hival : i.val = m := by
        have := i.isLt; omega
      have hlast : i = Fin.last m := Fin.ext hival
      have hui : (if h : i.val < m then u' ⟨i.val, h⟩ else L) = L :=
        dite_eq_right hi
      show SeqTendsTo (fun k => x (φ₁ (φ₂ k)) i)
        (if h : i.val < m then u' ⟨i.val, h⟩ else L)
      rw [hui, hlast]; exact hL

/-! ## 界：單位向量的座標與二次型 -/

/-- `sumFin` 的三角不等式。 -/
theorem abs_sumFin_le {m : Nat} (f : Fin m → Real) :
    abs (sumFin m f) ≤ sumFin m (fun i => abs (f i)) := by
  induction m with
  | zero => show abs (0 : Real) ≤ 0; rw [abs_of_nonneg (le_refl 0)]; exact le_refl 0
  | succ m ih =>
    show abs (sumFin m (fun i => f i.castSucc) + f (Fin.last m))
        ≤ sumFin m (fun i => abs (f i.castSucc)) + abs (f (Fin.last m))
    exact le_trans _ _ _ (abs_triangle _ _)
      (add_le_add (ih (fun i => f i.castSucc)) (le_refl _))

/-- `sumFin` 的逐項單調性。 -/
theorem sumFin_le_sumFin {m : Nat} {f g : Fin m → Real}
    (h : ∀ i, f i ≤ g i) : sumFin m f ≤ sumFin m g := by
  induction m with
  | zero => exact le_refl 0
  | succ m ih =>
    show sumFin m (fun i => f i.castSucc) + f (Fin.last m)
        ≤ sumFin m (fun i => g i.castSucc) + g (Fin.last m)
    exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last m))

/-- 非負項的和不小於每一項。 -/
theorem term_le_sumFin {m : Nat} {f : Fin m → Real}
    (h : ∀ i, 0 ≤ f i) (i : Fin m) : f i ≤ sumFin m f := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    show f i ≤ sumFin m (fun j => f j.castSucc) + f (Fin.last m)
    cases em (i = Fin.last m) with
    | inl heq =>
      subst heq
      exact le_add_of_nonneg_left (sumFin_nonneg (fun j => h j.castSucc))
    | inr hne =>
      have hi : i.val < m := by
        have h1 := i.isLt
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h1) with
        | inl heq => exact absurd (Fin.ext heq) hne
        | inr hlt => exact hlt
      have hcast : (⟨i.val, hi⟩ : Fin m).castSucc = i := Fin.ext rfl
      have hle := ih (fun j => h j.castSucc) ⟨i.val, hi⟩
      rw [hcast] at hle
      exact le_trans _ _ _ hle (le_add_of_nonneg_right (h (Fin.last m)))

/-- **單位向量的每個座標絕對值 `≤ 1`**。 -/
theorem coord_abs_le_one {x : Vec n} (hx : dot x x = 1) (i : Fin n) :
    abs (x i) ≤ 1 := by
  have hterm : x i * x i ≤ 1 := by
    have h := term_le_sumFin (f := fun j => x j * x j)
      (fun j => sq_nonneg (x j)) i
    have hdot : dot x x = sumFin n (fun j => x j * x j) := rfl
    rw [hx] at hdot; rw [← hdot] at h; exact h
  cases em (abs (x i) ≤ 1) with
  | inl h1 => exact h1
  | inr h1 =>
    exfalso
    have h2 : (1 : Real) < abs (x i) := lt_of_not_ge h1
    have h3 : (1 : Real) * 1 < abs (x i) * abs (x i) := by
      have ha := mul_lt_mul_right h2
        (show (0 : Real) < abs (x i) by
          have := abs_nonneg (x i); grind)
      have hb := mul_lt_mul_left h2 (show (0 : Real) < 1 from zero_lt_one)
      grind
    rw [← abs_mul, abs_of_nonneg (sq_nonneg (x i))] at h3
    grind

/-- 輔助：`0 ≤ a ≤ 1`、`0 ≤ b ≤ S` ⇒ `a * b ≤ S`。 -/
theorem mul_le_of_le_one {a b S : Real} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hbS : b ≤ S) : a * b ≤ S := by
  have h1 : a * b ≤ 1 * b := mul_le_mul_right ha1 hb0
  grind

/-- **單位向量上二次型的界**：`|⟨x, Ax⟩| ≤ Σᵢⱼ |Aᵢⱼ|`。 -/
theorem quad_abs_le (A : Fin n → Fin n → Real) {x : Vec n}
    (hx : dot x x = 1) :
    abs (quad A x) ≤ sumFin n (fun i => sumFin n (fun j => abs (A i j))) := by
  unfold quad dot mulVec
  refine le_trans _ _ _ (abs_sumFin_le _) ?_
  apply sumFin_le_sumFin; intro i
  rw [abs_mul]
  apply mul_le_of_le_one (abs_nonneg _) (coord_abs_le_one hx i)
    (abs_nonneg _)
  refine le_trans _ _ _ (abs_sumFin_le _) ?_
  apply sumFin_le_sumFin; intro j
  rw [abs_mul, mul_comm (abs (A i j)) (abs (x j))]
  exact mul_le_of_le_one (abs_nonneg _) (coord_abs_le_one hx j)
    (abs_nonneg _) (le_refl _)

/-! ## 正交補中的單位向量與 Rayleigh 商最大值 -/

/-- **`m < n` 時存在與 `f 0, …, f (m-1)` 都正交的單位向量**
（齊次方程組的自由變數個數 `≥ 1`，經秩–零化度）。 -/
theorem exists_unit_orth {m : Nat} (hmn : m < n) (f : Nat → Vec n) :
    ∃ u : Vec n, dot u u = 1 ∧ ∀ i, i < m → dot u (f i) = 0 := by
  let sys : Sys n Real :=
    (List.finRange m).map (fun i => (f i.val, (0 : Real)))
  have hlen : sys.length = m := by
    show ((List.finRange m).map _).length = m
    rw [List.length_map, List.length_finRange]
  obtain ⟨k, φ, hk, hinj, hadd, -, hhom⟩ := rank_nullity sys
  have hrank : rank sys ≤ m := by
    have h := FieldExt.rank_le_length sys; omega
  have hkpos : 0 < k := by omega
  -- 取自由變數 `t = e₀`，其像 `y = φ t` 非零且滿足齊次方程組
  let t : Fin k → Real := fun i => if i = ⟨0, hkpos⟩ then 1 else 0
  have ht : t ≠ vzero := by
    intro h
    have h0 : (if (⟨0, hkpos⟩ : Fin k) = ⟨0, hkpos⟩ then (1 : Real) else 0) = 0 :=
      congrFun h ⟨0, hkpos⟩
    rw [ite_eq_left rfl] at h0
    exact Ring.zero_ne_one h0.symm
  have hy : φ t ≠ vzero := by
    intro h
    have h0 : φ t = φ vzero := by rw [h, phi_zero hadd]
    exact ht (hinj h0)
  have hysol : HomSol sys (φ t) :=
    (hhom (φ t)).mpr ⟨t, rfl⟩
  refine ⟨normalize (φ t), dot_normalize_self hy, fun i hi => ?_⟩
  have hmem : (f i, (0 : Real)) ∈ sys := by
    show (f i, (0 : Real)) ∈ (List.finRange m).map (fun j => (f j.val, (0 : Real)))
    rw [List.mem_map]
    exact ⟨⟨i, hi⟩, List.mem_finRange ⟨i, hi⟩, rfl⟩
  have hdot : dot (f i) (φ t) = 0 := hysol _ hmem
  unfold normalize
  rw [dot_smul_left, dot_comm (φ t) (f i), hdot]; grind

/-- **Rayleigh 商最大值存在**：在單位球面與 `f 0, …, f (m-1)` 的
正交補的交集上，`⟨x, Ax⟩` 取得最大值（`m < n` 保證集合非空；
序列緊緻 + 二次型連續性）。 -/
theorem rayleigh_max (A : Fin n → Fin n → Real) {m : Nat} (hmn : m < n)
    (f : Nat → Vec n) :
    ∃ u : Vec n, dot u u = 1 ∧ (∀ i, i < m → dot u (f i) = 0) ∧
      ∀ x : Vec n, dot x x = 1 → (∀ i, i < m → dot x (f i) = 0) →
        quad A x ≤ quad A u := by
  -- 值集合 `S` 與其上確界 `L`
  let S : Set Real := fun v => ∃ x : Vec n, dot x x = 1 ∧
    (∀ i, i < m → dot x (f i) = 0) ∧ v = quad A x
  obtain ⟨x₀, hx₀, horth₀⟩ := exists_unit_orth hmn f
  have hSne : ∃ v, v ∈ S := ⟨quad A x₀, x₀, hx₀, horth₀, rfl⟩
  have hSbd : ∃ b, ∀ v ∈ S, v ≤ b :=
    ⟨sumFin n (fun i => sumFin n (fun j => abs (A i j))),
     fun v hv => by
       obtain ⟨x, hx, -, rfl⟩ := hv
       exact le_trans _ _ _ (le_abs_self _) (quad_abs_le A hx)⟩
  obtain ⟨L, hL⟩ := completeness S hSne hSbd
  -- 逼近上確界的序列
  have hex : ∀ k : Nat, ∃ x : Vec n, dot x x = 1 ∧
      (∀ i, i < m → dot x (f i) = 0) ∧
      L - inv (natCast k + 1) < quad A x := by
    intro k
    have hpos : 0 < inv (natCast k + 1) :=
      inv_pos (by have := Real.natCast_nonneg k; grind)
    obtain ⟨v, hv, hlt⟩ := Real.exists_lt_of_sup hpos hSne hSbd hL
    obtain ⟨x, hx, horth, rfl⟩ := hv
    exact ⟨x, hx, horth, hlt⟩
  let xs : Nat → Vec n := fun k => Classical.choose (hex k)
  have hxs : ∀ k, dot (xs k) (xs k) = 1 ∧
      (∀ i, i < m → dot (xs k) (f i) = 0) ∧
      L - inv (natCast k + 1) < quad A (xs k) :=
    fun k => Classical.choose_spec (hex k)
  -- 取逐座標收斂的子數列，極限 `u`
  obtain ⟨φ, hφ, u, hu⟩ := vec_seqCompact xs
    (fun k i => coord_abs_le_one (hxs k).1 i)
  have hφge : ∀ k, k ≤ φ k := by
    intro k; induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => have := hφ k; omega
  refine ⟨u, ?_, ?_, ?_⟩
  · -- `⟨u, u⟩ = 1`：左邊是常數列 `1` 的極限
    have hlim : SeqTendsTo (fun k => dot (xs (φ k)) (xs (φ k))) (dot u u) := by
      unfold dot
      apply seq_sumFin; intro i
      exact seq_mul (hu i) (hu i)
    have hconst : SeqTendsTo (fun k => dot (xs (φ k)) (xs (φ k))) 1 := by
      have heq : (fun k => dot (xs (φ k)) (xs (φ k))) = (fun _ => (1 : Real)) :=
        funext fun k => (hxs (φ k)).1
      rw [heq]; exact seq_const 1
    exact seq_unique hlim hconst
  · -- `⟨u, f i⟩ = 0`
    intro i hi
    have hlim := seq_dot hu (v := f i)
    have hconst : SeqTendsTo (fun k => dot (xs (φ k)) (f i)) 0 := by
      have heq : (fun k => dot (xs (φ k)) (f i)) = (fun _ => (0 : Real)) :=
        funext fun k => (hxs (φ k)).2.1 i hi
      rw [heq]; exact seq_const 0
    exact seq_unique hlim hconst
  · -- 最大性：`quad A u = L` 是上界
    intro x hx horth
    have hle : quad A x ≤ L := hL.1 _ ⟨x, hx, horth, rfl⟩
    have hquadL : quad A u = L := by
      have hlim := seq_quad A hu
      have hlimL : SeqTendsTo (fun k => quad A (xs (φ k))) L := by
        intro ε hε
        obtain ⟨N, hN⟩ := seq_inv_nat ε hε
        refine ⟨N, fun k hk => ?_⟩
        have hupper : quad A (xs (φ k)) ≤ L :=
          hL.1 _ ⟨xs (φ k), (hxs (φ k)).1, (hxs (φ k)).2.1, rfl⟩
        have hlower := (hxs (φ k)).2.2
        have hinv : inv (natCast (φ k) + 1) ≤ inv (natCast k + 1) := by
          apply inv_le_inv
            (by have := Real.natCast_nonneg k; grind)
          have h1 : natCast k ≤ natCast (φ k) :=
            Real.natCast_le_natCast (hφge k)
          grind
        have hNk := hN k hk
        have hpos : 0 < inv (natCast k + 1) :=
          inv_pos (by have := Real.natCast_nonneg k; grind)
        have habs : abs (inv (natCast k + 1) - 0) = inv (natCast k + 1) := by
          grind [abs_of_nonneg (le_of_lt hpos)]
        grind [abs_nonneg (quad A (xs (φ k)) - L),
          abs_of_nonpos (show quad A (xs (φ k)) - L ≤ 0 by grind)]
      exact seq_unique hlim hlimL
    rw [hquadL]; exact hle


end Spectral

end Minilib
