/-
# Minilib.GramSchmidt

**Gram–Schmidt 正交化與 `ℝⁿ` 的標準正交基**（線性代數）。
依賴 `GaussElim`（`Fin n → F` 向量與 `dot`）、`BestApprox`（部分和）、
`Sqrt`（實數平方根）；公理不超出既有白名單（實數公理與完備性，經 `sqrt`）。

向量是 `Fin n → Real`，內積重用 `GaussElim.dot`。
- `normSq`／`norm`／`normalize`：範數平方、範數、單位化；
  **非零向量的單位化是單位向量**（`dot_normalize_self`）。
- `stdBasis`：**標準基是標準正交的**（`dot_stdBasis`），且
  **每個向量都是標準基的展開** `x = Σᵢ ⟨x, eᵢ⟩ eᵢ`（`expand_stdBasis`），
  座標就是內積（`dot_stdBasis_right`）。
- `comb`／`InSpan`：有限線性組合與「在前 `k` 個向量張成的空間中」；
  標準正交族張成空間中的向量，其座標由內積唯一決定
  （`coord_eq_dot_of_mem_span`）。
- `gsResidual`／`gs`：**Gram–Schmidt 過程**。對序列 `v₀, v₁, …`，
  `gs v k` 是 `v k` 減去在先前輸出上的投影後再單位化；
  輸出**兩兩正交**（`gs_orth`），殘差非零時**是單位向量**
  （`gs_unit`），且**張成空間保持**：`gs v k ∈ span{v₀,…,v_k}`、
  `v k ∈ span{gs v 0,…,gs v k}`（`gs_mem_span`、`mem_span_gs`）。
  線性相依處殘差為零、輸出為零向量，正交性仍成立。
-/

import Minilib.GaussElim
import Minilib.BestApprox
import Minilib.Sqrt

set_option autoImplicit false

namespace Minilib

namespace GramSchmidt

open Ring CommRing Field LinearOrderedField Matrix GaussElim Series

variable {n : Nat}

/-- `ℝⁿ` 的向量。 -/
abbrev Vec (n : Nat) := Fin n → Real

/-! ## 內積的基本性質（`GaussElim.dot` 在實數上的補充） -/

/-- 內積對稱。 -/
theorem dot_comm (u v : Vec n) : dot u v = dot v u := by
  unfold dot
  apply sumFin_congr; intro j; exact mul_comm _ _

/-- 內積對左邊參數可加。 -/
theorem dot_add_left (u v w : Vec n) : dot (vadd u v) w = dot u w + dot v w := by
  rw [dot_comm, dot_vadd, dot_comm w u, dot_comm w v]

/-- 內積對左邊參數齊次。 -/
theorem dot_smul_left (c : Real) (u w : Vec n) : dot (vsmul c u) w = c * dot u w := by
  rw [dot_comm, dot_vsmul, dot_comm w u]

/-- 內積對左邊參數可減。 -/
theorem dot_sub_left (u v w : Vec n) : dot (vsub u v) w = dot u w - dot v w := by
  rw [dot_comm, dot_vsub, dot_comm w u, dot_comm w v]

/-- 與零向量的內積為零（左）。 -/
theorem dot_zero_left (w : Vec n) : dot vzero w = 0 := by
  rw [dot_comm]; exact dot_vzero w

/-- `sumFin` 的非負性：每項非負 ⇒ 和非負。 -/
theorem sumFin_nonneg {m : Nat} {f : Fin m → Real} (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin m f := by
  induction m with
  | zero => exact le_refl 0
  | succ m ih =>
    show 0 ≤ sumFin m (fun i => f i.castSucc) + f (Fin.last m)
    exact add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last m))

/-- **範數平方非負**：`⟨v, v⟩ ≥ 0`。 -/
theorem dot_self_nonneg (v : Vec n) : 0 ≤ dot v v :=
  sumFin_nonneg fun j => sq_nonneg (v j)

/-- `sumFin` 為零且每項非負 ⇒ 每項為零。 -/
theorem sumFin_eq_zero {m : Nat} {f : Fin m → Real} (h : ∀ i, 0 ≤ f i)
    (hs : sumFin m f = 0) : ∀ i, f i = 0 := by
  induction m with
  | zero => intro i; exact i.elim0
  | succ m ih =>
    intro i
    have hsum : sumFin m (fun i => f i.castSucc) + f (Fin.last m) = 0 := hs
    obtain ⟨h1, h2⟩ := add_eq_zero_of_nonneg
      (sumFin_nonneg (fun i => h i.castSucc)) (h (Fin.last m)) hsum
    by_cases hi : i = Fin.last m
    · rw [hi]; exact h2
    · have hlt : i.val < m := by
        have h1 := i.isLt
        have h2 : i.val ≠ m := fun hv => hi (Fin.ext hv)
        omega
      have := ih (fun i => h i.castSucc) h1 ⟨i.val, hlt⟩
      have he : (⟨i.val, hlt⟩ : Fin m).castSucc = i := Fin.ext rfl
      rwa [he] at this

/-- **內積正定**：`⟨v, v⟩ = 0 ⇒ v = 0`。 -/
theorem eq_zero_of_dot_self_eq_zero {v : Vec n} (h : dot v v = 0) : v = vzero := by
  funext j
  have hj := sumFin_eq_zero (fun j => sq_nonneg (v j)) h j
  show v j = 0
  cases Field.mul_eq_zero (v j) (v j) hj with
  | inl h0 => exact h0
  | inr h0 => exact h0

/-! ## 範數與單位化 -/

/-- 範數平方 `‖v‖² = ⟨v, v⟩`。 -/
noncomputable def normSq (v : Vec n) : Real := dot v v

/-- 範數 `‖v‖ = √⟨v, v⟩`。 -/
noncomputable def norm (v : Vec n) : Real := Real.sqrt (dot v v)

/-- 範數非負。 -/
theorem norm_nonneg (v : Vec n) : 0 ≤ norm v := Real.sqrt_nonneg _

/-- **`‖v‖² = ⟨v, v⟩`**。 -/
theorem norm_mul_self (v : Vec n) : norm v * norm v = dot v v :=
  Real.mul_self_sqrt (dot_self_nonneg v)

/-- 非零向量的範數為正。 -/
theorem norm_pos {v : Vec n} (h : v ≠ vzero) : 0 < norm v := by
  cases em (0 < norm v) with
  | inl hp => exact hp
  | inr hp =>
    exfalso
    apply h
    have h0 : norm v = 0 :=
      le_antisymm _ _ (le_of_not_lt hp) (norm_nonneg v)
    apply eq_zero_of_dot_self_eq_zero
    have hm := norm_mul_self v
    rw [h0] at hm
    rw [← hm]; grind

/-- 單位化：`v / ‖v‖`（`v = 0` 時為零向量，見 `normalize_zero`）。 -/
noncomputable def normalize (v : Vec n) : Vec n := vsmul (inv (norm v)) v

/-- 零向量的單位化是零向量。 -/
theorem normalize_zero : normalize (vzero : Vec n) = vzero := by
  funext j; show inv (norm vzero) * (0 : Real) = 0; grind

/-- **`v = ‖v‖ • normalize v`**（`v ≠ 0`）。 -/
theorem smul_normalize {v : Vec n} (h : v ≠ vzero) :
    vsmul (norm v) (normalize v) = v := by
  funext j
  show norm v * (inv (norm v) * v j) = v j
  have hp := norm_pos h
  have hnorm : norm v ≠ 0 := fun h0 => by rw [h0] at hp; exact lt_irrefl 0 hp
  rw [← Ring.mul_assoc, mul_inv_cancel _ hnorm, Ring.one_mul]

/-- **非零向量的單位化是單位向量**：`⟨v̂, v̂⟩ = 1`。 -/
theorem dot_normalize_self {v : Vec n} (h : v ≠ vzero) :
    dot (normalize v) (normalize v) = 1 := by
  unfold normalize
  rw [dot_smul_left, dot_vsmul]
  have hp := norm_pos h
  have hnorm : norm v ≠ 0 := fun h0 => by rw [h0] at hp; exact lt_irrefl 0 hp
  have h1 : inv (norm v) * (inv (norm v) * dot v v) = 1 := by
    rw [← norm_mul_self v]
    have e : inv (norm v) * (inv (norm v) * (norm v * norm v))
        = (inv (norm v) * norm v) * (inv (norm v) * norm v) := by grind
    rw [e, inv_mul_cancel _ hnorm]; grind
  exact h1

/-! ## 標準基與展開 -/

/-- 標準基向量 `eᵢ`（第 `i` 個分量為 1，其餘為 0）。 -/
noncomputable def stdBasis (i : Fin n) : Vec n := fun j => if i = j then 1 else 0

/-- **標準基是標準正交的**：`⟨eᵢ, eⱼ⟩ = δᵢⱼ`。 -/
theorem dot_stdBasis (i j : Fin n) :
    dot (stdBasis i) (stdBasis j) = if i = j then 1 else 0 := by
  unfold dot stdBasis
  have h : (fun k => (if i = k then (1 : Real) else 0) * (if j = k then 1 else 0))
      = fun k => if i = k then (if i = j then (1 : Real) else 0) else 0 := by
    funext k
    by_cases hik : i = k
    · subst hik
      by_cases hij : i = j
      · subst hij; simp
      · rw [ite_eq_left rfl, ite_eq_right (fun h => hij h.symm), ite_eq_left rfl,
          ite_eq_right hij]; grind
    · rw [ite_eq_right hik, ite_eq_right hik]; grind
  rw [h, sumFin_ite]

/-- **座標就是內積**：`⟨x, eᵢ⟩ = xᵢ`。 -/
theorem dot_stdBasis_right (x : Vec n) (i : Fin n) : dot x (stdBasis i) = x i := by
  unfold dot stdBasis
  have h : (fun k => x k * (if i = k then (1 : Real) else 0))
      = fun k => if i = k then x k else 0 := by
    funext k
    by_cases hik : i = k
    · rw [ite_eq_left hik, ite_eq_left hik]; grind
    · rw [ite_eq_right hik, ite_eq_right hik]; grind
  rw [h, sumFin_ite]

/-- 向量族的有限和 `Σ_{i : Fin n} f i`（逐分量）。 -/
noncomputable def sumVec (f : Fin n → Vec n) : Vec n := fun j => sumFin n (fun i => f i j)

/-- **每個向量都是標準基的展開**：`x = Σᵢ ⟨x, eᵢ⟩ eᵢ`。 -/
theorem expand_stdBasis (x : Vec n) :
    x = sumVec (fun i => vsmul (dot x (stdBasis i)) (stdBasis i)) := by
  funext j
  show x j = sumFin n (fun i => dot x (stdBasis i) * stdBasis i j)
  have h : (fun i => dot x (stdBasis i) * stdBasis i j)
      = fun i => if j = i then x j else 0 := by
    funext i
    rw [dot_stdBasis_right]
    unfold stdBasis
    by_cases hji : j = i
    · subst hji; rw [ite_eq_left rfl]; grind
    · rw [ite_eq_right hji, ite_eq_right (fun h => hji h.symm)]; grind
  rw [h, sumFin_ite]

/-- **Parseval（標準基）**：`⟨x, x⟩ = Σᵢ xᵢ²`。 -/
theorem dot_self_eq_sum_sq (x : Vec n) :
    dot x x = sumFin n (fun i => x i * x i) := rfl


/-! ## 有限線性組合與張成空間 -/

/-- 有限線性組合 `Σ_{i<k} cᵢ eᵢ`。 -/
noncomputable def comb (c : Nat → Real) (e : Nat → Vec n) : Nat → Vec n
  | 0 => vzero
  | k + 1 => vadd (comb c e k) (vsmul (c k) (e k))

/-- `x` 在 `e₀, …, e_{k-1}` 張成的空間中。 -/
def InSpan (e : Nat → Vec n) (k : Nat) (x : Vec n) : Prop :=
  ∃ c : Nat → Real, x = comb c e k

/-- `⟨Σ cᵢeᵢ, w⟩ = Σ cᵢ⟨eᵢ, w⟩`。 -/
theorem dot_comb_left (c : Nat → Real) (e : Nat → Vec n) (w : Vec n) :
    ∀ k, dot (comb c e k) w = partialSum (fun i => c i * dot (e i) w) k
  | 0 => dot_zero_left w
  | k + 1 => by
    show dot (vadd (comb c e k) (vsmul (c k) (e k))) w = partialSum _ k + _
    rw [dot_add_left, dot_smul_left, dot_comb_left c e w k]

/-- 係數相加的線性組合是線性組合的和。 -/
theorem comb_add_coeff (c d : Nat → Real) (e : Nat → Vec n) :
    ∀ k, comb (fun i => c i + d i) e k = vadd (comb c e k) (comb d e k)
  | 0 => by funext j; show (0 : Real) = 0 + 0; grind
  | k + 1 => by
    show vadd (comb (fun i => c i + d i) e k) (vsmul (c k + d k) (e k))
      = vadd (vadd (comb c e k) (vsmul (c k) (e k)))
          (vadd (comb d e k) (vsmul (d k) (e k)))
    rw [comb_add_coeff c d e k]
    funext j
    show (comb c e k j + comb d e k j) + (c k + d k) * e k j
      = (comb c e k j + c k * e k j) + (comb d e k j + d k * e k j)
    grind

/-- 係數同乘純量的線性組合。 -/
theorem comb_smul_coeff (a : Real) (c : Nat → Real) (e : Nat → Vec n) :
    ∀ k, comb (fun i => a * c i) e k = vsmul a (comb c e k)
  | 0 => by funext j; show (0 : Real) = a * 0; grind
  | k + 1 => by
    show vadd (comb (fun i => a * c i) e k) (vsmul (a * c k) (e k))
      = vsmul a (vadd (comb c e k) (vsmul (c k) (e k)))
    rw [comb_smul_coeff a c e k]
    funext j
    show a * comb c e k j + a * c k * e k j
      = a * (comb c e k j + c k * e k j)
    grind

/-- 係數在 `k` 以內相同 ⇒ 線性組合相同。 -/
theorem comb_ext_coeff {c d : Nat → Real} (e : Nat → Vec n) :
    ∀ {k}, (∀ i, i < k → c i = d i) → comb c e k = comb d e k
  | 0, _ => rfl
  | k + 1, h => by
    show vadd (comb c e k) (vsmul (c k) (e k))
      = vadd (comb d e k) (vsmul (d k) (e k))
    rw [comb_ext_coeff e (fun i hi => h i (by omega)), h k (by omega)]

/-- 係數與向量在 `k` 以內都相同 ⇒ 線性組合相同。 -/
theorem comb_congr {c d : Nat → Real} {e f : Nat → Vec n} :
    ∀ {k}, (∀ i, i < k → c i = d i) → (∀ i, i < k → e i = f i) →
      comb c e k = comb d f k
  | 0, _, _ => rfl
  | k + 1, hc, hf => by
    show vadd (comb c e k) (vsmul (c k) (e k))
      = vadd (comb d f k) (vsmul (d k) (f k))
    rw [comb_congr (fun i hi => hc i (by omega)) (fun i hi => hf i (by omega)),
      hc k (by omega), hf k (by omega)]

/-- 係數全為零的線性組合是零向量。 -/
theorem comb_zero_coeff (e : Nat → Vec n) :
    ∀ k, comb (fun _ => (0 : Real)) e k = vzero
  | 0 => rfl
  | k + 1 => by
    show vadd (comb (fun _ => (0 : Real)) e k) (vsmul 0 (e k)) = vzero
    rw [comb_zero_coeff e k]
    funext j; show (0 : Real) + 0 * e k j = 0; grind

/-- 零向量在任何張成空間中。 -/
theorem mem_span_zero (e : Nat → Vec n) (k : Nat) : InSpan e k vzero :=
  ⟨fun _ => 0, (comb_zero_coeff e k).symm⟩

/-- 張成空間對加法封閉。 -/
theorem mem_span_add {e : Nat → Vec n} {k : Nat} {x y : Vec n}
    (hx : InSpan e k x) (hy : InSpan e k y) : InSpan e k (vadd x y) := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨d, rfl⟩ := hy
  exact ⟨fun i => c i + d i, (comb_add_coeff c d e k).symm⟩

/-- 張成空間對純量倍封閉。 -/
theorem mem_span_smul {e : Nat → Vec n} {k : Nat} {x : Vec n} (a : Real)
    (hx : InSpan e k x) : InSpan e k (vsmul a x) := by
  obtain ⟨c, rfl⟩ := hx
  exact ⟨fun i => a * c i, (comb_smul_coeff a c e k).symm⟩

/-- 張成空間對減法封閉。 -/
theorem mem_span_sub {e : Nat → Vec n} {k : Nat} {x y : Vec n}
    (hx : InSpan e k x) (hy : InSpan e k y) : InSpan e k (vsub x y) := by
  have h : vsub x y = vadd x (vsmul (-1) y) := by
    funext j; show x j - y j = x j + (-1) * y j; grind
  rw [h]
  exact mem_span_add hx (mem_span_smul (-1) hy)

/-- 張成空間單調：`k ≤ m` 時 `span{e₀,…,e_{k-1}} ⊆ span{e₀,…,e_{m-1}}`。 -/
theorem mem_span_mono {e : Nat → Vec n} {k m : Nat} (hkm : k ≤ m) {x : Vec n}
    (hx : InSpan e k x) : InSpan e m x := by
  obtain ⟨c, rfl⟩ := hx
  refine ⟨fun i => if i < k then c i else 0, ?_⟩
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ m ih =>
    by_cases hkm' : k ≤ m
    · show comb c e k = vadd (comb (fun i => if i < k then c i else 0) e m)
          (vsmul (if m < k then c m else 0) (e m))
      rw [← ih hkm', ite_eq_right (by omega : ¬ m < k)]
      funext j; show comb c e k j = comb c e k j + 0 * e m j; grind
    · have hkm'' : k = m + 1 := by omega
      subst hkm''
      apply comb_ext_coeff
      intro i hi
      rw [ite_eq_left hi]

/-- 每個 `eᵢ`（`i < k`）都在 `span{e₀,…,e_{k-1}}` 中。 -/
theorem mem_span_self {e : Nat → Vec n} {k i : Nat} (hi : i < k) :
    InSpan e k (e i) := by
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  induction k with
  | zero => omega
  | succ k ih =>
    show e i = vadd (comb (fun j => if j = i then (1 : Real) else 0) e k)
      (vsmul (if k = i then 1 else 0) (e k))
    by_cases hik : i = k
    · subst hik
      have h0 : comb (fun j => if j = i then (1 : Real) else 0) e i = vzero := by
        rw [comb_ext_coeff e (c := fun j => if j = i then (1 : Real) else 0)
          (d := fun _ => 0) (fun j hj => ite_eq_right (by omega : ¬ j = i))]
        exact comb_zero_coeff e i
      rw [h0, ite_eq_left rfl]
      funext j; show e i j = 0 + 1 * e i j; grind
    · rw [ite_eq_right (fun h => hik h.symm), ← ih (by omega)]
      funext j; show e i j = e i j + 0 * e k j; grind


/-- 線性組合的每一項（`j < k`）都在某張成空間中 ⇒ 組合也在其中。 -/
theorem comb_mem_span {e f : Nat → Vec n} {m : Nat} (c : Nat → Real) :
    ∀ {k}, (∀ j, j < k → InSpan e m (f j)) → InSpan e m (comb c f k)
  | 0, _ => mem_span_zero e m
  | k + 1, hf => mem_span_add
      (comb_mem_span c (fun j hj => hf j (by omega)))
      (mem_span_smul (c k) (hf k (by omega)))

/-! ## 標準正交族的座標 -/

/-- 標準正交族：`⟨eᵢ, eⱼ⟩ = δᵢⱼ`。 -/
def Orthonormal (e : Nat → Vec n) : Prop :=
  ∀ i j, dot (e i) (e j) = if i = j then 1 else 0

/-- **座標就是內積**：標準正交族的線性組合 `x = Σ_{i<k} cᵢeᵢ`（`i < k`）
滿足 `cᵢ = ⟨x, eᵢ⟩`。 -/
theorem coord_eq_dot {e : Nat → Vec n} (he : Orthonormal e)
    {c : Nat → Real} {x : Vec n} {k i : Nat} (hx : x = comb c e k) (hi : i < k) :
    c i = dot x (e i) := by
  rw [hx, dot_comb_left]
  have h := Functional.InnerVS.kronecker_sum c i k
  rw [ite_eq_left hi] at h
  rw [← h]
  apply partialSum_congr'
  intro j _
  rw [he j i]
  by_cases hji : j = i
  · subst hji; rw [ite_eq_left rfl]
  · rw [ite_eq_right hji, ite_eq_right (fun h => hji h.symm)]

/-- **張成空間中的展開**：標準正交族張成空間中的向量
`x = Σ_{i<k} ⟨x, eᵢ⟩ eᵢ`。 -/
theorem expand_of_mem_span {e : Nat → Vec n} (he : Orthonormal e)
    {x : Vec n} {k : Nat} (hx : InSpan e k x) :
    x = comb (fun i => dot x (e i)) e k := by
  obtain ⟨c, hc⟩ := hx
  rw [hc]
  apply comb_ext_coeff
  intro i hi
  exact coord_eq_dot he (x := comb c e k) rfl hi

/-! ## Gram–Schmidt 過程 -/

/-- Gram–Schmidt 的輔助遞迴：`gsAux v k i` 是處理完前 `k` 個向量後
第 `i` 個輸出（`i ≥ k` 時尚未定義，值為零或舊值）。 -/
noncomputable def gsAux (v : Nat → Vec n) : Nat → (Nat → Vec n)
  | 0 => fun _ => vzero
  | k + 1 => fun i =>
      if i = k then
        normalize (vsub (v k)
          (comb (fun j => dot (v k) (gsAux v k j)) (gsAux v k) k))
      else gsAux v k i

/-- **Gram–Schmidt 輸出** `gs v k`：`v k` 減去在先前輸出上的投影後單位化。 -/
noncomputable def gs (v : Nat → Vec n) (k : Nat) : Vec n := gsAux v (k + 1) k

/-- Gram–Schmidt 殘差：`v k` 減去在先前輸出上的投影（未單位化）。 -/
noncomputable def gsResidual (v : Nat → Vec n) (k : Nat) : Vec n :=
  vsub (v k) (comb (fun j => dot (v k) (gs v j)) (gs v) k)

/-- 處理完前 `k` 個後，第 `i < k` 個輸出就是 `gs v i`（之後不再改變）。 -/
theorem gsAux_apply_of_lt (v : Nat → Vec n) :
    ∀ {k i : Nat}, i < k → gsAux v k i = gs v i
  | 0, _, hi => by omega
  | k + 1, i, hi => by
    show (if i = k then _ else gsAux v k i) = gs v i
    by_cases hik : i = k
    · subst hik; rfl
    · rw [ite_eq_right hik]
      exact gsAux_apply_of_lt v (by omega)

/-- **`gs v k` 是殘差的單位化**。 -/
theorem gs_eq_normalize_residual (v : Nat → Vec n) (k : Nat) :
    gs v k = normalize (gsResidual v k) := by
  show (if k = k then _ else _) = normalize (gsResidual v k)
  rw [ite_eq_left rfl]
  congr 1
  unfold gsResidual
  congr 1
  apply comb_congr
  · intro j hj; rw [gsAux_apply_of_lt v hj]
  · intro j hj; exact gsAux_apply_of_lt v hj

/-- 殘差為零時輸出為零向量（線性相依處）。 -/
theorem gs_eq_zero_of_residual_eq_zero {v : Nat → Vec n} {k : Nat}
    (h : gsResidual v k = vzero) : gs v k = vzero := by
  rw [gs_eq_normalize_residual, h, normalize_zero]

/-- **殘差非零時輸出是單位向量**。 -/
theorem gs_unit {v : Nat → Vec n} {k : Nat} (h : gsResidual v k ≠ vzero) :
    dot (gs v k) (gs v k) = 1 := by
  rw [gs_eq_normalize_residual]
  exact dot_normalize_self h


/-- Gram–Schmidt 不變量：前 `k` 個輸出每個不是零向量就是單位向量，
且兩兩正交。 -/
theorem gs_invariant (v : Nat → Vec n) : ∀ k,
    (∀ i, i < k → gs v i = vzero ∨ dot (gs v i) (gs v i) = 1)
    ∧ (∀ i j, i < k → j < k → i ≠ j → dot (gs v i) (gs v j) = 0)
  | 0 => ⟨fun i hi => by omega, fun i _ hi _ _ => by omega⟩
  | k + 1 => by
    obtain ⟨hunit, horth⟩ := gs_invariant v k
    -- 殘差與先前每個輸出正交
    have hres : ∀ i, i < k → dot (gsResidual v k) (gs v i) = 0 := by
      intro i hi
      unfold gsResidual
      rw [dot_sub_left, dot_comb_left]
      have hsum : partialSum (fun j => dot (v k) (gs v j) * dot (gs v j) (gs v i)) k
          = dot (v k) (gs v i) := by
        cases hunit i hi with
        | inl h0 =>
          rw [h0, dot_vzero]
          rw [partialSum_congr' (v := fun _ => (0 : Real)) (fun j _ => by
            rw [dot_vzero]; grind)]
          exact partialSum_zero k
        | inr h1 =>
          have hk := Functional.InnerVS.kronecker_sum (fun j => dot (v k) (gs v j)) i k
          rw [ite_eq_left hi] at hk
          rw [← hk]
          apply partialSum_congr'
          intro j _
          by_cases hji : j = i
          · subst hji; rw [h1, ite_eq_left rfl]
          · rw [horth j i (by omega) hi hji, ite_eq_right (fun h => hji h.symm)]
      rw [hsum]; grind
    constructor
    · intro i hi
      by_cases hik : i = k
      · subst hik
        cases em (gsResidual v i = vzero) with
        | inl h0 => exact Or.inl (gs_eq_zero_of_residual_eq_zero h0)
        | inr h0 => exact Or.inr (gs_unit h0)
      · exact hunit i (by omega)
    · intro i j hi hj hij
      by_cases hik : i = k
      · subst hik
        have hjk : j < i := by omega
        rw [gs_eq_normalize_residual]
        unfold normalize
        rw [dot_smul_left, hres j hjk]; grind
      · by_cases hjk : j = k
        · subst hjk
          have hik' : i < j := by omega
          rw [dot_comm, gs_eq_normalize_residual]
          unfold normalize
          rw [dot_smul_left, hres i hik']; grind
        · exact horth i j (by omega) (by omega) hij

/-- **Gram–Schmidt 輸出兩兩正交**：`i ≠ j ⇒ ⟨gs v i, gs v j⟩ = 0`。 -/
theorem gs_orth (v : Nat → Vec n) {i j : Nat} (hij : i ≠ j) :
    dot (gs v i) (gs v j) = 0 :=
  (gs_invariant v (i + j + 1)).2 i j (by omega) (by omega) hij

/-- 每個輸出不是零向量就是單位向量。 -/
theorem gs_zero_or_unit (v : Nat → Vec n) (i : Nat) :
    gs v i = vzero ∨ dot (gs v i) (gs v i) = 1 :=
  (gs_invariant v (i + 1)).1 i (by omega)

/-! ## 張成空間的保持 -/

/-- 前 `k` 個輸出都在 `span{v₀, …, v_{k-1}}` 中。 -/
theorem gs_mem_span_aux (v : Nat → Vec n) :
    ∀ k, ∀ j, j < k → InSpan v k (gs v j)
  | 0, _, hj => by omega
  | k + 1, j, hj => by
    by_cases hjk : j = k
    · subst hjk
      rw [gs_eq_normalize_residual]
      apply mem_span_smul
      unfold gsResidual
      apply mem_span_sub
      · exact mem_span_self (by omega)
      · apply mem_span_mono (k := j) (m := j + 1) (by omega)
        apply comb_mem_span
        intro t ht
        exact gs_mem_span_aux v j t ht
    · exact mem_span_mono (by omega) (gs_mem_span_aux v k j (by omega))


/-- **`gs v k ∈ span{v₀, …, v_k}`**（輸出在輸入張成的空間中）。 -/
theorem gs_mem_span (v : Nat → Vec n) (k : Nat) :
    InSpan v (k + 1) (gs v k) :=
  gs_mem_span_aux v (k + 1) k (by omega)

/-- **`v k ∈ span{gs v 0, …, gs v k}`**（輸入在輸出張成的空間中）。 -/
theorem mem_span_gs (v : Nat → Vec n) (k : Nat) :
    InSpan (gs v) (k + 1) (v k) := by
  have hv : v k = vadd (gsResidual v k)
      (comb (fun j => dot (v k) (gs v j)) (gs v) k) := by
    funext t
    show v k t = (v k t - comb (fun j => dot (v k) (gs v j)) (gs v) k t)
      + comb (fun j => dot (v k) (gs v j)) (gs v) k t
    grind
  rw [hv]
  apply mem_span_add
  · cases em (gsResidual v k = vzero) with
    | inl h0 => rw [h0]; exact mem_span_zero _ _
    | inr h0 =>
      have hr : gsResidual v k = vsmul (norm (gsResidual v k)) (gs v k) := by
        rw [gs_eq_normalize_residual]
        exact (smul_normalize h0).symm
      rw [hr]
      exact mem_span_smul _ (mem_span_self (by omega))
  · apply mem_span_mono (k := k) (m := k + 1) (by omega)
    apply comb_mem_span
    intro j hj
    exact mem_span_mono (k := j + 1) (m := k) (by omega)
      (mem_span_self (by omega))

/-- **張成空間保持**：`span{v₀, …, v_{k-1}} = span{gs v 0, …, gs v (k-1)}`。 -/
theorem span_gs_iff (v : Nat → Vec n) (k : Nat) (x : Vec n) :
    InSpan v k x ↔ InSpan (gs v) k x := by
  constructor
  · rintro ⟨c, rfl⟩
    apply comb_mem_span
    intro j hj
    exact mem_span_mono (k := j + 1) (m := k) (by omega) (mem_span_gs v j)
  · rintro ⟨c, rfl⟩
    apply comb_mem_span
    intro j hj
    exact mem_span_mono (k := j + 1) (m := k) (by omega) (gs_mem_span v j)

/-- 殘差全非零（線性獨立）時，**Gram–Schmidt 輸出是標準正交族**。 -/
theorem gs_orthonormal_of_residual_ne {v : Nat → Vec n}
    (h : ∀ k, gsResidual v k ≠ vzero) : Orthonormal (gs v) := by
  intro i j
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]; exact gs_unit (h i)
  · rw [ite_eq_right hij]; exact gs_orth v hij

/-- 線性獨立時，`span{v₀, …, v_{k-1}}` 中的向量以內積為座標展開：
`x = Σ_{i<k} ⟨x, gs v i⟩ (gs v i)`。 -/
theorem expand_gs {v : Nat → Vec n} (h : ∀ k, gsResidual v k ≠ vzero)
    {x : Vec n} {k : Nat} (hx : InSpan v k x) :
    x = comb (fun i => dot x (gs v i)) (gs v) k :=
  expand_of_mem_span (gs_orthonormal_of_residual_ne h)
    ((span_gs_iff v k x).mp hx)

end GramSchmidt

end Minilib
