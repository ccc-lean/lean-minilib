/-
# Minilib.Limits

ε-δ 極限、導數與連續性。**本層零公理**，也**不需要完備性**（完備性只在 `RealAnalysis` 用到）。

- **極限與連續**對任意**帶距離的空間** `X`（`DistSpace X F`，距離取值在有序域 `F`）上的函數
  `X → F` 成立（v0.38 起；之前只支援 `F → F`）。有序域 `F` 本身是距離空間（`dist x y = |x − y|`）。
- **導數**仍是一維的 `F → F`：差商 `(f x − f a)/(x − a)` 只在一維有意義。
- 極限唯一性需要「`a` 不是孤立點」（`NotIsolated`）；在 `F` 上自動成立，所以 `lim_unique` 照舊可用。

內容：`TendsTo`（極限的代數與唯一性、合成）、`HasDerivAt`（和、積、合成＝鏈式法則）、
Fermat 引理、`ContinuousAt`／`ContinuousOn`。
-/

import Minilib.Order

set_option autoImplicit false

namespace Minilib

/-- **帶距離的空間**：一個取值在線性有序域 `F` 的距離函數。
    極限與連續的定理只用到「`dist x a < δ`」這個形狀，**不需要任何距離公理**
    （對稱、三角不等式都用不到；唯一性另以 `NotIsolated` 處理），
    所以類別只有一個欄位、不帶公理，實例也不會把額外的公理帶進定理。 -/
class DistSpace (X : Type) (F : outParam Type) [LinearOrderedField F] where
  dist : X → X → F

namespace LinearOrderedField

open Ring CommRing Field DistSpace

variable {F : Type} [LinearOrderedField F]

attribute [local instance] Classical.propDecidable

/-! ### 距離空間 -/

/-- 有序域本身是距離空間：`dist x y = |x − y|`。 -/
noncomputable instance instDistSpaceSelf : DistSpace F F where
  dist x y := abs (x - y)

theorem dist_eq_abs (x y : F) : dist x y = abs (x - y) := rfl

variable {X : Type} [DistSpace X F]

/-! ### 極限（第 1 步） -/

/-- ε-δ 極限：`f x → L` 當 `x → a`。 -/
def TendsTo (f : X → F) (a : X) (L : F) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x, x ≠ a → dist x a < δ → abs (f x - L) < ε

/-- 常函數的極限。 -/
theorem lim_const (c : F) (a : X) : TendsTo (fun _ : X => c) a c := by
  intro ε hε
  refine ⟨1, zero_lt_one, ?_⟩
  intro x _ _
  show abs (c - c) < ε
  rw [Ring.sub_self, abs_of_nonneg (le_refl 0)]
  exact hε

/-- 極限對加法封閉（ε/2 與 `min`）。 -/
theorem lim_add {f g : X → F} {a : X} {L M : F}
    (hf : TendsTo f a L) (hg : TendsTo g a M) :
    TendsTo (fun x => f x + g x) a (L + M) := by
  intro ε hε
  have hh : 0 < half ε := half_pos hε
  cases hf (half ε) hh with
  | intro δ1 h1 =>
    cases hg (half ε) hh with
    | intro δ2 h2 =>
      refine ⟨min δ1 δ2, lt_min h1.left h2.left, ?_⟩
      intro x hx hd
      have hd1 : dist x a < δ1 := lt_of_lt_of_le hd (min_le_left δ1 δ2)
      have hd2 : dist x a < δ2 := lt_of_lt_of_le hd (min_le_right δ1 δ2)
      have hfε : abs (f x - L) < half ε := h1.right x hx hd1
      have hgε : abs (g x - M) < half ε := h2.right x hx hd2
      have hsum : abs (f x - L) + abs (g x - M) < half ε + half ε :=
        add_lt_add_of_lt_of_le hfε (le_of_lt hgε)
      rw [half_add] at hsum
      have htri : abs (f x + g x - (L + M)) ≤
          abs (f x - L) + abs (g x - M) := by
        rw [CommRing.add_sub_add]
        exact abs_triangle (f x - L) (g x - M)
      exact lt_of_le_of_lt htri hsum

/-- 極限對取負封閉。 -/
theorem lim_neg {f : X → F} {a : X} {L : F} (hf : TendsTo f a L) :
    TendsTo (fun x => -f x) a (-L) := by
  intro ε hε
  cases hf ε hε with
  | intro δ hδ =>
    refine ⟨δ, hδ.left, ?_⟩
    intro x hx hd
    have hx' := hδ.right x hx hd
    have heq : -f x - -L = -(f x - L) := by
      rw [Ring.neg_sub, Ring.sub_eq_add_neg, Ring.neg_neg]
    rw [heq, abs_neg]
    exact hx'

/-- 極限對乘法封閉（局部有界＋兩個 ε/2）。 -/
theorem lim_mul {f g : X → F} {a : X} {L M : F}
    (hf : TendsTo f a L) (hg : TendsTo g a M) :
    TendsTo (fun x => f x * g x) a (L * M) := by
  intro ε hε
  have hKpos : 0 < abs M + 1 := lt_of_le_of_lt (abs_nonneg M) (lt_add_one (abs M))
  have hK'pos : 0 < abs L + 1 := lt_of_le_of_lt (abs_nonneg L) (lt_add_one (abs L))
  have hεf : 0 < half ε / (abs M + 1) := div_pos (half_pos hε) hKpos
  have hεg : 0 < half ε / (abs L + 1) := div_pos (half_pos hε) hK'pos
  cases hf (half ε / (abs M + 1)) hεf with
  | intro δ1 h1 =>
    cases hg (half ε / (abs L + 1)) hεg with
    | intro δ2 h2 =>
      cases hg 1 zero_lt_one with
      | intro δ0 h0 =>
        refine ⟨min δ0 (min δ1 δ2),
          lt_min h0.left (lt_min h1.left h2.left), ?_⟩
        intro x hx hd
        have hd0 : dist x a < δ0 :=
          lt_of_lt_of_le hd (min_le_left δ0 (min δ1 δ2))
        have hd12 : dist x a < min δ1 δ2 :=
          lt_of_lt_of_le hd (min_le_right δ0 (min δ1 δ2))
        have hd1 : dist x a < δ1 :=
          lt_of_lt_of_le hd12 (min_le_left δ1 δ2)
        have hd2 : dist x a < δ2 :=
          lt_of_lt_of_le hd12 (min_le_right δ1 δ2)
        have hgM1 : abs (g x - M) < 1 := h0.right x hx hd0
        have hfx : abs (f x - L) < half ε / (abs M + 1) := h1.right x hx hd1
        have hgx : abs (g x - M) < half ε / (abs L + 1) := h2.right x hx hd2
        have hgK : abs (g x) ≤ abs M + 1 := by
          have htri : abs (g x) ≤ abs (g x - M) + abs M := by
            calc abs (g x) = abs ((g x - M) + M) :=
                  congrArg abs (Ring.sub_add_cancel (g x) M).symm
              _ ≤ abs (g x - M) + abs M := abs_triangle _ _
          have hlt : abs (g x - M) + abs M < 1 + abs M :=
            add_lt_add_right hgM1 (abs M)
          have hh := lt_of_le_of_lt htri hlt
          rw [Ring.add_comm 1 (abs M)] at hh
          exact le_of_lt hh
        have hterm1 : abs (f x - L) * abs (g x) < half ε := by
          have hle : abs (f x - L) * abs (g x) ≤
              abs (f x - L) * (abs M + 1) :=
            mul_le_mul_left hgK (abs (f x - L)) (abs_nonneg (f x - L))
          have hlt : abs (f x - L) * (abs M + 1) <
              (half ε / (abs M + 1)) * (abs M + 1) :=
            mul_lt_mul_right hfx hKpos
          have hh := lt_of_le_of_lt hle hlt
          rwa [div_mul_cancel (half ε) (abs M + 1) (Ne.symm hKpos.right)] at hh
        have hterm2 : abs L * abs (g x - M) < half ε := by
          have hLK : abs L ≤ abs L + 1 := le_add_of_nonneg_right zero_le_one
          have hle : abs L * abs (g x - M) ≤
              (abs L + 1) * abs (g x - M) :=
            mul_le_mul_right hLK (abs_nonneg (g x - M))
          have hlt : (abs L + 1) * abs (g x - M) <
              (abs L + 1) * (half ε / (abs L + 1)) :=
            mul_lt_mul_left hgx hK'pos
          have hh := lt_of_le_of_lt hle hlt
          rwa [CommRing.mul_comm (abs L + 1) (half ε / (abs L + 1)),
            div_mul_cancel (half ε) (abs L + 1) (Ne.symm hK'pos.right)] at hh
        have hdecomp : f x * g x - L * M =
            (f x - L) * g x + L * (g x - M) := by
          rw [Ring.sub_mul, Ring.mul_sub, Ring.sub_add_sub_cancel]
        have htri : abs (f x * g x - L * M) ≤
            abs (f x - L) * abs (g x) + abs L * abs (g x - M) := by
          calc abs (f x * g x - L * M)
              = abs ((f x - L) * g x + L * (g x - M)) := by rw [hdecomp]
            _ ≤ abs ((f x - L) * g x) + abs (L * (g x - M)) :=
                abs_triangle _ _
            _ = abs (f x - L) * abs (g x) + abs L * abs (g x - M) := by
                rw [abs_mul, abs_mul]
        have hsum : abs (f x - L) * abs (g x) + abs L * abs (g x - M) < ε := by
          have hh := add_lt_add_of_lt_of_le hterm1 (le_of_lt hterm2)
          rwa [half_add] at hh
        exact lt_of_le_of_lt htri hsum

/-- 恆等函數的極限。 -/
theorem lim_id (a : F) : TendsTo (fun x : F => x) a a := by
  intro ε hε
  exact ⟨ε, hε, fun x _ h => h⟩

/-- 極限對減法封閉。 -/
theorem lim_sub {f g : X → F} {a : X} {L M : F}
    (hf : TendsTo f a L) (hg : TendsTo g a M) :
    TendsTo (fun x => f x - g x) a (L - M) := by
  have h := lim_add hf (lim_neg hg)
  simpa [Ring.sub_eq_add_neg] using h

/-- `x → a` 時 `x - a → 0`。 -/
theorem lim_sub_id (a : F) : TendsTo (fun x => x - a) a 0 := by
  have h := lim_sub (lim_id a) (lim_const a a)
  simpa [Ring.sub_self] using h

/-- 極限合成：若 `h` 在 `b` 的值恰為 `L`，則 `h ∘ f → L`。 -/
theorem tendsTo_comp {f : X → F} {h : F → F} {a : X} {b L : F}
    (hf : TendsTo f a b) (hh : TendsTo h b L) (hval : h b = L) :
    TendsTo (fun x => h (f x)) a L := by
  intro ε hε
  cases hh ε hε with
  | intro δ hδ =>
    cases hf δ hδ.left with
    | intro η hη =>
      refine ⟨η, hη.left, ?_⟩
      intro x hx hxd
      have hfy : abs (f x - b) < δ := hη.right x hx hxd
      cases em (f x = b) with
      | inl heq =>
        change abs (h (f x) - L) < ε
        rw [heq, hval, Ring.sub_self, abs_of_nonneg (le_refl 0)]
        exact hε
      | inr hne =>
        exact hδ.right (f x) hne hfy

/-- 極限的函數替換（在 `a` 之外相等）。 -/
theorem tendsTo_congr {f g : X → F} {a : X} {L : F}
    (h : ∀ x, x ≠ a → f x = g x) (hf : TendsTo f a L) :
    TendsTo g a L := by
  intro ε hε
  cases hf ε hε with
  | intro δ hδ =>
    refine ⟨δ, hδ.left, ?_⟩
    intro x hx hd
    have hx' := hδ.right x hx hd
    rwa [h x hx] at hx'

/-- **正極限的最終正性**：若 `f → L > 0`，則在 `a` 附近 `f > 0`。 -/
theorem tendsTo_eventually_pos {f : X → F} {a : X} {L : F}
    (hL : 0 < L) (hf : TendsTo f a L) :
    ∃ δ, 0 < δ ∧ ∀ x, x ≠ a → dist x a < δ → 0 < f x := by
  have hhalf : 0 < half L := half_pos hL
  cases hf (half L) hhalf with
  | intro δ hδ =>
    refine ⟨δ, hδ.left, ?_⟩
    intro x hx hd
    have hlt : abs (f x - L) < half L := hδ.right x hx hd
    have hle : -(half L) ≤ f x - L := (abs_le.mp (le_of_lt hlt)).left
    have hLhalf : L - half L = half L := by
      apply Ring.add_right_cancel (L - half L) (half L) (half L)
      rw [Ring.sub_add_cancel]
      exact (half_add L).symm
    have hge : half L ≤ f x := by
      have hh := add_le_add_right hle L
      rw [Ring.add_comm (-(half L)) L, ← Ring.sub_eq_add_neg,
        Ring.sub_add_cancel, hLhalf] at hh
      exact hh
    exact lt_of_lt_of_le hhalf hge

/-- `a` 不是孤立點：任意近處都有異於 `a` 的點（極限唯一性需要）。 -/
def NotIsolated (F : Type) [LinearOrderedField F] {X : Type} [DistSpace X F] (a : X) : Prop :=
  ∀ δ : F, 0 < δ → ∃ x, x ≠ a ∧ dist x a < δ

/-- 有序域中沒有孤立點（取 `a + δ/2`）。 -/
theorem notIsolated_self (a : F) : NotIsolated F a := by
  intro δ hδ
  have hδhalf : 0 < half δ := half_pos hδ
  refine ⟨a + half δ, ?_, ?_⟩
  · intro heq
    have hh : a + half δ = a + 0 := by rw [heq, Ring.add_zero]
    exact absurd (Ring.add_left_cancel a (half δ) 0 hh) (Ne.symm hδhalf.right)
  · show abs (a + half δ - a) < δ
    have hxa : a + half δ - a = half δ := by
      apply Ring.add_right_cancel (a := a)
      rw [Ring.sub_add_cancel, Ring.add_comm (half δ) a]
    rw [hxa, abs_of_nonneg (le_of_lt hδhalf)]
    exact half_lt_self hδ

/-- 只在 `a` 附近相等就能替換函數。 -/
theorem tendsTo_congr_near {f g : X → F} {a : X} {L : F} {δ0 : F} (hδ0 : 0 < δ0)
    (h : ∀ x, x ≠ a → dist x a < δ0 → f x = g x) (hf : TendsTo f a L) : TendsTo g a L := by
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := hf ε hε
  refine ⟨min δ δ0, lt_min hδ hδ0, fun x hx hd => ?_⟩
  rw [← h x hx (lt_of_lt_of_le hd (min_le_right _ _))]
  exact hb x hx (lt_of_lt_of_le hd (min_le_left _ _))

/-- **倒數的極限**：`g → L ≠ 0` ⇒ `1/g → 1/L`。
    在 `a` 附近 `|g| > |L|/2`，於是 `|1/g − 1/L| = |g − L|/(|g||L|) ≤ |g − L|·(|L|/2)⁻¹|L|⁻¹`。 -/
theorem lim_inv {g : X → F} {a : X} {L : F} (hg : TendsTo g a L) (hL : L ≠ 0) :
    TendsTo (fun x => inv (g x)) a (inv L) := by
  intro ε hε
  have hA : 0 < abs L := abs_pos_of_ne hL
  have hH : 0 < half (abs L) := half_pos hA
  obtain ⟨δ1, hδ1, h1⟩ := hg (half (abs L)) hH
  obtain ⟨δ2, hδ2, h2⟩ := hg (ε * abs L * half (abs L)) (mul_pos (mul_pos hε hA) hH)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun x hx hd => ?_⟩
  have e1 := h1 x hx (lt_of_lt_of_le hd (min_le_left _ _))
  have e2 := h2 x hx (lt_of_lt_of_le hd (min_le_right _ _))
  -- `|g x| > |L|/2`
  have hgx : half (abs L) < abs (g x) := by
    have htri : abs L ≤ abs (g x - L) + abs (g x) := by
      have e : L = -(g x - L) + g x := by ring_ac_cancel_left (g x)
      calc abs L = abs (-(g x - L) + g x) := by rw [← e]
        _ ≤ abs (-(g x - L)) + abs (g x) := abs_triangle _ _
        _ = abs (g x - L) + abs (g x) := by rw [abs_neg]
    have h3 := lt_of_le_of_lt htri (add_lt_add_right e1 (abs (g x)))
    have h4 : half (abs L) + half (abs L) < half (abs L) + abs (g x) := by
      rw [half_add]; exact h3
    exact lt_of_add_lt_add_left h4
  have hgpos : 0 < abs (g x) := lt_trans hH hgx
  have hgne : g x ≠ 0 := fun h0 => (Ne.symm hgpos.right) (by rw [h0, abs_of_nonneg (le_refl 0)])
  show abs (inv (g x) - inv L) < ε
  rw [inv_sub_inv hgne hL, abs_mul, abs_neg, abs_mul, abs_inv hgne, abs_inv hL]
  have hle : inv (abs (g x)) ≤ inv (half (abs L)) := inv_le_inv hH (le_of_lt hgx)
  have hK : 0 < inv (half (abs L)) * inv (abs L) := mul_pos (inv_pos hH) (inv_pos hA)
  have s1 : abs (g x - L) * (inv (abs (g x)) * inv (abs L))
      ≤ abs (g x - L) * (inv (half (abs L)) * inv (abs L)) :=
    mul_le_mul_left (mul_le_mul_right hle (le_of_lt (inv_pos hA))) _ (abs_nonneg _)
  have s2 : abs (g x - L) * (inv (half (abs L)) * inv (abs L))
      < ε * abs L * half (abs L) * (inv (half (abs L)) * inv (abs L)) :=
    mul_lt_mul_right e2 hK
  have s3 : ε * abs L * half (abs L) * (inv (half (abs L)) * inv (abs L)) = ε := by
    have e : ε * abs L * half (abs L) * (inv (half (abs L)) * inv (abs L))
        = ε * (abs L * inv (abs L)) * (half (abs L) * inv (half (abs L))) := by ring_ac
    rw [e, Field.mul_inv_cancel _ (Ne.symm hA.right), Field.mul_inv_cancel _ (Ne.symm hH.right),
      mul_one, mul_one]
  rw [← s3]
  exact lt_of_le_of_lt s1 s2

/-- 若 `L < M`，則 `f` 不可能同時趨近 `L` 與 `M`（`a` 非孤立點）。 -/
theorem lim_lt_lim_false_of {f : X → F} {a : X} {L M : F} (ha : NotIsolated F a)
    (hLM : L < M) (hL : TendsTo f a L) (hM : TendsTo f a M) : False := by
  have hd : 0 < M - L := sub_pos hLM
  let ε : F := half (M - L)
  have hε : 0 < ε := half_pos hd
  have hεε : ε + ε = M - L := half_add (M - L)
  obtain ⟨δ1, h1⟩ := hL ε hε
  obtain ⟨δ2, h2⟩ := hM ε hε
  obtain ⟨x, hxne, hxd⟩ := ha (min δ1 δ2) (lt_min h1.left h2.left)
  have hLx : abs (f x - L) < ε := h1.right x hxne (lt_of_lt_of_le hxd (min_le_left δ1 δ2))
  have hMx : abs (f x - M) < ε := h2.right x hxne (lt_of_lt_of_le hxd (min_le_right δ1 δ2))
  have hupper0 : f x - L < ε :=
    lt_of_le_of_lt (le_abs_self (f x - L)) hLx
  have hupper : f x < L + ε := by
    have hh := add_lt_add_right hupper0 L
    rwa [Ring.sub_add_cancel, Ring.add_comm ε L] at hh
  have hMbound := abs_le.mp (le_of_lt hMx)
  have hlower : M - ε ≤ f x := by
    have hh := add_le_add_left hMbound.left M
    rw [Ring.add_comm M (f x - M), Ring.sub_add_cancel] at hh
    rwa [← Ring.sub_eq_add_neg] at hh
  have hLMeq : (L + ε) + ε = M := by
    rw [Ring.add_assoc L ε ε, hεε, Ring.add_comm L (M - L), Ring.sub_add_cancel]
  have hmid : L + ε = M - ε := by
    rw [← hLMeq, Ring.add_sub_cancel]
  have hcontra : M - ε < M - ε :=
    lt_of_le_of_lt hlower (by rw [hmid] at hupper; exact hupper)
  exact lt_irrefl (M - ε) hcontra

/-- 一維版本（有序域上自動非孤立）。 -/
theorem lim_lt_lim_false {f : F → F} {a L M : F}
    (hLM : L < M) (hL : TendsTo f a L) (hM : TendsTo f a M) : False :=
  lim_lt_lim_false_of (notIsolated_self a) hLM hL hM

/-- **極限唯一**（`a` 非孤立點）。 -/
theorem lim_unique_of {f : X → F} {a : X} {L M : F} (ha : NotIsolated F a)
    (hL : TendsTo f a L) (hM : TendsTo f a M) : L = M := by
  cases le_total L M with
  | inl hle =>
    cases em (L = M) with
    | inl heq => exact heq
    | inr hne => exact False.elim (lim_lt_lim_false_of ha ⟨hle, hne⟩ hL hM)
  | inr hle =>
    cases em (M = L) with
    | inl heq => exact heq.symm
    | inr hne => exact False.elim (lim_lt_lim_false_of ha ⟨hle, hne⟩ hM hL)

/-- 極限唯一（一維）。 -/
theorem lim_unique {f : F → F} {a L M : F}
    (hL : TendsTo f a L) (hM : TendsTo f a M) : L = M :=
  lim_unique_of (notIsolated_self a) hL hM

/-- **夾擠定理**：`f ≤ g ≤ h`（在 `a` 之外），`f → L` 且 `h → L` ⇒ `g → L`。 -/
theorem tendsTo_squeeze {f g h : X → F} {a : X} {L : F}
    (hfg : ∀ x, x ≠ a → f x ≤ g x) (hgh : ∀ x, x ≠ a → g x ≤ h x)
    (hf : TendsTo f a L) (hh : TendsTo h a L) : TendsTo g a L := by
  intro ε hε
  obtain ⟨δ1, hδ1, h1⟩ := hf ε hε
  obtain ⟨δ2, hδ2, h2⟩ := hh ε hε
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun x hx hd => ?_⟩
  have hlo := lt_of_abs_sub_lt_lo (h1 x hx (lt_of_lt_of_le hd (min_le_left _ _)))
  have hhi := lt_of_abs_sub_lt_hi (h2 x hx (lt_of_lt_of_le hd (min_le_right _ _)))
  exact abs_sub_lt_of_lt (lt_of_lt_of_le hlo (hfg x hx)) (lt_of_le_of_lt (hgh x hx) hhi)

/-! ### 導數（第 2 步） -/

/-- `f` 在 `a` 的導數為 `f'`（差商的 ε-δ 極限）。 -/
def HasDerivAt (f : F → F) (a f' : F) : Prop :=
  TendsTo (fun x => (f x - f a) / (x - a)) a f'

/-- 導數值可改寫成相等的式子。 -/
theorem deriv_eq_of {f : F → F} {a d d' : F} (h : HasDerivAt f a d) (e : d = d') :
    HasDerivAt f a d' := e ▸ h

/-- 常函數導數為零。 -/
theorem deriv_const (c a : F) : HasDerivAt (fun _ => c) a 0 := by
  unfold HasDerivAt
  apply tendsTo_congr (f := fun _ => (0 : F)) ?_ (lim_const 0 a)
  intro x _
  rw [Ring.sub_self, Field.div_eq_mul_inv, Ring.zero_mul]

/-- 恆等函數導數為一。 -/
theorem deriv_id (a : F) : HasDerivAt (fun x => x) a 1 := by
  unfold HasDerivAt
  apply tendsTo_congr (f := fun _ => (1 : F)) ?_ (lim_const 1 a)
  intro x hx
  exact (Field.div_self (x - a)
    (by intro h; exact hx (Ring.sub_eq_zero h))).symm

/-- 導數對加法封閉。 -/
theorem deriv_add {f g : F → F} {a f' g' : F}
    (hf : HasDerivAt f a f') (hg : HasDerivAt g a g') :
    HasDerivAt (fun x => f x + g x) a (f' + g') := by
  unfold HasDerivAt at *
  apply tendsTo_congr
    (f := fun x => (f x - f a) / (x - a) + (g x - g a) / (x - a)) ?_
    (lim_add hf hg)
  intro x _
  rw [CommRing.add_sub_add, Field.div_add_distrib]

/-- 可微 ⇒ 連續。 -/
theorem deriv_continuous {f : F → F} {a f' : F} (hf : HasDerivAt f a f') :
    TendsTo f a (f a) := by
  have hlin : TendsTo
      (fun x => f a + ((f x - f a) / (x - a)) * (x - a)) a
      (f a + f' * 0) :=
    lim_add (lim_const (f a) a) (lim_mul hf (lim_sub_id a))
  have hval : f a + f' * 0 = f a := by rw [Ring.mul_zero, Ring.add_zero]
  rw [hval] at hlin
  apply tendsTo_congr
    (f := fun x => f a + ((f x - f a) / (x - a)) * (x - a)) ?_ hlin
  intro x hx
  have hxa : x - a ≠ 0 := fun h => hx (Ring.sub_eq_zero h)
  rw [div_mul_cancel (f x - f a) (x - a) hxa]
  rw [Ring.add_comm (f a) (f x - f a), Ring.sub_add_cancel]

/-- 導數的乘法法則。 -/
theorem deriv_mul {f g : F → F} {a f' g' : F}
    (hf : HasDerivAt f a f') (hg : HasDerivAt g a g') :
    HasDerivAt (fun x => f x * g x) a (f' * g a + f a * g') := by
  have h1 : TendsTo (fun x => (f x - f a) / (x - a) * g x) a (f' * g a) :=
    lim_mul hf (deriv_continuous hg)
  have h2 : TendsTo (fun x => f a * ((g x - g a) / (x - a))) a (f a * g') :=
    lim_mul (lim_const (f a) a) hg
  have hsum := lim_add h1 h2
  apply tendsTo_congr
    (f := fun x => (f x - f a) / (x - a) * g x +
      f a * ((g x - g a) / (x - a))) ?_ hsum
  intro x _
  show (f x - f a) / (x - a) * g x + f a * ((g x - g a) / (x - a))
      = (f x * g x - f a * g a) / (x - a)
  have heq : f x * g x - f a * g a =
      (f x - f a) * g x + f a * (g x - g a) := by
    rw [Ring.sub_mul, Ring.mul_sub, Ring.sub_add_sub_cancel]
  rw [heq, Field.div_add_distrib, Field.mul_div_mul, Field.mul_div_assoc]

/-- 導數對取負封閉。 -/
theorem deriv_neg {f : F → F} {a f' : F} (hf : HasDerivAt f a f') :
    HasDerivAt (fun x => -f x) a (-f') := by
  apply tendsTo_congr (f := fun x => -((f x - f a) / (x - a))) ?_
    (lim_neg hf)
  intro x _
  show -((f x - f a) / (x - a)) = (-f x - -f a) / (x - a)
  have heq : -f x - -f a = -(f x - f a) := by
    rw [Ring.neg_sub, Ring.sub_eq_add_neg, Ring.neg_neg]
  rw [heq, Field.div_eq_mul_inv (f x - f a) (x - a),
    Field.div_eq_mul_inv (-(f x - f a)) (x - a), Ring.neg_mul]

/-- 導數對減法封閉。 -/
theorem deriv_sub {f g : F → F} {a f' g' : F}
    (hf : HasDerivAt f a f') (hg : HasDerivAt g a g') :
    HasDerivAt (fun x => f x - g x) a (f' - g') :=
  deriv_add hf (deriv_neg hg)

/-- 常數倍法則。 -/
theorem deriv_const_mul (c : F) {f : F → F} {a f' : F}
    (hf : HasDerivAt f a f') :
    HasDerivAt (fun x => c * f x) a (c * f') := by
  simpa [Ring.zero_mul, Ring.zero_add] using
    (deriv_mul (deriv_const c a) hf)

/-- 鏈式法則：`(g ∘ f)' = g'(f a) · f'(a)`。 -/
theorem deriv_comp {f g : F → F} {a f' g' : F}
    (hf : HasDerivAt f a f') (hg : HasDerivAt g (f a) g') :
    HasDerivAt (fun x => g (f x)) a (g' * f') := by
  let H : F → F := fun y =>
    if y = f a then g' else (g y - g (f a)) / (y - f a)
  have hHval : H (f a) = g' := by
    dsimp [H]
    rw [ite_eq_left (Eq.refl (f a))]
  have hH : TendsTo H (f a) g' := by
    apply tendsTo_congr (f := fun y => (g y - g (f a)) / (y - f a)) ?_ hg
    intro y hy
    dsimp [H]
    rw [ite_eq_right hy]
  have hcomp : TendsTo (fun x => H (f x)) a g' :=
    tendsTo_comp (deriv_continuous hf) hH hHval
  apply tendsTo_congr
    (f := fun x => H (f x) * ((f x - f a) / (x - a))) ?_
    (lim_mul hcomp hf)
  intro x hx
  show H (f x) * ((f x - f a) / (x - a)) =
      (g (f x) - g (f a)) / (x - a)
  cases em (f x = f a) with
  | inl heq =>
    rw [heq]
    dsimp [H]
    rw [ite_eq_left (Eq.refl (f a))]
    have h0 : (f a - f a) / (x - a) = 0 := by
      rw [Ring.sub_self, Field.div_eq_mul_inv, Ring.zero_mul]
    have h1 : (g (f a) - g (f a)) / (x - a) = 0 := by
      rw [Ring.sub_self, Field.div_eq_mul_inv, Ring.zero_mul]
    rw [h0, h1, Ring.mul_zero]
  | inr hne =>
    dsimp [H]
    rw [ite_eq_right hne]
    exact Field.div_mul_div_cancel (g (f x) - g (f a))
      (f x - f a) (x - a) (fun h => hne (Ring.sub_eq_zero h))

/-- **倒數的導數**：`(1/f)' = −f'/f²`（`f(a) ≠ 0`）。 -/
theorem deriv_inv {f : F → F} {a f' : F} (hf : HasDerivAt f a f') (ha : f a ≠ 0) :
    HasDerivAt (fun x => inv (f x)) a (-f' * (inv (f a) * inv (f a))) := by
  have hc : TendsTo f a (f a) := deriv_continuous hf
  -- 差商在 `a` 附近等於 `−[(f x − f a)/(x − a)] · (1/f x)(1/f a)`
  have hq : TendsTo (fun x => -((f x - f a) / (x - a)) * (inv (f x) * inv (f a))) a
      (-f' * (inv (f a) * inv (f a))) :=
    lim_mul (lim_neg hf) (lim_mul (lim_inv hc ha) (lim_const _ a))
  have hA : 0 < abs (f a) := abs_pos_of_ne ha
  obtain ⟨δ0, hδ0, h0⟩ := hc (abs (f a)) hA
  refine tendsTo_congr_near hδ0 (fun x hx hd => ?_) hq
  have hfx : f x ≠ 0 := fun h => by
    have := h0 x hx hd
    rw [h, Ring.sub_eq_add_neg, zero_add, abs_neg] at this
    exact lt_irrefl _ this
  show -((f x - f a) / (x - a)) * (inv (f x) * inv (f a)) = (inv (f x) - inv (f a)) / (x - a)
  rw [inv_sub_inv hfx ha, div_eq_mul_inv, div_eq_mul_inv]
  ring_ac

/-- **商的求導法則**：`(f/g)' = (f'g − fg')/g²`（`g(a) ≠ 0`）。 -/
theorem deriv_div {f g : F → F} {a f' g' : F} (hf : HasDerivAt f a f') (hg : HasDerivAt g a g')
    (ha : g a ≠ 0) :
    HasDerivAt (fun x => f x / g x) a ((f' * g a - f a * g') * (inv (g a) * inv (g a))) := by
  refine deriv_eq_of (deriv_mul hf (deriv_inv hg ha)) ?_
  have e : (f' * g a - f a * g') * (inv (g a) * inv (g a))
      = f' * (g a * inv (g a)) * inv (g a) + f a * (-g' * (inv (g a) * inv (g a))) := by ring_ac
  rw [e, Field.mul_inv_cancel _ ha, mul_one]

/-- **Fermat 引理**：內點取得局部極大且可微，則導數為零。 -/
theorem fermat {f : F → F} {c f' : F}
    (hmax : ∃ δ, 0 < δ ∧ ∀ y, abs (y - c) < δ → f y ≤ f c)
    (hf : HasDerivAt f c f') : f' = 0 := by
  refine by_contra fun hne => ?_
  have htri : f' < 0 ∨ 0 < f' := by
    cases le_total 0 f' with
    | inl h0 =>
      refine Or.inr ⟨h0, ?_⟩
      intro hz
      exact hne hz.symm
    | inr h0 =>
      cases em (f' = 0) with
      | inl heq => exact False.elim (hne heq)
      | inr hn => exact Or.inl ⟨h0, hn⟩
  let q : F → F := fun x => (f x - f c) / (x - c)
  have hq : TendsTo q c f' := hf
  cases hmax with
  | intro δ2 hδ2 =>
  cases htri with
  | inl hneg =>
    have hneg' : 0 < -f' := neg_pos_of_neg hneg
    have hqn : TendsTo (fun x => -q x) c (-f') := lim_neg hq
    cases tendsTo_eventually_pos hneg' hqn with
    | intro δ1 h1 =>
      let δ : F := min δ1 δ2
      have hδpos : 0 < δ := lt_min h1.left hδ2.left
      let x : F := c - half δ
      have hxsub : x - c = -(half δ) := by
        dsimp [x]
        rw [Ring.sub_eq_add_neg, Ring.sub_eq_add_neg]
        rw [Ring.add_assoc, Ring.add_comm (-half δ) (-c),
          ← Ring.add_assoc, Ring.add_right_neg, Ring.zero_add]
      have hxsubne : x - c ≠ 0 := by
        rw [hxsub]
        intro h0
        have hz : half δ = 0 := by
          rw [← Ring.neg_neg (half δ), h0, Ring.neg_zero]
        exact (half_pos hδpos).right hz.symm
      have hxne : x ≠ c := by
        intro heq
        exact hxsubne (by rw [heq, Ring.sub_self])
      have hxabs : abs (x - c) < δ := by
        rw [hxsub, abs_neg, abs_of_nonneg (le_of_lt (half_pos hδpos))]
        exact half_lt_self hδpos
      have hxd1 : abs (x - c) < δ1 :=
        lt_of_lt_of_le hxabs (min_le_left δ1 δ2)
      have hxd2 : abs (x - c) < δ2 :=
        lt_of_lt_of_le hxabs (min_le_right δ1 δ2)
      have hposq : 0 < -q x := h1.right x hxne hxd1
      have hqle : q x ≤ 0 := by
        have hh := neg_le_neg hposq.left
        rwa [Ring.neg_neg, Ring.neg_zero] at hh
      have hqne : q x ≠ 0 := by
        intro h0
        have hz : -q x = 0 := by rw [h0, Ring.neg_zero]
        exact hposq.right hz.symm
      have hqxneg : q x < 0 := ⟨hqle, hqne⟩
      have hxneg : x - c < 0 := by
        rw [hxsub]
        exact neg_neg_of_pos (half_pos hδpos)
      have hprod : 0 < q x * (x - c) := mul_pos_of_neg hqxneg hxneg
      have hsub : q x * (x - c) = f x - f c :=
        div_mul_cancel (f x - f c) (x - c) hxsubne
      rw [hsub] at hprod
      have hgt : f c < f x := by
        have hh := add_lt_add_right hprod (f c)
        rwa [Ring.zero_add, Ring.sub_add_cancel] at hh
      exact lt_irrefl (f c) (lt_of_lt_of_le hgt (hδ2.right x hxd2))
  | inr hpos =>
    cases tendsTo_eventually_pos hpos hq with
    | intro δ1 h1 =>
      let δ : F := min δ1 δ2
      have hδpos : 0 < δ := lt_min h1.left hδ2.left
      let x : F := c + half δ
      have hxsub : x - c = half δ := by
        dsimp [x]
        apply Ring.add_right_cancel (a := c)
        rw [Ring.sub_add_cancel, Ring.add_comm (half δ) c]
      have hxsubne : x - c ≠ 0 := by
        rw [hxsub]
        intro h0
        exact (half_pos hδpos).right h0.symm
      have hxne : x ≠ c := by
        intro heq
        exact hxsubne (by rw [heq, Ring.sub_self])
      have hxabs : abs (x - c) < δ := by
        rw [hxsub, abs_of_nonneg (le_of_lt (half_pos hδpos))]
        exact half_lt_self hδpos
      have hxd1 : abs (x - c) < δ1 :=
        lt_of_lt_of_le hxabs (min_le_left δ1 δ2)
      have hxd2 : abs (x - c) < δ2 :=
        lt_of_lt_of_le hxabs (min_le_right δ1 δ2)
      have hqx : 0 < q x := h1.right x hxne hxd1
      have hxpos : 0 < x - c := by rw [hxsub]; exact half_pos hδpos
      have hprod : 0 < q x * (x - c) := mul_pos hqx hxpos
      have hsub : q x * (x - c) = f x - f c :=
        div_mul_cancel (f x - f c) (x - c) hxsubne
      rw [hsub] at hprod
      have hgt : f c < f x := by
        have hh := add_lt_add_right hprod (f c)
        rwa [Ring.zero_add, Ring.sub_add_cancel] at hh
      exact lt_irrefl (f c) (lt_of_lt_of_le hgt (hδ2.right x hxd2))

/-- 全域上界在內點成為局部上界。 -/
theorem local_max_of_global {f : F → F} {a b c M : F}
    (hac : a < c) (hcb : c < b)
    (hM : ∀ y, a ≤ y → y ≤ b → f y ≤ M) (hcM : f c = M) :
    ∃ δ, 0 < δ ∧ ∀ y, abs (y - c) < δ → f y ≤ f c := by
  let δ : F := min (c - a) (b - c)
  have hδpos : 0 < δ := lt_min (sub_pos hac) (sub_pos hcb)
  refine ⟨δ, hδpos, ?_⟩
  intro y hy
  cases le_total c y with
  | inl hcy =>
    have h1 : y - c < δ := by
      rw [abs_of_nonneg (sub_nonneg hcy)] at hy
      exact hy
    have hyb : y < b := by
      have h2 := lt_of_lt_of_le h1 (min_le_right (c - a) (b - c))
      have h3 := add_lt_add_right h2 c
      have h4 : (y - c) + c = y := Ring.sub_add_cancel y c
      have h5 : (b - c) + c = b := Ring.sub_add_cancel b c
      rwa [h4, h5] at h3
    rw [hcM]
    exact hM y (le_trans a c y (le_of_lt hac) hcy) (le_of_lt hyb)
  | inr hyc =>
    have h1 : c - y < δ := by
      rw [abs_sub_of_le hyc] at hy
      exact hy
    have hay : a < y := by
      have h2 := lt_of_lt_of_le h1 (min_le_left (c - a) (b - c))
      exact lt_of_sub_lt_sub h2
    rw [hcM]
    exact hM y (le_of_lt hay) (le_trans y c b hyc (le_of_lt hcb))

/-! ### 連續性（第 5 步） -/

/-- 函數在 `a` 連續。 -/
def ContinuousAt (f : X → F) (a : X) : Prop :=
  TendsTo f a (f a)

/-- 函數在閉區間 `[a, b]` 上連續。 -/
def ContinuousOn (f : F → F) (a b : F) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ContinuousAt f x

/-- 常函數連續。 -/
theorem continuousAt_const (c : F) (a : X) : ContinuousAt (fun _ : X => c) a :=
  lim_const c a

/-- 恆等函數連續。 -/
theorem continuousAt_id (a : F) : ContinuousAt (fun x : F => x) a :=
  lim_id a

/-- 連續對加法封閉。 -/
theorem continuousAt_add {f g : X → F} {a : X}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x => f x + g x) a :=
  lim_add hf hg

/-- 連續對取負封閉。 -/
theorem continuousAt_neg {f : X → F} {a : X} (hf : ContinuousAt f a) :
    ContinuousAt (fun x => -f x) a :=
  lim_neg hf

/-- 連續對減法封閉。 -/
theorem continuousAt_sub {f g : X → F} {a : X}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x => f x - g x) a :=
  lim_sub hf hg

/-- 連續對乘法封閉。 -/
theorem continuousAt_mul {f g : X → F} {a : X}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x => f x * g x) a :=
  lim_mul hf hg

/-- 連續的常數倍。 -/
theorem continuousAt_const_mul (c : F) {f : X → F} {a : X}
    (hf : ContinuousAt f a) :
    ContinuousAt (fun x => c * f x) a :=
  lim_mul (lim_const c a) hf

/-- 連續的合成。 -/
theorem continuousAt_comp {f : X → F} {g : F → F} {a : X}
    (hf : ContinuousAt f a) (hg : ContinuousAt g (f a)) :
    ContinuousAt (fun x => g (f x)) a :=
  tendsTo_comp hf hg rfl

/-- 連續點的局部上界。 -/
theorem continuousAt_local_bound {f : X → F} {x : X}
    (hx : ContinuousAt f x) :
    ∃ δ, 0 < δ ∧ ∃ M, ∀ y, dist y x < δ → f y ≤ M := by
  cases hx 1 zero_lt_one with
  | intro δ hδ =>
    refine ⟨δ, hδ.left, abs (f x) + 1, ?_⟩
    intro y hy
    have hM : f x ≤ abs (f x) + 1 :=
      le_trans (f x) (abs (f x)) (abs (f x) + 1)
        (le_abs_self (f x)) (le_add_of_nonneg_right zero_le_one)
    cases em (y = x) with
    | inl hyx => rw [hyx]; exact hM
    | inr hyx =>
      have hlt : abs (f y - f x) < 1 := hδ.right y hyx hy
      have h1 : f y - f x < 1 := lt_of_le_of_lt (le_abs_self _) hlt
      have h2 : f y < f x + 1 := by
        have hh := add_lt_add_right h1 (f x)
        rw [Ring.sub_add_cancel, Ring.add_comm 1 (f x)] at hh
        exact hh
      exact le_of_lt (lt_of_lt_of_le h2
        (add_le_add_right (le_abs_self (f x)) 1))

/-- **局部正間隙**：若 `f x < M` 且 `f` 在 `x` 連續，則在 `x` 附近
    `f` 被某個嚴格小於 `M` 的常數 `C` 控制。 -/
theorem continuousAt_gap {f : X → F} {x : X} {M : F}
    (hx : ContinuousAt f x) (hxM : f x < M) :
    ∃ δ, 0 < δ ∧ ∃ C, C < M ∧ ∀ y, dist y x < δ → f y ≤ C := by
  have hpos : 0 < M - f x := sub_pos hxM
  have hhalf : 0 < half (M - f x) := half_pos hpos
  cases hx (half (M - f x)) hhalf with
  | intro δ hδ =>
    refine ⟨δ, hδ.left, f x + half (M - f x), ?_, ?_⟩
    · have hh := add_lt_add_left (half_lt_self hpos) (f x)
      rw [Ring.add_comm (f x) (M - f x), Ring.sub_add_cancel] at hh
      exact hh
    · intro y hy
      have hC : f x ≤ f x + half (M - f x) :=
        le_add_of_nonneg_right (le_of_lt hhalf)
      cases em (y = x) with
      | inl hyx => rw [hyx]; exact hC
      | inr hyx =>
        have hlt : abs (f y - f x) < half (M - f x) := hδ.right y hyx hy
        have h1 : f y - f x < half (M - f x) :=
          lt_of_le_of_lt (le_abs_self _) hlt
        have h2 : f y < f x + half (M - f x) := by
          have hh := add_lt_add_right h1 (f x)
          rw [Ring.sub_add_cancel, Ring.add_comm (half (M - f x)) (f x)] at hh
          exact hh
        exact le_of_lt h2

/-- 可微 ⇒ 連續。 -/
theorem continuousAt_of_deriv {f : F → F} {a f' : F}
    (hf : HasDerivAt f a f') : ContinuousAt f a :=
  deriv_continuous hf

/-- **反函數的導數**（局部版）：在 `f a` 附近 `f(g y) = y`、`g(f a) = a`、`g` 在 `f a` 連續、
    `f'(a) ≠ 0` ⇒ `g'(f a) = 1/f'(a)`。
    差商 `(g y − a)/(y − f a)` 等於 `f` 的差商在 `g y` 處的倒數；由 `f(g y) = y` 可知
    `y ≠ f a ⇒ g y ≠ a`，所以不必另設單射。只在 `f a` 附近成立即可（例如 `log` 只定義在正數上）。 -/
theorem deriv_inverse_local {f g : F → F} {a f' r : F} (hf : HasDerivAt f a f') (hf' : f' ≠ 0)
    (hr : 0 < r) (hfg : ∀ y, abs (y - f a) < r → f (g y) = y) (hga : g (f a) = a)
    (hgc : ContinuousAt g (f a)) : HasDerivAt g (f a) (inv f') := by
  have hne : ∀ y, y ≠ f a → abs (y - f a) < r → g y ≠ a :=
    fun y hy hyr h => hy (by rw [← hfg y hyr, h])
  -- `f` 的差商在 `g y` 處取值，當 `y → f a` 時趨近 `f'`
  have hcomp : TendsTo (fun y => (f (g y) - f a) / (g y - a)) (f a) f' := by
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := hf ε hε
    obtain ⟨η, hη, hc⟩ := hgc δ hδ
    refine ⟨min η r, lt_min hη hr, fun y hy hd => ?_⟩
    have h1 : abs (g y - a) < δ := by
      have := hc y hy (lt_of_lt_of_le hd (min_le_left _ _)); rwa [hga] at this
    exact hb (g y) (hne y hy (lt_of_lt_of_le hd (min_le_right _ _))) h1
  refine tendsTo_congr_near hr (fun y hy hyr => ?_) (lim_inv hcomp hf')
  have hd1 : g y - a ≠ 0 := fun h => hne y hy hyr (sub_eq_zero h)
  have hd2 : f (g y) - f a ≠ 0 := fun h => hy (by rw [← hfg y hyr]; exact sub_eq_zero h)
  show inv ((f (g y) - f a) / (g y - a)) = (g y - g (f a)) / (y - f a)
  rw [hga, ← div_eq_inv_div hd1 hd2, hfg y hyr]

/-- **反函數的導數**：`g` 是 `f` 的右反函數（`f(g y) = y`）、`g(f a) = a`、`g` 在 `f a` 連續、
    `f'(a) ≠ 0` ⇒ `g'(f a) = 1/f'(a)`。 -/
theorem deriv_inverse {f g : F → F} {a f' : F} (hf : HasDerivAt f a f') (hf' : f' ≠ 0)
    (hfg : ∀ y, f (g y) = y) (hga : g (f a) = a) (hgc : ContinuousAt g (f a)) :
    HasDerivAt g (f a) (inv f') :=
  deriv_inverse_local hf hf' zero_lt_one (fun y _ => hfg y) hga hgc

end LinearOrderedField

end Minilib
