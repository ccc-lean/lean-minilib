/-
# Minilib.Constructible

**尺規作圖數與三大作圖問題（倍立方、三等分角不可能）**。
**本層零新公理**（用到 `Real`／完備性／`em` 白名單），依賴
`ConstructiblePrep`（`ℚ` 子域、廣義塔律、二次擴張、基底抽取）與 `Pi`。

定義：**可作圖體** `ConstructibleField F` 是由 `ℚ` 出發、反覆 adjoining
非負元平方根（`quadExt`）得到的子域；**可作圖數** `Constructible x`
是屬於某個可作圖體的實數。這正是尺規作圖的代數刻劃
（作圖步驟產生的座標都在這樣的塔裡；反之塔中元素可用尺規作出——
後者是幾何敘述，本模組只做代數側，見檔尾誠實範圍）。

主結果：
- **可作圖體的次數是 2 的冪**（`constructibleField_degree`）：
  每步 adjoining 次數 1 或 2，塔律相乘。
- **三次擴張判準**（`not_constructible_of_cubic`）：若 `α³ = sα + t`
  （`s t ∈ ℚ`）且 `x³ - sx - t` 無有理根，則 `{1, α, α²}` 在 `ℚ` 上
  線性獨立、`ℚ(α)` 次數為 3；3 不整除 2 的冪，故 **`α` 不可作圖**。
- **倍立方不可能**（`not_constructible_cbrt2`）：`∛2` 不可作圖
  （`x³ - 2` 無有理根，由有理根定理）。
- **三等分角不可能**（`not_constructible_cos_pi_div_nine`）：
  `cos(π/3) = 1/2` 可作圖，但 `cos(π/9)`（20°）不可作圖
  （`2cos(π/9)` 滿足 `u³ - 3u - 1 = 0`，無有理根）。
-/

import Minilib.ConstructiblePrep
import Minilib.Pi

set_option autoImplicit false

namespace Minilib

namespace Constructible

open Ring CommRing Field Real FieldExt Matrix LinearOrderedField

attribute [local instance] Classical.propDecidable

/-! ## 可作圖體與可作圖數 -/

/-- **可作圖體**：由 `ℚ` 出發，反覆 adjoining 非負元的平方根得到的子域。 -/
inductive ConstructibleField : Subfield Real → Prop where
  | rat : ConstructibleField ratSubfield
  | adjoin {F : Subfield Real} (hF : ConstructibleField F)
      {x : Real} (hxF : x ∈ F) (hx : 0 ≤ x) :
      ConstructibleField (quadExt F hxF hx)

/-- **可作圖數**：屬於某個可作圖體的實數。 -/
def Constructible (x : Real) : Prop :=
  ∃ F : Subfield Real, ConstructibleField F ∧ x ∈ F

/-- 可作圖體包含 `ℚ`。 -/
theorem rat_subset_constructibleField {F : Subfield Real}
    (hF : ConstructibleField F) :
    ∀ a, a ∈ ratSubfield → a ∈ F := by
  induction hF with
  | rat => exact fun a ha => ha
  | adjoin hF hxF hx ih =>
    exact fun a ha => subset_quadExt _ hxF hx a (ih a ha)

/-- **可作圖體在 `ℚ` 上的次數是 2 的冪**。 -/
theorem constructibleField_degree {F : Subfield Real}
    (hF : ConstructibleField F) :
    ∃ m : Nat, HasDegree ratSubfield F.carrier (2 ^ m) := by
  induction hF with
  | rat => exact ⟨0, ⟨basis_one ratSubfield⟩⟩
  | adjoin hF hxF hx ih =>
    obtain ⟨m, hm⟩ := ih
    cases quadExt_degree _ hxF hx with
    | inl hdeg =>
      refine ⟨m, ?_⟩
      have h := tower_law_gen (rat_subset_constructibleField hF)
        (subset_quadExt _ hxF hx) hm hdeg
      rwa [Nat.mul_one] at h
    | inr hdeg =>
      refine ⟨m + 1, ?_⟩
      have h := tower_law_gen (rat_subset_constructibleField hF)
        (subset_quadExt _ hxF hx) hm hdeg
      rw [Nat.pow_succ]
      exact h

/-- **共同擴張**：兩個可作圖體都含在某個可作圖體中
（把第二個塔的 adjoining 步驟在第一個體上重做）。 -/
theorem exists_common_constructibleField {F G : Subfield Real}
    (hF : ConstructibleField F) (hG : ConstructibleField G) :
    ∃ H : Subfield Real, ConstructibleField H
      ∧ (∀ a, a ∈ F → a ∈ H) ∧ (∀ a, a ∈ G → a ∈ H) := by
  induction hG with
  | rat =>
    exact ⟨F, hF, fun a ha => ha, rat_subset_constructibleField hF⟩
  | adjoin hG hxG hx ih =>
    obtain ⟨H, hH, hFH, hGH⟩ := ih
    refine ⟨quadExt H (hGH _ hxG) hx, ConstructibleField.adjoin hH _ hx,
      fun a ha => subset_quadExt H _ hx a (hFH a ha),
      quadExt_mono hGH hxG (hGH _ hxG) hx⟩

/-- 有理數可作圖。 -/
theorem constructible_rat {x : Real} (hx : x ∈ ratSubfield) :
    Constructible x :=
  ⟨ratSubfield, ConstructibleField.rat, hx⟩

/-- **可作圖數的平方根可作圖**（非負時）。 -/
theorem constructible_sqrt {x : Real} (hx : Constructible x)
    (hx0 : 0 ≤ x) : Constructible (sqrt x) := by
  obtain ⟨F, hF, hxF⟩ := hx
  exact ⟨quadExt F hxF hx0, ConstructibleField.adjoin hF hxF hx0,
    sqrt_mem_quadExt F hxF hx0⟩

/-- 可作圖數對加法封閉。 -/
theorem constructible_add {x y : Real} (hx : Constructible x)
    (hy : Constructible y) : Constructible (x + y) := by
  obtain ⟨F, hF, hxF⟩ := hx
  obtain ⟨G, hG, hyG⟩ := hy
  obtain ⟨H, hH, hFH, hGH⟩ := exists_common_constructibleField hF hG
  exact ⟨H, hH, H.add_mem (hFH x hxF) (hGH y hyG)⟩

/-- 可作圖數對乘法封閉。 -/
theorem constructible_mul {x y : Real} (hx : Constructible x)
    (hy : Constructible y) : Constructible (x * y) := by
  obtain ⟨F, hF, hxF⟩ := hx
  obtain ⟨G, hG, hyG⟩ := hy
  obtain ⟨H, hH, hFH, hGH⟩ := exists_common_constructibleField hF hG
  exact ⟨H, hH, H.mul_mem (hFH x hxF) (hGH y hyG)⟩

/-- 可作圖數對取負封閉。 -/
theorem constructible_neg {x : Real} (hx : Constructible x) :
    Constructible (-x) := by
  obtain ⟨F, hF, hxF⟩ := hx
  exact ⟨F, hF, F.neg_mem hxF⟩

/-- 可作圖數對取逆封閉（非零時）。 -/
theorem constructible_inv {x : Real} (hx : Constructible x)
    (hx0 : x ≠ 0) : Constructible (Field.inv x) := by
  obtain ⟨F, hF, hxF⟩ := hx
  exact ⟨F, hF, F.inv_mem hxF hx0⟩

/-- **可作圖數落在某個次數為 2 的冪的體中**。 -/
theorem constructible_degree_pow_two {x : Real} (hx : Constructible x) :
    ∃ (F : Subfield Real) (m : Nat), x ∈ F
      ∧ HasDegree ratSubfield F.carrier (2 ^ m) := by
  obtain ⟨F, hF, hxF⟩ := hx
  obtain ⟨m, hm⟩ := constructibleField_degree hF
  exact ⟨F, m, hxF, hm⟩

/-! ## 三次擴張：`{1, α, α²}` 獨立與 `ℚ(α)` -/

/-- 三次族 `{1, α, α²}`。 -/
noncomputable def cubicVec (α : Real) : Fin 3 → Real :=
  fun i => if i = 0 then 1 else if i = 1 then α else α * α

/-- 三次族的組合展開。 -/
theorem combo_cubicVec (α : Real) (c : Fin 3 → Real) :
    combo (cubicVec α) c = c 0 + c 1 * α + c 2 * (α * α) := by
  unfold combo cubicVec
  rw [sumFin_three]
  simp only [ite_eq_left, ite_eq_right (show ¬((1 : Fin 3) = 0) by decide),
    ite_eq_right (show ¬((2 : Fin 3) = 0) by decide),
    ite_eq_right (show ¬((2 : Fin 3) = 1) by decide)]
  grind

/-- **三次獨立性**：`α³ = sα + t`（`s t ∈ ℚ`）且 `x³ - sx - t` 無有理根
⇒ `{1, α, α²}` 在 `ℚ` 上線性獨立。
若 `a + bα + cα² = 0`、`c ≠ 0`，則 `α² = pα + q`（`p q ∈ ℚ`），
代入 `α³` 得 `(p² + q - s)α + (pq - t) = 0`，故 `α ∈ ℚ`
或 `-p` 是有理根，皆矛盾。 -/
theorem cubic_indep {α s t : Real} (hα : α * α * α = s * α + t)
    (hs : s ∈ ratSubfield) (ht : t ∈ ratSubfield)
    (hroot : ∀ r : Real, r ∈ ratSubfield → r * r * r ≠ s * r + t) :
    LinIndep ratSubfield (cubicVec α) := by
  intro c hcF hc i
  rw [combo_cubicVec] at hc
  have ha : c 0 ∈ ratSubfield := hcF 0
  have hb : c 1 ∈ ratSubfield := hcF 1
  have hc2 : c 2 ∈ ratSubfield := hcF 2
  have hαQ : α ∉ ratSubfield := fun h => hroot α h hα
  have hc20 : c 2 = 0 := by
    cases em (c 2 = 0) with
    | inl h => exact h
    | inr h =>
      exfalso
      -- α² = pα + q，p q ∈ ℚ
      let p : Real := -c 1 * Field.inv (c 2)
      let q : Real := -c 0 * Field.inv (c 2)
      have hp : p ∈ ratSubfield :=
        ratSubfield.mul_mem (ratSubfield.neg_mem hb)
          (ratSubfield.inv_mem hc2 h)
      have hq : q ∈ ratSubfield :=
        ratSubfield.mul_mem (ratSubfield.neg_mem ha)
          (ratSubfield.inv_mem hc2 h)
      have hcc : c 2 * Field.inv (c 2) = 1 := Field.mul_inv_cancel _ h
      have hα2 : α * α = p * α + q := by grind
      -- α³ 兩種算法：(p²+q)α + pq = sα + t
      have hα3 : (p * p + q - s) * α = t - p * q := by
        have h1 : α * α * α = (p * p + q) * α + p * q := by grind
        grind
      cases em (p * p + q - s = 0) with
      | inl hcoef =>
        -- pq = t 且 q = s - p² ⇒ -p 是有理根
        have hpq : p * q = t := by grind
        apply hroot (-p) (ratSubfield.neg_mem hp)
        grind
      | inr hcoef =>
        -- α ∈ ℚ，矛盾
        apply hαQ
        have hαeq : α = (t - p * q) * Field.inv (p * p + q - s) := by
          have hkk : (p * p + q - s) * Field.inv (p * p + q - s) = 1 :=
            Field.mul_inv_cancel _ hcoef
          grind
        rw [hαeq]
        exact ratSubfield.mul_mem
          (ratSubfield.sub_mem ht (ratSubfield.mul_mem hp hq))
          (ratSubfield.inv_mem
            (ratSubfield.sub_mem
              (ratSubfield.add_mem (ratSubfield.mul_mem hp hp) hq) hs)
            hcoef)
  have hc10 : c 1 = 0 := by
    cases em (c 1 = 0) with
    | inl h => exact h
    | inr h =>
      exfalso
      apply hαQ
      have hαeq : α = -c 0 * Field.inv (c 1) := by
        have hcc : c 1 * Field.inv (c 1) = 1 := Field.mul_inv_cancel _ h
        grind
      rw [hαeq]
      exact ratSubfield.mul_mem (ratSubfield.neg_mem ha)
        (ratSubfield.inv_mem hb h)
  have hc00 : c 0 = 0 := by grind
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
    have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by
      have h := i.isLt
      omega
    cases hv with
    | inl h => exact Or.inl (Fin.ext h)
    | inr h =>
      cases h with
      | inl h => exact Or.inr (Or.inl (Fin.ext h))
      | inr h => exact Or.inr (Or.inr (Fin.ext h))
  cases hi with
  | inl h => rw [h]; exact hc00
  | inr h =>
    cases h with
    | inl h => rw [h]; exact hc10
    | inr h => rw [h]; exact hc20

/-- `ℚ(α)` 的載體：`{a + bα + cα² | a b c ∈ ℚ}`。 -/
def cubicCarrier (α : Real) : Set Real :=
  fun y => ∃ a b c : Real, a ∈ ratSubfield ∧ b ∈ ratSubfield
    ∧ c ∈ ratSubfield ∧ y = a + b * α + c * (α * α)

/-- `{1, α, α²}` 張成 `ℚ(α)` 載體（定義上）。 -/
theorem cubicVec_spans (α : Real) :
    Spans ratSubfield (cubicVec α) (cubicCarrier α) := by
  rintro y ⟨a, b, c, ha, hb, hc, rfl⟩
  refine ⟨fun i => if i = 0 then a else if i = 1 then b else c,
    fun i => by
      show (if i = 0 then a else if i = 1 then b else c) ∈ ratSubfield
      by_cases hi : i = 0
      · rw [ite_eq_left hi]; exact ha
      · rw [ite_eq_right hi]
        by_cases hi1 : i = 1
        · rw [ite_eq_left hi1]; exact hb
        · rw [ite_eq_right hi1]; exact hc, ?_⟩
  rw [combo_cubicVec]
  simp only [ite_eq_left, ite_eq_right (show ¬((1 : Fin 3) = 0) by decide),
    ite_eq_right (show ¬((2 : Fin 3) = 0) by decide),
    ite_eq_right (show ¬((2 : Fin 3) = 1) by decide)]

/-- 四元族組合展開（逆元論證用）。 -/
theorem combo_four {g : Fin 4 → Real} {c : Fin 4 → Real} :
    combo g c = c 0 * g 0 + c 1 * g 1 + c 2 * g 2 + c 3 * g 3 := by
  unfold combo
  show sumFin 3 (fun i => c i.castSucc * g i.castSucc)
      + c (Fin.last 3) * g (Fin.last 3) = _
  rw [sumFin_three]
  grind

/-- 四元族 `{1, y, yα, yα²}`（逆元論證用）。 -/
noncomputable def cubicFour (α y : Real) : Fin 4 → Real :=
  fun i => if i = 0 then 1 else if i = 1 then y
    else if i = 2 then y * α else y * (α * α)

/-- 四元族的取值。 -/
theorem cubicFour_apply (α y : Real) :
    cubicFour α y 0 = 1 ∧ cubicFour α y 1 = y
      ∧ cubicFour α y 2 = y * α ∧ cubicFour α y 3 = y * (α * α) := by
  refine ⟨ite_eq_left rfl, ?_, ?_, ?_⟩
  · show (if (1 : Fin 4) = 0 then (1 : Real)
      else if (1 : Fin 4) = 1 then y
      else if (1 : Fin 4) = 2 then y * α else y * (α * α)) = y
    rw [ite_eq_right (by decide), ite_eq_left rfl]
  · show (if (2 : Fin 4) = 0 then (1 : Real)
      else if (2 : Fin 4) = 1 then y
      else if (2 : Fin 4) = 2 then y * α else y * (α * α)) = y * α
    rw [ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left rfl]
  · show (if (3 : Fin 4) = 0 then (1 : Real)
      else if (3 : Fin 4) = 1 then y
      else if (3 : Fin 4) = 2 then y * α else y * (α * α)) = y * (α * α)
    rw [ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide)]

/-- `Fin 4` 指標分案。 -/
theorem fin_four_cases (i : Fin 4) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by
    have hlt := i.isLt
    omega
  cases hv with
  | inl h => exact Or.inl (Fin.ext h)
  | inr h =>
    cases h with
    | inl h => exact Or.inr (Or.inl (Fin.ext h))
    | inr h =>
      cases h with
      | inl h => exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      | inr h => exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

/-- **四元族獨立性**：`y ≠ 0` 且 `1 ∉ span_ℚ{y, yα, yα²}`
⇒ `{1, y, yα, yα²}` 在 `ℚ` 上獨立。 -/
theorem cubicFour_indep {α s t y : Real} (hα : α * α * α = s * α + t)
    (hs : s ∈ ratSubfield) (ht : t ∈ ratSubfield)
    (hroot : ∀ r : Real, r ∈ ratSubfield → r * r * r ≠ s * r + t)
    (hy0 : y ≠ 0)
    (h : ¬ ∃ u v w : Real, u ∈ ratSubfield ∧ v ∈ ratSubfield
      ∧ w ∈ ratSubfield ∧ u * y + v * (y * α) + w * (y * (α * α)) = 1) :
    LinIndep ratSubfield (cubicFour α y) := by
  intro d hdF hd i
  obtain ⟨hg0, hg1, hg2, hg3⟩ := cubicFour_apply α y
  rw [combo_four, hg0, hg1, hg2, hg3] at hd
  have hd0 : d 0 = 0 := by
    cases em (d 0 = 0) with
    | inl h0 => exact h0
    | inr h0 =>
      exfalso
      apply h
      refine ⟨-d 1 * Field.inv (d 0), -d 2 * Field.inv (d 0),
        -d 3 * Field.inv (d 0),
        ratSubfield.mul_mem (ratSubfield.neg_mem (hdF 1))
          (ratSubfield.inv_mem (hdF 0) h0),
        ratSubfield.mul_mem (ratSubfield.neg_mem (hdF 2))
          (ratSubfield.inv_mem (hdF 0) h0),
        ratSubfield.mul_mem (ratSubfield.neg_mem (hdF 3))
          (ratSubfield.inv_mem (hdF 0) h0), ?_⟩
      have hdd : d 0 * Field.inv (d 0) = 1 :=
        Field.mul_inv_cancel _ h0
      have hd' : d 1 * y + d 2 * (y * α) + d 3 * (y * (α * α))
          = -d 0 := by grind
      have hfact : (-d 1 * Field.inv (d 0)) * y
          + (-d 2 * Field.inv (d 0)) * (y * α)
          + (-d 3 * Field.inv (d 0)) * (y * (α * α))
          = -(d 1 * y + d 2 * (y * α) + d 3 * (y * (α * α)))
            * Field.inv (d 0) := by grind
      rw [hfact, hd']
      grind
  -- y·(d₁ + d₂α + d₃α²) = 0 ⇒ d₁ = d₂ = d₃ = 0
  have hfac : y * (d 1 + d 2 * α + d 3 * (α * α)) = 0 := by grind
  have hzero : d 1 + d 2 * α + d 3 * (α * α) = 0 :=
    (Field.mul_eq_zero _ _ hfac).elim (fun hcon => absurd hcon hy0) id
  have hindep := cubic_indep hα hs ht hroot
    (fun j => if j = 0 then d 1 else if j = 1 then d 2 else d 3)
    (fun j => by
      show (if j = 0 then d 1 else if j = 1 then d 2 else d 3)
        ∈ ratSubfield
      by_cases hj : j = 0
      · rw [ite_eq_left hj]; exact hdF 1
      · rw [ite_eq_right hj]
        by_cases hj1 : j = 1
        · rw [ite_eq_left hj1]; exact hdF 2
        · rw [ite_eq_right hj1]; exact hdF 3)
    (by
      rw [combo_cubicVec]
      simp only [ite_eq_left,
        ite_eq_right (show ¬((1 : Fin 3) = 0) by decide),
        ite_eq_right (show ¬((2 : Fin 3) = 0) by decide),
        ite_eq_right (show ¬((2 : Fin 3) = 1) by decide)]
      exact hzero)
  have hd1 : d 1 = 0 := by
    have h1 := hindep 0
    rwa [ite_eq_left rfl] at h1
  have hd2 : d 2 = 0 := by
    have h1 := hindep 1
    rwa [ite_eq_right (show ¬((1 : Fin 3) = 0) by decide),
      ite_eq_left rfl] at h1
  have hd3 : d 3 = 0 := by
    have h1 := hindep 2
    rwa [ite_eq_right (show ¬((2 : Fin 3) = 0) by decide),
      ite_eq_right (show ¬((2 : Fin 3) = 1) by decide)] at h1
  cases fin_four_cases i with
  | inl h => rw [h]; exact hd0
  | inr h =>
    cases h with
    | inl h => rw [h]; exact hd1
    | inr h =>
      cases h with
      | inl h => rw [h]; exact hd2
      | inr h => rw [h]; exact hd3

/-- **`ℚ(α)` 對取逆封閉**：`y = a + bα + cα² ≠ 0` 時 `y⁻¹` 仍在載體中。
論證：若 `1 ∉ span_ℚ{y, yα, yα²}`，則 `{1, y, yα, yα²}` 在 `ℚ` 上
獨立（`cubicFour_indep`），但四者都在被 `{1, α, α²}` 張成的載體中，
與維度不變性（`indep_le_of_spans`：4 ≤ 3）矛盾。
故 `1 = uy + vyα + wyα²`，`y⁻¹ = u + vα + wα²`。 -/
theorem cubicCarrier_inv_mem {α s t : Real} (hα : α * α * α = s * α + t)
    (hs : s ∈ ratSubfield) (ht : t ∈ ratSubfield)
    (hroot : ∀ r : Real, r ∈ ratSubfield → r * r * r ≠ s * r + t)
    {y : Real} (hy : y ∈ cubicCarrier α) (hy0 : y ≠ 0) :
    Field.inv y ∈ cubicCarrier α := by
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := hy
  -- yα、yα² 的展開（用 α³ = sα + t、α⁴ = sα² + tα）
  have hyα : (a + b * α + c * (α * α)) * α
      = c * t + (a + c * s) * α + b * (α * α) := by grind
  have hyα2 : (a + b * α + c * (α * α)) * (α * α)
      = b * t + (b * s + c * t) * α + (a + c * s) * (α * α) := by grind
  have hgmem : ∀ i, cubicFour α (a + b * α + c * (α * α)) i
      ∈ cubicCarrier α := by
    intro i
    obtain ⟨hg0, hg1, hg2, hg3⟩ :=
      cubicFour_apply α (a + b * α + c * (α * α))
    cases fin_four_cases i with
    | inl h =>
      rw [h, hg0]
      exact ⟨1, 0, 0, ratSubfield.one_mem, ratSubfield.zero_mem,
        ratSubfield.zero_mem, by grind⟩
    | inr h =>
      cases h with
      | inl h =>
        rw [h, hg1]
        exact ⟨a, b, c, ha, hb, hc, rfl⟩
      | inr h =>
        cases h with
        | inl h =>
          rw [h, hg2, hyα]
          exact ⟨c * t, a + c * s, b,
            ratSubfield.mul_mem hc ht,
            ratSubfield.add_mem ha (ratSubfield.mul_mem hc hs), hb, rfl⟩
        | inr h =>
          rw [h, hg3, hyα2]
          exact ⟨b * t, b * s + c * t, a + c * s,
            ratSubfield.mul_mem hb ht,
            ratSubfield.add_mem (ratSubfield.mul_mem hb hs)
              (ratSubfield.mul_mem hc ht),
            ratSubfield.add_mem ha (ratSubfield.mul_mem hc hs), rfl⟩
  -- 關鍵：1 在 span{y, yα, yα²} 中
  have hone : ∃ u v w : Real, u ∈ ratSubfield ∧ v ∈ ratSubfield
      ∧ w ∈ ratSubfield
      ∧ u * (a + b * α + c * (α * α))
        + v * ((a + b * α + c * (α * α)) * α)
        + w * ((a + b * α + c * (α * α)) * (α * α)) = 1 := by
    cases em (∃ u v w : Real, u ∈ ratSubfield ∧ v ∈ ratSubfield
        ∧ w ∈ ratSubfield
        ∧ u * (a + b * α + c * (α * α))
          + v * ((a + b * α + c * (α * α)) * α)
          + w * ((a + b * α + c * (α * α)) * (α * α)) = 1) with
    | inl h => exact h
    | inr h =>
      exfalso
      have hle := indep_le_of_spans hgmem
        (cubicFour_indep hα hs ht hroot hy0 h) (cubicVec_spans α)
      omega
  obtain ⟨u, v, w, hu, hv, hw, hone⟩ := hone
  exact ⟨u, v, w, hu, hv, hw, by
    apply Field.inv_eq_of_mul_eq_one
    grind⟩

/-- **`ℚ(α)` 子域**（`α³ = sα + t`、`s t ∈ ℚ`、無有理根時）。 -/
def cubicExt {α s t : Real} (hα : α * α * α = s * α + t)
    (hs : s ∈ ratSubfield) (ht : t ∈ ratSubfield)
    (hroot : ∀ r : Real, r ∈ ratSubfield → r * r * r ≠ s * r + t) :
    Subfield Real where
  carrier := cubicCarrier α
  zero_mem := ⟨0, 0, 0, ratSubfield.zero_mem, ratSubfield.zero_mem,
    ratSubfield.zero_mem, by grind⟩
  one_mem := ⟨1, 0, 0, ratSubfield.one_mem, ratSubfield.zero_mem,
    ratSubfield.zero_mem, by grind⟩
  add_mem := by
    rintro y z ⟨a, b, c, ha, hb, hc, rfl⟩ ⟨d, e, f, hd, he, hf, rfl⟩
    exact ⟨a + d, b + e, c + f, ratSubfield.add_mem ha hd,
      ratSubfield.add_mem hb he, ratSubfield.add_mem hc hf, by grind⟩
  neg_mem := by
    rintro y ⟨a, b, c, ha, hb, hc, rfl⟩
    exact ⟨-a, -b, -c, ratSubfield.neg_mem ha, ratSubfield.neg_mem hb,
      ratSubfield.neg_mem hc, by grind⟩
  mul_mem := by
    rintro y z ⟨a, b, c, ha, hb, hc, rfl⟩ ⟨d, e, f, hd, he, hf, rfl⟩
    refine ⟨a * d + (b * f + c * e) * t,
      a * e + b * d + (b * f + c * e) * s + c * f * t,
      a * f + b * e + c * d + c * f * s,
      ratSubfield.add_mem (ratSubfield.mul_mem ha hd)
        (ratSubfield.mul_mem
          (ratSubfield.add_mem (ratSubfield.mul_mem hb hf)
            (ratSubfield.mul_mem hc he)) ht),
      ratSubfield.add_mem
        (ratSubfield.add_mem
          (ratSubfield.add_mem (ratSubfield.mul_mem ha he)
            (ratSubfield.mul_mem hb hd))
          (ratSubfield.mul_mem
            (ratSubfield.add_mem (ratSubfield.mul_mem hb hf)
              (ratSubfield.mul_mem hc he)) hs))
        (ratSubfield.mul_mem (ratSubfield.mul_mem hc hf) ht),
      ratSubfield.add_mem
        (ratSubfield.add_mem
          (ratSubfield.add_mem (ratSubfield.mul_mem ha hf)
            (ratSubfield.mul_mem hb he))
          (ratSubfield.mul_mem hc hd))
        (ratSubfield.mul_mem (ratSubfield.mul_mem hc hf) hs), ?_⟩
    have hα4 : (α * α) * (α * α) = s * (α * α) + t * α := by grind
    clear hs ht hroot ha hb hc hd he hf
    have hexpand : (a + b * α + c * (α * α)) * (d + e * α + f * (α * α))
        = a * d + (a * e + b * d) * α + (a * f + b * e + c * d) * (α * α)
          + (b * f + c * e) * (α * α * α)
          + (c * f) * ((α * α) * (α * α)) := by grind
    rw [hexpand, hα, hα4]
    grind
  inv_mem := fun hy hy0 => cubicCarrier_inv_mem hα hs ht hroot hy hy0

/-- `ℚ ⊆ ℚ(α)`。 -/
theorem rat_subset_cubicExt {α s t : Real} (hα : α * α * α = s * α + t)
    (hs : s ∈ ratSubfield) (ht : t ∈ ratSubfield)
    (hroot : ∀ r : Real, r ∈ ratSubfield → r * r * r ≠ s * r + t) :
    ∀ a, a ∈ ratSubfield → a ∈ cubicExt hα hs ht hroot :=
  fun a ha => ⟨a, 0, 0, ha, ratSubfield.zero_mem, ratSubfield.zero_mem,
    by grind⟩

/-- `α ∈ ℚ(α)`。 -/
theorem alpha_mem_cubicExt {α s t : Real} (hα : α * α * α = s * α + t)
    (hs : s ∈ ratSubfield) (ht : t ∈ ratSubfield)
    (hroot : ∀ r : Real, r ∈ ratSubfield → r * r * r ≠ s * r + t) :
    α ∈ cubicExt hα hs ht hroot :=
  ⟨0, 1, 0, ratSubfield.zero_mem, ratSubfield.one_mem,
    ratSubfield.zero_mem, by grind⟩

/-- **`[ℚ(α) : ℚ] = 3`**，基底 `{1, α, α²}`。 -/
theorem cubicExt_degree_three {α s t : Real} (hα : α * α * α = s * α + t)
    (hs : s ∈ ratSubfield) (ht : t ∈ ratSubfield)
    (hroot : ∀ r : Real, r ∈ ratSubfield → r * r * r ≠ s * r + t) :
    HasDegree ratSubfield (cubicExt hα hs ht hroot).carrier 3 :=
  ⟨{ vec := cubicVec α
     mem := by
       intro i
       have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
         have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by
           have hlt := i.isLt
           omega
         cases hv with
         | inl h => exact Or.inl (Fin.ext h)
         | inr h =>
           cases h with
           | inl h => exact Or.inr (Or.inl (Fin.ext h))
           | inr h => exact Or.inr (Or.inr (Fin.ext h))
       cases hi with
       | inl h =>
         rw [h]
         show cubicVec α 0 ∈ cubicCarrier α
         unfold cubicVec
         rw [ite_eq_left rfl]
         exact ⟨1, 0, 0, ratSubfield.one_mem, ratSubfield.zero_mem,
           ratSubfield.zero_mem, by grind⟩
       | inr h =>
         cases h with
         | inl h =>
           rw [h]
           show cubicVec α 1 ∈ cubicCarrier α
           unfold cubicVec
           rw [ite_eq_right (show ¬((1 : Fin 3) = 0) by decide),
             ite_eq_left rfl]
           exact alpha_mem_cubicExt hα hs ht hroot
         | inr h =>
           rw [h]
           show cubicVec α 2 ∈ cubicCarrier α
           unfold cubicVec
           rw [ite_eq_right (show ¬((2 : Fin 3) = 0) by decide),
             ite_eq_right (show ¬((2 : Fin 3) = 1) by decide)]
           exact ⟨0, 0, 1, ratSubfield.zero_mem, ratSubfield.zero_mem,
             ratSubfield.one_mem, by grind⟩
     indep := cubic_indep hα hs ht hroot
     spans := cubicVec_spans α }⟩

/-- `2^m ≡ 1` 或 `2 (mod 3)`，特別地 3 不整除 `2^m`。 -/
theorem pow_two_mod_three (m : Nat) :
    ∃ r : Nat, 2 ^ m = 3 * r + 1 ∨ 2 ^ m = 3 * r + 2 := by
  induction m with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ m ih =>
    obtain ⟨r, hr⟩ := ih
    have h : 2 ^ (m + 1) = 2 * 2 ^ m := by
      rw [Nat.pow_succ]; omega
    cases hr with
    | inl hr => exact ⟨2 * r, Or.inr (by omega)⟩
    | inr hr => exact ⟨2 * r + 1, Or.inl (by omega)⟩

/-- **三次判準：滿足無有理根三次方程的數不可作圖**。
若 `α` 可作圖，落在次數 `2^m` 的體 `F` 中；`ℚ(α) ⊆ F` 且
`[ℚ(α):ℚ] = 3`，由基底抽取 `[F:ℚ(α)]` 有限，塔律給 `2^m = 3k`，
但 3 不整除 2 的冪，矛盾。 -/
theorem not_constructible_of_cubic {α s t : Real}
    (hα : α * α * α = s * α + t)
    (hs : s ∈ ratSubfield) (ht : t ∈ ratSubfield)
    (hroot : ∀ r : Real, r ∈ ratSubfield → r * r * r ≠ s * r + t) :
    ¬ Constructible α := by
  rintro ⟨F, hF, hαF⟩
  obtain ⟨m, hdegF⟩ := constructibleField_degree hF
  -- ℚ(α) ⊆ F
  have hKF : ∀ a, a ∈ cubicExt hα hs ht hroot → a ∈ F := by
    rintro a ⟨u, v, w, hu, hv, hw, rfl⟩
    have hratF := rat_subset_constructibleField hF
    exact F.add_mem (F.add_mem (hratF u hu)
      (F.mul_mem (hratF v hv) hαF))
      (F.mul_mem (hratF w hw) (F.mul_mem hαF hαF))
  -- F 在 ℚ(α) 上有基底（由 ℚ-基底抽取）
  let e := Classical.choice hdegF
  obtain ⟨k, f, hfindep, hfmem, hfspan⟩ :=
    exists_basis_of_spans (cubicExt hα hs ht hroot) (2 ^ m) e.vec
  have hdegFK : HasDegree (cubicExt hα hs ht hroot) F.carrier k := by
    refine ⟨{ vec := f
              mem := ?_
              indep := hfindep
              spans := ?_ }⟩
    · intro i
      obtain ⟨c, hcK, hc⟩ := hfmem i
      rw [← hc]
      unfold combo
      apply sumFin_mem
      intro j
      exact F.mul_mem (hKF _ (hcK j)) (e.mem j)
    · intro x hx
      obtain ⟨c, hcQ, hc⟩ := e.spans x hx
      exact hfspan x ⟨c, fun j =>
        rat_subset_cubicExt hα hs ht hroot _ (hcQ j), hc⟩
  have hdeg3k : HasDegree ratSubfield F.carrier (3 * k) :=
    tower_law_gen (rat_subset_cubicExt hα hs ht hroot) hKF
      (cubicExt_degree_three hα hs ht hroot) hdegFK
  have heq : 2 ^ m = 3 * k := degree_unique hdegF hdeg3k
  obtain ⟨r, hr⟩ := pow_two_mod_three m
  cases hr with
  | inl hr => omega
  | inr hr => omega

/-! ## 有理根排除：`x³ - 2` 與 `x³ - 3x - 1` 無有理根 -/

/-- 最低項表示的符號形式。 -/
theorem exists_lowest_sign {r : Real} (hr : r ∈ ratSubfield) :
    ∃ p : Int, ∃ q : Nat, q ≠ 0 ∧ Int.gcd p q = 1
      ∧ ((p = (p.natAbs : Int) ∧ r * natCast q = natCast p.natAbs)
        ∨ (p = -(p.natAbs : Int) ∧ r * natCast q = -natCast p.natAbs)) := by
  obtain ⟨p, q, hq, hgcd, hrq⟩ := exists_lowest hr
  refine ⟨p, q, hq, hgcd, ?_⟩
  cases em (0 ≤ p) with
  | inl hp =>
    rw [ite_eq_left hp] at hrq
    exact Or.inl ⟨by omega, hrq⟩
  | inr hp =>
    rw [ite_eq_right hp] at hrq
    exact Or.inr ⟨by omega, hrq⟩

/-- **`x³ = 2` 無有理根**（有理根定理：分子整除 2、分母整除 1）。 -/
theorem no_rat_cube_two (r : Real) (hr : r ∈ ratSubfield) :
    r * r * r ≠ 2 := by
  intro hcube
  obtain ⟨p, q, hq, hgcd, hsign⟩ := exists_lowest_sign hr
  have hmul : (r * natCast q) * (r * natCast q) * (r * natCast q)
      = 2 * (natCast q * natCast q * natCast q) := by grind
  cases hsign with
  | inl hsign =>
    obtain ⟨hp, hrq⟩ := hsign
    rw [hrq] at hmul
    have hNat : p.natAbs * p.natAbs * p.natAbs = 2 * (q * q * q) := by
      apply natCast_inj
      show natCast (p.natAbs * p.natAbs * p.natAbs)
          = natCast (2 * (q * q * q))
      rw [natCast_mul, natCast_mul, natCast_mul, natCast_mul, natCast_mul]
      exact hmul
    -- 整數方程 p³ - 2q³ = 0，套用有理根定理
    have hInt : p * p * p - 2 * ((q : Int) * (q : Int) * (q : Int)) = 0 := by
      have hcast : ((p.natAbs * p.natAbs * p.natAbs : Nat) : Int)
          = ((2 * (q * q * q) : Nat) : Int) := by rw [hNat]
      simp only [Int.natCast_mul] at hcast
      rw [hp]
      grind
    have e1 : p ^ 3 = p * p * p := by grind
    have e2 : (q : Int) ^ 3 = (q : Int) * (q : Int) * (q : Int) := by grind
    have hsum : NumberTheory.sumZ
        (fun i => (match i with | 0 => -2 | 3 => 1 | _ => 0)
          * p ^ i * (q : Int) ^ (3 - i)) (3 + 1) = 0 := by
      simp only [NumberTheory.sumZ, e1, e2]
      grind
    obtain ⟨hpdvd, hqdvd⟩ := NumberTheory.rational_root _ 3 hgcd hsum
    have hq1 : q = 1 := by
      have h2 : q ∣ (1 : Int).natAbs := Int.natAbs_dvd_natAbs.mpr hqdvd
      simpa using Nat.dvd_one.mp h2
    have hAdvd : p.natAbs ∣ 2 := by
      have h2 : p.natAbs ∣ (-2 : Int).natAbs :=
        Int.natAbs_dvd_natAbs.mpr hpdvd
      simpa using h2
    have hA : p.natAbs = 1 ∨ p.natAbs = 2 := by
      have hle : p.natAbs ≤ 2 := Nat.le_of_dvd (by decide) hAdvd
      have hne : p.natAbs ≠ 0 := by
        intro h0
        rw [h0] at hNat
        simp only [Nat.zero_mul] at hNat
        have hqq : q * q * q ≠ 0 :=
          Nat.mul_ne_zero (Nat.mul_ne_zero hq hq) hq
        omega
      omega
    have hr_eq : r = natCast p.natAbs := by
      rw [hq1, natCast_one] at hrq
      grind
    cases hA with
    | inl hA => rw [hr_eq, hA] at hcube; grind
    | inr hA => rw [hr_eq, hA] at hcube; grind
  | inr hsign =>
    obtain ⟨hp, hrq⟩ := hsign
    rw [hrq] at hmul
    have hNat : p.natAbs * p.natAbs * p.natAbs + 2 * (q * q * q) = 0 := by
      have hcast : natCast (p.natAbs * p.natAbs * p.natAbs
            + 2 * (q * q * q)) = natCast 0 := by
        rw [natCast_add, natCast_mul, natCast_mul, natCast_mul,
          natCast_mul, natCast_mul, show natCast 0 = (0 : Real) from rfl,
          show natCast 2 = (2 : Real) from rfl]
        grind
      exact natCast_inj hcast
    have hqq : q * q * q ≠ 0 :=
      Nat.mul_ne_zero (Nat.mul_ne_zero hq hq) hq
    omega

/-- **`x³ = 3x + 1` 無有理根**（有理根定理：分子整除 1、分母整除 1）。 -/
theorem no_rat_trisect (r : Real) (hr : r ∈ ratSubfield) :
    r * r * r ≠ 3 * r + 1 := by
  intro hcube
  obtain ⟨p, q, hq, hgcd, hsign⟩ := exists_lowest_sign hr
  have hmul : (r * natCast q) * (r * natCast q) * (r * natCast q)
      = 3 * (r * natCast q) * (natCast q * natCast q)
        + natCast q * natCast q * natCast q := by grind
  -- 整數方程 p³ - 3pq² - q³ = 0（兩種符號都化到此式）
  have hInt : p * p * p - 3 * p * ((q : Int) * (q : Int))
      - (q : Int) * (q : Int) * (q : Int) = 0 := by
    cases hsign with
    | inl hsign =>
      obtain ⟨hp, hrq⟩ := hsign
      rw [hrq] at hmul
      have hNat : p.natAbs * p.natAbs * p.natAbs
          = 3 * p.natAbs * (q * q) + q * q * q := by
        apply natCast_inj
        show natCast (p.natAbs * p.natAbs * p.natAbs)
            = natCast (3 * p.natAbs * (q * q) + q * q * q)
        rw [natCast_add, natCast_mul, natCast_mul, natCast_mul,
          natCast_mul, natCast_mul, natCast_mul, natCast_mul]
        exact hmul
      have hcast : ((p.natAbs * p.natAbs * p.natAbs : Nat) : Int)
          = ((3 * p.natAbs * (q * q) + q * q * q : Nat) : Int) := by
        rw [hNat]
      simp only [Int.natCast_add, Int.natCast_mul] at hcast
      rw [hp]
      grind
    | inr hsign =>
      obtain ⟨hp, hrq⟩ := hsign
      rw [hrq] at hmul
      have hNat : q * q * q + p.natAbs * p.natAbs * p.natAbs
          = 3 * p.natAbs * (q * q) := by
        apply natCast_inj
        show natCast (q * q * q + p.natAbs * p.natAbs * p.natAbs)
            = natCast (3 * p.natAbs * (q * q))
        rw [natCast_add, natCast_mul, natCast_mul, natCast_mul,
          natCast_mul, natCast_mul, natCast_mul, natCast_mul,
          show natCast 3 = (3 : Real) from rfl]
        grind
      have hcast : ((q * q * q + p.natAbs * p.natAbs * p.natAbs : Nat) : Int)
          = ((3 * p.natAbs * (q * q) : Nat) : Int) := by rw [hNat]
      simp only [Int.natCast_add, Int.natCast_mul] at hcast
      rw [hp]
      grind
  have e1 : p ^ 3 = p * p * p := by grind
  have e2 : (q : Int) ^ 3 = (q : Int) * (q : Int) * (q : Int) := by grind
  have e3 : (q : Int) ^ 2 = (q : Int) * (q : Int) := by grind
  have hsum : NumberTheory.sumZ
      (fun i => (match i with | 0 => -1 | 1 => -3 | 3 => 1 | _ => 0)
        * p ^ i * (q : Int) ^ (3 - i)) (3 + 1) = 0 := by
    simp only [NumberTheory.sumZ, e1, e2, e3]
    grind
  obtain ⟨hpdvd, hqdvd⟩ := NumberTheory.rational_root _ 3 hgcd hsum
  have hq1 : q = 1 := by
    have h2 : q ∣ (1 : Int).natAbs := Int.natAbs_dvd_natAbs.mpr hqdvd
    simpa using Nat.dvd_one.mp h2
  have hA : p.natAbs = 1 := by
    have h2 : p.natAbs ∣ (-1 : Int).natAbs :=
      Int.natAbs_dvd_natAbs.mpr hpdvd
    exact Nat.dvd_one.mp (by simpa using h2)
  cases hsign with
  | inl hsign =>
    have hr_eq : r = 1 := by
      have hrq := hsign.2
      rw [hq1, hA, natCast_one] at hrq
      grind
    rw [hr_eq] at hcube
    grind
  | inr hsign =>
    have hr_eq : r = -1 := by
      have hrq := hsign.2
      rw [hq1, hA, natCast_one] at hrq
      grind
    rw [hr_eq] at hcube
    grind

/-! ## 倍立方不可能 -/

/-- `∛2` 存在（IVT 用在 `x ↦ x³`、`[0, 2]`）。 -/
theorem exists_cbrt2 : ∃ x : Real, 0 ≤ x ∧ x * x * x = 2 := by
  obtain ⟨x, hx0, -, hx⟩ := RealAnalysis.IVT (f := fun x => x * x * x)
    (a := 0) (b := 2) (c := 2) (by grind)
    (fun x _ _ => continuousAt_mul
      (continuousAt_mul (continuousAt_id x) (continuousAt_id x))
      (continuousAt_id x))
    (by grind) (by grind)
  exact ⟨x, hx0, hx⟩

/-- **2 的立方根**。 -/
noncomputable def cbrt2 : Real := Classical.choose exists_cbrt2

/-- `∛2 ≥ 0`。 -/
theorem cbrt2_nonneg : 0 ≤ cbrt2 := (Classical.choose_spec exists_cbrt2).1

/-- **`(∛2)³ = 2`**。 -/
theorem cbrt2_cube : cbrt2 * cbrt2 * cbrt2 = 2 :=
  (Classical.choose_spec exists_cbrt2).2

/-- `∛2 > 0`。 -/
theorem cbrt2_pos : 0 < cbrt2 := by
  refine ⟨cbrt2_nonneg, fun h => ?_⟩
  have hc := cbrt2_cube
  rw [← h] at hc
  grind

/-- **倍立方不可能：`∛2` 不可作圖**。 -/
theorem not_constructible_cbrt2 : ¬ Constructible cbrt2 :=
  not_constructible_of_cubic (s := 0) (t := 2)
    (by have h := cbrt2_cube; grind) ratSubfield.zero_mem two_mem_rat
    (fun r hr h => no_rat_cube_two r hr (by grind))

/-! ## 三等分角不可能 -/

open Trig

/-- **三倍角公式**：`cos 3x = 4cos³x - 3cos x`。 -/
theorem cos_triple (x : Real) :
    cos (x + x + x) = 4 * cos x * cos x * cos x - 3 * cos x := by
  have h1 := (sin_add_cos_add x x).2
  have h2 := (sin_add_cos_add x x).1
  have h3 := (sin_add_cos_add (x + x) x).2
  have h4 := sin_sq_add_cos_sq x
  have h5 : x + x + x = (x + x) + x := by grind
  rw [h5]
  grind

/-- **`cos(π/3) = 1/2`**（以 `2cos(π/3) = 1` 呈現）：
`φ = π/3` 滿足 `cos 3φ = cos π = -1`，即 `(cos φ + 1)(2cos φ - 1)² = 0`；
`φ < π/2` 故 `cos φ > 0`，只能 `2cos φ = 1`。 -/
theorem two_mul_cos_pi_div_three : 2 * cos (pi * Field.inv 3) = 1 := by
  have h3inv : (3 : Real) * Field.inv 3 = 1 :=
    Field.mul_inv_cancel 3 (by grind)
  have hφ : pi * Field.inv 3 + pi * Field.inv 3 + pi * Field.inv 3 = pi := by
    have h : pi * ((3 : Real) * Field.inv 3) = pi := by
      rw [h3inv]; grind
    grind
  have hφlt : pi * Field.inv 3 < halfPi := by
    have hpos : 0 < halfPi * Field.inv 3 :=
      mul_pos halfPi_pos (inv_pos (by grind))
    have hsum : pi * Field.inv 3 + halfPi * Field.inv 3 = halfPi := by
      have h : halfPi * ((3 : Real) * Field.inv 3) = halfPi := by
        rw [h3inv]; grind
      unfold pi at *
      grind
    grind
  have hcos_pos : 0 < cos (pi * Field.inv 3) :=
    cos_pos_of_lt_halfPi
      (le_of_lt (mul_pos pi_pos (inv_pos (by grind)))) hφlt
  have htriple := cos_triple (pi * Field.inv 3)
  rw [hφ, cos_pi] at htriple
  have hfactor : (cos (pi * Field.inv 3) + 1)
      * ((2 * cos (pi * Field.inv 3) - 1)
        * (2 * cos (pi * Field.inv 3) - 1)) = 0 := by grind
  cases Field.mul_eq_zero _ _ hfactor with
  | inl h => grind
  | inr h =>
    have h0 : 2 * cos (pi * Field.inv 3) - 1 = 0 :=
      (Field.mul_eq_zero _ _ h).elim id id
    grind

/-- **`cos(π/3)` 可作圖**（它等於 `1/2`）。 -/
theorem constructible_cos_pi_div_three :
    Constructible (cos (pi * Field.inv 3)) := by
  have h2inv : (2 : Real) * Field.inv 2 = 1 :=
    Field.mul_inv_cancel 2 (by grind)
  have heq : cos (pi * Field.inv 3) = Field.inv 2 := by
    have h := two_mul_cos_pi_div_three
    grind
  rw [heq]
  exact constructible_rat
    (ratSubfield.inv_mem two_mem_rat (by grind))

/-- `2cos(π/9)` 滿足 `u³ = 3u + 1`（三倍角 + `cos(π/3) = 1/2`）。 -/
theorem two_mul_cos_pi_div_nine_cube :
    (2 * cos (pi * Field.inv 9)) * (2 * cos (pi * Field.inv 9))
        * (2 * cos (pi * Field.inv 9))
      = 3 * (2 * cos (pi * Field.inv 9)) + 1 := by
  have h3inv : (3 : Real) * Field.inv 3 = 1 :=
    Field.mul_inv_cancel 3 (by grind)
  have h9inv : (9 : Real) * Field.inv 9 = 1 :=
    Field.mul_inv_cancel 9 (by grind)
  have hinv : Field.inv (9 : Real) + Field.inv (9 : Real)
      + Field.inv (9 : Real) = Field.inv (3 : Real) := by
    apply Field.mul_left_cancel (9 : Real) (by grind) _ _
    grind
  have hθ : pi * Field.inv 9 + pi * Field.inv 9 + pi * Field.inv 9
      = pi * Field.inv 3 := by grind
  have htriple := cos_triple (pi * Field.inv 9)
  rw [hθ] at htriple
  have hcos := two_mul_cos_pi_div_three
  grind

/-- **三等分角不可能：`cos(π/9)`（20°）不可作圖**，
雖然 `cos(π/3)`（60°）可作圖。 -/
theorem not_constructible_cos_pi_div_nine :
    ¬ Constructible (cos (pi * Field.inv 9)) := by
  intro h
  have hu : Constructible (2 * cos (pi * Field.inv 9)) :=
    constructible_mul (constructible_rat two_mem_rat) h
  exact not_constructible_of_cubic (s := 3) (t := 1)
    two_mul_cos_pi_div_nine_cube three_mem_rat ratSubfield.one_mem
    (fun r hr hcon => no_rat_trisect r hr hcon) hu

/-! ## 公理稽核與誠實範圍

以下 `#print axioms` 應只出現白名單：`propext`、`Classical.choice`、
`Quot.sound`、`Minilib.em`、`Minilib.Real`、`instLinearOrderedFieldReal`、
`Minilib.completeness`。

誠實範圍：本模組證明的是**代數側**——可作圖數（屬於二次擴張塔的實數）
的次數是 2 的冪，`∛2` 與 `cos(π/9)` 不在此塔中。未形式化的是幾何側：
「尺規作圖步驟產生的座標屬於此塔」與「塔中元素可用尺規作出」
（需要作圖步驟的幾何模型，本庫 `Geometry` 尚未與此接軌）。
另外未做：化圓為方（需要 π 超越性，遠超出本庫目前範圍）、
正多邊形作圖（Gauss–Wantzel 需要分圓多項式不可約性）。 -/

#print axioms constructibleField_degree
#print axioms not_constructible_of_cubic
#print axioms not_constructible_cbrt2
#print axioms not_constructible_cos_pi_div_nine
#print axioms constructible_cos_pi_div_three

end Constructible

end Minilib
