/-
# Examples.ArzelaAscoli

Arzelà–Ascoli 定理的範例（同時是迴歸測試：編譯通過即範例成立）。
函數列 `F n x = x / (n+1)` 在 `[0, 1]` 上等度連續
（`|F n x − F n y| ≤ |x − y|`）且逐點有界，
故有子列一致收斂到連續極限。另驗證 BW 子列形式與有限網。
-/

import Minilib
set_option autoImplicit false

namespace Examples.ArzelaAscoli

open Minilib ArzelaAscoli Ring CommRing Field LinearOrderedField Real RealAnalysis

/-- 範例函數列 `F n x = x / (n+1)`。 -/
noncomputable def F (n : Nat) (x : Real) : Real := inv (natCast n + 1) * x

/-- `1/(n+1) ≤ 1`。 -/
theorem inv_natCast_add_one_le_one (n : Nat) : inv (natCast n + 1) ≤ 1 := by
  have h1 : (0 : Real) < 1 := zero_lt_one
  have h2 : (1 : Real) ≤ natCast n + 1 := by
    have := natCast_nonneg n; grind
  have h := inv_le_inv h1 h2
  have h3 : inv (1 : Real) = 1 := by
    have := Field.mul_inv_cancel (1 : Real) (Ne.symm h1.right)
    grind
  grind

/-- **`F` 在 `[0, 1]` 上等度連續**（`δ = ε` 即可）。 -/
theorem equicontinuous_F : EquicontinuousOn F 0 1 := by
  intro ε hε
  refine ⟨ε, hε, fun n x y _ _ _ _ hxy => ?_⟩
  have hpos : (0 : Real) < inv (natCast n + 1) :=
    inv_pos (lt_of_le_of_lt (natCast_nonneg n) (lt_add_one _))
  have he : F n x - F n y = inv (natCast n + 1) * (x - y) := by
    unfold F; grind
  rw [he, abs_mul, abs_of_nonneg (le_of_lt hpos)]
  have hle := mul_le_mul_right (inv_natCast_add_one_le_one n)
    (abs_nonneg (x - y))
  grind

/-- **`F` 在 `[0, 1]` 上逐點有界**（界取 1）。 -/
theorem pointwiseBounded_F : PointwiseBoundedOn F 0 1 := by
  intro x hx0 hx1
  refine ⟨1, fun n => ?_⟩
  have hpos : (0 : Real) < inv (natCast n + 1) :=
    inv_pos (lt_of_le_of_lt (natCast_nonneg n) (lt_add_one _))
  have he : abs (F n x) = inv (natCast n + 1) * abs x := by
    unfold F
    rw [abs_mul, abs_of_nonneg (le_of_lt hpos)]
  rw [he]
  have hle := mul_le_mul_right (inv_natCast_add_one_le_one n) (abs_nonneg x)
  have hx : abs x ≤ 1 := by grind [abs]
  grind

/-- **Arzelà–Ascoli 套用**：`F` 有子列在 `[0, 1]` 上一致收斂，
    極限連續。 -/
theorem exists_unifConv_subseq_F :
    ∃ φ, StrictInc φ ∧ ∃ f, UnifConvOn (fun n x => F (φ n) x) f 0 1 ∧
      ContinuousOn f 0 1 :=
  arzela_ascoli (le_of_lt zero_lt_one) equicontinuous_F pointwiseBounded_F

/-- **BW 子列形式套用**：`u n = 1/(n+1)` 有收斂子列。 -/
theorem exists_subseq_inv :
    ∃ φ, StrictInc φ ∧ ∃ L,
      SeqTendsTo (fun n => inv (natCast (φ n) + 1)) L :=
  exists_subseq_tendsTo_of_bounded (B := 1) (fun n => by
    have hpos : (0 : Real) < inv (natCast n + 1) :=
      inv_pos (lt_of_le_of_lt (natCast_nonneg n) (lt_add_one _))
    rw [abs_of_nonneg (le_of_lt hpos)]
    exact inv_natCast_add_one_le_one n)

/-- **有限網套用**：`[0, 1]` 有有限 `1/10`-網。 -/
theorem exists_tenth_net :
    ∃ pts : List Real, (∀ pt ∈ pts, (0 : Real) ≤ pt ∧ pt ≤ 1) ∧
      ∀ x, (0 : Real) ≤ x → x ≤ 1 → ∃ pt ∈ pts,
        abs (x - pt) < inv (natCast 9 + 1) :=
  ⟨netPts 0 1 (le_of_lt zero_lt_one) 9, netPts_spec 0 1 (le_of_lt zero_lt_one) 9⟩

end Examples.ArzelaAscoli
