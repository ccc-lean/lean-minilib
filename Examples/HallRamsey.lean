/-
# Examples.HallRamsey

Hall 婚配定理與 Ramsey 數 `R(3,3) = 6` 的範例
（同時是迴歸測試：編譯通過即所有範例成立）。
Hall 部分以三個集合 `A₀ = A₁ = A₂ = {0, 1, 2}` 為例驗證 Hall 條件
並取得相異代表系；另以 `A₀ = {0}`、`A₁ = {0, 1}` 驗證必要性方向。
Ramsey 部分驗證 `K₅` 5-循環著色無單色三角形、
同一著色延伸到 `K₆` 必有單色三角形。
-/

import Minilib
set_option autoImplicit false

namespace Examples.HallRamsey

open Minilib

/-- 三個集合都是 `{0, 1, 2}`。 -/
def A3 : Fin 3 → List Nat := fun _ => [0, 1, 2]

/-- `A3` 滿足 Hall 條件：非空子族的聯集恰為 `{0, 1, 2}`，
基數 3 不小於子族大小（至多 3）。 -/
theorem A3_hall : ∀ J : List (Fin 3), J.Nodup →
    J.length ≤ cardUnion A3 J := by
  intro J hJ
  have hJlen : J.length ≤ 3 := by
    have h := hJ.length_le_of_subset (l₂ := List.finRange 3)
      (fun i _ => List.mem_finRange i)
    rwa [List.length_finRange] at h
  cases J with
  | nil => simp [cardUnion, unionOf]
  | cons a J =>
    have hcard : cardUnion A3 (a :: J) = 3 := by
      unfold cardUnion
      have h := length_eq_of_nodup_mem (nodup_unionOf A3 (a :: J))
        (by decide : ([0, 1, 2] : List Nat).Nodup) (fun x => by
          rw [mem_unionOf]
          constructor
          · rintro ⟨i, -, hx⟩
            exact hx
          · intro hx
            exact ⟨a, List.mem_cons_self, hx⟩)
      simpa using h
    omega

/-- **Hall 範例**：`A3` 有相異代表系（`{0,1,2}` 的一個排列）。 -/
theorem A3_sdr : ∃ f : Fin 3 → Nat, (∀ i, f i ∈ A3 i) ∧
    ∀ i j, f i = f j → i = j :=
  hall_fin A3 A3_hall

/-- 兩個集合 `A₀ = {0}`、`A₁ = {0, 1}`，代表系 `f i = i`。 -/
def A2 : Nat → List Nat := fun i => if i = 0 then [0] else [0, 1]

/-- **必要性範例**：代表系存在 ⇒ Hall 條件成立。 -/
theorem A2_hall : HallCond A2 [0, 1] :=
  hall_necessary A2 [0, 1] (fun i => i)
    (by intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi;
        cases hi with
        | inl h => rw [h]; decide
        | inr h => rw [h]; decide)
    (by intro i _ j _ h; exact h)

/-- **`K₅` 範例**：5-循環著色中頂點 `0, 1, 3` 不成單色三角形
（邊色：`0-1` 紅、`0-3` 藍、`1-3` 藍），且一般地無單色三角形。 -/
theorem k5_no_mono : ¬ MonoTriangle cycleColor 0 1 3 :=
  cycleColor_no_mono (by omega) (by omega) (by omega)

/-- **`K₆` 範例**：同一著色公式用在 6 個頂點上，
必存在單色三角形（實際上 `0, 2, 5` 三邊皆藍，見下）。 -/
theorem k6_has_mono :
    ∃ a b d, a < 6 ∧ b < 6 ∧ d < 6 ∧ MonoTriangle cycleColor a b d :=
  ramsey33_upper cycleColor

/-- 具體的單色三角形：`cycleColor` 下 `0, 2, 5` 三邊皆藍
（差 mod 5 分別為 `2, 0, 3`，皆非 `±1`）。 -/
theorem mono_025 : MonoTriangle cycleColor 0 2 5 := by
  unfold MonoTriangle cycleColor
  decide

/-- **Ramsey 數範例**：`R(3,3) = 6` 的兩半都成立。 -/
theorem ramsey33_example :
    (∀ c : Nat → Nat → Bool,
      ∃ a b d, a < 6 ∧ b < 6 ∧ d < 6 ∧ MonoTriangle c a b d) ∧
    ∃ c : Nat → Nat → Bool,
      (∀ u v, u < 5 → v < 5 → c u v = c v u) ∧
      ∀ a b d, a < 5 → b < 5 → d < 5 → ¬ MonoTriangle c a b d :=
  ramsey33

end Examples.HallRamsey
