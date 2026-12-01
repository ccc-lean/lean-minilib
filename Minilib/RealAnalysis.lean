/-
# Minilib.RealAnalysis

實數上的大定理：本庫中**唯一需要完備性公理**的分析定理都在這裡
（另有 `Real` 層的 Archimedean 性質與 √2）。

內容：連續 ⇒ 有界、極值定理 EVT、中間值定理 IVT、Rolle 定理、均值定理 MVT。
-/

import Minilib.Real
import Minilib.Limits

set_option autoImplicit false

namespace Minilib

/-! ## 中間值定理（Real，第 6 步） -/

namespace RealAnalysis

open LinearOrderedField Ring CommRing Field

/-- **連續 ⇒ 有界**：在閉區間 `[a,b]` 上連續的實函數有上界。
    以「有界前段」集合的上確界配合局部有界性逐步延拓。 -/
theorem continuousOn_bddAbove {f : Real → Real} {a b : Real}
    (hab : a ≤ b) (hcont : ContinuousOn f a b) :
    ∃ B, ∀ x, a ≤ x → x ≤ b → f x ≤ B := by
  let S : Set Real := fun x => a ≤ x ∧ x ≤ b ∧
    ∃ B, ∀ y, a ≤ y → y ≤ x → f y ≤ B
  have haS : a ∈ S :=
    ⟨le_refl a, hab, f a, fun y hay hya => by
      rw [le_antisymm y a hya hay]; exact le_refl (f a)⟩
  have hSne : ∃ x, x ∈ S := ⟨a, haS⟩
  have hSbd : ∃ B, ∀ x ∈ S, x ≤ B := ⟨b, fun x hx => hx.right.left⟩
  cases completeness S hSne hSbd with
  | intro s hs =>
    have hSA : a ≤ s := hs.left a haS
    have hSB : s ≤ b := hs.right b (fun x hx => hx.right.left)
    have hbs : b ≤ s := by
      refine by_contra fun hnot => ?_
      have hsltb : s < b := by
        refine ⟨hSB, ?_⟩
        intro hsb
        exact hnot (by rw [hsb]; exact le_refl b)
      have hcs : ContinuousAt f s := hcont s hSA hSB
      cases continuousAt_local_bound hcs with
      | intro δ hδ =>
        cases hδ.right with
        | intro M hM =>
          have hdpos : 0 < min (b - s) δ := lt_min (sub_pos hsltb) hδ.left
          cases exists_lt_of_sup (half_pos hdpos) hSne hSbd hs with
          | intro x hx =>
            have hxS : x ∈ S := hx.left
            have hxlt : s - half (min (b - s) δ) < x := hx.right
            have hxs : x ≤ s := hs.left x hxS
            cases hxS.right.right with
            | intro Bx hBx =>
              let t : Real := s + half (min (b - s) δ)
              have hst : s < t := by
                dsimp [t]
                have hh := add_lt_add_left (half_pos hdpos) s
                rwa [Ring.add_zero] at hh
              have htle : t ≤ b := by
                dsimp [t]
                have h1 := add_lt_add_left (half_lt_self hdpos) s
                have h2 := add_le_add_left (min_le_left (b - s) δ) s
                have h3 : s + (b - s) = b := by
                  rw [Ring.add_comm s (b - s), Ring.sub_add_cancel]
                have h2' : s + min (b - s) δ ≤ b := by rwa [h3] at h2
                exact le_of_lt (lt_of_lt_of_le h1 h2')
              have htS : t ∈ S := by
                refine ⟨le_trans a s t hSA (le_of_lt hst), htle, ?_⟩
                refine ⟨max Bx M, ?_⟩
                intro y hay hyt
                cases le_total y x with
                | inl hyx =>
                  exact le_trans (f y) Bx (max Bx M)
                    (hBx y hay hyx) (le_max_left Bx M)
                | inr hxy =>
                  have hys_lo : s - half (min (b - s) δ) < y :=
                    lt_of_lt_of_le hxlt hxy
                  have hys_hi : y ≤ s + half (min (b - s) δ) := by
                    dsimp [t] at hyt; exact hyt
                  have h1 : y - s ≤ half (min (b - s) δ) := by
                    have hh := add_le_add_right hys_hi (-s)
                    rw [Ring.add_assoc, Ring.add_comm (half (min (b - s) δ)) (-s),
                      ← Ring.add_assoc, Ring.add_right_neg, Ring.zero_add] at hh
                    rwa [← Ring.sub_eq_add_neg] at hh
                  have h2 : s - y < half (min (b - s) δ) := by
                    have hh := add_lt_add_right hys_lo (half (min (b - s) δ))
                    rw [Ring.sub_add_cancel] at hh
                    have hh2 := add_lt_add_right hh (-y)
                    rw [Ring.add_assoc, Ring.add_comm (half (min (b - s) δ)) (-y),
                      ← Ring.add_assoc, Ring.add_right_neg, Ring.zero_add] at hh2
                    rwa [← Ring.sub_eq_add_neg] at hh2
                  have hlt : half (min (b - s) δ) < δ :=
                    lt_of_lt_of_le (half_lt_self hdpos) (min_le_right (b - s) δ)
                  have hyd : abs (y - s) < δ := by
                    cases le_total s y with
                    | inl hsy =>
                      rw [abs_of_nonneg (sub_nonneg hsy)]
                      exact lt_of_le_of_lt h1 hlt
                    | inr hys =>
                      rw [abs_sub_of_le hys]
                      exact lt_trans h2 hlt
                  exact le_trans (f y) M (max Bx M)
                    (hM y hyd) (le_max_right Bx M)
              exact lt_irrefl s (lt_of_lt_of_le hst (hs.left t htS))
    have hsb : s = b := le_antisymm s b hSB hbs
    have hcs : ContinuousAt f b := hcont b hab (le_refl b)
    cases continuousAt_local_bound hcs with
    | intro δ hδ =>
      cases hδ.right with
      | intro M hM =>
        have hbS : b ∈ S := by
          refine ⟨hab, le_refl b, ?_⟩
          cases exists_lt_of_sup (half_pos hδ.left) hSne hSbd hs with
          | intro x hx =>
            have hxS : x ∈ S := hx.left
            have hxlt : b - half δ < x := by
              have hh := hx.right
              rwa [hsb] at hh
            have hxs : x ≤ b := by
              rw [← hsb]; exact hs.left x hxS
            cases hxS.right.right with
            | intro Bx hBx =>
              refine ⟨max Bx M, ?_⟩
              intro y hay hyb
              cases le_total y x with
              | inl hyx =>
                exact le_trans (f y) Bx (max Bx M)
                  (hBx y hay hyx) (le_max_left Bx M)
              | inr hxy =>
                have hyl : b - half δ < y := lt_of_lt_of_le hxlt hxy
                have h2 : b - y < half δ := by
                  have hh := add_lt_add_right hyl (half δ)
                  rw [Ring.sub_add_cancel] at hh
                  have hh2 := add_lt_add_right hh (-y)
                  rw [Ring.add_assoc, Ring.add_comm (half δ) (-y),
                    ← Ring.add_assoc, Ring.add_right_neg, Ring.zero_add] at hh2
                  rwa [← Ring.sub_eq_add_neg] at hh2
                have hyd : abs (y - b) < δ := by
                  cases le_total b y with
                  | inl hby =>
                    have : y = b := le_antisymm y b hyb hby
                    rw [this, Ring.sub_self]
                    rw [show abs (0 : Real) = 0 from abs_of_nonneg (le_refl 0)]
                    exact hδ.left
                  | inr hyb' =>
                    rw [abs_sub_of_le hyb']
                    exact lt_trans h2 (half_lt_self hδ.left)
                exact le_trans (f y) M (max Bx M)
                  (hM y hyd) (le_max_right Bx M)
        cases hbS.right.right with
        | intro B hB => exact ⟨B, hB⟩

/-- **極值定理（上確界可達）**：在閉區間 `[a,b]` 上連續的實函數在某點取得最大值。 -/
theorem EVT {f : Real → Real} {a b : Real}
    (hab : a ≤ b) (hcont : ContinuousOn f a b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → f y ≤ f x := by
  cases continuousOn_bddAbove hab hcont with
  | intro B hB =>
    let R : Set Real := fun v => ∃ x, a ≤ x ∧ x ≤ b ∧ v = f x
    have hRne : ∃ v, v ∈ R := ⟨f a, a, le_refl a, hab, rfl⟩
    have hRbd : ∃ C, ∀ v ∈ R, v ≤ C :=
      ⟨B, fun v hv => by
        cases hv with
        | intro x hx =>
          rw [hx.right.right]
          exact hB x hx.left hx.right.left⟩
    cases completeness R hRne hRbd with
    | intro M hM =>
      have hattain : ∃ x, a ≤ x ∧ x ≤ b ∧ f x = M := by
        refine by_contra fun hno => ?_
        have hltM : ∀ x, a ≤ x → x ≤ b → f x < M := by
          intro x hax hxb
          have hle : f x ≤ M := hM.left (f x) ⟨x, hax, hxb, rfl⟩
          refine ⟨hle, ?_⟩
          intro heq
          exact hno ⟨x, hax, hxb, heq⟩
        let S : Set Real := fun x => a ≤ x ∧ x ≤ b ∧
          ∃ C, C < M ∧ ∀ y, a ≤ y → y ≤ x → f y ≤ C
        have haS : a ∈ S := by
          cases continuousAt_gap (hcont a (le_refl a) hab)
            (hltM a (le_refl a) hab) with
          | intro δ hδ =>
            cases hδ.right with
            | intro C hC =>
              refine ⟨le_refl a, hab, C, hC.left, ?_⟩
              intro y hay hya
              have heq : y = a := le_antisymm y a hya hay
              rw [heq]
              have h0 : abs (a - a) < δ := by
                rw [Ring.sub_self]
                rw [show abs (0 : Real) = 0 from abs_of_nonneg (le_refl 0)]
                exact hδ.left
              exact hC.right a h0
        have hSne : ∃ x, x ∈ S := ⟨a, haS⟩
        have hSbd : ∃ C, ∀ x ∈ S, x ≤ C := ⟨b, fun x hx => hx.right.left⟩
        cases completeness S hSne hSbd with
        | intro s hs =>
          have hSA : a ≤ s := hs.left a haS
          have hSB : s ≤ b := hs.right b (fun x hx => hx.right.left)
          have hbs : b ≤ s := by
            refine by_contra fun hnot => ?_
            have hsltb : s < b := by
              refine ⟨hSB, ?_⟩
              intro hsb
              exact hnot (by rw [hsb]; exact le_refl b)
            cases continuousAt_gap (hcont s hSA hSB) (hltM s hSA hSB) with
            | intro δ hδ =>
              cases hδ.right with
              | intro C hC =>
                have hdpos : 0 < min (b - s) δ := lt_min (sub_pos hsltb) hδ.left
                cases exists_lt_of_sup (half_pos hdpos) hSne hSbd hs with
                | intro x hx =>
                  have hxS : x ∈ S := hx.left
                  have hxlt : s - half (min (b - s) δ) < x := hx.right
                  have hxs : x ≤ s := hs.left x hxS
                  cases hxS.right.right with
                  | intro Bx hBx =>
                    let t : Real := s + half (min (b - s) δ)
                    have hst : s < t := by
                      dsimp [t]
                      have hh := add_lt_add_left (half_pos hdpos) s
                      rwa [Ring.add_zero] at hh
                    have htle : t ≤ b := by
                      dsimp [t]
                      have h1 := add_lt_add_left (half_lt_self hdpos) s
                      have h2 := add_le_add_left (min_le_left (b - s) δ) s
                      have h3 : s + (b - s) = b := by
                        rw [Ring.add_comm s (b - s), Ring.sub_add_cancel]
                      have h2' : s + min (b - s) δ ≤ b := by rwa [h3] at h2
                      exact le_of_lt (lt_of_lt_of_le h1 h2')
                    have htS : t ∈ S := by
                      refine ⟨le_trans a s t hSA (le_of_lt hst), htle, ?_⟩
                      refine ⟨max Bx C, max_lt hBx.left hC.left, ?_⟩
                      intro y hay hyt
                      cases le_total y x with
                      | inl hyx =>
                        exact le_trans (f y) Bx (max Bx C)
                          (hBx.right y hay hyx) (le_max_left Bx C)
                      | inr hxy =>
                        have hys_lo : s - half (min (b - s) δ) < y :=
                          lt_of_lt_of_le hxlt hxy
                        have hys_hi : y ≤ s + half (min (b - s) δ) := by
                          dsimp [t] at hyt; exact hyt
                        have h1 : y - s ≤ half (min (b - s) δ) := by
                          have hh := add_le_add_right hys_hi (-s)
                          rw [Ring.add_assoc,
                            Ring.add_comm (half (min (b - s) δ)) (-s),
                            ← Ring.add_assoc, Ring.add_right_neg,
                            Ring.zero_add] at hh
                          rwa [← Ring.sub_eq_add_neg] at hh
                        have h2 : s - y < half (min (b - s) δ) := by
                          have hh := add_lt_add_right hys_lo
                            (half (min (b - s) δ))
                          rw [Ring.sub_add_cancel] at hh
                          have hh2 := add_lt_add_right hh (-y)
                          rw [Ring.add_assoc,
                            Ring.add_comm (half (min (b - s) δ)) (-y),
                            ← Ring.add_assoc, Ring.add_right_neg,
                            Ring.zero_add] at hh2
                          rwa [← Ring.sub_eq_add_neg] at hh2
                        have hlt : half (min (b - s) δ) < δ :=
                          lt_of_lt_of_le (half_lt_self hdpos)
                            (min_le_right (b - s) δ)
                        have hyd : abs (y - s) < δ := by
                          cases le_total s y with
                          | inl hsy =>
                            rw [abs_of_nonneg (sub_nonneg hsy)]
                            exact lt_of_le_of_lt h1 hlt
                          | inr hys =>
                            rw [abs_sub_of_le hys]
                            exact lt_trans h2 hlt
                        exact le_trans (f y) C (max Bx C)
                          (hC.right y hyd) (le_max_right Bx C)
                    exact lt_irrefl s (lt_of_lt_of_le hst (hs.left t htS))
          have hsb : s = b := le_antisymm s b hSB hbs
          have hbS : b ∈ S := by
            cases continuousAt_gap (hcont b hab (le_refl b))
              (hltM b hab (le_refl b)) with
            | intro δ hδ =>
              cases hδ.right with
              | intro C hC =>
                refine ⟨hab, le_refl b, ?_⟩
                cases exists_lt_of_sup (half_pos hδ.left) hSne hSbd hs with
                | intro x hx =>
                  have hxS : x ∈ S := hx.left
                  have hxlt : b - half δ < x := by
                    have hh := hx.right
                    rwa [hsb] at hh
                  have hxs : x ≤ b := by
                    rw [← hsb]; exact hs.left x hxS
                  cases hxS.right.right with
                  | intro Bx hBx =>
                    refine ⟨max Bx C, max_lt hBx.left hC.left, ?_⟩
                    intro y hay hyb
                    cases le_total y x with
                    | inl hyx =>
                      exact le_trans (f y) Bx (max Bx C)
                        (hBx.right y hay hyx) (le_max_left Bx C)
                    | inr hxy =>
                      have hyl : b - half δ < y := lt_of_lt_of_le hxlt hxy
                      have h2 : b - y < half δ := by
                        have hh := add_lt_add_right hyl (half δ)
                        rw [Ring.sub_add_cancel] at hh
                        have hh2 := add_lt_add_right hh (-y)
                        rw [Ring.add_assoc, Ring.add_comm (half δ) (-y),
                          ← Ring.add_assoc, Ring.add_right_neg,
                          Ring.zero_add] at hh2
                        rwa [← Ring.sub_eq_add_neg] at hh2
                      have hyd : abs (y - b) < δ := by
                        cases le_total b y with
                        | inl hby =>
                          have heq : y = b := le_antisymm y b hyb hby
                          rw [heq, Ring.sub_self]
                          rw [show abs (0 : Real) = 0 from abs_of_nonneg (le_refl 0)]
                          exact hδ.left
                        | inr hyb' =>
                          rw [abs_sub_of_le hyb']
                          exact lt_trans h2 (half_lt_self hδ.left)
                      exact le_trans (f y) C (max Bx C)
                        (hC.right y hyd) (le_max_right Bx C)
          cases hbS.right.right with
          | intro C hC =>
            have hub : ∀ v ∈ R, v ≤ C := by
              intro v hv
              cases hv with
              | intro x hx =>
                rw [hx.right.right]
                exact hC.right x hx.left hx.right.left
            exact lt_irrefl C (lt_of_lt_of_le hC.left (hM.right C hub))
      cases hattain with
      | intro x hx =>
        exact ⟨x, hx.left, hx.right.left, fun y hay hyb => by
          rw [hx.right.right]
          exact hM.left (f y) ⟨y, hay, hyb, rfl⟩⟩

/-- **極值定理（下確界可達）**：在閉區間 `[a,b]` 上連續的實函數在某點取得最小值。 -/
theorem EVT_min {f : Real → Real} {a b : Real}
    (hab : a ≤ b) (hcont : ContinuousOn f a b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → f x ≤ f y := by
  cases EVT (f := fun x => -f x) hab
    (fun x hx hy => continuousAt_neg (hcont x hx hy)) with
  | intro x hx =>
    refine ⟨x, hx.left, hx.right.left, ?_⟩
    intro y hay hyb
    have hh := neg_le_neg (hx.right.right y hay hyb)
    rwa [Ring.neg_neg, Ring.neg_neg] at hh

/-- **Rolle 定理**：`g` 在 `[a,b]` 連續、在 `(a,b)` 可微且 `g a = g b`，
    則存在內點 `c` 使 `g' c = 0`。 -/
theorem rolle {g g' : Real → Real} {a b : Real}
    (hab : a < b) (hcont : ContinuousOn g a b)
    (hdiff : ∀ x, a < x → x < b → HasDerivAt g x (g' x))
    (hend : g a = g b) :
    ∃ c, a < c ∧ c < b ∧ g' c = 0 := by
  cases EVT hab.left hcont with
  | intro xM hxM =>
    cases EVT_min hab.left hcont with
    | intro xm hxm =>
      have hM : ∀ y, a ≤ y → y ≤ b → g y ≤ g xM := hxM.right.right
      have hm : ∀ y, a ≤ y → y ≤ b → g xm ≤ g y := hxm.right.right
      cases em (g xm = g xM) with
      | inl heqconst =>
        let c : Real := a + half (b - a)
        have hba : 0 < b - a := sub_pos hab
        have hca : a < c := by
          dsimp [c]
          have hh := add_lt_add_left (half_pos hba) a
          rwa [Ring.add_zero] at hh
        have hcb : c < b := by
          dsimp [c]
          have hh := add_lt_add_left (half_lt_self hba) a
          rw [Ring.add_comm a (b - a), Ring.sub_add_cancel] at hh
          exact hh
        have hconst : ∀ y, a ≤ y → y ≤ b → g y = g xM := by
          intro y hay hyb
          have h1 : g xm ≤ g y := hm y hay hyb
          have h2 : g y ≤ g xM := hM y hay hyb
          rw [heqconst] at h1
          exact le_antisymm (g y) (g xM) h2 h1
        have hcM : g c = g xM := hconst c (le_of_lt hca) (le_of_lt hcb)
        have hzero : HasDerivAt g c 0 := by
          unfold HasDerivAt
          intro ε hε
          let δ : Real := min (c - a) (b - c)
          have hδpos : 0 < δ := lt_min (sub_pos hca) (sub_pos hcb)
          refine ⟨δ, hδpos, ?_⟩
          intro x hx hd
          have hxab : a ≤ x ∧ x ≤ b := by
            constructor
            · cases le_total c x with
              | inl hcx => exact le_trans a c x (le_of_lt hca) hcx
              | inr hxc =>
                have h1 : c - x < δ := by
                  rw [abs_sub_of_le hxc] at hd
                  exact hd
                have h2 := lt_of_lt_of_le h1 (min_le_left (c - a) (b - c))
                exact le_of_lt (lt_of_sub_lt_sub h2)
            · cases le_total c x with
              | inl hcx =>
                have h1 : x - c < δ := by
                  rw [abs_of_nonneg (sub_nonneg hcx)] at hd
                  exact hd
                have h2 := lt_of_lt_of_le h1 (min_le_right (c - a) (b - c))
                have h3 := add_lt_add_right h2 c
                have h4 : (x - c) + c = x := Ring.sub_add_cancel x c
                have h5 : (b - c) + c = b := Ring.sub_add_cancel b c
                exact le_of_lt (by rwa [h4, h5] at h3)
              | inr hxc => exact le_trans x c b hxc (le_of_lt hcb)
          have hgx : g x = g c := by
            rw [hconst x hxab.left hxab.right, hcM]
          change abs ((g x - g c) / (x - c) - 0) < ε
          have hq0 : (g x - g c) / (x - c) = 0 := by
            rw [hgx, Ring.sub_self, Field.div_eq_mul_inv, Ring.zero_mul]
          rw [hq0]
          rw [Ring.sub_self, abs_of_nonneg (le_refl 0)]
          exact hε
        have hder := hdiff c hca hcb
        exact ⟨c, hca, hcb, lim_unique hder hzero⟩
      | inr hneconst =>
        have hmax : g a = g xM ∨ g a < g xM := by
          have hle : g a ≤ g xM := hM a (le_refl a) (le_of_lt hab)
          cases em (g a = g xM) with
          | inl heq => exact Or.inl heq
          | inr hne => exact Or.inr ⟨hle, hne⟩
        cases hmax with
        | inl heqmax =>
          have hltmin : g xm < g a := by
            have hle : g xm ≤ g a := hm a (le_refl a) (le_of_lt hab)
            refine ⟨hle, ?_⟩
            intro heq
            exact hneconst (heq.trans heqmax)
          have hxma : a < xm := by
            refine ⟨hxm.left, ?_⟩
            intro heq
            exact hltmin.right (by rw [heq])
          have hxmb : xm < b := by
            refine ⟨hxm.right.left, ?_⟩
            intro heq
            exact hltmin.right (by rw [heq]; exact hend.symm)
          have hMneg : ∀ y, a ≤ y → y ≤ b → -g y ≤ -g xm := by
            intro y hay hyb
            exact neg_le_neg (hm y hay hyb)
          have hloc := local_max_of_global (f := fun y => -g y)
            hxma hxmb hMneg rfl
          have hderneg : HasDerivAt (fun y => -g y) xm (-(g' xm)) :=
            deriv_neg (hdiff xm hxma hxmb)
          have hzero := fermat hloc hderneg
          have hg' : g' xm = 0 := by
            have hh := congrArg Neg.neg hzero
            rwa [Ring.neg_neg, Ring.neg_zero] at hh
          exact ⟨xm, hxma, hxmb, hg'⟩
        | inr hltM =>
          have hxMa : a < xM := by
            refine ⟨hxM.left, ?_⟩
            intro heq
            exact hltM.right (by rw [heq])
          have hxMb : xM < b := by
            refine ⟨hxM.right.left, ?_⟩
            intro heq
            exact hltM.right (by rw [heq]; exact hend)
          have hloc := local_max_of_global hxMa hxMb hM rfl
          have hzero := fermat hloc (hdiff xM hxMa hxMb)
          exact ⟨xM, hxMa, hxMb, hzero⟩

/-- **均值定理（MVT）**：`f` 在 `[a,b]` 連續、在 `(a,b)` 可微，則存在內點
    `c` 使 `f' c = (f b − f a)/(b − a)`。 -/
theorem MVT {f f' : Real → Real} {a b : Real}
    (hab : a < b) (hcont : ContinuousOn f a b)
    (hdiff : ∀ x, a < x → x < b → HasDerivAt f x (f' x)) :
    ∃ c, a < c ∧ c < b ∧ f' c = (f b - f a) / (b - a) := by
  let k : Real := (f b - f a) / (b - a)
  let g : Real → Real := fun x => f x - k * x
  let g' : Real → Real := fun x => f' x - k
  have hba_ne : b - a ≠ 0 := by
    intro h
    exact hab.right (Ring.sub_eq_zero h).symm
  have hk : k * (b - a) = f b - f a := by
    dsimp [k]
    exact div_mul_cancel (f b - f a) (b - a) hba_ne
  have hmul : k * b - k * a = f b - f a := by
    rw [← Ring.mul_sub k b a]
    exact hk
  have hgend : g a = g b := by
    dsimp [g]
    apply Ring.add_right_cancel (f a - k * a) (k * b) (f b - k * b)
    have hL : (f a - k * a) + k * b = f a + (k * b - k * a) := by
      rw [Ring.sub_eq_add_neg, Ring.add_assoc,
        Ring.add_comm (-(k * a)) (k * b), ← Ring.sub_eq_add_neg]
    rw [hL, Ring.sub_add_cancel, hmul]
    rw [Ring.add_comm (f a) (f b - f a), Ring.sub_add_cancel]
  have hcontg : ContinuousOn g a b := by
    intro x hax hxb
    dsimp [g]
    exact continuousAt_sub (hcont x hax hxb)
      (continuousAt_const_mul k (continuousAt_id x))
  have hdiffg : ∀ x, a < x → x < b → HasDerivAt g x (g' x) := by
    intro x hax hxb
    dsimp [g, g']
    have hkder : HasDerivAt (fun y => k * y) x k := by
      simpa [Ring.mul_one] using deriv_const_mul k (deriv_id x)
    exact deriv_sub (hdiff x hax hxb) hkder
  cases rolle hab hcontg hdiffg hgend with
  | intro c hc =>
    refine ⟨c, hc.left, hc.right.left, ?_⟩
    have hzero : g' c = 0 := hc.right.right
    dsimp [g'] at hzero
    have hh := congrArg (fun z => z + k) hzero
    rw [Ring.sub_add_cancel, Ring.zero_add] at hh
    exact hh

/-- **中間值定理**：`f` 在 `[a,b]` 連續、`f a ≤ c ≤ f b`，則存在 `x ∈ [a,b]` 使 `f x = c`。 -/
theorem IVT {f : Real → Real} {a b c : Real}
    (hab : a ≤ b) (hcont : ContinuousOn f a b)
    (hfa : f a ≤ c) (hfc : c ≤ f b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ f x = c := by
  let S : Set Real := fun x => a ≤ x ∧ x ≤ b ∧ f x ≤ c
  have hSne : ∃ x, x ∈ S := ⟨a, le_refl a, hab, hfa⟩
  have hSbd : ∃ B, ∀ x ∈ S, x ≤ B := ⟨b, fun x hx => hx.right.left⟩
  cases completeness S hSne hSbd with
  | intro s hs =>
    have hSA : a ≤ s := hs.left a ⟨le_refl a, hab, hfa⟩
    have hSB : s ≤ b := hs.right b (fun x hx => hx.right.left)
    have hfsle : f s ≤ c := by
      refine by_contra fun hnot => ?_
      have hcfs : c < f s := by
        have hle : c ≤ f s := by
          cases le_total (f s) c with
          | inl h => exact absurd h hnot
          | inr h => exact h
        refine ⟨hle, ?_⟩
        intro hceq
        exact hnot (by rw [hceq]; exact le_refl (f s))
      have hcsT : TendsTo f s (f s) := hcont s hSA hSB
      cases hcsT (f s - c) (sub_pos hcfs) with
      | intro δ hδ =>
        cases exists_lt_of_sup hδ.left hSne hSbd hs with
        | intro x hx =>
          have hxS : x ∈ S := hx.left
          have hxlt : s - δ < x := hx.right
          have hfx : f x ≤ c := hxS.right.right
          have hxs : x ≤ s := hs.left x hxS
          have hxne : x ≠ s := by
            intro heq
            have hfsx : f s = f x := by rw [heq]
            exact lt_irrefl c (lt_of_lt_of_le hcfs (by rw [hfsx]; exact hfx))
          have hxd : abs (x - s) < δ := by
            rw [abs_sub_of_le hxs]
            have h1 := add_lt_add_right hxlt δ
            rw [Ring.sub_add_cancel] at h1
            have h2 := add_lt_add_right h1 (-x)
            rw [Ring.add_assoc, Ring.add_comm δ (-x), ← Ring.add_assoc,
              Ring.add_right_neg, Ring.zero_add] at h2
            rwa [← Ring.sub_eq_add_neg] at h2
          have hlt2 := hδ.right x hxne hxd
          have hle1 : f s - c ≤ f s - f x := by
            have hh := add_le_add_left (neg_le_neg hfx) (f s)
            rwa [← Ring.sub_eq_add_neg, ← Ring.sub_eq_add_neg] at hh
          have hle2 : f s - f x ≤ abs (f x - f s) := by
            have heq : f s - f x = -(f x - f s) := by
              rw [Ring.neg_sub, Ring.sub_eq_add_neg, Ring.add_comm]
            rw [heq]
            exact neg_le_abs_self (f x - f s)
          exact lt_irrefl (f s - c)
            (lt_of_le_of_lt hle1 (lt_of_le_of_lt hle2 hlt2))
    have hcfsle : c ≤ f s := by
      refine by_contra fun hnot => ?_
      have hfsc : f s < c := by
        have hle : f s ≤ c := by
          cases le_total (f s) c with
          | inl h => exact h
          | inr h => exact absurd h hnot
        refine ⟨hle, ?_⟩
        intro hceq
        exact hnot (by rw [hceq]; exact le_refl c)
      have hcsT : TendsTo f s (f s) := hcont s hSA hSB
      cases hcsT (c - f s) (sub_pos hfsc) with
      | intro δ hδ =>
        cases em (s = b) with
        | inl hsb =>
          have hcle : c ≤ f s := by
            rw [← hsb] at hfc
            exact hfc
          exact lt_irrefl c (lt_of_le_of_lt hcle hfsc)
        | inr hne =>
          have hsltb : s < b := ⟨hSB, hne⟩
          have hdpos : 0 < min (b - s) δ := lt_min (sub_pos hsltb) hδ.left
          let x : Real := s + half (min (b - s) δ)
          have hsx : s < x := by
            dsimp [x]
            have hh := add_lt_add_left (half_pos hdpos) s
            rwa [Ring.add_zero] at hh
          have hxne : x ≠ s := by
            intro h
            exact lt_irrefl s (by rwa [h] at hsx)
          have hxbound : x ≤ b := by
            dsimp [x]
            have h1 := add_lt_add_left (half_lt_self hdpos) s
            have h2 := add_le_add_left (min_le_left (b - s) δ) s
            have h3 : s + (b - s) = b := by
              rw [Ring.add_comm s (b - s), Ring.sub_add_cancel]
            have h2' : s + min (b - s) δ ≤ b := by rwa [h3] at h2
            exact le_of_lt (lt_of_lt_of_le h1 h2')
          have hxd : abs (x - s) < δ := by
            have hxsub : x - s = half (min (b - s) δ) := by
              dsimp [x]
              apply Ring.add_right_cancel (a := s)
              rw [Ring.sub_add_cancel, Ring.add_comm (half (min (b - s) δ)) s]
            rw [hxsub, abs_of_nonneg (le_of_lt (half_pos hdpos))]
            exact lt_of_lt_of_le (half_lt_self hdpos) (min_le_right (b - s) δ)
          have hlt2 := hδ.right x hxne hxd
          have h1 : f x - f s < c - f s :=
            lt_of_le_of_lt (le_abs_self (f x - f s)) hlt2
          have hfxc : f x ≤ c := by
            have hh := add_lt_add_right h1 (f s)
            have hx' : (f x - f s) + f s = f x := Ring.sub_add_cancel (f x) (f s)
            have hc' : (c - f s) + f s = c := Ring.sub_add_cancel c (f s)
            rw [hx', hc'] at hh
            exact le_of_lt hh
          have hxS : x ∈ S :=
            ⟨le_trans a s x hSA (le_of_lt hsx), hxbound, hfxc⟩
          exact lt_irrefl s (lt_of_lt_of_le hsx (hs.left x hxS))
    exact ⟨s, hSA, hSB, le_antisymm (f s) c hfsle hcfsle⟩

end RealAnalysis

end Minilib

