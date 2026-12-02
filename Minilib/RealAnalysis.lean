/-
# Minilib.RealAnalysis

實數上的大定理：本庫中**唯一需要完備性公理**的分析定理都在這裡
（另有 `Real` 層的 Archimedean 性質與 √2）。

內容：區間歸納原理、連續 ⇒ 有界、極值定理 EVT、中間值定理 IVT、Rolle 定理、均值定理 MVT
與其推論（導數符號決定單調、導數為零則常數）、Cauchy 均值定理、L'Hôpital 法則、二階 Taylor 定理、冪函數的導數、
Heine–Cantor（閉區間上連續 ⇒ 均勻連續）、一維不動點定理、Darboux 定理（導函數的中間值性質）。
-/

import Minilib.Real
import Minilib.Limits

set_option autoImplicit false

namespace Minilib

/-! ## 中間值定理（Real，第 6 步） -/

namespace RealAnalysis

open LinearOrderedField Ring CommRing Field Real

/-- **區間歸納原理**：若 `P a` 成立，而且對 `[a,b]` 中每個 `s` 都有 `δ > 0`，
    使得「`P` 在 `s` 左側 `(s − δ, s]` 某點成立 ⇒ `P` 在 `[s, s + δ)`（不超過 `b`）都成立」，
    則 `P b` 成立。
    證明：取 `{x ∈ [a,b] | P x}` 的上確界 `s`，由上確界刻劃在 `(s − δ, s]` 找到 `P` 成立的點，
    往右延拓得矛盾，除非 `s = b`。
    `bound_extend`（有界延拓）與 `heine_cantor`（均勻連續）都由此推出。 -/
theorem interval_induction {a b : Real} (hab : a ≤ b) (P : Real → Prop) (h0 : P a)
    (hstep : ∀ s, a ≤ s → s ≤ b → ∃ δ, 0 < δ ∧
      ∀ x, s - δ < x → x ≤ s → a ≤ x → P x → ∀ t, s ≤ t → t ≤ b → t < s + δ → P t) :
    P b := by
  let S : Set Real := fun x => a ≤ x ∧ x ≤ b ∧ P x
  have haS : a ∈ S := ⟨le_refl a, hab, h0⟩
  have hSne : ∃ x, x ∈ S := ⟨a, haS⟩
  have hSbd : ∃ B, ∀ x ∈ S, x ≤ B := ⟨b, fun x hx => hx.right.left⟩
  obtain ⟨s, hs⟩ := completeness S hSne hSbd
  have hSA : a ≤ s := hs.left a haS
  have hSB : s ≤ b := hs.right b (fun x hx => hx.right.left)
  obtain ⟨δ, hδ, hst⟩ := hstep s hSA hSB
  obtain ⟨x, hxS, hxlt⟩ := exists_lt_of_sup hδ hSne hSbd hs
  have hext := hst x hxlt (hs.left x hxS) hxS.left hxS.right.right
  have hsδ : s < s + δ := lt_add_of_pos hδ
  -- `s = b`：否則 `t = min b (s + δ/2) > s` 也滿足 `P`，與 `s` 為上界矛盾
  have hbs : b ≤ s := by
    refine by_contra fun hnot => ?_
    have hsltb : s < b := lt_of_not_ge hnot
    have hst' : s < min b (s + half δ) := lt_min hsltb (lt_add_of_pos (half_pos hδ))
    have htδ : min b (s + half δ) < s + δ :=
      lt_of_le_of_lt (min_le_right _ _) (add_lt_add_left (half_lt_self hδ) s)
    have hPt := hext _ (le_of_lt hst') (min_le_left _ _) htδ
    exact lt_irrefl s (lt_of_lt_of_le hst'
      (hs.left _ ⟨le_trans _ _ _ hSA (le_of_lt hst'), min_le_left _ _, hPt⟩))
  exact hext b hSB (le_refl b) (lt_of_le_of_lt hbs hsδ)

/-- **有界延拓原理**：若 `[a,b]` 的每一點附近都有「好」的上界，
    而且好上界對 `max` 封閉，則整個 `[a,b]` 有一個好上界。
    以 `P x =`「`[a, x]` 上有好上界」套用 `interval_induction`。
    `continuousOn_bddAbove`（好 = 任意）與 `EVT`（好 = 小於 sup）共用此論證。 -/
theorem bound_extend {f : Real → Real} {a b : Real} (good : Real → Prop)
    (hmax : ∀ B C, good B → good C → good (max B C)) (hab : a ≤ b)
    (hloc : ∀ s, a ≤ s → s ≤ b →
      ∃ δ, 0 < δ ∧ ∃ M, good M ∧ ∀ y, abs (y - s) < δ → f y ≤ M) :
    ∃ B, good B ∧ ∀ y, a ≤ y → y ≤ b → f y ≤ B := by
  refine interval_induction hab (fun x => ∃ B, good B ∧ ∀ y, a ≤ y → y ≤ x → f y ≤ B) ?_ ?_
  · obtain ⟨δ, hδ, M, hgM, hM⟩ := hloc a (le_refl a) hab
    refine ⟨M, hgM, fun y hay hya => ?_⟩
    rw [le_antisymm y a hya hay]
    exact hM a (abs_sub_self_lt hδ)
  · intro s hsa hsb
    obtain ⟨δ, hδ, M, hgM, hM⟩ := hloc s hsa hsb
    refine ⟨half δ, half_pos hδ, fun x hxlt _ _ ⟨Bx, hgB, hBx⟩ t _ _ htlt => ?_⟩
    refine ⟨max Bx M, hmax Bx M hgB hgM, fun y hay hyt => ?_⟩
    cases le_total y x with
    | inl hyx => exact le_trans _ _ _ (hBx y hay hyx) (le_max_left Bx M)
    | inr hxy =>
      have hyd := abs_sub_lt_of_mem (lt_of_lt_of_le hxlt hxy)
        (le_of_lt (lt_of_le_of_lt hyt htlt)) (half_lt_self hδ)
      exact le_trans _ _ _ (hM y hyd) (le_max_right Bx M)

/-- **連續 ⇒ 有界**：在閉區間 `[a,b]` 上連續的實函數有上界。 -/
theorem continuousOn_bddAbove {f : Real → Real} {a b : Real}
    (hab : a ≤ b) (hcont : ContinuousOn f a b) :
    ∃ B, ∀ x, a ≤ x → x ≤ b → f x ≤ B := by
  obtain ⟨B, _, hB⟩ := bound_extend (f := f) (fun _ => True) (fun _ _ _ _ => trivial) hab
    (fun s hsa hsb => by
      obtain ⟨δ, hδ, M, hM⟩ := continuousAt_local_bound (hcont s hsa hsb)
      exact ⟨δ, hδ, M, trivial, hM⟩)
  exact ⟨B, hB⟩

/-- **極值定理（上確界可達）**：在閉區間 `[a,b]` 上連續的實函數在某點取得最大值。
    取值域的上確界 `M`；若 `M` 不可達，則每點附近都有小於 `M` 的上界，
    由 `bound_extend` 得整體上界 `C < M`，與 `M` 為最小上界矛盾。 -/
theorem EVT {f : Real → Real} {a b : Real}
    (hab : a ≤ b) (hcont : ContinuousOn f a b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → f y ≤ f x := by
  obtain ⟨B, hB⟩ := continuousOn_bddAbove hab hcont
  let R : Set Real := fun v => ∃ x, a ≤ x ∧ x ≤ b ∧ v = f x
  have hRne : ∃ v, v ∈ R := ⟨f a, a, le_refl a, hab, rfl⟩
  have hRbd : ∃ C, ∀ v ∈ R, v ≤ C := ⟨B, fun v ⟨x, hax, hxb, hv⟩ => by
    rw [hv]; exact hB x hax hxb⟩
  obtain ⟨M, hM⟩ := completeness R hRne hRbd
  have hattain : ∃ x, a ≤ x ∧ x ≤ b ∧ f x = M := by
    refine by_contra fun hno => ?_
    have hltM : ∀ x, a ≤ x → x ≤ b → f x < M := fun x hax hxb =>
      ⟨hM.left (f x) ⟨x, hax, hxb, rfl⟩, fun heq => hno ⟨x, hax, hxb, heq⟩⟩
    obtain ⟨C, hCM, hC⟩ := bound_extend (f := f) (· < M)
      (fun _ _ hB hC => max_lt hB hC) hab
      (fun s hsa hsb => continuousAt_gap (hcont s hsa hsb) (hltM s hsa hsb))
    have hub : ∀ v ∈ R, v ≤ C := fun v ⟨x, hax, hxb, hv⟩ => by
      rw [hv]; exact hC x hax hxb
    exact lt_irrefl C (lt_of_lt_of_le hCM (hM.right C hub))
  obtain ⟨x, hax, hxb, hx⟩ := hattain
  exact ⟨x, hax, hxb, fun y hay hyb => by
    rw [hx]; exact hM.left (f y) ⟨y, hay, hyb, rfl⟩⟩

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
                  rw [dist_eq_abs, abs_sub_of_le hxc] at hd
                  exact hd
                have h2 := lt_of_lt_of_le h1 (min_le_left (c - a) (b - c))
                exact le_of_lt (lt_of_sub_lt_sub h2)
            · cases le_total c x with
              | inl hcx =>
                have h1 : x - c < δ := by
                  rw [dist_eq_abs, abs_of_nonneg (sub_nonneg hcx)] at hd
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

/-! ## 均值定理的推論 -/

/-- `ContinuousOn` 限制到子區間。 -/
theorem continuousOn_sub {f : Real → Real} {a b x y : Real} (h : ContinuousOn f a b)
    (hax : a ≤ x) (hyb : y ≤ b) : ContinuousOn f x y :=
  fun t hxt hty => h t (le_trans _ _ _ hax hxt) (le_trans _ _ _ hty hyb)

/-- 均值定理的乘法形式（在子區間 `[x, y] ⊆ [a, b]` 上）：`f y − f x = f'(c)·(y − x)`。 -/
theorem mvt_sub {f f' : Real → Real} {a b x y : Real} (hcont : ContinuousOn f a b)
    (hdiff : ∀ t, a < t → t < b → HasDerivAt f t (f' t)) (hax : a ≤ x) (hxy : x < y)
    (hyb : y ≤ b) : ∃ c, a < c ∧ c < b ∧ f y - f x = f' c * (y - x) := by
  obtain ⟨c, hxc, hcy, hc⟩ := MVT hxy (continuousOn_sub hcont hax hyb)
    (fun t h1 h2 => hdiff t (lt_of_le_of_lt hax h1) (lt_of_lt_of_le h2 hyb))
  refine ⟨c, lt_of_le_of_lt hax hxc, lt_of_lt_of_le hcy hyb, ?_⟩
  rw [hc, div_mul_cancel _ _ (Ne.symm (sub_pos hxy).right)]

/-- **導數非負 ⇒ 遞增**。 -/
theorem monotone_of_deriv_nonneg {f f' : Real → Real} {a b : Real} (hcont : ContinuousOn f a b)
    (hdiff : ∀ t, a < t → t < b → HasDerivAt f t (f' t))
    (hpos : ∀ t, a < t → t < b → 0 ≤ f' t) :
    ∀ x y, a ≤ x → x ≤ y → y ≤ b → f x ≤ f y := by
  intro x y hax hxy hyb
  cases em (x = y) with
  | inl he => rw [he]; exact le_refl _
  | inr hne =>
    obtain ⟨c, hac, hcb, hc⟩ := mvt_sub hcont hdiff hax ⟨hxy, hne⟩ hyb
    have h0 : 0 ≤ f y - f x := by rw [hc]; exact mul_nonneg (hpos c hac hcb) (sub_nonneg hxy)
    have h1 := add_le_add_right h0 (f x)
    rwa [zero_add, Ring.sub_add_cancel] at h1

/-- **導數為正 ⇒ 嚴格遞增**。 -/
theorem strictMono_of_deriv_pos {f f' : Real → Real} {a b : Real} (hcont : ContinuousOn f a b)
    (hdiff : ∀ t, a < t → t < b → HasDerivAt f t (f' t))
    (hpos : ∀ t, a < t → t < b → 0 < f' t) :
    ∀ x y, a ≤ x → x < y → y ≤ b → f x < f y := by
  intro x y hax hxy hyb
  obtain ⟨c, hac, hcb, hc⟩ := mvt_sub hcont hdiff hax hxy hyb
  have h0 : 0 < f y - f x := by rw [hc]; exact mul_pos (hpos c hac hcb) (sub_pos hxy)
  have h1 := add_lt_add_right h0 (f x)
  rwa [zero_add, Ring.sub_add_cancel] at h1

/-- **導數為零 ⇒ 常數**。 -/
theorem const_of_deriv_zero {f f' : Real → Real} {a b : Real} (hcont : ContinuousOn f a b)
    (hdiff : ∀ t, a < t → t < b → HasDerivAt f t (f' t))
    (hzero : ∀ t, a < t → t < b → f' t = 0) :
    ∀ x, a ≤ x → x ≤ b → f x = f a := by
  intro x hax hxb
  cases em (a = x) with
  | inl he => rw [he]
  | inr hne =>
    obtain ⟨c, hac, hcb, hc⟩ := mvt_sub hcont hdiff (le_refl a) ⟨hax, hne⟩ hxb
    rw [hzero c hac hcb, zero_mul] at hc
    exact sub_eq_zero hc

/-! ## Cauchy 均值定理與 L'Hôpital 法則 -/

/-- **Cauchy 均值定理**：`(f b − f a)·g'(c) = (g b − g a)·f'(c)`，`c ∈ (a, b)`。
    對 `h = (f b − f a)·g − (g b − g a)·f` 用 Rolle 定理。 -/
theorem cauchy_mvt {f g f' g' : Real → Real} {a b : Real} (hab : a < b)
    (hfc : ContinuousOn f a b) (hgc : ContinuousOn g a b)
    (hf : ∀ x, a < x → x < b → HasDerivAt f x (f' x))
    (hg : ∀ x, a < x → x < b → HasDerivAt g x (g' x)) :
    ∃ c, a < c ∧ c < b ∧ (f b - f a) * g' c = (g b - g a) * f' c := by
  have hha : (f b - f a) * g a - (g b - g a) * f a = f b * g a - g b * f a := by
    ring_ac_cancel (f a * g a)
  have hhb : (f b - f a) * g b - (g b - g a) * f b = f b * g a - g b * f a := by
    ring_ac_cancel (f b * g b)
  obtain ⟨c, hac, hcb, hc⟩ := rolle (g := fun x => (f b - f a) * g x - (g b - g a) * f x)
    (g' := fun x => (f b - f a) * g' x - (g b - g a) * f' x) hab
    (fun x h1 h2 => continuousAt_sub (continuousAt_const_mul _ (hgc x h1 h2))
      (continuousAt_const_mul _ (hfc x h1 h2)))
    (fun x h1 h2 => deriv_sub (deriv_const_mul _ (hg x h1 h2)) (deriv_const_mul _ (hf x h1 h2)))
    (by show (f b - f a) * g a - (g b - g a) * f a = (f b - f a) * g b - (g b - g a) * f b
        rw [hha, hhb])
  exact ⟨c, hac, hcb, sub_eq_zero hc⟩

/-- L'Hôpital 的一側（`a < x`）：存在 `c ∈ (a, x)` 使 `g x ≠ 0` 且 `f x / g x = f'(c) / g'(c)`。 -/
theorem lhopital_right {f g f' g' : Real → Real} {a x δ0 : Real}
    (hf : ∀ t, abs (t - a) < δ0 → HasDerivAt f t (f' t))
    (hg : ∀ t, abs (t - a) < δ0 → HasDerivAt g t (g' t))
    (hg' : ∀ t, t ≠ a → abs (t - a) < δ0 → g' t ≠ 0)
    (hfa : f a = 0) (hga : g a = 0) (hax : a < x) (hx : abs (x - a) < δ0) :
    ∃ c, a < c ∧ c < x ∧ f x / g x = f' c / g' c := by
  have hin : ∀ t, a ≤ t → t ≤ x → abs (t - a) < δ0 := fun t h1 h2 =>
    lt_of_le_of_lt (abs_sub_le_right h1 h2) hx
  have hcont : ∀ (u : Real → Real) (u' : Real → Real),
      (∀ t, abs (t - a) < δ0 → HasDerivAt u t (u' t)) → ContinuousOn u a x :=
    fun u u' hu t h1 h2 => continuousAt_of_deriv (hu t (hin t h1 h2))
  have hne : ∀ t, a < t → t < x → g' t ≠ 0 := fun t h1 h2 =>
    hg' t (Ne.symm h1.right) (hin t (le_of_lt h1) (le_of_lt h2))
  -- `g x ≠ 0`：否則 Rolle 給出 `g' = 0` 的點
  have hgx : g x ≠ 0 := fun h0 => by
    obtain ⟨c, h1, h2, hc⟩ := rolle hax (hcont g g' hg)
      (fun t h1 h2 => hg t (hin t (le_of_lt h1) (le_of_lt h2))) (by rw [hga, h0])
    exact hne c h1 h2 hc
  obtain ⟨c, h1, h2, hc⟩ := cauchy_mvt hax (hcont f f' hf) (hcont g g' hg)
    (fun t h1 h2 => hf t (hin t (le_of_lt h1) (le_of_lt h2)))
    (fun t h1 h2 => hg t (hin t (le_of_lt h1) (le_of_lt h2)))
  rw [hfa, hga, sub_zero, sub_zero] at hc
  exact ⟨c, h1, h2, Field.div_eq_div_of_mul_eq hgx (hne c h1 h2) (by rw [hc, mul_comm])⟩

/-- L'Hôpital 的另一側（`x < a`）。 -/
theorem lhopital_left {f g f' g' : Real → Real} {a x δ0 : Real}
    (hf : ∀ t, abs (t - a) < δ0 → HasDerivAt f t (f' t))
    (hg : ∀ t, abs (t - a) < δ0 → HasDerivAt g t (g' t))
    (hg' : ∀ t, t ≠ a → abs (t - a) < δ0 → g' t ≠ 0)
    (hfa : f a = 0) (hga : g a = 0) (hxa : x < a) (hx : abs (x - a) < δ0) :
    ∃ c, x < c ∧ c < a ∧ f x / g x = f' c / g' c := by
  have hin : ∀ t, x ≤ t → t ≤ a → abs (t - a) < δ0 := fun t h1 h2 =>
    lt_of_le_of_lt (abs_sub_le_left h1 h2) hx
  have hcont : ∀ (u : Real → Real) (u' : Real → Real),
      (∀ t, abs (t - a) < δ0 → HasDerivAt u t (u' t)) → ContinuousOn u x a :=
    fun u u' hu t h1 h2 => continuousAt_of_deriv (hu t (hin t h1 h2))
  have hne : ∀ t, x < t → t < a → g' t ≠ 0 := fun t h1 h2 =>
    hg' t h2.right (hin t (le_of_lt h1) (le_of_lt h2))
  have hgx : g x ≠ 0 := fun h0 => by
    obtain ⟨c, h1, h2, hc⟩ := rolle hxa (hcont g g' hg)
      (fun t h1 h2 => hg t (hin t (le_of_lt h1) (le_of_lt h2))) (by rw [hga, h0])
    exact hne c h1 h2 hc
  obtain ⟨c, h1, h2, hc⟩ := cauchy_mvt hxa (hcont f f' hf) (hcont g g' hg)
    (fun t h1 h2 => hf t (hin t (le_of_lt h1) (le_of_lt h2)))
    (fun t h1 h2 => hg t (hin t (le_of_lt h1) (le_of_lt h2)))
  rw [hfa, hga, sub_eq_add_neg, sub_eq_add_neg, zero_add, zero_add, neg_mul, neg_mul] at hc
  have hc' : f x * g' c = g x * f' c := by rw [← neg_neg (f x * g' c), hc, neg_neg]
  exact ⟨c, h1, h2, Field.div_eq_div_of_mul_eq hgx (hne c h1 h2) (by rw [hc', mul_comm])⟩

/-- **L'Hôpital 法則（0/0 型）**：`f(a) = g(a) = 0`，`f, g` 在 `a` 附近可微，
    `g'` 在 `a` 以外不為零，且 `f'/g' → L` ⇒ `f/g → L`。
    （本版本要求 `f, g` 在 `a` 點也可微，比教科書版本稍強。） -/
theorem lhopital {f g f' g' : Real → Real} {a L δ0 : Real} (hδ0 : 0 < δ0)
    (hf : ∀ t, abs (t - a) < δ0 → HasDerivAt f t (f' t))
    (hg : ∀ t, abs (t - a) < δ0 → HasDerivAt g t (g' t))
    (hg' : ∀ t, t ≠ a → abs (t - a) < δ0 → g' t ≠ 0)
    (hfa : f a = 0) (hga : g a = 0)
    (hlim : TendsTo (fun x => f' x / g' x) a L) :
    TendsTo (fun x => f x / g x) a L := by
  intro ε hε
  obtain ⟨δ1, hδ1, h1⟩ := hlim ε hε
  refine ⟨min δ0 δ1, lt_min hδ0 hδ1, fun x hxa hd => ?_⟩
  have hx0 : abs (x - a) < δ0 := lt_of_lt_of_le hd (min_le_left _ _)
  have hx1 : abs (x - a) < δ1 := lt_of_lt_of_le hd (min_le_right _ _)
  show abs (f x / g x - L) < ε
  cases le_total a x with
  | inl hle =>
    obtain ⟨c, hac, hcx, hq⟩ :=
      lhopital_right hf hg hg' hfa hga ⟨hle, Ne.symm hxa⟩ hx0
    rw [hq]
    exact h1 c (Ne.symm hac.right) (lt_trans (abs_sub_lt_right (le_of_lt hac) hcx) hx1)
  | inr hle =>
    obtain ⟨c, hxc, hca, hq⟩ := lhopital_left hf hg hg' hfa hga ⟨hle, hxa⟩ hx0
    rw [hq]
    exact h1 c hca.right (lt_trans (abs_sub_lt_left hxc (le_of_lt hca)) hx1)

/-! ## 二階 Taylor 定理 -/

/-- **二階 Taylor 定理（Lagrange 餘項）**：`f`、`f'` 在 `[a, x]` 上可微 ⇒ 存在 `ξ ∈ (a, x)` 使
    `2·(f(x) − f(a) − f'(a)(x − a)) = f''(ξ)·(x − a)²`。
    對 `g(t) = f(x) − f(t) − f'(t)(x − t) − M(x − t)²`（`M` 使 `g(a) = 0`）用 Rolle 定理：
    `g'(t) = (x − t)(2M − f''(t))`。 -/
theorem taylor2 {f f' f'' : Real → Real} {a x : Real} (hax : a < x)
    (hf : ∀ t, a ≤ t → t ≤ x → HasDerivAt f t (f' t))
    (hf2 : ∀ t, a ≤ t → t ≤ x → HasDerivAt f' t (f'' t)) :
    ∃ ξ, a < ξ ∧ ξ < x ∧ 2 * (f x - f a - f' a * (x - a)) = f'' ξ * ((x - a) * (x - a)) := by
  have hD : (x - a) * (x - a) ≠ 0 := by
    have h := sub_pos hax
    exact Ne.symm (mul_pos h h).right
  let N := f x - f a - f' a * (x - a)
  let M := N * inv ((x - a) * (x - a))
  have hMD : M * ((x - a) * (x - a)) = N := by
    show N * inv ((x - a) * (x - a)) * ((x - a) * (x - a)) = N
    rw [mul_assoc, Field.inv_mul_cancel _ hD, mul_one]
  let g : Real → Real := fun t => f x - f t - f' t * (x - t) - M * ((x - t) * (x - t))
  let g' : Real → Real := fun t => 0 - f' t - (f'' t * (x - t) + f' t * (0 - 1))
    - M * ((0 - 1) * (x - t) + (x - t) * (0 - 1))
  have hg : ∀ t, a ≤ t → t ≤ x → HasDerivAt g t (g' t) := fun t h1 h2 => by
    have hxt : HasDerivAt (fun s => x - s) t (0 - 1) := deriv_sub (deriv_const x t) (deriv_id t)
    exact deriv_sub (deriv_sub (deriv_sub (deriv_const _ t) (hf t h1 h2))
      (deriv_mul (hf2 t h1 h2) hxt)) (deriv_const_mul M (deriv_mul hxt hxt))
  have hga : g a = 0 := by
    show f x - f a - f' a * (x - a) - M * ((x - a) * (x - a)) = 0
    rw [hMD]; exact sub_self N
  have hgx : g x = 0 := by
    show f x - f x - f' x * (x - x) - M * ((x - x) * (x - x)) = 0
    rw [sub_self, sub_self, mul_zero, mul_zero, mul_zero, sub_self, sub_self]
  obtain ⟨ξ, h1, h2, hξ⟩ := rolle hax (fun t ha hb => continuousAt_of_deriv (hg t ha hb))
    (fun t ha hb => hg t (le_of_lt ha) (le_of_lt hb)) (by rw [hga, hgx])
  -- `g'(ξ) = (x − ξ)(2M − f''(ξ)) = 0`，而 `x − ξ ≠ 0`
  have hfac : g' ξ = (x - ξ) * (M + M - f'' ξ) := by
    show 0 - f' ξ - (f'' ξ * (x - ξ) + f' ξ * (0 - 1)) - M * ((0 - 1) * (x - ξ) + (x - ξ) * (0 - 1))
      = (x - ξ) * (M + M - f'' ξ)
    ring_ac_cancel (f' ξ)
  rw [hfac] at hξ
  have hxξ : x - ξ ≠ 0 := Ne.symm (sub_pos h2).right
  have h2M : M + M = f'' ξ := by
    cases Field.mul_eq_zero _ _ hξ with
    | inl h => exact absurd h hxξ
    | inr h => exact sub_eq_zero h
  refine ⟨ξ, h1, h2, ?_⟩
  show 2 * N = _
  rw [← hMD, ← h2M, two_eq]
  ring_ac

/-! ## 冪函數的導數 -/

/-- **`(xⁿ)' = n·xⁿ⁻¹`**（`n = 0` 時右邊為 `0`）。 -/
theorem deriv_npow (n : Nat) (a : Real) :
    HasDerivAt (fun x => npow x n) a (natCast n * npow a (n - 1)) := by
  induction n with
  | zero =>
    exact deriv_eq_of (deriv_const _ a) (by show (0 : Real) = 0 * npow a 0; rw [zero_mul])
  | succ n ih =>
    have h := deriv_mul ih (deriv_id a)
    refine deriv_eq_of h ?_
    show natCast n * npow a (n - 1) * a + npow a n * 1 = (natCast n + 1) * npow a n
    cases n with
    | zero =>
      show natCast 0 * npow a 0 * a + npow a 0 * 1 = (natCast 0 + 1) * npow a 0
      show (0 : Real) * npow a 0 * a + npow a 0 * 1 = ((0 : Real) + 1) * npow a 0
      rw [zero_mul, zero_mul, zero_add, zero_add, mul_one, one_mul]
    | succ m =>
      show natCast (m + 1) * npow a m * a + npow a (m + 1) * 1
        = (natCast (m + 1) + 1) * (npow a m * a)
      rw [npow_succ]; ring_ac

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

/-! ## Darboux 定理 -/

/-- 差商在 `a` 右側為負 ⇒ 右側某點的函數值比 `f a` 小（`f'(a) < 0` 的局部意義）。 -/
theorem lt_right_of_deriv_neg {g : Real → Real} {a b d : Real} (hab : a < b)
    (hg : HasDerivAt g a d) (hd : d < 0) : ∃ t, a < t ∧ t ≤ b ∧ g t < g a := by
  obtain ⟨δ, hδ, hq⟩ := tendsTo_eventually_pos (neg_pos_of_neg hd) (lim_neg hg)
  have hm : 0 < min δ (b - a) := lt_min hδ (sub_pos hab)
  let t := a + half (min δ (b - a))
  have hta : t - a = half (min δ (b - a)) := by show a + _ - a = _; ring_ac_cancel a
  have htpos : 0 < t - a := by rw [hta]; exact half_pos hm
  have htb : t ≤ b := by
    have h1 : t - a ≤ b - a := by
      rw [hta]; exact le_trans _ _ _ (le_of_lt (half_lt_self hm)) (min_le_right _ _)
    have := add_le_add_right h1 a
    rwa [Ring.sub_add_cancel, Ring.sub_add_cancel] at this
  have hdist : abs (t - a) < δ := by
    rw [abs_of_nonneg (le_of_lt htpos), hta]
    exact lt_of_lt_of_le (half_lt_self hm) (min_le_left _ _)
  have hneg := hq t (fun h => (Ne.symm htpos.right) (by rw [h, sub_self])) hdist
  -- `−(g t − g a)/(t − a) > 0` 且 `t − a > 0` ⇒ `g t − g a < 0`
  have hprod : 0 < -((g t - g a) / (t - a)) * (t - a) := mul_pos hneg htpos
  rw [neg_mul, div_mul_cancel _ _ (Ne.symm htpos.right)] at hprod
  exact ⟨t, lt_of_sub_pos htpos, htb, lt_of_neg_sub_pos hprod⟩

/-- 對稱版本：`g'(b) > 0` ⇒ `b` 左側某點的函數值比 `g b` 小。 -/
theorem lt_left_of_deriv_pos {g : Real → Real} {a b d : Real} (hab : a < b)
    (hg : HasDerivAt g b d) (hd : 0 < d) : ∃ t, a ≤ t ∧ t < b ∧ g t < g b := by
  obtain ⟨δ, hδ, hq⟩ := tendsTo_eventually_pos hd hg
  have hm : 0 < min δ (b - a) := lt_min hδ (sub_pos hab)
  let t := b - half (min δ (b - a))
  have hbt : b - t = half (min δ (b - a)) := by show b - (b - _) = _; exact sub_sub_self _ _
  have hbtpos : 0 < b - t := by rw [hbt]; exact half_pos hm
  have hat : a ≤ t := by
    have h1 : b - t ≤ b - a := by
      rw [hbt]; exact le_trans _ _ _ (le_of_lt (half_lt_self hm)) (min_le_right _ _)
    have h2 := add_le_add_right (add_le_add_left h1 (-b)) (t + a)
    have e1 : -b + (b - t) + (t + a) = a := by ring_ac_cancel (b + t)
    have e2 : -b + (b - a) + (t + a) = t := by ring_ac_cancel (a + b)
    rwa [e1, e2] at h2
  have hdist : abs (t - b) < δ := by
    rw [abs_sub_of_le (le_of_lt (lt_of_sub_pos hbtpos)), hbt]
    exact lt_of_lt_of_le (half_lt_self hm) (min_le_left _ _)
  have htne : t ≠ b := fun h => (Ne.symm hbtpos.right) (by rw [h, sub_self])
  have hpos := hq t htne hdist
  have hprod : 0 < (g t - g b) / (t - b) * (b - t) := mul_pos hpos hbtpos
  have htb0 : t - b ≠ 0 := fun h => htne (sub_eq_zero h)
  rw [sub_swap b t, mul_neg, div_mul_cancel _ _ htb0] at hprod
  exact ⟨t, hat, lt_of_sub_pos hbtpos, lt_of_neg_sub_pos hprod⟩

/-- **Darboux 定理**：導函數具有中間值性質（即使不連續）。
    `f` 在 `[a, b]` 上可微、`f'(a) < c < f'(b)` ⇒ 存在 `x ∈ (a, b)` 使 `f'(x) = c`。
    `g(x) = f(x) − cx` 的最小值不在端點，再用 Fermat 引理。 -/
theorem darboux {f f' : Real → Real} {a b c : Real} (hab : a < b)
    (hf : ∀ x, a ≤ x → x ≤ b → HasDerivAt f x (f' x)) (hca : f' a < c) (hcb : c < f' b) :
    ∃ x, a < x ∧ x < b ∧ f' x = c := by
  let g : Real → Real := fun x => f x - c * x
  have hg : ∀ x, a ≤ x → x ≤ b → HasDerivAt g x (f' x - c) := fun x h1 h2 =>
    deriv_eq_of (deriv_sub (hf x h1 h2) (deriv_const_mul c (deriv_id x)))
      (by rw [Ring.mul_one])
  obtain ⟨x0, hax, hxb, hmin⟩ := EVT_min (le_of_lt hab)
    (fun x h1 h2 => continuousAt_of_deriv (hg x h1 h2))
  -- 最小值不在 `a`
  have hxa : a < x0 := by
    refine ⟨hax, fun he => ?_⟩
    obtain ⟨t, hat, htb, hlt⟩ := lt_right_of_deriv_neg hab (hg a (le_refl a) (le_of_lt hab))
      (by have := add_lt_add_right hca (-c); rwa [add_right_neg, ← sub_eq_add_neg] at this)
    have := hmin t (le_of_lt hat) htb
    rw [← he] at this
    exact lt_irrefl _ (lt_of_lt_of_le hlt this)
  -- 最小值不在 `b`
  have hxb' : x0 < b := by
    refine ⟨hxb, fun he => ?_⟩
    obtain ⟨t, hat, htb, hlt⟩ := lt_left_of_deriv_pos hab (hg b (le_of_lt hab) (le_refl b))
      (sub_pos hcb)
    have := hmin t hat (le_of_lt htb)
    rw [he] at this
    exact lt_irrefl _ (lt_of_lt_of_le hlt this)
  -- 內部極小值：`−g` 的局部極大值，Fermat 引理
  have hloc := local_max_of_global (f := fun x => -g x) (M := -g x0) hxa hxb'
    (fun y h1 h2 => neg_le_neg (hmin y h1 h2)) rfl
  have hz := fermat hloc (deriv_neg (hg x0 (le_of_lt hxa) (le_of_lt hxb')))
  refine ⟨x0, hxa, hxb', ?_⟩
  have h0 : f' x0 - c = 0 := by rw [← neg_neg (f' x0 - c), hz, neg_zero]
  exact sub_eq_zero h0

/-! ## 一維不動點定理 -/

/-- **一維不動點定理**（Brouwer 的一維版）：連續的 `f : [a, b] → [a, b]` 必有不動點。
    對 `h(x) = x − f(x)` 用中間值定理：`h(a) ≤ 0 ≤ h(b)`。 -/
theorem fixed_point {f : Real → Real} {a b : Real} (hab : a ≤ b) (hcont : ContinuousOn f a b)
    (hmap : ∀ x, a ≤ x → x ≤ b → a ≤ f x ∧ f x ≤ b) : ∃ c, a ≤ c ∧ c ≤ b ∧ f c = c := by
  have ha : a - f a ≤ 0 := by
    have h := (hmap a (le_refl a) hab).left
    have := add_le_add_right h (-f a)
    rwa [add_right_neg, ← sub_eq_add_neg] at this
  have hb : 0 ≤ b - f b := sub_nonneg (hmap b hab (le_refl b)).right
  obtain ⟨c, hac, hcb, hc⟩ := IVT (f := fun x => x - f x) (c := 0) hab
    (fun x h1 h2 => continuousAt_sub (continuousAt_id x) (hcont x h1 h2)) ha hb
  exact ⟨c, hac, hcb, (sub_eq_zero hc).symm⟩

/-! ## Heine–Cantor：閉區間上連續 ⇒ 均勻連續 -/

/-- 在 `[a,b]` 上**均勻連續**：同一個 `δ` 對區間內所有點都有效。 -/
def UniformContinuousOn (f : Real → Real) (a b : Real) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x y, a ≤ x → x ≤ b → a ≤ y → y ≤ b →
    abs (x - y) < δ → abs (f x - f y) < ε

/-- 輔助：`x` 在 `(s − d, s]`、`y, z ≤ t < s + d`、`z ≥ x`、`|y − z| < d`
    ⇒ `y`、`z` 都落在 `(s − 2d, s + 2d)`。 -/
theorem near_pair {s d x y z t : Real} (hx : s - d < x) (hxz : x ≤ z) (hyt : y ≤ t)
    (hzt : z ≤ t) (ht : t < s + d) (hyz : abs (y - z) < d) (hd : 0 < d) :
    abs (y - s) < d + d ∧ abs (z - s) < d + d := by
  have hdd : s + d < s + (d + d) := add_lt_add_left (lt_add_of_pos hd) s
  have hsub : s - (d + d) < s - d := by
    have := add_lt_add_left (neg_neg_of_pos hd) (s + -d)
    have e : s + -d + -d = s - (d + d) := by ring_ac
    rwa [add_zero, e, ← sub_eq_add_neg] at this
  have hz_lo : s - (d + d) < z := lt_of_lt_of_le (lt_trans hsub hx) hxz
  have hy_lo : s - (d + d) < y := by
    have h1 : z - y < d := lt_of_le_of_lt (by rw [sub_swap]; exact neg_le_abs_self _) hyz
    have h2 : z - d < y := by
      have := add_lt_add_right h1 (y - d)
      have e1 : z - y + (y - d) = z - d := by ring_ac_cancel y
      have e2 : d + (y - d) = y := by ring_ac_cancel d
      rwa [e1, e2] at this
    have h3 : s - (d + d) < z - d := by
      have := add_lt_add_right (lt_of_lt_of_le hx hxz) (-d)
      have e1 : s - d + -d = s - (d + d) := by ring_ac
      rwa [e1, ← sub_eq_add_neg] at this
    exact lt_trans h3 h2
  exact ⟨abs_sub_lt_of_lt hy_lo (lt_trans (lt_of_le_of_lt hyt ht) hdd),
    abs_sub_lt_of_lt hz_lo (lt_trans (lt_of_le_of_lt hzt ht) hdd)⟩

/-- **Heine–Cantor 定理**：在閉區間 `[a,b]` 上連續的實函數均勻連續。
    以 `P x =`「`[a, x]` 上存在共同的 `δ`」套用 `interval_induction`：
    在 `s` 附近用連續性的 `δ₀`（誤差 `ε/2`），把共同的 `δ` 往右延拓。 -/
theorem heine_cantor {f : Real → Real} {a b : Real} (hab : a ≤ b)
    (hcont : ContinuousOn f a b) : UniformContinuousOn f a b := by
  intro ε hε
  have key := interval_induction hab (fun x => ∃ δ, 0 < δ ∧ ∀ y z, a ≤ y → y ≤ x →
      a ≤ z → z ≤ x → abs (y - z) < δ → abs (f y - f z) < ε) ?_ ?_
  · obtain ⟨δ, hδ, hb⟩ := key
    exact ⟨δ, hδ, fun x y hax hxb hay hyb hxy => hb x y hax hxb hay hyb hxy⟩
  · -- `P a`：`[a, a]` 只有一點
    refine ⟨1, zero_lt_one, fun y z hay hya haz hza _ => ?_⟩
    rw [le_antisymm y a hya hay, le_antisymm z a hza haz]
    exact abs_sub_self_lt hε
  · intro s hsa hsb
    -- 在 `s` 的連續性：`|w − s| < δ₀ ⇒ |f w − f s| < ε/2`
    obtain ⟨δ0, hδ0, hc0⟩ := hcont s hsa hsb (half ε) (half_pos hε)
    have hc : ∀ w, abs (w - s) < δ0 → abs (f w - f s) < half ε := fun w hw => by
      cases em (w = s) with
      | inl he => rw [he]; exact abs_sub_self_lt (half_pos hε)
      | inr hne => exact hc0 w hne hw
    have hd : 0 < half δ0 := half_pos hδ0
    refine ⟨half δ0, hd, fun x hxlt _ _ ⟨δx, hδx, hbx⟩ t _ _ htlt => ?_⟩
    refine ⟨min δx (half δ0), lt_min hδx hd, fun y z hay hyt haz hzt hyz => ?_⟩
    have hyz' : abs (y - z) < half δ0 := lt_of_lt_of_le hyz (min_le_right _ _)
    -- 兩點都在 `s` 附近時，經由 `f s` 估計
    have hnear : abs (y - s) < δ0 → abs (z - s) < δ0 → abs (f y - f z) < ε := by
      intro h1 h2
      have e : f y - f z = (f y - f s) + -(f z - f s) := by ring_ac_cancel_left (f s)
      rw [e]
      refine lt_of_le_of_lt (abs_triangle _ _) ?_
      rw [abs_neg]
      have := add_lt_add_of_lt_of_le (hc y h1) (le_of_lt (hc z h2))
      rwa [half_add] at this
    cases le_total y x with
    | inl hyx =>
      cases le_total z x with
      | inl hzx => exact hbx y z hay hyx haz hzx (lt_of_lt_of_le hyz (min_le_left _ _))
      | inr hxz =>
        have h := near_pair hxlt hxz hyt hzt htlt hyz' hd
        rw [half_add] at h
        exact hnear h.left h.right
    | inr hxy =>
      have hzy : abs (z - y) < half δ0 := by rw [sub_swap, abs_neg]; exact hyz'
      have h := near_pair hxlt hxy hzt hyt htlt hzy hd
      rw [half_add] at h
      exact hnear h.right h.left

end RealAnalysis

end Minilib
