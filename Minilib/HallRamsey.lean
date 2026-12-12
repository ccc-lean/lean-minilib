/-
# Minilib.HallRamsey
**Hall 婚配定理與 Ramsey 數 `R(3,3) = 6`**。本層只用排中律 `em`
（`Minilib.Logic`）與 Lean 標準公理，不引入新公理。
有限集合以 `List Nat` 表示，集合族以索引函數 `A : α → List Nat`
加上索引串列 `I : List α` 表示；聯集 `unionOf A I` 是去重後的
`List Nat`，`cardUnion` 是其長度。
- **`hall`**：Hall 條件（每個子族的聯集大小 ≥ 子族大小）⇒
  存在相異代表系（單射選擇函數 `f`，`f i ∈ A i`）。
  證明對 `|I|` 歸納：有緊子族（聯集大小恰等於子族大小）時
  分拆成緊子族與其餘兩部分；否則任一集合取一元素、
  從其餘集合刪去後用歸納假設。
- **`hall_necessary`**：逆方向——相異代表系存在 ⇒ Hall 條件成立。
- **`hall_fin`**：`Fin n` 索引的版本。
- **`ramsey33_upper`**：`K₆` 的任一紅藍邊著色含單色三角形
  （鴿籠原理：0 號頂點的 5 條邊中至少 3 條同色）。
  證明甚至不需要著色對稱。
- **`cycleColor_no_mono`**：`K₅` 的 5-循環著色（循環相鄰為紅）
  沒有單色三角形，故 `R(3,3) = 6`（**`ramsey33`**）。
-/
import Minilib.Logic
set_option autoImplicit false
namespace Minilib

/-- **無重複且元素相同 ⇒ 長度相同**（有限集合基數良定義）。 -/
theorem length_eq_of_nodup_mem {α : Type} {l m : List α} (hl : l.Nodup)
    (hm : m.Nodup) (h : ∀ x, x ∈ l ↔ x ∈ m) : l.length = m.length :=
  Nat.le_antisymm
    (hl.length_le_of_subset fun x hx => (h x).mp hx)
    (hm.length_le_of_subset fun x hx => (h x).mpr hx)

/-- **真子集基數嚴格較小**：無重複的 `l ⊆ m` 且 `m` 有元素不在 `l` 中
⇒ `|l| < |m|`。 -/
theorem length_lt_of_nodup_subset {α : Type} {l m : List α} (hl : l.Nodup)
    (hsub : ∀ x ∈ l, x ∈ m) {y : α} (hy : y ∈ m) (hyl : y ∉ l) :
    l.length < m.length := by
  have h1 : (y :: l).Nodup := List.nodup_cons.mpr ⟨hyl, hl⟩
  have h2 := h1.length_le_of_subset (l₂ := m) (by
    intro x hx
    simp only [List.mem_cons] at hx
    cases hx with
    | inl h => rw [h]; exact hy
    | inr h => exact hsub x h)
  simp only [List.length_cons] at h2
  omega

/-- **不交的無重複串列接起來仍無重複**。 -/
theorem nodup_append_of_disjoint {α : Type} {l m : List α} (hl : l.Nodup)
    (hm : m.Nodup) (hdis : ∀ x ∈ l, x ∉ m) : (l ++ m).Nodup := by
  induction l with
  | nil => simpa using hm
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.cons_append]
    rw [List.nodup_cons]
    refine ⟨?_, ih hl.2 (fun x hx => hdis x (List.mem_cons_of_mem a hx))⟩
    rw [List.mem_append]
    intro h
    cases h with
    | inl h => exact hl.1 h
    | inr h => exact hdis a (List.mem_cons_self) h

/-- **在串列上單射的函數保持無重複性**。 -/
theorem nodup_map_on {α : Type} {f : α → Nat} {l : List α} (hl : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons]
    rw [List.nodup_cons]
    refine ⟨?_, ih hl.2 (fun x hx y hy h =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h)⟩
    intro h
    rw [List.mem_map] at h
    obtain ⟨y, hy, hfy⟩ := h
    have : a = y :=
      hinj a (List.mem_cons_self) y (List.mem_cons_of_mem a hy) hfy.symm
    exact hl.1 (this ▸ hy)

/-- **filter 兩半長度相加**：`(filter p l).length + (filter (¬p) l).length
= l.length`。 -/
theorem length_filter_add {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hp : p a <;> simp [hp] <;> omega

/-- 把 `x` 插入串列（已存在則不變）：去重聯集的基本步驟。 -/
def insertNew (x : Nat) (l : List Nat) : List Nat :=
  if x ∈ l then l else x :: l

/-- `insertNew` 的成員刻畫。 -/
theorem mem_insertNew {x y : Nat} {l : List Nat} :
    y ∈ insertNew x l ↔ y = x ∨ y ∈ l := by
  unfold insertNew
  split
  · rename_i h
    constructor
    · intro hy; exact Or.inr hy
    · intro hy
      cases hy with
      | inl e => rw [e]; exact h
      | inr hy => exact hy
  · simp [List.mem_cons]

/-- `insertNew` 保持無重複性。 -/
theorem nodup_insertNew {x : Nat} {l : List Nat} (hl : l.Nodup) :
    (insertNew x l).Nodup := by
  unfold insertNew
  split
  · exact hl
  · rename_i h
    exact List.nodup_cons.mpr ⟨h, hl⟩

/-- 逐一 `insertNew` 的成員刻畫。 -/
theorem mem_foldr_insertNew {x : Nat} {l acc : List Nat} :
    x ∈ l.foldr insertNew acc ↔ x ∈ l ∨ x ∈ acc := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, mem_insertNew, ih, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl h => exact Or.inl (Or.inl h)
      | inr h =>
        cases h with
        | inl h => exact Or.inl (Or.inr h)
        | inr h => exact Or.inr h
    · intro h
      cases h with
      | inl h =>
        cases h with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr (Or.inl h)
      | inr h => exact Or.inr (Or.inr h)

/-- 逐一 `insertNew` 保持無重複性。 -/
theorem nodup_foldr_insertNew {l acc : List Nat} (hacc : acc.Nodup) :
    (l.foldr insertNew acc).Nodup := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact nodup_insertNew (ih hacc)

/-- **集合族的聯集**（去重後以 `List Nat` 表示）。 -/
def unionOf {α : Type} (A : α → List Nat) : List α → List Nat
  | [] => []
  | i :: I => (A i).foldr insertNew (unionOf A I)

/-- 聯集的成員刻畫：`x ∈ ⋃_{i∈I} A i ↔ ∃ i ∈ I, x ∈ A i`。 -/
theorem mem_unionOf {α : Type} {A : α → List Nat} {I : List α} {x : Nat} :
    x ∈ unionOf A I ↔ ∃ i ∈ I, x ∈ A i := by
  induction I with
  | nil => simp [unionOf]
  | cons a I ih =>
    simp only [unionOf, mem_foldr_insertNew, ih, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl h => exact ⟨a, Or.inl rfl, h⟩
      | inr h =>
        obtain ⟨i, hi, hx⟩ := h
        exact ⟨i, Or.inr hi, hx⟩
    · intro h
      obtain ⟨i, hi, hx⟩ := h
      cases hi with
      | inl h => rw [h] at hx; exact Or.inl hx
      | inr h => exact Or.inr ⟨i, h, hx⟩

/-- 聯集無重複。 -/
theorem nodup_unionOf {α : Type} (A : α → List Nat) (I : List α) :
    (unionOf A I).Nodup := by
  induction I with
  | nil => exact List.nodup_nil
  | cons a I ih =>
    simp only [unionOf]
    exact nodup_foldr_insertNew ih

/-- **聯集的基數**。 -/
def cardUnion {α : Type} (A : α → List Nat) (I : List α) : Nat :=
  (unionOf A I).length

/-- **刪去一個子族的聯集**：把 `⋃_{J} A` 從每個 `A i` 中刪去後，
`L` 的聯集基數加上 `|⋃_{J} A|` 等於 `|⋃_{J∪L} A|`。 -/
theorem cardUnion_filter_not_mem {α : Type} (A : α → List Nat)
    (J L : List α) :
    cardUnion (fun i => (A i).filter (fun y => decide (y ∉ unionOf A J))) L
      + cardUnion A J = cardUnion A (J ++ L) := by
  obtain ⟨V, hV⟩ : ∃ V, V = unionOf A J := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = unionOf A (J ++ L) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W =
      unionOf (fun i => (A i).filter (fun y => decide (y ∉ V))) L := ⟨_, rfl⟩
  have hVnodup : V.Nodup := by rw [hV]; exact nodup_unionOf A J
  have hUnodup : U.Nodup := by rw [hU]; exact nodup_unionOf A (J ++ L)
  have hWnodup : W.Nodup := by rw [hW]; exact nodup_unionOf _ L
  have hmemW : ∀ x, x ∈ W ↔ x ∈ U ∧ x ∉ V := by
    intro x
    constructor
    · intro hx
      rw [hW, mem_unionOf] at hx
      obtain ⟨i, hiL, hxAi⟩ := hx
      rw [List.mem_filter] at hxAi
      refine ⟨?_, by simpa using hxAi.2⟩
      rw [hU, mem_unionOf]
      exact ⟨i, List.mem_append.mpr (Or.inr hiL), hxAi.1⟩
    · intro hx
      rw [hU, mem_unionOf] at hx
      obtain ⟨⟨i, hiJL, hxAi⟩, hxV⟩ := hx
      rw [List.mem_append] at hiJL
      cases hiJL with
      | inl hiJ =>
        have hxV' : x ∈ V := by
          rw [hV]; exact mem_unionOf.mpr ⟨i, hiJ, hxAi⟩
        exact absurd hxV' hxV
      | inr hiL =>
        rw [hW, mem_unionOf]
        exact ⟨i, hiL, List.mem_filter.mpr ⟨hxAi, by simp [hxV]⟩⟩
  have hWlen : W.length = (U.filter (fun y => decide (y ∉ V))).length := by
    apply length_eq_of_nodup_mem hWnodup
      (hUnodup.sublist List.filter_sublist)
    intro x
    rw [hmemW, List.mem_filter]
    simp
  have hVlen : V.length = (U.filter (fun y => decide (y ∈ V))).length := by
    apply length_eq_of_nodup_mem hVnodup
      (hUnodup.sublist List.filter_sublist)
    intro x
    rw [List.mem_filter]
    constructor
    · intro hx
      refine ⟨?_, by simp [hx]⟩
      rw [hV, mem_unionOf] at hx
      obtain ⟨i, hiJ, hxAi⟩ := hx
      rw [hU, mem_unionOf]
      exact ⟨i, List.mem_append.mpr (Or.inl hiJ), hxAi⟩
    · intro hx
      simpa using hx.2
  have hsum := length_filter_add (fun y => decide (y ∉ V)) U
  have hfilter : (U.filter (fun y => !(decide (y ∉ V)))).length
      = (U.filter (fun y => decide (y ∈ V))).length := by
    apply length_eq_of_nodup_mem
      (hUnodup.sublist List.filter_sublist)
      (hUnodup.sublist List.filter_sublist)
    intro x
    simp [List.mem_filter]
  unfold cardUnion
  rw [← hV, ← hW, ← hU]
  omega

/-- **從每個集合刪去一個元素，聯集基數至多減一**。 -/
theorem cardUnion_le_filter_ne_add_one {α : Type} (A : α → List Nat)
    (J : List α) (x : Nat) :
    cardUnion A J
      ≤ cardUnion (fun i => (A i).filter (fun y => decide (y ≠ x))) J + 1 := by
  have hsub : ∀ y ∈ unionOf A J,
      y ∈ x :: unionOf (fun i => (A i).filter (fun y => decide (y ≠ x))) J := by
    intro y hy
    by_cases hyx : y = x
    · rw [hyx]; exact List.mem_cons_self
    · rw [mem_unionOf] at hy
      obtain ⟨i, hiJ, hyAi⟩ := hy
      exact List.mem_cons_of_mem x (mem_unionOf.mpr
        ⟨i, hiJ, List.mem_filter.mpr ⟨hyAi, by simp [hyx]⟩⟩)
  have h := (nodup_unionOf A J).length_le_of_subset (l₂ :=
    x :: unionOf (fun i => (A i).filter (fun y => decide (y ≠ x))) J)
    (fun y hy => hsub y hy)
  simp only [List.length_cons] at h
  unfold cardUnion
  omega

/-- Hall 條件：每個子族的聯集基數不小於子族大小。 -/
def HallCond {α : Type} (A : α → List Nat) (I : List α) : Prop :=
  ∀ J : List α, J.Nodup → (∀ i ∈ J, i ∈ I) → J.length ≤ cardUnion A J

/-- **Hall 證明的緊子族情形**：存在非空真緊子族 `J`
（`|⋃_J A| = |J|`）時，`J` 與其餘索引分別用歸納假設，
其餘集合先刪去 `⋃_J A` 以保證代表相異。 -/
theorem hall_tight_case {α : Type} [DecidableEq α] {n : Nat}
    (ih : ∀ (A : α → List Nat) (I : List α), I.length ≤ n → I.Nodup →
      HallCond A I →
      ∃ f : α → Nat, (∀ i ∈ I, f i ∈ A i) ∧
        ∀ i ∈ I, ∀ j ∈ I, f i = f j → i = j)
    {A : α → List Nat} {a : α} {I' : List α} (hlen : I'.length ≤ n)
    (haI' : a ∉ I') (hI' : I'.Nodup) (hHall : HallCond A (a :: I'))
    {J : List α} (hJ : J.Nodup) (hJI : ∀ i ∈ J, i ∈ a :: I')
    (hJne : J ≠ []) (hJlt : J.length < (a :: I').length)
    (hJcard : cardUnion A J = J.length) :
    ∃ f : α → Nat, (∀ i ∈ a :: I', f i ∈ A i) ∧
        ∀ i ∈ a :: I', ∀ j ∈ a :: I', f i = f j → i = j := by
    -- 其餘索引 K = I \ J，集合刪去 ⋃_J A
    obtain ⟨K, hK⟩ : ∃ K, K = (a :: I').filter (fun i => decide (i ∉ J)) := ⟨_, rfl⟩
    have hKnodup : K.Nodup := by
      rw [hK]
      exact (List.nodup_cons.mpr ⟨haI', hI'⟩).sublist List.filter_sublist
    have hKI : ∀ i ∈ K, i ∈ a :: I' := by
      intro i hi
      rw [hK, List.mem_filter] at hi
      exact hi.1
    have hKnotJ : ∀ i ∈ K, i ∉ J := by
      intro i hi
      rw [hK, List.mem_filter] at hi
      simpa using hi.2
    obtain ⟨j0, hj0J⟩ : ∃ j0, j0 ∈ J := by
      cases J with
      | nil => exact absurd rfl hJne
      | cons j0 J => exact ⟨j0, List.mem_cons_self⟩
    have hKlt : K.length < (a :: I').length :=
      length_lt_of_nodup_subset hKnodup hKI (hJI j0 hj0J)
        (fun hj0K => hKnotJ j0 hj0K hj0J)
    simp only [List.length_cons] at hJlt hKlt
    obtain ⟨fJ, hfJmem, hfJinj⟩ := ih A J (by omega) hJ
      (fun L hL hLJ => hHall L hL (fun i hi => hJI i (hLJ i hi)))
    obtain ⟨fK, hfKmem, hfKinj⟩ := ih
      (fun i => (A i).filter (fun y => decide (y ∉ unionOf A J))) K
      (by omega) hKnodup (by
        intro L hL hLK
        have hJLnodup : (J ++ L).Nodup :=
          nodup_append_of_disjoint hJ hL (fun x hxJ hxL =>
            hKnotJ x (hLK x hxL) hxJ)
        have hJL := hHall (J ++ L) hJLnodup (fun i hi => by
          rw [List.mem_append] at hi
          cases hi with
          | inl hi => exact hJI i hi
          | inr hi => exact hKI i (hLK i hi))
        rw [List.length_append] at hJL
        have hcard := cardUnion_filter_not_mem A J L
        omega)
    refine ⟨fun i => if i ∈ J then fJ i else fK i, ?_, ?_⟩
    · intro i hi
      by_cases hiJ : i ∈ J
      · simp only [hiJ, ite_true]
        exact hfJmem i hiJ
      · have hiK : i ∈ K := by
          rw [hK, List.mem_filter]
          exact ⟨hi, by simp [hiJ]⟩
        simp only [hiJ, ite_false]
        exact (List.mem_filter.mp (hfKmem i hiK)).1
    · intro i hi j hj hEq
      by_cases hiJ : i ∈ J <;> by_cases hjJ : j ∈ J
      · simp only [hiJ, hjJ, ite_true] at hEq
        exact hfJinj i hiJ j hjJ hEq
      · -- fJ i ∈ ⋃_J A，但 fK j ∉ ⋃_J A，矛盾
        have hjK : j ∈ K := by
          rw [hK, List.mem_filter]
          exact ⟨hj, by simp [hjJ]⟩
        simp only [hiJ, hjJ, ite_true, ite_false] at hEq
        have h1 : fJ i ∈ unionOf A J :=
          mem_unionOf.mpr ⟨i, hiJ, hfJmem i hiJ⟩
        have h2 : fK j ∉ unionOf A J := by
          have := (List.mem_filter.mp (hfKmem j hjK)).2
          simpa using this
        exact absurd (hEq ▸ h1) h2
      · have hiK : i ∈ K := by
          rw [hK, List.mem_filter]
          exact ⟨hi, by simp [hiJ]⟩
        simp only [hiJ, hjJ, ite_true, ite_false] at hEq
        have h1 : fJ j ∈ unionOf A J :=
          mem_unionOf.mpr ⟨j, hjJ, hfJmem j hjJ⟩
        have h2 : fK i ∉ unionOf A J := by
          have := (List.mem_filter.mp (hfKmem i hiK)).2
          simpa using this
        exact absurd (hEq.symm ▸ h1) h2
      · have hiK : i ∈ K := by
          rw [hK, List.mem_filter]
          exact ⟨hi, by simp [hiJ]⟩
        have hjK : j ∈ K := by
          rw [hK, List.mem_filter]
          exact ⟨hj, by simp [hjJ]⟩
        simp only [hiJ, hjJ, ite_false] at hEq
        exact hfKinj i hiK j hjK hEq

/-- **Hall 證明的無緊子族情形**：每個非空真子族都有餘裕時，
取 `x ∈ A a`，從其餘集合刪去 `x` 後用歸納假設。 -/
theorem hall_slack_case {α : Type} [DecidableEq α] {n : Nat}
    (ih : ∀ (A : α → List Nat) (I : List α), I.length ≤ n → I.Nodup →
      HallCond A I →
      ∃ f : α → Nat, (∀ i ∈ I, f i ∈ A i) ∧
        ∀ i ∈ I, ∀ j ∈ I, f i = f j → i = j)
    {A : α → List Nat} {a : α} {I' : List α} (hlen : I'.length ≤ n)
    (hI' : I'.Nodup) (hHall : HallCond A (a :: I'))
    (hNoTight : ¬ ∃ J : List α, J.Nodup ∧ (∀ i ∈ J, i ∈ a :: I') ∧
      J ≠ [] ∧ J.length < (a :: I').length ∧
      cardUnion A J = J.length) :
    ∃ f : α → Nat, (∀ i ∈ a :: I', f i ∈ A i) ∧
        ∀ i ∈ a :: I', ∀ j ∈ a :: I', f i = f j → i = j := by
    -- 無緊子族：A a 非空，取 x ∈ A a，從其餘集合刪去 x
    have hAa : ∃ x, x ∈ A a := by
      have h1 := hHall [a] (by simp [List.Nodup]) (by
        intro i hi
        simp only [List.mem_cons] at hi
        cases hi with
        | inl h => rw [h]; exact List.mem_cons_self
        | inr h => exact absurd h (by simp))
      simp only [List.length_cons, List.length_nil] at h1
      cases hAa : A a with
      | nil =>
        simp [cardUnion, unionOf, hAa] at h1
      | cons x xs => exact ⟨x, List.mem_cons_self⟩
    obtain ⟨x, hxAa⟩ := hAa
    obtain ⟨f', hf'mem, hf'inj⟩ := ih
      (fun i => (A i).filter (fun y => decide (y ≠ x))) I'
      (by omega) hI' (by
        intro J hJ hJI'
        cases J with
        | nil => simp [cardUnion, unionOf]
        | cons b J =>
          have hJlen : (b :: J).length ≤ I'.length :=
            hJ.length_le_of_subset (fun i hi => hJI' i hi)
          have hHallJ := hHall (b :: J) hJ (fun i hi =>
            List.mem_cons_of_mem a (hJI' i hi))
          have hne : cardUnion A (b :: J) ≠ (b :: J).length := by
            intro heq
            exact hNoTight ⟨b :: J, hJ,
              fun i hi => List.mem_cons_of_mem a (hJI' i hi),
              by simp, by simp only [List.length_cons] at hJlen ⊢; omega, heq⟩
          have hle := cardUnion_le_filter_ne_add_one A (b :: J) x
          omega)
    refine ⟨fun i => if i = a then x else f' i, ?_, ?_⟩
    · intro i hi
      by_cases hia : i = a
      · simp only [hia, ite_true]
        exact hxAa
      · simp only [hia, ite_false]
        rw [List.mem_cons] at hi
        cases hi with
        | inl h => exact absurd h hia
        | inr hi => exact (List.mem_filter.mp (hf'mem i hi)).1
    · intro i hi j hj hEq
      by_cases hia : i = a <;> by_cases hja : j = a
      · rw [hia, hja]
      · simp only [hia, hja, ite_true, ite_false] at hEq
        rw [List.mem_cons] at hj
        cases hj with
        | inl h => exact absurd h hja
        | inr hj =>
          have hne : f' j ≠ x := by
            have := (List.mem_filter.mp (hf'mem j hj)).2
            simpa using this
          exact absurd hEq.symm hne
      · simp only [hia, hja, ite_true, ite_false] at hEq
        rw [List.mem_cons] at hi
        cases hi with
        | inl h => exact absurd h hia
        | inr hi =>
          have hne : f' i ≠ x := by
            have := (List.mem_filter.mp (hf'mem i hi)).2
            simpa using this
          exact absurd hEq hne
      · simp only [hia, hja, ite_false] at hEq
        rw [List.mem_cons] at hi hj
        cases hi with
        | inl h => exact absurd h hia
        | inr hi =>
          cases hj with
          | inl h => exact absurd h hja
          | inr hj => exact hf'inj i hi j hj hEq

/-- **Hall 婚配定理**（對 `|I|` 歸納的輔助形式）：
Hall 條件成立 ⇒ 存在相異代表系。 -/
theorem hall_aux {α : Type} [DecidableEq α] (n : Nat) :
    ∀ (A : α → List Nat) (I : List α), I.length ≤ n → I.Nodup →
      HallCond A I →
      ∃ f : α → Nat, (∀ i ∈ I, f i ∈ A i) ∧
        ∀ i ∈ I, ∀ j ∈ I, f i = f j → i = j := by
  induction n with
  | zero =>
    intro A I hlen _ _
    have hI : I = [] :=
      List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    subst hI
    exact ⟨fun _ => 0, by simp, by simp⟩
  | succ n ih =>
    intro A I hlen hI hHall
    cases I with
    | nil => exact ⟨fun _ => 0, by simp, by simp⟩
    | cons a I' =>
      rw [List.nodup_cons] at hI
      obtain ⟨haI', hI'⟩ := hI
      simp only [List.length_cons] at hlen
      -- 是否存在非空真緊子族？
      cases em (∃ J : List α, J.Nodup ∧ (∀ i ∈ J, i ∈ a :: I') ∧
          J ≠ [] ∧ J.length < (a :: I').length ∧
          cardUnion A J = J.length) with
      | inl hTight =>
        obtain ⟨J, hJ, hJI, hJne, hJlt, hJcard⟩ := hTight
        exact hall_tight_case ih (by omega) haI' hI' hHall
          hJ hJI hJne hJlt hJcard
      | inr hNoTight =>
        exact hall_slack_case ih (by omega) hI' hHall hNoTight

/-- **Hall 婚配定理**：有限集合族 `A`（索引串列 `I`）滿足 Hall 條件
（每個子族 `J` 有 `|J| ≤ |⋃_{i∈J} A i|`）⇒ 存在相異代表系：
單射選擇函數 `f` 使每個 `f i ∈ A i`。 -/
theorem hall {α : Type} [DecidableEq α] (A : α → List Nat) (I : List α)
    (hI : I.Nodup) (hHall : HallCond A I) :
    ∃ f : α → Nat, (∀ i ∈ I, f i ∈ A i) ∧
      ∀ i ∈ I, ∀ j ∈ I, f i = f j → i = j :=
  hall_aux I.length A I (Nat.le_refl _) hI hHall

/-- **Hall 條件的必要性**：相異代表系存在 ⇒ Hall 條件成立。 -/
theorem hall_necessary {α : Type} (A : α → List Nat) (I : List α)
    (f : α → Nat) (hfmem : ∀ i ∈ I, f i ∈ A i)
    (hfinj : ∀ i ∈ I, ∀ j ∈ I, f i = f j → i = j) : HallCond A I := by
  intro J hJ hJI
  have hnodup : (J.map f).Nodup :=
    nodup_map_on hJ (fun x hx y hy h => hfinj x (hJI x hx) y (hJI y hy) h)
  have hsub : ∀ y ∈ J.map f, y ∈ unionOf A J := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨i, hiJ, rfl⟩ := hy
    exact mem_unionOf.mpr ⟨i, hiJ, hfmem i (hJI i hiJ)⟩
  have h := hnodup.length_le_of_subset (l₂ := unionOf A J) (fun y hy => hsub y hy)
  rw [List.length_map] at h
  exact h

/-- **Hall 定理（`Fin n` 版）**：`n` 個有限集合滿足 Hall 條件
⇒ 存在單射選擇函數 `f : Fin n → Nat`，`f i ∈ A i`。 -/
theorem hall_fin {n : Nat} (A : Fin n → List Nat)
    (hHall : ∀ J : List (Fin n), J.Nodup → J.length ≤ cardUnion A J) :
    ∃ f : Fin n → Nat, (∀ i, f i ∈ A i) ∧ ∀ i j, f i = f j → i = j := by
  obtain ⟨f, hfmem, hfinj⟩ := hall A (List.finRange n) (List.nodup_finRange n)
    (fun J hJ _ => hHall J hJ)
  exact ⟨f, fun i => hfmem i (List.mem_finRange i),
    fun i j h => hfinj i (List.mem_finRange i) j (List.mem_finRange j) h⟩

/-- 單色三角形：三個相異頂點，兩兩邊同色（`true` 紅、`false` 藍）。 -/
def MonoTriangle (c : Nat → Nat → Bool) (a b d : Nat) : Prop :=
  a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
    ((c a b = true ∧ c a d = true ∧ c b d = true) ∨
     (c a b = false ∧ c a d = false ∧ c b d = false))

/-- 單色三角形是可判定的（供 `K₅` 有限檢查）。 -/
instance decidableMonoTriangle (c : Nat → Nat → Bool) (a b d : Nat) :
    Decidable (MonoTriangle c a b d) := by
  unfold MonoTriangle
  infer_instance

/-- 無重複串列長度 ≥ 3 ⇒ 有三個相異元素。 -/
theorem exists_three_of_length_ge {l : List Nat} (hl : l.Nodup)
    (h : 3 ≤ l.length) :
    ∃ x y z, x ∈ l ∧ y ∈ l ∧ z ∈ l ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  cases l with
  | nil => simp at h
  | cons x l =>
    cases l with
    | nil => simp at h
    | cons y l =>
      cases l with
      | nil => simp at h
      | cons z l =>
        rw [List.nodup_cons] at hl
        obtain ⟨hx, hl⟩ := hl
        rw [List.nodup_cons] at hl
        obtain ⟨hy, _⟩ := hl
        refine ⟨x, y, z, List.mem_cons_self,
          List.mem_cons_of_mem x (List.mem_cons_self),
          List.mem_cons_of_mem x (List.mem_cons_of_mem y
            (List.mem_cons_self)), ?_, ?_, ?_⟩
        · intro e; exact hx (e ▸ List.mem_cons_self)
        · intro e
          exact hx (e ▸ List.mem_cons_of_mem y (List.mem_cons_self))
        · intro e; exact hy (e ▸ List.mem_cons_self)

/-- **鴿籠步驟**：若 `x y z` 與 0 號頂點的邊同色，則
`{0, x, y, z}` 中必有單色三角形。 -/
theorem exists_mono_of_same_color {c : Nat → Nat → Bool} {col : Bool}
    {x y z : Nat} (hx : x < 6) (hy : y < 6) (hz : z < 6)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h0x : c 0 x = col) (h0y : c 0 y = col) (h0z : c 0 z = col) :
    ∃ a b d, a < 6 ∧ b < 6 ∧ d < 6 ∧ MonoTriangle c a b d := by
  cases col <;> cases hxy' : c x y <;> cases hxz' : c x z <;>
    cases hyz' : c y z <;>
    first
      | exact ⟨0, x, y, by omega, hx, hy,
          Ne.symm hx0, Ne.symm hy0, hxy, Or.inl ⟨h0x, h0y, hxy'⟩⟩
      | exact ⟨0, x, y, by omega, hx, hy,
          Ne.symm hx0, Ne.symm hy0, hxy, Or.inr ⟨h0x, h0y, hxy'⟩⟩
      | exact ⟨0, x, z, by omega, hx, hz,
          Ne.symm hx0, Ne.symm hz0, hxz, Or.inl ⟨h0x, h0z, hxz'⟩⟩
      | exact ⟨0, x, z, by omega, hx, hz,
          Ne.symm hx0, Ne.symm hz0, hxz, Or.inr ⟨h0x, h0z, hxz'⟩⟩
      | exact ⟨0, y, z, by omega, hy, hz,
          Ne.symm hy0, Ne.symm hz0, hyz, Or.inl ⟨h0y, h0z, hyz'⟩⟩
      | exact ⟨0, y, z, by omega, hy, hz,
          Ne.symm hy0, Ne.symm hz0, hyz, Or.inr ⟨h0y, h0z, hyz'⟩⟩
      | exact ⟨x, y, z, hx, hy, hz,
          hxy, hxz, hyz, Or.inl ⟨hxy', hxz', hyz'⟩⟩
      | exact ⟨x, y, z, hx, hy, hz,
          hxy, hxz, hyz, Or.inr ⟨hxy', hxz', hyz'⟩⟩

/-- **Ramsey 上界 `R(3,3) ≤ 6`**：`K₆` 的任一紅藍邊著色
（甚至不要求對稱）都含單色三角形。 -/
theorem ramsey33_upper (c : Nat → Nat → Bool) :
    ∃ a b d, a < 6 ∧ b < 6 ∧ d < 6 ∧ MonoTriangle c a b d := by
  obtain ⟨reds, hreds⟩ : ∃ l, l = [1, 2, 3, 4, 5].filter (fun v => c 0 v) :=
    ⟨_, rfl⟩
  obtain ⟨blues, hblues⟩ :
      ∃ l, l = [1, 2, 3, 4, 5].filter (fun v => !(c 0 v)) := ⟨_, rfl⟩
  have hsum : reds.length + blues.length = 5 := by
    rw [hreds, hblues]
    exact length_filter_add (fun v => c 0 v) [1, 2, 3, 4, 5]
  have hnodup : ([1, 2, 3, 4, 5] : List Nat).Nodup := by decide
  cases em (3 ≤ reds.length) with
  | inl hred =>
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ :=
      exists_three_of_length_ge
        (by rw [hreds]; exact hnodup.sublist List.filter_sublist) hred
    have hmem : ∀ v ∈ reds, v < 6 ∧ v ≠ 0 ∧ c 0 v = true := by
      intro v hv
      rw [hreds, List.mem_filter] at hv
      obtain ⟨hv, hcv⟩ := hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      exact ⟨by omega, by omega, hcv⟩
    obtain ⟨hx6, hx0, hcx⟩ := hmem x hx
    obtain ⟨hy6, hy0, hcy⟩ := hmem y hy
    obtain ⟨hz6, hz0, hcz⟩ := hmem z hz
    exact exists_mono_of_same_color hx6 hy6 hz6 hx0 hy0 hz0
      hxy hxz hyz hcx hcy hcz
  | inr hblue =>
    have hbluelen : 3 ≤ blues.length := by omega
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ :=
      exists_three_of_length_ge
        (by rw [hblues]; exact hnodup.sublist List.filter_sublist) hbluelen
    have hmem : ∀ v ∈ blues, v < 6 ∧ v ≠ 0 ∧ c 0 v = false := by
      intro v hv
      rw [hblues, List.mem_filter] at hv
      obtain ⟨hv, hcv⟩ := hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      cases h : c 0 v with
      | true => simp [h] at hcv
      | false => exact ⟨by omega, by omega, rfl⟩
    obtain ⟨hx6, hx0, hcx⟩ := hmem x hx
    obtain ⟨hy6, hy0, hcy⟩ := hmem y hy
    obtain ⟨hz6, hz0, hcz⟩ := hmem z hz
    exact exists_mono_of_same_color hx6 hy6 hz6 hx0 hy0 hz0
      hxy hxz hyz hcx hcy hcz

/-- **`K₅` 的 5-循環著色**：循環相鄰（差 `±1 mod 5`）為紅，
其餘（差 `±2 mod 5`，亦成 5-循環）為藍。 -/
def cycleColor (u v : Nat) : Bool :=
  decide ((v + 5 - u) % 5 = 1 ∨ (v + 5 - u) % 5 = 4)

/-- 5-循環著色在 `K₅` 上對稱。 -/
theorem cycleColor_symm {u v : Nat} (hu : u < 5) (hv : v < 5) :
    cycleColor u v = cycleColor v u := by
  have h : ∀ a b : Fin 5, cycleColor a.val b.val = cycleColor b.val a.val := by
    decide
  exact h ⟨u, hu⟩ ⟨v, hv⟩

/-- **`K₅` 5-循環著色無單色三角形**（有限檢查）。 -/
theorem cycleColor_no_mono {a b d : Nat} (ha : a < 5) (hb : b < 5)
    (hd : d < 5) : ¬ MonoTriangle cycleColor a b d := by
  have h : ∀ x y z : Fin 5, ¬ MonoTriangle cycleColor x.val y.val z.val := by
    decide
  exact h ⟨a, ha⟩ ⟨b, hb⟩ ⟨d, hd⟩

/-- **Ramsey 數 `R(3,3) = 6`**：`K₆` 任一紅藍著色含單色三角形，
而 `K₅` 有對稱著色不含單色三角形。 -/
theorem ramsey33 :
    (∀ c : Nat → Nat → Bool,
      ∃ a b d, a < 6 ∧ b < 6 ∧ d < 6 ∧ MonoTriangle c a b d) ∧
    ∃ c : Nat → Nat → Bool,
      (∀ u v, u < 5 → v < 5 → c u v = c v u) ∧
      ∀ a b d, a < 5 → b < 5 → d < 5 → ¬ MonoTriangle c a b d :=
  ⟨ramsey33_upper, cycleColor,
    fun _u _v hu hv => cycleColor_symm hu hv,
    fun _a _b _d ha hb hd => cycleColor_no_mono ha hb hd⟩

#print axioms hall
#print axioms hall_necessary
#print axioms hall_fin
#print axioms ramsey33_upper
#print axioms cycleColor_no_mono
#print axioms ramsey33

end Minilib
