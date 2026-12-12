/-
# Minilib.Graph
**圖論基礎：握手定理、樹有 `n − 1` 條邊、Euler 迴路判準**。**本層零公理** （只用 Lean 標準公理），不依賴其他模組。
有限簡單圖以「頂點串列 + 邊串列」表示：邊以 `(u, v)`、`u < v` 的正規形
儲存且不重複。跡（trail）是定向邊的串列，相鄰邊首尾相接。
- **`handshake`**：`Σ_{v} deg v = 2|E|`。
- **`tree_edges`**：連通且無環 ⇒ `|E| + 1 = |V|`（最長路徑的端點是葉子，逐葉移除）。
- **`euler_of_even_connected`**：連通且每個頂點度數為偶數 ⇒ 存在 Euler 迴路
  （取最長的閉跡；若有未用邊，剩餘圖仍全偶度，其閉跡可拼接進去，矛盾）。
- **`euler_even`**、**`euler_connected`**：逆方向——Euler 迴路 ⇒ 度數全偶、
  有邊的頂點彼此可達。
-/
set_option autoImplicit false
namespace Minilib
/-- 有限簡單圖：頂點串列與邊串列，邊以 `u < v` 正規形儲存、不重複、無自環。 -/
structure Graph where
  verts : List Nat
  edges : List (Nat × Nat)
  verts_nodup : verts.Nodup
  edges_nodup : edges.Nodup
  edge_lt : ∀ e ∈ edges, e.1 < e.2
  edge_mem : ∀ e ∈ edges, e.1 ∈ verts ∧ e.2 ∈ verts
namespace Graph
/-- 邊的正規形：較小的端點在前。 -/
def canon (e : Nat × Nat) : Nat × Nat := (min e.1 e.2, max e.1 e.2)
/-- 正規形的首端點不超過次端點。 -/ theorem canon_fst_le (e : Nat × Nat) : (canon e).1 ≤ (canon e).2 := by
  unfold canon; omega
/-- 已是正規形的邊，正規化不變。 -/ theorem canon_eq_of_lt {e : Nat × Nat} (h : e.1 < e.2) : canon e = e := by
  unfold canon; rw [Nat.min_eq_left (Nat.le_of_lt h), Nat.max_eq_right (Nat.le_of_lt h)]
/-- 正規化與端點順序無關。 -/ theorem canon_swap (a b : Nat) : canon (b, a) = canon (a, b) := by
  unfold canon; rw [Nat.min_comm, Nat.max_comm]
/-- 相異端點的正規形首小於次。 -/ theorem canon_ne_of_ne {e : Nat × Nat} (h : e.1 ≠ e.2) : (canon e).1 < (canon e).2 := by
  unfold canon; omega
/-- 相鄰：`{u, v}` 是圖的一條邊。 -/
def Adj (G : Graph) (u v : Nat) : Prop := (u, v) ∈ G.edges ∨ (v, u) ∈ G.edges
/-- 相鄰是對稱的。 -/ theorem adj_symm {G : Graph} {u v : Nat} (h : G.Adj u v) : G.Adj v u := h.symm
theorem adj_ne {G : Graph} {u v : Nat} (h : G.Adj u v) : u ≠ v := by
  cases h with
  | inl h => have := G.edge_lt _ h; omega
  | inr h => have := G.edge_lt _ h; omega
/-- 相鄰頂點都在頂點串列中。 -/ theorem adj_mem {G : Graph} {u v : Nat} (h : G.Adj u v) : u ∈ G.verts ∧ v ∈ G.verts := by
  cases h with
  | inl h => exact G.edge_mem _ h
  | inr h => exact ⟨(G.edge_mem _ h).2, (G.edge_mem _ h).1⟩
/-- 相鄰頂點的正規形邊在邊串列中。 -/ theorem canon_mem_of_adj {G : Graph} {u v : Nat} (h : G.Adj u v) : canon (u, v) ∈ G.edges := by
  cases h with
  | inl h => rwa [canon_eq_of_lt (G.edge_lt _ h)] 
  | inr h =>
    have hlt := G.edge_lt _ h; rw [canon_swap, canon_eq_of_lt hlt]; exact h
/-- 正規形邊在邊串列中 ⇒ 相鄰。 -/ theorem adj_of_canon_mem {G : Graph} {u v : Nat} (h : canon (u, v) ∈ G.edges) : G.Adj u v := by
  have hlt := G.edge_lt _ h; unfold canon at h hlt
  by_cases huv : u ≤ v
  · rw [Nat.min_eq_left huv, Nat.max_eq_right huv] at h; exact Or.inl h
  · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)] at h
    exact Or.inr h
/-- 邊串列中與 `v` 相關聯的邊數。 -/
def countInc (L : List (Nat × Nat)) (v : Nat) : Nat := (L.filter fun e => decide (e.1 = v ∨ e.2 = v)).length
/-- 頂點的度數。 -/
def deg (G : Graph) (v : Nat) : Nat := countInc G.edges v
/-- 空邊串列的關聯數為零。 -/ theorem countInc_nil (v : Nat) : countInc [] v = 0 := rfl
theorem countInc_cons (e : Nat × Nat) (L : List (Nat × Nat)) (v : Nat) :
    countInc (e :: L) v = countInc L v + (if e.1 = v ∨ e.2 = v then 1 else 0) := by
  unfold countInc
  by_cases h : e.1 = v ∨ e.2 = v <;> simp [h]
/-- 正規化不改變關聯數。 -/ theorem countInc_map_canon (L : List (Nat × Nat)) (v : Nat) : countInc (L.map canon) v = countInc L v := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [List.map_cons, countInc_cons, countInc_cons, ih]
    congr 1
    by_cases h : e.1 = v ∨ e.2 = v
    · have : (canon e).1 = v ∨ (canon e).2 = v := by
        unfold canon
        cases h with
        | inl h => omega
        | inr h => omega
      simp [h, this]
    · have : ¬ ((canon e).1 = v ∨ (canon e).2 = v) := by
        unfold canon; omega
      simp [h, this]
/-- 串列和對逐點加法的分配。 -/ private theorem sum_map_add (verts : List Nat) (f g : Nat → Nat) :
    (verts.map fun v => f v + g v).sum = (verts.map f).sum + (verts.map g).sum := by
  induction verts with
  | nil => rfl
  | cons v verts ih => simp [ih]; omega
/-- 逐點為零則和為零。 -/ private theorem sum_map_zero {l : List Nat} {f : Nat → Nat} (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]; rw [h y List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
/-- nodup 串列上單點指示函數的和為一。 -/ private theorem sum_ind_single (verts : List Nat) (hnd : verts.Nodup)
    {a : Nat} (ha : a ∈ verts) : (verts.map fun v => if a = v then 1 else 0).sum = 1 := by
  induction verts with
  | nil => cases ha
  | cons v verts ih =>
    rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
    by_cases hv : v = a
    · subst hv; have h0 : (verts.map fun x => if v = x then 1 else 0).sum = 0 := by
        exact sum_map_zero (fun x hx => ite_eq_right (fun h : v = x => hnd.1 (h.symm.subst hx)))
      simp [h0]
    · have ha' : a ∈ verts := by
        cases List.mem_cons.mp ha with
        | inl h => exact absurd h.symm hv
        | inr h => exact h
      have hne : ¬ a = v := fun h => hv h.symm; simp [hne, ih hnd.2 ha']
/-- 兩相異點指示函數的和為二。 -/ private theorem sum_indicator (verts : List Nat) (hnd : verts.Nodup) {a b : Nat} (ha : a ∈ verts) (hb : b ∈ verts) (hab : a ≠ b) :
    (verts.map fun v => if a = v ∨ b = v then 1 else 0).sum = 2 := by
  have hmap : verts.map (fun v => if a = v ∨ b = v then 1 else 0) =
      verts.map fun v => (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
    apply List.map_congr_left; intro v _
    by_cases h1 : a = v
    · have h2 : ¬ b = v := fun h => hab (h1.trans h.symm); simp [h1, h2]
    · by_cases h2 : b = v <;> simp [h1, h2]
  rw [hmap, sum_map_add, sum_ind_single verts hnd ha, sum_ind_single verts hnd hb]
/-- 握手定理的歸納核心。 -/ private theorem handshake_aux (verts : List Nat) (hnd : verts.Nodup) :
    ∀ edges : List (Nat × Nat), (∀ e ∈ edges, e.1 ∈ verts ∧ e.2 ∈ verts ∧ e.1 ≠ e.2) →
      (verts.map (countInc edges)).sum = 2 * edges.length := by
  intro edges
  induction edges with
  | nil =>
    intro _; simp [sum_map_zero (l := verts) (f := countInc ([] : List (Nat × Nat)))
      (fun v _ => rfl)]
  | cons e edges ih =>
    intro h; have he := h e List.mem_cons_self
    have hrest : ∀ e' ∈ edges, e'.1 ∈ verts ∧ e'.2 ∈ verts ∧ e'.1 ≠ e'.2 := fun e' he' => h e' (List.mem_cons_of_mem _ he')
    have hmap : verts.map (countInc (e :: edges)) =
        verts.map fun v => countInc edges v + (if e.1 = v ∨ e.2 = v then 1 else 0) := by
      apply List.map_congr_left; intro v _; rw [countInc_cons]
    rw [hmap, sum_map_add, ih hrest, sum_indicator verts hnd he.1 he.2.1 he.2.2]; simp [List.length_cons]; omega
/-- **握手定理**：所有頂點的度數和等於邊數的兩倍。 -/
theorem handshake (G : Graph) : (G.verts.map G.deg).sum = 2 * G.edges.length := handshake_aux G.verts G.verts_nodup G.edges
    (fun e he => ⟨(G.edge_mem e he).1, (G.edge_mem e he).2, by have hlt := G.edge_lt e he; omega⟩)
/-- 邊串列上的相鄰關係（不要求是某圖的邊集）。 -/
def AdjOf (edges : List (Nat × Nat)) (u v : Nat) : Prop := (u, v) ∈ edges ∨ (v, u) ∈ edges
/-- 可達性：沿邊走得到的傳遞閉包。 -/
inductive Reach (edges : List (Nat × Nat)) : Nat → Nat → Prop where
  | refl (u : Nat) : Reach edges u u
  | step {u v w : Nat} : Reach edges u v → AdjOf edges v w → Reach edges u w
/-- 邊串列擴大時可達性保持。 -/ theorem reach_mono {edges edges' : List (Nat × Nat)} (hsub : edges ⊆ edges')
    {u v : Nat} (h : Reach edges u v) : Reach edges' u v := by
  induction h with
  | refl => exact Reach.refl _
  | step _ hadj ih =>
    refine Reach.step ih ?_
    cases hadj with
    | inl h => exact Or.inl (hsub h)
    | inr h => exact Or.inr (hsub h)
/-- 可達性是傳遞的。 -/ theorem reach_trans {edges : List (Nat × Nat)} {u v w : Nat} (h1 : Reach edges u v) (h2 : Reach edges v w) : Reach edges u w := by
  induction h2 with
  | refl => exact h1
  | step _ hadj ih => exact Reach.step ih hadj
/-- 可達性是對稱的。 -/ theorem reach_symm {edges : List (Nat × Nat)} {u v : Nat} (h : Reach edges u v) : Reach edges v u := by
  induction h with
  | refl => exact Reach.refl _
  | step _ hadj ih =>
    exact reach_trans (Reach.step (Reach.refl _) hadj.symm) ih
/-- 相鄰 ⇒ 可達。 -/ theorem reach_adj {edges : List (Nat × Nat)} {u v : Nat} (h : AdjOf edges u v) : Reach edges u v := Reach.step (Reach.refl u) h
/-- 連通：非空，且任意兩頂點可達。 -/
def Connected (G : Graph) : Prop := G.verts ≠ [] ∧ ∀ u ∈ G.verts, ∀ v ∈ G.verts, Reach G.edges u v
/-- 無環：每條邊的兩端在拿掉該邊後不可達（即沒有包含該邊的環）。 -/
def Acyclic (G : Graph) : Prop := ∀ e ∈ G.edges, ¬ Reach (G.edges.erase e) e.1 e.2
/-- 跡的相鄰條件：相鄰兩邊首尾相接。 -/
def Chain : List (Nat × Nat) → Prop | [] => True | [_] => True | e :: f :: rest => e.2 = f.1 ∧ Chain (f :: rest)
/-- 鏈的尾巴仍是鏈。 -/ theorem chain_cons {e : Nat × Nat} {L : List (Nat × Nat)} (h : Chain (e :: L)) : Chain L := by
  cases L with
  | nil => trivial
  | cons f rest => exact h.2
/-- 鏈的前兩邊首尾相接。 -/ theorem chain_head {e f : Nat × Nat} {L : List (Nat × Nat)} (h : Chain (e :: f :: L)) : e.2 = f.1 := h.1
/-- 跡：首尾相接的定向邊串列，每條邊的正規形都在圖中，起點為 `s`。 -/
def IsTrail (G : Graph) (s : Nat) (L : List (Nat × Nat)) : Prop := Chain L ∧ (∀ e ∈ L, canon e ∈ G.edges) ∧
    (∀ e, L.head? = some e → e.1 = s)
/-- 跡經過的頂點（起點加上每條邊的終點）。 -/
def trailVerts (s : Nat) (L : List (Nat × Nat)) : List Nat := s :: L.map Prod.snd
/-- 跡的終點。 -/
def endOf (s : Nat) (L : List (Nat × Nat)) : Nat := (L.getLast?.map Prod.snd).getD s
/-- 空跡的終點是起點。 -/ theorem endOf_nil (s : Nat) : endOf s [] = s := rfl
theorem endOf_cons (s : Nat) (e : Nat × Nat) (L : List (Nat × Nat)) : endOf s (e :: L) = endOf e.2 L := by
  cases L with
  | nil => rfl
  | cons f rest =>
    unfold endOf; rw [List.getLast?_cons_cons]
    cases h : (f :: rest).getLast? with
    | none => simp at h
    | some a => rfl
/-- 正規形邊在串列中 ⇒ 相對於該串列相鄰。 -/ theorem adjOf_of_canon_mem {l : List (Nat × Nat)} {a b : Nat} (h : canon (a, b) ∈ l) : AdjOf l a b := by
  unfold canon at h
  by_cases hab : a ≤ b
  · rw [Nat.min_eq_left hab, Nat.max_eq_right hab] at h; exact Or.inl h
  · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)] at h
    exact Or.inr h
/-- 正規形邊在圖中 ⇒ 兩端都是頂點。 -/ theorem mem_verts_of_canon_mem {G : Graph} {e : Nat × Nat} (h : canon e ∈ G.edges) : e.1 ∈ G.verts ∧ e.2 ∈ G.verts := by
  have hm := G.edge_mem _ h; unfold canon at hm
  by_cases hle : e.1 ≤ e.2
  · rw [Nat.min_eq_left hle, Nat.max_eq_right hle] at hm; exact hm
  · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)] at hm
    exact ⟨hm.2, hm.1⟩
/-- 跡的起點可達終點。 -/ theorem reach_of_trail {G : Graph} {s : Nat} {L : List (Nat × Nat)} (h : IsTrail G s L) : Reach G.edges s (endOf s L) := by
  induction L generalizing s with
  | nil => exact Reach.refl _
  | cons e rest ih =>
    have he : canon e ∈ G.edges := h.2.1 e List.mem_cons_self; have hs : e.1 = s := h.2.2 e rfl
    have htrail : IsTrail G e.2 rest := ⟨chain_cons h.1, fun f hf => h.2.1 f (List.mem_cons_of_mem _ hf), fun f hf => by
         cases rest with
         | nil => cases hf
         | cons g rest' =>
           simp only [List.head?_cons, Option.some.injEq] at hf; subst hf; exact (chain_head h.1).symm⟩
    rw [endOf_cons]; exact reach_trans (reach_adj (hs ▸ adjOf_of_canon_mem he)) (ih htrail)
/-- 沿跡可達經過的每個頂點（避開一條不在跡中的邊）。 -/
theorem reach_to_mem_trail {G : Graph} {s : Nat} {L : List (Nat × Nat)} {l : List (Nat × Nat)} (h : IsTrail G s L)
    (hmem : ∀ f ∈ L, canon f ∈ l)
    {w : Nat} (hw : w ∈ trailVerts s L) : Reach l s w := by
  induction L generalizing s with
  | nil =>
    simp only [trailVerts, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact Reach.refl _
  | cons e rest ih =>
    have he : canon e ∈ G.edges := h.2.1 e List.mem_cons_self; have hs : e.1 = s := h.2.2 e rfl
    have htrail : IsTrail G e.2 rest := ⟨chain_cons h.1, fun f hf => h.2.1 f (List.mem_cons_of_mem _ hf), fun f hf => by
         cases rest with
         | nil => cases hf
         | cons g rest' =>
           simp only [List.head?_cons, Option.some.injEq] at hf; subst hf; exact (chain_head h.1).symm⟩
    simp only [trailVerts, List.map_cons, List.mem_cons] at hw
    cases hw with
    | inl hw => subst hw; exact Reach.refl _
    | inr hw =>
      have hw' : w ∈ trailVerts e.2 rest := by
        simp only [trailVerts, List.mem_cons]
        cases hw with
        | inl hw => exact Or.inl hw
        | inr hw => exact Or.inr hw
      have hreach := ih htrail
        (fun f hf => hmem f (List.mem_cons_of_mem _ hf)) hw'
      exact reach_trans (reach_adj (hs ▸ adjOf_of_canon_mem
        (hmem e List.mem_cons_self))) hreach
/-- 有界的自然數集合有最大元（古典邏輯）。 -/
private theorem exists_max_le {P : Nat → Prop} : ∀ B : Nat, (∃ k, P k) → (∀ k, P k → k ≤ B) → ∃ k, P k ∧ ∀ j, P j → j ≤ k := by
  intro B
  induction B with
  | zero =>
    rintro ⟨k, hk⟩ hB
    exact ⟨k, hk, fun j hj => by have := hB j hj; omega⟩
  | succ B ih =>
    intro hex hB
    by_cases htop : ∃ k, P k ∧ k = B + 1
    · obtain ⟨k, hk, hkB⟩ := htop; subst hkB; exact ⟨B + 1, hk, fun j hj => hB j hj⟩
    · exact ih hex (fun k hk => by
        have h1 := hB k hk; have h2 : k ≠ B + 1 := fun h => htop ⟨k, hk, h⟩; omega)
/-- 長度有界的非空述詞有最長的見證。 -/
private theorem exists_maximal {α : Type} (len : α → Nat) (P : α → Prop)
    (B : Nat) (hex : ∃ x, P x) (hB : ∀ x, P x → len x ≤ B) : ∃ x, P x ∧ ∀ y, P y → len y ≤ len x := by
  obtain ⟨k, hk, hmax⟩ := exists_max_le (P := fun k => ∃ x, P x ∧ len x = k) B (Exists.elim hex fun x hx => ⟨len x, x, hx, rfl⟩)
      (fun k hk => Exists.elim hk fun x hx => hx.2 ▸ hB x hx.1)
  obtain ⟨x, hx, rfl⟩ := hk; exact ⟨x, hx, fun y hy => hmax (len y) ⟨y, hy, rfl⟩⟩
/-- 鏈中非首邊的首端點是前一邊的次端點。 -/ private theorem tail_fst_mem_map_snd :
    ∀ {L : List (Nat × Nat)}, Chain L → ∀ {f : Nat × Nat}, f ∈ L.tail → f.1 ∈ L.map Prod.snd := by
  intro L
  induction L with
  | nil => intro _ f hf; cases hf
  | cons e rest ih =>
    intro hchain f hf
    cases rest with
    | nil => cases hf
    | cons g rest' =>
      simp only [List.tail_cons, List.mem_cons] at hf
      cases hf with
      | inl hf =>
        subst hf; simp only [List.map_cons, List.mem_cons]; exact Or.inl (chain_head hchain).symm
      | inr hf =>
        have := ih (chain_cons hchain) hf; simp only [List.map_cons, List.mem_cons] at this ⊢; exact Or.inr this
/-- 度數為 1 的頂點鄰居唯一。 -/
theorem neighbor_unique_of_deg_one {G : Graph} {v x y : Nat} (hdeg : G.deg v = 1) (hx : G.Adj v x) (hy : G.Adj v y) : y = x := by
  have hmem : ∀ z, G.Adj v z → canon (v, z) ∈ G.edges.filter (fun e => decide (e.1 = v ∨ e.2 = v)) := by
    intro z hz; rw [List.mem_filter]; refine ⟨G.canon_mem_of_adj hz, ?_⟩; simp only [decide_eq_true_eq]; unfold canon; omega
  have hlen : (G.edges.filter (fun e => decide (e.1 = v ∨ e.2 = v))).length = 1 := hdeg; have heq : canon (v, y) = canon (v, x) := by
    have hnd : (G.edges.filter
        (fun e => decide (e.1 = v ∨ e.2 = v))).Nodup := List.filter_sublist.nodup G.edges_nodup
    cases hlist : G.edges.filter (fun e => decide (e.1 = v ∨ e.2 = v)) with
    | nil => rw [hlist] at hlen; cases hlen
    | cons a rest =>
      cases rest with
      | nil =>
        have h1 := hmem x hx; have h2 := hmem y hy; rw [hlist] at h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2; rw [h2, h1]
      | cons b rest' =>
        rw [hlist] at hlen; simp at hlen
  unfold canon at heq; have h1 : min v y = min v x := congrArg Prod.fst heq
  have h2 : max v y = max v x := congrArg Prod.snd heq; have hxv : x ≠ v := Ne.symm (G.adj_ne hx); have hyv : y ≠ v := Ne.symm (G.adj_ne hy); omega
/-- 連通無環、至少兩頂點的圖有葉子（度數 1 的頂點）： 取最長的無重複頂點跡，其起點的鄰居只能是跡的第二個頂點。 -/
theorem exists_leaf {G : Graph} (hconn : G.Connected) (hacyc : G.Acyclic)
    (h2 : 2 ≤ G.verts.length) : ∃ v x, v ∈ G.verts ∧ G.Adj v x ∧ G.deg v = 1 := by
  -- 先找一條邊
  have hexists_edge : ∃ e ∈ G.edges, True := by
    obtain ⟨u, hu, w, hw, huw⟩ : ∃ u ∈ G.verts, ∃ w ∈ G.verts, u ≠ w := by
      cases hverts : G.verts with
      | nil => simp [hverts] at h2
      | cons a rest =>
        cases rest with
        | nil => simp [hverts] at h2
        | cons b rest' =>
          refine ⟨a, by simp, b, by simp, ?_⟩
          intro hab; subst hab; have hnd := G.verts_nodup; rw [hverts, List.nodup_cons] at hnd; exact hnd.1 (by simp)
    have hreach := hconn.2 u hu w hw
    induction hreach with
    | refl => exact absurd rfl huw
    | step _ hadj _ =>
      cases hadj with
      | inl h => exact ⟨_, h, trivial⟩
      | inr h => exact ⟨_, h, trivial⟩
  obtain ⟨e0, he0, -⟩ := hexists_edge
  -- 最長的無重複頂點跡
  obtain ⟨L, ⟨s, htrail, hnd, hne⟩, hmax⟩ := exists_maximal List.length
    (fun L => ∃ s, IsTrail G s L ∧ (trailVerts s L).Nodup ∧ L ≠ [])
    G.verts.length
    ⟨[e0], e0.1, ⟨trivial, fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf
        rw [canon_eq_of_lt (G.edge_lt _ he0)]; exact he0, fun f hf => by simp at hf; subst hf; rfl⟩, by
        simp only [trailVerts, List.map_cons, List.map_nil]; rw [List.nodup_cons]; refine ⟨fun h => ?_, by simp⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h; have := G.edge_lt _ he0; omega, by simp⟩
    (fun L hL => by
      obtain ⟨s, htrail, hnd, hne⟩ := hL; have hsub : trailVerts s L ⊆ G.verts := by
        intro z hz; simp only [trailVerts, List.mem_cons] at hz
        cases hz with
        | inl hz =>
          subst hz
          cases L with
          | nil => cases hne rfl
          | cons e rest =>
            have hs : e.1 = z := htrail.2.2 e rfl; have := mem_verts_of_canon_mem
              (htrail.2.1 e List.mem_cons_self)
            rw [hs] at this; exact this.1
        | inr hz =>
          rw [List.mem_map] at hz; obtain ⟨e, he, rfl⟩ := hz; exact (mem_verts_of_canon_mem (htrail.2.1 e he)).2
      have hle := hnd.length_le_of_subset hsub; simp only [trailVerts, List.length_cons, List.length_map] at hle; omega)
  cases L with
  | nil => cases hne rfl
  | cons e rest =>
    have hs : e.1 = s := htrail.2.2 e rfl; subst hs; refine ⟨e.1, e.2, (mem_verts_of_canon_mem
      (htrail.2.1 e List.mem_cons_self)).1, adj_of_canon_mem (htrail.2.1 e List.mem_cons_self), ?_⟩
    -- 鄰居唯一性
    have hneigh : ∀ w, G.Adj e.1 w → w = e.2 := by
      intro w hw
      by_cases hwne : w = e.2
      · exact hwne
      exfalso
      by_cases hwmem : w ∈ trailVerts e.1 (e :: rest)
      · -- w 在跡上但不是第二個頂點：形成環，與無環矛盾
        have hreach : Reach (G.edges.erase (canon (e.1, w))) e.1 w := reach_to_mem_trail htrail (fun f hf =>
            (List.mem_erase_of_ne (fun hcanon => by
              cases List.mem_cons.mp hf with
            | inl hf =>
              rw [hf] at hcanon; unfold canon at hcanon; have h1 : min e.1 e.2 = min e.1 w := congrArg Prod.fst hcanon
              have h2 : max e.1 e.2 = max e.1 w := congrArg Prod.snd hcanon; have hne1 : e.1 ≠ e.2 := by
                have := mem_verts_of_canon_mem
                  (htrail.2.1 e List.mem_cons_self)
                have hlt := G.edge_lt _ (htrail.2.1 e List.mem_cons_self); unfold canon at hlt; omega
              have hne2 : e.1 ≠ w := G.adj_ne hw; omega
            | inr hf =>
              have htail : f ∈ (e :: rest).tail := hf; have hf2 : f.2 ≠ e.1 := by
                intro h; have hnd' := hnd; simp only [trailVerts, List.map_cons, List.nodup_cons] at hnd'; exact hnd'.1 (by
                  simp only [List.mem_cons]; right; rw [List.mem_map]; exact ⟨f, hf, h⟩)
              have hf1 : f.1 ≠ e.1 := by
                intro h; have hmem := tail_fst_mem_map_snd htrail.1 htail; have hnd' := hnd
                simp only [trailVerts, List.map_cons, List.nodup_cons] at hnd'; exact hnd'.1 (h ▸ hmem)
              unfold canon at hcanon; have h1 : min f.1 f.2 = min e.1 w := congrArg Prod.fst hcanon
              have h2 : max f.1 f.2 = max e.1 w := congrArg Prod.snd hcanon; omega)).mpr (htrail.2.1 f hf)) hwmem
        have hew : canon (e.1, w) ∈ G.edges := G.canon_mem_of_adj hw; have hac := hacyc _ hew; apply hac
        by_cases hle : e.1 ≤ w
        · have : canon (e.1, w) = (e.1, w) := by
            unfold canon; rw [Nat.min_eq_left hle, Nat.max_eq_right hle]
          rw [this] at hreach ⊢; exact hreach
        · have : canon (e.1, w) = (w, e.1) := by
            unfold canon; rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]
          rw [this] at hreach ⊢; exact reach_symm hreach
      · -- w 不在跡上：可以延長，與最長矛盾
        have hlonger := hmax ((w, e.1) :: e :: rest)
          ⟨w, ⟨⟨rfl, htrail.1⟩, fun f hf => by
              cases List.mem_cons.mp hf with
              | inl hf =>
                subst hf; rw [canon_swap]; exact G.canon_mem_of_adj hw
              | inr hf => exact htrail.2.1 f hf, fun f hf => by simp at hf; subst hf; rfl⟩, by
              simp only [trailVerts, List.map_cons]; rw [List.nodup_cons]; exact ⟨hwmem, hnd⟩, by simp⟩
        simp only [List.length_cons] at hlonger; omega
    -- 度數恰為 1
    have hfilter : (G.edges.filter
        (fun f => decide (f.1 = e.1 ∨ f.2 = e.1))).length = 1 := by
      have hndf : (G.edges.filter
          (fun f => decide (f.1 = e.1 ∨ f.2 = e.1))).Nodup := List.filter_sublist.nodup G.edges_nodup
      have hmem : canon (e.1, e.2) ∈ G.edges.filter
          (fun f => decide (f.1 = e.1 ∨ f.2 = e.1)) := by
        rw [List.mem_filter]; refine ⟨htrail.2.1 e List.mem_cons_self, ?_⟩; simp only [decide_eq_true_eq]; unfold canon; omega
      have hall : ∀ f ∈ G.edges.filter
          (fun f => decide (f.1 = e.1 ∨ f.2 = e.1)), f = canon (e.1, e.2) := by
        intro f hf; rw [List.mem_filter] at hf; simp only [decide_eq_true_eq] at hf; have hlt := G.edge_lt _ hf.1
        cases hf.2 with
        | inl h =>
          have hadj : G.Adj e.1 f.2 := Or.inl (h ▸ hf.1); have : f.2 = e.2 := hneigh f.2 hadj; have hcanon : canon (e.1, e.2) = f := by
            rw [← h, ← this]; exact canon_eq_of_lt hlt
          exact hcanon.symm
        | inr h =>
          have hadj : G.Adj e.1 f.1 := Or.inr (h ▸ hf.1); have : f.1 = e.2 := hneigh f.1 hadj; have hcanon : canon (e.1, e.2) = f := by
            rw [← this, ← h]; exact (canon_swap f.1 f.2).trans (canon_eq_of_lt hlt)
          exact hcanon.symm
      have hsub : G.edges.filter (fun f => decide (f.1 = e.1 ∨ f.2 = e.1)) ⊆
          [canon (e.1, e.2)] := by
        intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hall f hf
      have hle := hndf.length_le_of_subset hsub; have hpos := List.length_pos_of_mem hmem; simp only [List.length_cons, List.length_nil] at hle; omega
    exact hfilter
/-- 可達相異頂點 ⇒ 有相關聯的邊。 -/ private theorem exists_incident_of_reach {l : List (Nat × Nat)} {u w : Nat}
    (h : Reach l u w) (hne : u ≠ w) : ∃ e ∈ l, e.1 = w ∨ e.2 = w := by
  cases h with
  | refl => exact absurd rfl hne
  | step _ hadj =>
    cases hadj with
    | inl h => exact ⟨_, h, Or.inr rfl⟩
    | inr h => exact ⟨_, h, Or.inl rfl⟩
/-- 拿掉葉子的唯一邊後，其餘頂點間的可達性不變。 -/
private theorem reach_erase_leaf {G : Graph} {v x : Nat} (hdeg : G.deg v = 1) (hx : G.Adj v x) {u w : Nat} (hu : u ≠ v)
    (h : Reach G.edges u w) : Reach (G.edges.erase (canon (v, x))) u w ∨ (w = v ∧ Reach (G.edges.erase (canon (v, x))) u x) := by
  induction h with
  | refl => exact Or.inl (Reach.refl _)
  | @step y w _ hadj ih =>
    have hadjG : G.Adj y w := hadj
    cases ih with
    | inl ih =>
      by_cases hw : w = v
      · subst hw; refine Or.inr ⟨rfl, ?_⟩; have hyx : y = x := neighbor_unique_of_deg_one hdeg hx
          (G.adj_symm hadjG)
        rwa [hyx] at ih
      · by_cases hy : y = v
        · subst hy; exfalso; obtain ⟨e, he, hinc⟩ := exists_incident_of_reach ih hu
          have heG : e ∈ G.edges := List.erase_subset he; have hlt := G.edge_lt _ heG; have hadjv : G.Adj y (if e.1 = y then e.2 else e.1) := by
            cases hinc with
            | inl h1 => simp only [h1, ite_true]; exact Or.inl (h1 ▸ heG)
            | inr h2 =>
              have hne : e.1 ≠ y := by omega
              simp only [hne, ite_false]; exact Or.inr (h2 ▸ heG)
          have hother : (if e.1 = y then e.2 else e.1) = x := neighbor_unique_of_deg_one hdeg hx hadjv; have heq : e = canon (y, x) := by
            cases hinc with
            | inl h1 =>
              simp only [h1, ite_true] at hother; rw [← h1, ← hother]; exact (canon_eq_of_lt hlt).symm
            | inr h2 =>
              have hne : e.1 ≠ y := by omega
              simp only [hne, ite_false] at hother; rw [← hother, ← h2]; exact ((canon_swap e.1 e.2).trans (canon_eq_of_lt hlt)).symm
          exact G.edges_nodup.not_mem_erase (heq ▸ he)
        · refine Or.inl (Reach.step ih ?_)
          have hcanon : canon (y, w) ∈ G.edges := G.canon_mem_of_adj hadjG; have hne : canon (y, w) ≠ canon (v, x) := by
            intro h; unfold canon at h; have h1 : min y w = min v x := congrArg Prod.fst h
            have h2 : max y w = max v x := congrArg Prod.snd h; have hyw : y ≠ w := G.adj_ne hadjG; have hxv : x ≠ v := Ne.symm (G.adj_ne hx); omega
          exact adjOf_of_canon_mem
            ((List.mem_erase_of_ne hne).mpr hcanon)
    | inr ih =>
      obtain ⟨rfl, ih⟩ := ih; have hwx : w = x := neighbor_unique_of_deg_one hdeg hx hadjG; subst hwx; exact Or.inl ih
/-- **樹的邊數**：連通且無環的圖滿足 `|E| + 1 = |V|`。 -/
theorem tree_edges (G : Graph) (hconn : G.Connected) (hacyc : G.Acyclic) : G.edges.length + 1 = G.verts.length := by
  have key : ∀ n : Nat, ∀ G : Graph, G.verts.length = n → G.Connected → G.Acyclic → G.edges.length + 1 = G.verts.length := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro G hn hconn hacyc
      by_cases h1 : G.verts.length = 1
      · have hempty : G.edges = [] := by
          cases he : G.edges with
          | nil => rfl
          | cons e rest =>
            exfalso; have hmem := G.edge_mem e (by rw [he]; exact List.mem_cons_self)
            have hlt := G.edge_lt e (by rw [he]; exact List.mem_cons_self)
            cases hv : G.verts with
            | nil => simp [hv] at h1
            | cons a rest' =>
              cases rest' with
              | nil =>
                simp only [hv, List.mem_cons, List.not_mem_nil, or_false]
                  at hmem
                omega
              | cons b rest'' => simp [hv] at h1
        simp [hempty, h1]
      · have h2 : 2 ≤ G.verts.length := by
          have hpos : 0 < G.verts.length := by
            cases hv : G.verts with
            | nil => exact absurd hv hconn.1
            | cons a rest => simp
          omega
        obtain ⟨v, x, hv, hx, hdeg⟩ := exists_leaf hconn hacyc h2; have he0 : canon (v, x) ∈ G.edges := G.canon_mem_of_adj hx
        -- 移除葉子 v 及其唯一邊
        let G' : Graph :=
          { verts := G.verts.erase v
            edges := G.edges.erase (canon (v, x))
            verts_nodup := G.verts_nodup.erase v
            edges_nodup := G.edges_nodup.erase _
            edge_lt := fun e he => G.edge_lt e (List.erase_subset he)
            edge_mem := fun e he => by
              have hm := G.edge_mem e (List.erase_subset he); have hlt := G.edge_lt e (List.erase_subset he); have hev : e.1 ≠ v ∧ e.2 ≠ v := by
                constructor
                · intro h1; have hadj : G.Adj v e.2 := Or.inl (h1 ▸ List.erase_subset he)
                  have h2 : e.2 = x := neighbor_unique_of_deg_one hdeg hx hadj; have heq : e = canon (v, x) := by
                    rw [← h1, ← h2]; exact (canon_eq_of_lt hlt).symm
                  exact G.edges_nodup.not_mem_erase (heq ▸ he)
                · intro h2; have hadj : G.Adj v e.1 := Or.inr (h2 ▸ List.erase_subset he)
                  have h1 : e.1 = x := neighbor_unique_of_deg_one hdeg hx hadj; have heq : e = canon (v, x) := by
                    rw [← h1, ← h2]; exact ((canon_swap e.1 e.2).trans
                      (canon_eq_of_lt hlt)).symm
                  exact G.edges_nodup.not_mem_erase (heq ▸ he)
              exact ⟨(List.mem_erase_of_ne hev.1).mpr hm.1, (List.mem_erase_of_ne hev.2).mpr hm.2⟩ }
        have hconn' : G'.Connected := by
          constructor
          · intro hempty
            have hlen := List.length_erase_of_mem hv; simp only [G'] at hempty; rw [hempty] at hlen; simp at hlen; omega
          · intro u hu w hw; have huG : u ∈ G.verts := List.erase_subset hu; have hwG : w ∈ G.verts := List.erase_subset hw
            have huv : u ≠ v := fun h =>
              G.verts_nodup.not_mem_erase (h ▸ hu)
            have hwv : w ≠ v := fun h =>
              G.verts_nodup.not_mem_erase (h ▸ hw)
            cases reach_erase_leaf hdeg hx huv (hconn.2 u huG w hwG) with
            | inl h => exact h
            | inr h => exact absurd h.1 hwv
        have hacyc' : G'.Acyclic := by
          intro e he hreach; have heG : e ∈ G.edges := List.erase_subset he; refine hacyc e heG (reach_mono ?_ hreach)
          intro f hf; exact (List.mem_erase_of_ne (fun h => by
            subst h; exact G'.edges_nodup.not_mem_erase hf)).mpr
            (List.erase_subset (List.erase_subset hf))
        have hlenv : G'.verts.length = G.verts.length - 1 := List.length_erase_of_mem hv
        have hlene : G'.edges.length = G.edges.length - 1 := List.length_erase_of_mem he0; have := ih G'.verts.length (by omega) G' rfl hconn' hacyc'
        have hpos : 0 < G.edges.length := List.length_pos_of_mem he0; omega
  exact key _ G rfl hconn hacyc
/-- 跡的尾巴仍是跡。 -/ theorem isTrail_cons_inv {G : Graph} {s : Nat} {e : Nat × Nat} {L : List (Nat × Nat)} (h : IsTrail G s (e :: L)) :
    e.1 = s ∧ IsTrail G e.2 L := ⟨h.2.2 e rfl, chain_cons h.1, fun f hf => h.2.1 f (List.mem_cons_of_mem _ hf), fun f hf => by
     cases L with
     | nil => cases hf
     | cons g rest =>
       simp only [List.head?_cons, Option.some.injEq] at hf; subst hf; exact (chain_head h.1).symm⟩
/-- 兩鏈拼接（接縫相接）仍是鏈。 -/ theorem chain_append {L M : List (Nat × Nat)} (hL : Chain L) (hM : Chain M)
    (hj : ∀ e f, L.getLast? = some e → M.head? = some f → e.2 = f.1) : Chain (L ++ M) := by
  induction L with
  | nil => simpa using hM
  | cons e rest ih =>
    cases rest with
    | nil =>
      cases M with
      | nil => trivial
      | cons f M' => exact ⟨hj e f rfl rfl, hM⟩
    | cons g rest' =>
      refine ⟨chain_head hL, ih (chain_cons hL) (fun a b ha hb => hj a b ?_ hb)⟩; rw [List.getLast?_cons_cons]; exact ha
/-- 兩跡拼接仍是跡。 -/ theorem isTrail_append {G : Graph} {s : Nat} {L M : List (Nat × Nat)}
    (hL : IsTrail G s L) (hM : IsTrail G (endOf s L) M) : IsTrail G s (L ++ M) := by
  refine ⟨chain_append hL.1 hM.1 (fun e f he hf => ?_), fun g hg => by
      cases List.mem_append.mp hg with
      | inl hg => exact hL.2.1 g hg
      | inr hg => exact hM.2.1 g hg, fun g hg => by
      cases L with
      | nil =>
        simp only [List.nil_append] at hg ⊢; have := hM.2.2 g hg; rwa [endOf_nil] at this
      | cons e rest =>
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hg; subst hg; exact hL.2.2 e rfl⟩
  have hhead : f.1 = endOf s L := hM.2.2 f hf; rw [hhead]; unfold endOf; rw [he]
  rfl
/-- 拼接跡的終點由後段決定。 -/ theorem endOf_append {s t : Nat} {L M : List (Nat × Nat)} (hM : M ≠ []) : endOf s (L ++ M) = endOf t M := by
  unfold endOf; rw [List.getLast?_append]
  cases h : M.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at h; exact absurd h hM
  | some e => rfl
/-- 跡中與 `v` 相關聯的邊數奇偶性：內部頂點貢獻偶數，端點各貢獻 1。 -/
theorem countInc_trail_parity {G : Graph} {s : Nat} {L : List (Nat × Nat)}
    (h : IsTrail G s L) (v : Nat) : countInc L v % 2 = ((if v = s then 1 else 0) + (if v = endOf s L then 1 else 0)) % 2 := by
  induction L generalizing s with
  | nil =>
    by_cases hv : v = s <;> simp [countInc, endOf, hv]
  | cons e rest ih =>
    obtain ⟨hs, htrail⟩ := isTrail_cons_inv h; have hne : e.1 ≠ e.2 := by
      have hlt := G.edge_lt _ (h.2.1 e List.mem_cons_self); unfold canon at hlt; omega
    have hih := ih htrail; rw [countInc_cons, endOf_cons, ← hs]; have hind : (if e.1 = v ∨ e.2 = v then 1 else 0) =
        (if v = e.1 then 1 else 0) + (if v = e.2 then 1 else 0) := by
      by_cases h1 : v = e.1
      · have h2 : ¬ v = e.2 := fun h => hne (h1.symm.trans h); simp [h1, hne, Ne.symm hne]
      · by_cases h2 : v = e.2
        · simp [h2, hne, Ne.symm hne]
        · have h3 : ¬ (e.1 = v ∨ e.2 = v) := fun h => by
            cases h with
            | inl h => exact h1 h.symm
            | inr h => exact h2 h.symm
          simp [h1, h2, h3]
    omega
/-- nodup 子串列的關聯數不超過原串列。 -/ theorem countInc_le_of_nodup_subset {l₁ l₂ : List (Nat × Nat)} (hnd : l₁.Nodup) (hsub : l₁ ⊆ l₂) (v : Nat) :
    countInc l₁ v ≤ countInc l₂ v := (List.filter_sublist.nodup hnd).length_le_of_subset
    (fun e he => by
      rw [List.mem_filter] at he ⊢; exact ⟨hsub he.1, he.2⟩)
/-- 排列不改變關聯數。 -/ theorem countInc_eq_of_perm {l₁ l₂ : List (Nat × Nat)}
    (h : l₁.Perm l₂) (v : Nat) : countInc l₁ v = countInc l₂ v := List.Perm.length_eq (List.Perm.filter _ h)
/-- 相關聯的邊使關聯數為正。 -/ theorem countInc_pos_of_mem {l : List (Nat × Nat)} {e : Nat × Nat}
    (he : e ∈ l) {v : Nat} (hinc : e.1 = v ∨ e.2 = v) : 0 < countInc l v := List.length_pos_of_mem (by
    rw [List.mem_filter]; exact ⟨he, by simp [hinc]⟩)
/-- 跡的終點在跡頂點串列中。 -/ theorem endOf_mem_trailVerts (s : Nat) : ∀ L : List (Nat × Nat), endOf s L ∈ trailVerts s L := by
  intro L
  induction L generalizing s with
  | nil => simp [endOf, trailVerts]
  | cons e rest ih =>
    rw [endOf_cons]; have h := ih (s := e.2); simp only [trailVerts, List.map_cons, List.mem_cons] at h ⊢; exact Or.inr h
/-- 跡頂點都是圖的頂點。 -/ theorem trailVerts_subset_verts {G : Graph} {s : Nat} {L : List (Nat × Nat)}
    (h : IsTrail G s L) (hs : s ∈ G.verts) : trailVerts s L ⊆ G.verts := by
  intro z hz; simp only [trailVerts, List.mem_cons] at hz
  cases hz with
  | inl hz => rwa [hz]
  | inr hz =>
    rw [List.mem_map] at hz; obtain ⟨f, hf, rfl⟩ := hz; exact (mem_verts_of_canon_mem (h.2.1 f hf)).2
/-- 單邊跡。 -/ theorem isTrail_single {G : Graph} {s w : Nat} (h : G.Adj s w) : IsTrail G s [(s, w)] := ⟨trivial, fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; exact G.canon_mem_of_adj h, fun f hf => by simp at hf; subst hf; rfl⟩
/-- 相關聯的邊給出相鄰頂點。 -/ theorem adj_of_incident {G : Graph} {e : Nat × Nat} (he : e ∈ G.edges)
    {s : Nat} (hinc : e.1 = s ∨ e.2 = s) : G.Adj s (if e.1 = s then e.2 else e.1) := by
  cases hinc with
  | inl h1 =>
    simp only [h1, ite_true]; have he' : (e.1, e.2) ∈ G.edges := he; rw [h1] at he'; exact Or.inl he'
  | inr h2 =>
    have hne : e.1 ≠ s := by
      have := G.edge_lt _ he; omega
    simp only [hne, ite_false]; have he' : (e.1, e.2) ∈ G.edges := he; rw [h2] at he'; exact Or.inr he'
/-- 全偶度圖中，從 `s` 出發的最長跡必是閉跡（Hierholzer 的關鍵一步）。 -/
theorem exists_closed_trail {G : Graph} (heven : ∀ v ∈ G.verts, G.deg v % 2 = 0)
    {s : Nat} (hs : s ∈ G.verts) (hpos : 0 < G.deg s) : ∃ L, IsTrail G s L ∧ L ≠ [] ∧ endOf s L = s ∧ (L.map canon).Nodup := by
  -- 起始的一條邊
  obtain ⟨e0, he0, hinc0⟩ : ∃ e ∈ G.edges, e.1 = s ∨ e.2 = s := Classical.byContradiction fun hcon => by
    have : G.deg s = 0 := by
      unfold deg countInc; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro e he
      simp only [decide_eq_true_eq]; exact fun hinc => hcon ⟨e, he, hinc⟩
    omega
  obtain ⟨L, ⟨htrail, hnd, hnonempty⟩, hmax⟩ := exists_maximal List.length
    (fun L => IsTrail G s L ∧ (L.map canon).Nodup ∧ L ≠ []) G.edges.length
    ⟨[(s, if e0.1 = s then e0.2 else e0.1)], isTrail_single (adj_of_incident he0 hinc0), by simp, by simp⟩
    (fun L hL => by
      have hle := hL.2.1.length_le_of_subset
        (fun e he => by
          rw [List.mem_map] at he; obtain ⟨f, hf, rfl⟩ := he; exact hL.1.2.1 f hf)
      rwa [List.length_map] at hle)
  refine ⟨L, htrail, hnonempty, ?_, hnd⟩
  by_cases hend : endOf s L = s
  · exact hend
  exfalso
  -- 終點 t ≠ s：跡中與 t 相關聯的邊數為奇數，小於 deg t，可延長
  have htmem : endOf s L ∈ G.verts := trailVerts_subset_verts htrail hs (endOf_mem_trailVerts s L)
  have hparity := countInc_trail_parity htrail (endOf s L); have hodd : countInc L (endOf s L) % 2 = 1 := by
    rw [hparity]; simp [hend]
  have hle : countInc L (endOf s L) ≤ G.deg (endOf s L) := by
    rw [← countInc_map_canon]; exact countInc_le_of_nodup_subset hnd
      (fun e he => by
        rw [List.mem_map] at he; obtain ⟨f, hf, rfl⟩ := he; exact htrail.2.1 f hf) _
  have hlt : countInc L (endOf s L) < G.deg (endOf s L) := by
    have := heven _ htmem; omega
  obtain ⟨e, he, hinc, hnot⟩ : ∃ e ∈ G.edges, (e.1 = endOf s L ∨ e.2 = endOf s L) ∧ e ∉ L.map canon :=
    Classical.byContradiction fun hcon => by
    have hsub : G.edges.filter
        (fun f => decide (f.1 = endOf s L ∨ f.2 = endOf s L)) ⊆
        (L.map canon).filter
          (fun f => decide (f.1 = endOf s L ∨ f.2 = endOf s L)) := by
      intro f hf; rw [List.mem_filter] at hf ⊢; simp only [decide_eq_true_eq] at hf; refine ⟨?_, by simp [hf.2]⟩
      exact Classical.byContradiction fun hnot =>
        hcon ⟨f, hf.1, hf.2, hnot⟩
    have hle2 := (List.filter_sublist.nodup G.edges_nodup).length_le_of_subset
      hsub
    unfold deg countInc at hlt; have hcc := countInc_map_canon L (endOf s L); unfold countInc at hcc; omega
  -- 延長跡，矛盾
  have hnodup : ((L ++ [(endOf s L, if e.1 = endOf s L then e.2 else e.1)]).map canon).Nodup := by
    rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]; refine ⟨hnd, by simp, fun a ha b hb hab => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
    have hcanon : canon (endOf s L, if e.1 = endOf s L then e.2 else e.1) = e := by
      cases hinc with
      | inl h1 =>
        simp only [h1, ite_true]; rw [← h1]; exact canon_eq_of_lt (G.edge_lt _ he)
      | inr h2 =>
        have hne : e.1 ≠ endOf s L := by
          have := G.edge_lt _ he; omega
        simp only [hne, ite_false]; rw [← h2, canon_swap]; exact canon_eq_of_lt (G.edge_lt _ he)
    exact hnot (hcanon ▸ hab ▸ ha)
  have hlonger := hmax (L ++ [(endOf s L, if e.1 = endOf s L then e.2 else e.1)])
    ⟨isTrail_append htrail (isTrail_single (adj_of_incident he hinc)), hnodup, by simp⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at hlonger; omega
/-- Euler 迴路：閉跡，且每條邊恰好用一次。 -/
def IsEulerCircuit (G : Graph) (L : List (Nat × Nat)) : Prop := Chain L ∧ (L.map canon).Perm G.edges ∧
    (∀ e, L.head? = some e → endOf e.1 L = e.1)
/-- **Euler 迴路 ⇒ 度數全偶**（逆方向）。 -/
theorem euler_even {G : Graph} {L : List (Nat × Nat)} (h : IsEulerCircuit G L) (v : Nat) : G.deg v % 2 = 0 := by
  cases L with
  | nil =>
    have : G.edges = [] := by
      have hlen := List.Perm.length_eq h.2.1; simp at hlen; exact List.length_eq_zero_iff.mp hlen.symm
    simp [deg, countInc, this]
  | cons e rest =>
    have htrail : IsTrail G e.1 (e :: rest) := ⟨h.1, fun f hf => h.2.1.subset (List.mem_map_of_mem hf),
       fun f hf => by simp at hf; subst hf; rfl⟩
    have hparity := countInc_trail_parity htrail v; have hend : endOf e.1 (e :: rest) = e.1 := h.2.2 e rfl
    have hdeg : G.deg v = countInc (e :: rest) v := by
      unfold deg; rw [← countInc_eq_of_perm h.2.1, countInc_map_canon]
    rw [hdeg, hparity, hend]
    by_cases hv : v = e.1 <;> simp [hv]
/-- **Euler 迴路 ⇒ 有邊的頂點彼此可達**（逆方向的連通性）。 -/
theorem euler_connected {G : Graph} {L : List (Nat × Nat)} (h : IsEulerCircuit G L) {u w : Nat}
    (hu : 0 < G.deg u) (hw : 0 < G.deg w) : Reach G.edges u w := by
  have hmem_trail : ∀ z, 0 < G.deg z → ∃ s, IsTrail G s L ∧ z ∈ trailVerts s L := by
    intro z hz; obtain ⟨e, he, hinc⟩ : ∃ e ∈ G.edges, e.1 = z ∨ e.2 = z := Classical.byContradiction fun hcon => by
      have : G.deg z = 0 := by
        unfold deg countInc; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro f hf
        simp only [decide_eq_true_eq]; exact fun hinc => hcon ⟨f, hf, hinc⟩
      omega
    have heL : e ∈ L.map canon := h.2.1.symm.subset he; rw [List.mem_map] at heL; obtain ⟨f, hf, hfe⟩ := heL
    cases L with
    | nil => cases hf
    | cons g rest =>
      refine ⟨g.1, ⟨h.1, fun a ha => h.2.1.subset (List.mem_map_of_mem ha), fun a ha => by simp at ha; subst ha; rfl⟩, ?_⟩
      have hzmem : z = f.1 ∨ z = f.2 := by
        have hlt := G.edge_lt _ he
        cases hinc with
        | inl h1 =>
          rw [← hfe] at h1; unfold canon at h1
          by_cases hle : f.1 ≤ f.2
          · rw [Nat.min_eq_left hle] at h1; exact Or.inl h1.symm
          · rw [Nat.min_eq_right (by omega)] at h1; exact Or.inr h1.symm
        | inr h2 =>
          rw [← hfe] at h2; unfold canon at h2
          by_cases hle : f.1 ≤ f.2
          · rw [Nat.max_eq_right hle] at h2; exact Or.inr h2.symm
          · rw [Nat.max_eq_left (by omega)] at h2; exact Or.inl h2.symm
      simp only [trailVerts, List.map_cons, List.mem_cons]
      cases hzmem with
      | inl hz =>
        subst hz
        cases List.mem_cons.mp hf with
        | inl hf => subst hf; exact Or.inl rfl
        | inr hf =>
          have hmem := tail_fst_mem_map_snd h.1 hf; simp only [List.map_cons, List.mem_cons] at hmem
          cases hmem with
          | inl hmem => exact Or.inr (Or.inl hmem)
          | inr hmem => exact Or.inr (Or.inr hmem)
      | inr hz =>
        subst hz; have hmem : f.2 ∈ (g :: rest).map Prod.snd := List.mem_map_of_mem hf; simp only [List.map_cons, List.mem_cons] at hmem
        cases hmem with
        | inl hmem => exact Or.inr (Or.inl hmem)
        | inr hmem => exact Or.inr (Or.inr hmem)
  obtain ⟨s, htrail, hu'⟩ := hmem_trail u hu; obtain ⟨s', htrail', hw'⟩ := hmem_trail w hw; have hs : s = s' := by
    cases L with
    | nil =>
      exfalso; have hlen := List.Perm.length_eq h.2.1; simp at hlen
      have hempty : G.edges = [] := List.length_eq_zero_iff.mp hlen.symm; simp [deg, countInc, hempty] at hu
    | cons g rest =>
      have h1 := htrail.2.2 g rfl; have h2 := htrail'.2.2 g rfl; omega
  subst hs; exact reach_trans
    (reach_symm (reach_to_mem_trail htrail
      (fun f hf => h.2.1.subset (List.mem_map_of_mem hf)) hu'))
    (reach_to_mem_trail htrail'
      (fun f hf => h.2.1.subset (List.mem_map_of_mem hf)) hw')
/-- nodup 子串列同長 ⇒ 排列。 -/ private theorem perm_of_nodup_subset_length {l₁ l₂ : List (Nat × Nat)}
    (hnd : l₁.Nodup) (hsub : l₁ ⊆ l₂) (hlen : l₁.length = l₂.length) : l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons a rest => simp at hlen
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd; have ha : a ∈ l₂ := hsub List.mem_cons_self; have hperm := List.perm_cons_erase ha
    have hsub' : rest ⊆ l₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (a := x) (b := a) (fun h => hnd.1 (h ▸ hx))).mpr
        (hsub (List.mem_cons_of_mem _ hx))
    have hlen' : rest.length = (l₂.erase a).length := by
      rw [List.length_erase_of_mem ha]; simp only [List.length_cons] at hlen; have := List.length_pos_of_mem ha; omega
    exact (List.Perm.cons a (ih hnd.2 hsub' hlen')).trans hperm.symm
/-- 關聯數對 filter 分割的加法性。 -/ private theorem countInc_filter_partition (l : List (Nat × Nat))
    (q : Nat × Nat → Bool) (v : Nat) : countInc l v = countInc (l.filter q) v + countInc (l.filter fun e => !q e) v := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    rw [countInc_cons, ih]
    by_cases hq : q e = true <;>
      simp [hq, countInc_cons] <;> omega
/-- 鏈的兩段與接縫。 -/ private theorem chain_append_inv {L M : List (Nat × Nat)}
    (h : Chain (L ++ M)) : Chain L ∧ Chain M ∧ ∀ e f, L.getLast? = some e → M.head? = some f → e.2 = f.1 := by
  induction L with
  | nil => exact ⟨trivial, by simpa using h, fun e f he => by cases he⟩
  | cons e rest ih =>
    cases rest with
    | nil =>
      cases M with
      | nil => exact ⟨trivial, trivial, fun a b ha hb => by cases hb⟩
      | cons f M' =>
        exact ⟨trivial, h.2, fun a b ha hb => by
          simp at ha hb; subst ha; subst hb; exact h.1⟩
    | cons g rest' =>
      obtain ⟨h1, h2, h3⟩ := ih (chain_cons h); refine ⟨⟨chain_head h, h1⟩, h2, fun a b ha hb => h3 a b ?_ hb⟩; rwa [List.getLast?_cons_cons] at ha
/-- 未用邊的相關聯頂點可取在閉跡上（沿可達路徑走，首次離開跡的邊即是）。 -/
private theorem exists_unused_incident {G : Graph} (hconn : G.Connected) {s : Nat} (hsverts : s ∈ G.verts)
    {C : List (Nat × Nat)} (htrail : IsTrail G s C) {e : Nat × Nat} (he : e ∈ G.edges) (hnot : e ∉ C.map canon) :
    ∃ x ∈ trailVerts s C, ∃ e ∈ G.edges, e ∉ C.map canon ∧ (e.1 = x ∨ e.2 = x) := by
  have key : ∀ u, Reach G.edges s u → u ∈ trailVerts s C ∨ ∃ x ∈ trailVerts s C, ∃ e ∈ G.edges, e ∉ C.map canon ∧ (e.1 = x ∨ e.2 = x) := by
    intro u hu
    induction hu with
    | refl => exact Or.inl List.mem_cons_self
    | @step y w _ hadj ih =>
      cases ih with
      | inr ih => exact Or.inr ih
      | inl ih =>
        by_cases hused : canon (y, w) ∈ C.map canon
        · refine Or.inl ?_; rw [List.mem_map] at hused; obtain ⟨g, hg, hgw⟩ := hused; have hwg : w = g.1 ∨ w = g.2 := by
            have h1 := congrArg Prod.fst hgw; have h2 := congrArg Prod.snd hgw; simp only [canon] at h1 h2; omega
          simp only [trailVerts, List.mem_cons]
          cases hwg with
          | inl hw =>
            subst hw
            cases C with
            | nil => cases hg
            | cons a rest =>
              cases List.mem_cons.mp hg with
              | inl hg =>
                subst hg; exact Or.inl (htrail.2.2 g rfl)
              | inr hg =>
                exact Or.inr (tail_fst_mem_map_snd htrail.1 hg)
          | inr hw =>
            subst hw; exact Or.inr (List.mem_map_of_mem hg)
        · exact Or.inr ⟨y, ih, canon (y, w), G.canon_mem_of_adj hadj, hused, by
            simp only [canon]; omega⟩
  cases key e.1 (hconn.2 s hsverts e.1 (G.edge_mem _ he).1) with
  | inl h => exact ⟨e.1, h, e, he, hnot, Or.inl rfl⟩
  | inr h => exact h
/-- 拿掉閉跡用過的邊後，剩餘邊串列的關聯數仍全偶。 -/
private theorem countInc_filter_even {G : Graph} {s : Nat} {C : List (Nat × Nat)} (htrail : IsTrail G s C)
    (hend : endOf s C = s) (hnd : (C.map canon).Nodup) (heven : ∀ v ∈ G.verts, G.deg v % 2 = 0) :
    ∀ v ∈ G.verts, countInc (G.edges.filter (fun f => decide (f ∉ C.map canon))) v % 2 = 0 := by
  intro v hv; have hpart : G.deg v = countInc (C.map canon) v + countInc (G.edges.filter (fun f => decide (f ∉ C.map canon))) v := by
    have h1 := countInc_filter_partition G.edges
      (fun f => decide (f ∈ C.map canon)) v
    have hfilter : (G.edges.filter
        (fun f => decide (f ∈ C.map canon))).Perm (C.map canon) := by
      apply perm_of_nodup_subset_length
        (List.filter_sublist.nodup G.edges_nodup)
      · intro f hf; exact of_decide_eq_true (List.mem_filter.mp hf).2
      · have hle1 : (C.map canon).length ≤ (G.edges.filter (fun f => decide (f ∈ C.map canon))).length :=
          hnd.length_le_of_subset (fun f hf =>
          List.mem_filter.mpr ⟨by
            rw [List.mem_map] at hf; obtain ⟨g, hg, rfl⟩ := hf; exact htrail.2.1 g hg, decide_eq_true hf⟩)
        have hle2 : (G.edges.filter
            (fun f => decide (f ∈ C.map canon))).length ≤ (C.map canon).length := (List.filter_sublist.nodup
          G.edges_nodup).length_le_of_subset (fun f hf =>
          of_decide_eq_true (List.mem_filter.mp hf).2)
        omega
    have h2 : countInc (G.edges.filter
        (fun f => decide (f ∈ C.map canon))) v = countInc (C.map canon) v := countInc_eq_of_perm hfilter v
    have h3 : countInc (G.edges.filter (fun f => decide (f ∉ C.map canon))) v = countInc (G.edges.filter
        (fun f => !decide (f ∈ C.map canon))) v := rfl
    have h1' : G.deg v = countInc (G.edges.filter
        (fun f => decide (f ∈ C.map canon))) v + countInc
        (G.edges.filter (fun f => !decide (f ∈ C.map canon))) v := h1
    omega
  have hparity := countInc_trail_parity htrail v; rw [hend] at hparity; have hC : countInc C v % 2 = 0 := by
    rw [hparity]
    by_cases hv : v = s <;> simp [hv]
  rw [countInc_map_canon] at hpart; have := heven v hv; omega
/-- 全偶度且有邊的圖存在最長的閉跡。 -/
private theorem exists_maximal_closed_trail {G : Graph} (heven : ∀ v ∈ G.verts, G.deg v % 2 = 0)
    (hempty : G.edges ≠ []) : ∃ C s, IsTrail G s C ∧ C ≠ [] ∧ endOf s C = s ∧ (C.map canon).Nodup ∧ s ∈ G.verts ∧
    ∀ L, (∃ s, IsTrail G s L ∧ L ≠ [] ∧ endOf s L = s ∧ (L.map canon).Nodup) → L.length ≤ C.length := by
  obtain ⟨e0, he0⟩ : ∃ e, e ∈ G.edges := by
    cases h : G.edges with
    | nil => exact absurd h hempty
    | cons e rest => exact ⟨e, List.mem_cons_self⟩
  have hs0 : e0.1 ∈ G.verts := (G.edge_mem _ he0).1; have hdeg0 : 0 < G.deg e0.1 := countInc_pos_of_mem he0 (Or.inl rfl)
  obtain ⟨C, ⟨s, htrail, hne, hend, hnd⟩, hmax⟩ := exists_maximal List.length
    (fun L => ∃ s, IsTrail G s L ∧ L ≠ [] ∧ endOf s L = s ∧ (L.map canon).Nodup) G.edges.length
    (by
      obtain ⟨L, h1, h2, h3, h4⟩ := exists_closed_trail heven hs0 hdeg0; exact ⟨L, e0.1, h1, h2, h3, h4⟩)
    (fun L hL => by
      obtain ⟨s, htrail, -, -, hnd⟩ := hL; have hle := hnd.length_le_of_subset (fun e he => by
        rw [List.mem_map] at he; obtain ⟨f, hf, rfl⟩ := he; exact htrail.2.1 f hf)
      rwa [List.length_map] at hle)
  have hsverts : s ∈ G.verts := trailVerts_subset_verts htrail (by
      cases C with
      | nil => cases hne rfl
      | cons e rest =>
        have hs : e.1 = s := htrail.2.2 e rfl; have := (mem_verts_of_canon_mem
          (htrail.2.1 e List.mem_cons_self)).1
        rwa [hs] at this) List.mem_cons_self
  exact ⟨C, s, htrail, hne, hend, hnd, hsverts, hmax⟩
/-- **Euler 迴路判準（充分性）**：連通且度數全偶 ⇒ 存在 Euler 迴路。 取最長的閉跡；若有未用邊，剩餘圖仍全偶度，其閉跡拼接進去得到更長的閉跡，矛盾。 -/
theorem euler_of_even_connected {G : Graph} (hconn : G.Connected)
    (heven : ∀ v ∈ G.verts, G.deg v % 2 = 0) : ∃ L, IsEulerCircuit G L := by
  by_cases hempty : G.edges = []
  · exact ⟨[], trivial, by simp [hempty], fun e he => by cases he⟩
  obtain ⟨C, s, htrail, hne, hend, hnd, hsverts, hmax⟩ := exists_maximal_closed_trail heven hempty
  by_cases hfull : C.length = G.edges.length
  · refine ⟨C, htrail.1, perm_of_nodup_subset_length hnd
      (fun e he => by
        rw [List.mem_map] at he; obtain ⟨f, hf, rfl⟩ := he; exact htrail.2.1 f hf)
      (by rw [List.length_map]; exact hfull), fun e he => ?_⟩
    have hs : e.1 = s := htrail.2.2 e he; rw [hs, hend]
  exfalso; have hCle : C.length ≤ G.edges.length := by
    have hle := hnd.length_le_of_subset (fun e he => by
      rw [List.mem_map] at he; obtain ⟨f, hf, rfl⟩ := he; exact htrail.2.1 f hf)
    rwa [List.length_map] at hle
  obtain ⟨e, he, hnot⟩ : ∃ e ∈ G.edges, e ∉ C.map canon := Classical.byContradiction fun hcon => by
      have hsub : G.edges ⊆ C.map canon := fun f hf =>
        Classical.byContradiction fun hnot => hcon ⟨f, hf, hnot⟩
      have hle := G.edges_nodup.length_le_of_subset hsub; rw [List.length_map] at hle; omega
  obtain ⟨x, hxmem, e, he, hnot, hinc⟩ := exists_unused_incident hconn hsverts htrail he hnot
  have hxverts : x ∈ G.verts := trailVerts_subset_verts htrail hsverts hxmem
  -- 剩餘圖 H：拿掉 C 用過的邊，度數仍全偶
  let H : Graph :=
    { verts := G.verts
      edges := G.edges.filter (fun f => decide (f ∉ C.map canon))
      verts_nodup := G.verts_nodup
      edges_nodup := List.filter_sublist.nodup G.edges_nodup
      edge_lt := fun f hf => G.edge_lt f (List.mem_filter.mp hf).1
      edge_mem := fun f hf => G.edge_mem f (List.mem_filter.mp hf).1 }
  have hevenH : ∀ v ∈ H.verts, H.deg v % 2 = 0 := fun v hv => countInc_filter_even htrail hend hnd heven v hv
  have hdegH : 0 < H.deg x := countInc_pos_of_mem (List.mem_filter.mpr ⟨he, by simp [hnot]⟩) hinc
  obtain ⟨D, hDtrailH, hDne, hDend, hDnd⟩ := exists_closed_trail hevenH hxverts hdegH; have hDtrail : IsTrail G x D := ⟨hDtrailH.1, fun f hf =>
      (List.mem_filter.mp (hDtrailH.2.1 f hf)).1, hDtrailH.2.2⟩
  have hDdisj : ∀ a ∈ D.map canon, a ∉ C.map canon := by
    intro a ha; rw [List.mem_map] at ha; obtain ⟨f, hf, rfl⟩ := ha; have := (List.mem_filter.mp (hDtrailH.2.1 f hf)).2
    simpa using this
  -- 拼接 D 與 C，得到更長的閉跡，矛盾
  by_cases hxs : x = s
  · subst hxs; have hlonger := hmax (D ++ C)
      ⟨x, isTrail_append hDtrail (show IsTrail G (endOf x D) C from hDend.symm ▸ htrail), by
        cases D with
        | nil => cases hDne rfl
        | cons a rest => simp, by rw [endOf_append hne]; exact hend, by
         rw [List.map_append, List.nodup_append]; exact ⟨hDnd, hnd, fun a ha b hb hab =>
           hDdisj a ha (hab ▸ hb)⟩⟩
    simp only [List.length_append] at hlonger; have : 0 < D.length := Nat.pos_of_ne_zero (fun h => hDne (List.length_eq_zero_iff.mp h)); omega
  · -- x 在 C 的中段：把 C 在 x 處切開再拼接
    have hxmap : x ∈ C.map Prod.snd := by
      simp only [trailVerts, List.mem_cons] at hxmem
      cases hxmem with
      | inl h => exact absurd h hxs
      | inr h => exact h
    rw [List.mem_map] at hxmap; obtain ⟨g, hg, rfl⟩ := hxmap; obtain ⟨C1, C2, rfl⟩ := List.append_of_mem hg; have hC2ne : C2 ≠ [] := by
      intro h; subst h; rw [endOf_append (t := g.2) (by simp : [(g)] ≠ [])] at hend
      exact hxs hend
    obtain ⟨f, C2', rfl⟩ := List.exists_cons_of_ne_nil hC2ne; have hchainC := htrail.1; have hf1 : f.1 = g.2 := by
      have h1 := (chain_append_inv hchainC).2.1; exact (chain_head h1).symm
    have htrailC2 : IsTrail G g.2 (f :: C2') := ⟨chain_cons (chain_append_inv hchainC).2.1,
       fun a ha => htrail.2.1 a (List.mem_append_right _
         (List.mem_cons_of_mem _ ha)), fun a ha => by simp at ha; subst ha; exact hf1⟩
    have htrailC1g : IsTrail G (endOf g.2 (D ++ f :: C2')) (C1 ++ [g]) := by
      have hendC2 : endOf g.2 (D ++ f :: C2') = s := by
        rw [endOf_append (t := g.2) (by simp : f :: C2' ≠ [])]
        have h1 : endOf s (C1 ++ g :: f :: C2') = endOf g.2 (f :: C2') := by
          rw [endOf_append (t := g.2) (by simp : g :: f :: C2' ≠ [])]
          exact endOf_cons _ _ _
        omega
      rw [hendC2]; refine ⟨chain_append (chain_append_inv hchainC).1 trivial
          (fun a b ha hb => by
            simp at hb; subst hb; exact (chain_append_inv hchainC).2.2 a g ha rfl), fun a ha => htrail.2.1 a (by
          cases List.mem_append.mp ha with
          | inl ha => exact List.mem_append_left _ ha
          | inr ha =>
            simp at ha; subst ha; exact List.mem_append_right _ List.mem_cons_self), fun a ha => by
          cases C1 with
          | nil =>
            simp at ha; subst ha; exact htrail.2.2 g rfl
          | cons a0 rest =>
            simp only [List.cons_append, List.head?_cons, Option.some.injEq] at ha; subst ha; exact htrail.2.2 a0 rfl⟩
    have hlonger := hmax (D ++ (f :: C2') ++ (C1 ++ [g]))
      ⟨g.2, isTrail_append (isTrail_append hDtrail (show IsTrail G (endOf g.2 D) (f :: C2') from hDend.symm ▸ htrailC2)) htrailC1g,
       by cases D with
          | nil => cases hDne rfl
          | cons a rest => simp, by
         rw [endOf_append (t := g.2) (by simp : C1 ++ [g] ≠ []),
           endOf_append (t := g.2) (by simp : [g] ≠ [])]
         rfl, by
         have hndC : ((C1 ++ g :: f :: C2').map canon).Nodup := hnd; rw [List.map_append, List.map_cons] at hndC
         have hparts := List.nodup_append.mp hndC
         have hmemC : ∀ b, b ∈ (f :: C2').map canon ∨ b ∈ (C1 ++ [g]).map canon → b ∈ (C1 ++ g :: f :: C2').map canon := by
           intro b hb; rw [List.map_append, List.map_cons]
           cases hb with
           | inl hb =>
             exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
           | inr hb =>
             rw [List.map_append] at hb
             cases List.mem_append.mp hb with
             | inl hb => exact List.mem_append_left _ hb
             | inr hb =>
               simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
               exact List.mem_append_right _ List.mem_cons_self
         rw [List.map_append, List.map_append, List.nodup_append]; refine ⟨?_, ?_, fun a ha b hb hab => ?_⟩
         · rw [List.nodup_append]
           exact ⟨hDnd, (List.nodup_cons.mp hparts.2.1).2, fun a ha b hb hab => hDdisj a ha (hab ▸ hmemC b (Or.inl hb))⟩
         · rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
           refine ⟨hparts.1, by simp, fun a ha b hb hab => ?_⟩
           simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact hparts.2.2 a ha (canon g) List.mem_cons_self hab
         · cases List.mem_append.mp ha with
           | inl ha => exact hDdisj a ha (hab ▸ hmemC b (Or.inr hb))
           | inr ha =>
             rw [List.map_append] at hb
             cases List.mem_append.mp hb with
             | inl hb =>
               exact hparts.2.2 b hb a (List.mem_cons_of_mem _ ha) hab.symm
             | inr hb =>
               simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
               subst hb; exact (List.nodup_cons.mp hparts.2.1).1 (hab ▸ ha)⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
      at hlonger
    have : 0 < D.length := Nat.pos_of_ne_zero (fun h => hDne (List.length_eq_zero_iff.mp h)); omega
end Graph
end Minilib
