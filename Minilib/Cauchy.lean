/-
# Minilib.Cauchy

**群論：Cauchy 定理（McKay 證明）**。**本層零公理**
（計數用古典可判定性），依賴 `GroupAction`、`GroupOrder`。

**Cauchy 定理**（`cauchy`）：有限群 `G` 的階被質數 `p` 整除
⇒ `G` 有階恰為 `p` 的元素。

McKay 證明：考慮乘積為 `1` 的 `p` 元組集合
`X = {(g₁, …, gₚ) | g₁⋯gₚ = 1}`，循環群 `Cₚ` 以「循環移位」作用在 `X` 上。

- `|X| = |G|^(p−1)`（前 `p − 1` 個分量任意、最後一個被決定），
  故 `p ∣ |X|`。
- 每條軌道的大小整除 `p`（軌道–穩定子定理），`p` 是質數，
  所以軌道大小是 `1` 或 `p`。
- 大小 `1` 的軌道恰是常數元組 `(a, …, a)`，其中 `aᵖ = 1`。
  計數得這類軌道數 `≡ |X| ≡ 0 (mod p)`，且至少有單位元元組一條，
  故至少 `p ≥ 2` 條；取非單位元的那條，`a ≠ 1`、`aᵖ = 1`，
  `a` 的階整除 `p` 且不是 `1`，所以階恰為 `p`。
-/

import Minilib.GroupAction
import Minilib.GroupOrder

set_option autoImplicit false

namespace Minilib

namespace Cauchy

open Group Monoid GroupHom GroupAction

variable {G : Type} [Group G] {p : Nat}

open scoped Classical

/-! ## 循環群 `Cₚ` 與迭代 -/

/-- 循環群 `Cₚ` 的元素（`Fin p` 的同義詞，運算是模 `p` 加法）。 -/
abbrev Cyc (p : Nat) : Type := Fin p

instance (p : Nat) [NeZero p] : Mul (Cyc p) :=
  ⟨fun a b => ⟨(a.val + b.val) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩⟩

instance (p : Nat) [NeZero p] : Monoid (Cyc p) where
  one := ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩
  mul_assoc a b c := by
    apply Fin.ext
    show ((a.val + b.val) % p + c.val) % p = (a.val + (b.val + c.val) % p) % p
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  one_mul a := by
    apply Fin.ext
    show (0 + a.val) % p = a.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  mul_one a := by
    apply Fin.ext
    show (a.val + 0) % p = a.val
    rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]

instance (p : Nat) [NeZero p] : Group (Cyc p) where
  inv a := ⟨(p - a.val) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩
  mul_left_inv a := by
    apply Fin.ext
    show ((p - a.val) % p + a.val) % p = 0
    rw [Nat.mod_add_mod]
    have h : p - a.val + a.val = p := by have := a.isLt; omega
    rw [h, Nat.mod_self]

/-- `Cₚ` 的列舉：`0, 1, …, p − 1`。 -/
theorem isEnum_cyc (p : Nat) : FiniteGroup.IsEnum (List.finRange p : List (Cyc p)) :=
  ⟨List.nodup_finRange p, fun x => List.mem_finRange x⟩

/-- 函數迭代：`iter f n x = f (f (… (f x)))`（`n` 次）。 -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter f n (f x)

theorem iter_zero {α : Type} (f : α → α) (x : α) : iter f 0 x = x := rfl

theorem iter_succ {α : Type} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = iter f n (f x) := rfl

theorem iter_add {α : Type} (f : α → α) (m : Nat) :
    ∀ (n : Nat) (x : α), iter f (m + n) x = iter f m (iter f n x) := by
  intro n
  induction n with
  | zero => intro x; rw [Nat.add_zero]; rfl
  | succ n ih =>
    intro x
    have h : m + (n + 1) = (m + n) + 1 := by omega
    rw [h, iter_succ, ih, iter_succ]

/-- `iter f p = id` ⇒ `iter f (k % p) = iter f k`。 -/
theorem iter_mod {α : Type} {f : α → α} {p : Nat}
    (hp : ∀ x, iter f p x = x) (k : Nat) (x : α) :
    iter f (k % p) x = iter f k x := by
  have aux : ∀ q r, iter f (p * q + r) x = iter f r x := by
    intro q
    induction q with
    | zero => intro r; rw [Nat.mul_zero, Nat.zero_add]
    | succ q ih =>
      intro r
      have h : p * (q + 1) + r = p + (p * q + r) := by rw [Nat.mul_succ]; omega
      rw [h, iter_add, hp, ih]
  have hk : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
  calc iter f (k % p) x = iter f (p * (k / p) + k % p) x := (aux (k / p) (k % p)).symm
    _ = iter f k x := by rw [← hk]

/-! ## 元組的列舉與乘積計數 -/

/-- 串列的乘積（左到右）。 -/
def prodList : List G → G
  | [] => one
  | a :: l => a * prodList l

theorem prodList_nil : prodList ([] : List G) = one := rfl

theorem prodList_cons (a : G) (l : List G) : prodList (a :: l) = a * prodList l := rfl

/-- 乘積的串接公式：`prod (l₁ ++ l₂) = prod l₁ · prod l₂`。 -/
theorem prodList_append : ∀ l₁ l₂ : List G,
    prodList (l₁ ++ l₂) = prodList l₁ * prodList l₂ := by
  intro l₁
  induction l₁ with
  | nil => intro l₂; show prodList l₂ = one * prodList l₂; rw [Monoid.one_mul]
  | cons a l ih =>
    intro l₂
    show a * prodList (l ++ l₂) = (a * prodList l) * prodList l₂
    rw [ih, Monoid.mul_assoc]

/-- 同底冪交換：`a · aⁿ = aⁿ · a`。 -/
theorem npow_comm (a : G) : ∀ n, a * npow a n = npow a n * a := by
  intro n
  induction n with
  | zero => show a * one = one * a; rw [Monoid.mul_one, Monoid.one_mul]
  | succ n ih =>
    show a * (npow a n * a) = (npow a n * a) * a
    rw [← Monoid.mul_assoc, ih, Monoid.mul_assoc]

/-- `prod (replicate n a) = aⁿ`。 -/
theorem prodList_replicate (a : G) : ∀ n, prodList (List.replicate n a) = npow a n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, prodList_cons, ih]
    show a * npow a n = npow a n * a
    exact npow_comm a n

/-- 長度為 `n` 的元組（分量取自 `elems`）的列舉。 -/
def tuples (elems : List G) : Nat → List (List G)
  | 0 => [[]]
  | n + 1 => elems.flatMap fun a => (tuples elems n).map (a :: ·)

omit [Group G] in
theorem mem_tuples {elems : List G} (he : FiniteGroup.IsEnum elems) :
    ∀ (n : Nat) (l : List G), l.length = n → l ∈ tuples elems n := by
  intro n
  induction n with
  | zero =>
    intro l hl
    have : l = [] := List.length_eq_zero_iff.mp hl
    rw [this]; exact List.mem_singleton_self []
  | succ n ih =>
    intro l hl
    cases l with
    | nil => simp at hl
    | cons a t =>
      rw [List.length_cons] at hl
      have ht : t.length = n := by omega
      show a :: t ∈ elems.flatMap fun a => (tuples elems n).map (a :: ·)
      exact List.mem_flatMap.mpr ⟨a, he.2 a, List.mem_map.mpr ⟨t, ih t ht, rfl⟩⟩

omit [Group G] in
theorem length_of_mem_tuples {elems : List G} :
    ∀ (n : Nat) {l : List G}, l ∈ tuples elems n → l.length = n := by
  intro n
  induction n with
  | zero =>
    intro l hl
    have : l = [] := List.mem_singleton.mp hl
    rw [this]; rfl
  | succ n ih =>
    intro l hl
    obtain ⟨a, -, ht⟩ := List.mem_flatMap.mp hl
    obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp ht
    rw [List.length_cons, ih htmem]

omit [Group G] in
theorem nodup_tuples {elems : List G} (he : FiniteGroup.IsEnum elems) :
    ∀ n, (tuples elems n).Nodup := by
  intro n
  induction n with
  | zero => exact List.Pairwise.cons (by simp) List.nodup_nil
  | succ n ih =>
    -- 對 `elems` 歸納：`flatMap` 的各塊互不相交（首元素不同）
    have aux : ∀ l : List G, l.Nodup →
        (l.flatMap fun a => (tuples elems n).map (a :: ·)).Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a l ihl =>
        intro hl
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨ih.map _ (fun x y hxy h => hxy (List.cons.inj h).2),
          ihl (List.nodup_cons.mp hl).2, fun x hx y hy hxy => ?_⟩
        obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
        obtain ⟨b, hb, hy'⟩ := List.mem_flatMap.mp hy
        obtain ⟨s, -, hs⟩ := List.mem_map.mp hy'
        have hab : a = b := (List.cons.inj (hxy.trans hs.symm)).1
        exact (List.nodup_cons.mp hl).1 (hab ▸ hb)
    exact aux elems he.1

/-- **乘積計數**：長度 `n + 1`、乘積為 `g` 的元組恰有 `|G|ⁿ` 個
（前 `n` 個分量任意、最後一個被決定）。 -/
theorem count_tuples_prod {elems : List G} (he : FiniteGroup.IsEnum elems) :
    ∀ (n : Nat) (g : G),
      count (tuples elems (n + 1)) (fun l => prodList l = g) = elems.length ^ n := by
  intro n
  induction n with
  | zero =>
    intro g
    -- 元組是 `[a]`，乘積 `a = g` 恰一個
    have htuples : tuples elems 1 = elems.map (fun a => [a]) := by
      have aux : ∀ l : List G,
          l.flatMap (fun a => (tuples elems 0).map (a :: ·)) = l.map (fun a => [a]) := by
        intro l
        induction l with
        | nil => rfl
        | cons a l ih => rw [List.flatMap_cons, List.map_cons, ← ih]; rfl
      exact aux elems
    rw [htuples]
    have : count (elems.map fun a => [a]) (fun l => prodList l = g)
        = count elems (fun a => g = a) := by
      unfold count
      rw [List.countP_map]
      apply List.countP_congr
      intro a _
      simp only [decide_eq_true_eq, Function.comp_apply]
      show (prodList [a] = g) ↔ g = a
      rw [prodList_cons, prodList_nil, Monoid.mul_one]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    rw [this, count_singleton ⟨he.1, he.2⟩ g]
    rfl
  | succ n ih =>
    intro g
    show count (elems.flatMap fun a => (tuples elems (n + 1)).map (a :: ·))
        (fun l => prodList l = g) = elems.length ^ (n + 1)
    unfold count
    rw [List.countP_flatMap]
    -- 每塊 `a :: t` 中乘積為 `g` 的個數 = 乘積為 `a⁻¹g` 的 `t` 的個數 = `|G|ⁿ`
    have hblock : ∀ a : G,
        (fun l => decide (prodList l = g)) ∘ (a :: ·)
          = fun t => decide (prodList t = inv a * g) := by
      intro a
      funext t
      simp only [Function.comp_apply, decide_eq_decide]
      rw [prodList_cons]
      constructor
      · intro h
        have := congrArg (fun x => inv a * x) h
        rwa [← Monoid.mul_assoc, mul_left_inv, Monoid.one_mul] at this
      · intro h
        have := congrArg (fun x => a * x) h
        rwa [← Monoid.mul_assoc, mul_right_inv, Monoid.one_mul] at this
    have hsum : (elems.map (List.countP (fun l => decide (prodList l = g))
          ∘ fun a => (tuples elems (n + 1)).map (a :: ·))).sum
        = (elems.map fun _ => elems.length ^ n).sum := by
      congr 1
      apply List.map_congr_left
      intro a _
      show List.countP (fun l => decide (prodList l = g))
          ((tuples elems (n + 1)).map (a :: ·)) = elems.length ^ n
      rw [List.countP_map, hblock a]
      exact ih (inv a * g)
    rw [hsum]
    show sumOver elems (fun _ => elems.length ^ n) = elems.length ^ (n + 1)
    rw [sumOver_const, Nat.pow_succ, Nat.mul_comm]

/-! ## 循環移位與元組集合 `X` -/

/-- 循環移位：首元素移到最後。 -/
def rot : List G → List G
  | [] => []
  | a :: t => t ++ [a]

omit [Group G] in
theorem rot_cons (a : G) (t : List G) : rot (a :: t) = t ++ [a] := rfl

omit [Group G] in
theorem rot_length (l : List G) : (rot l).length = l.length := by
  cases l with
  | nil => rfl
  | cons a t => simp [rot_cons]

/-- 乘積為 `1` 的元組，移位後乘積仍為 `1`。 -/
theorem prodList_rot {l : List G} (h : prodList l = one) : prodList (rot l) = one := by
  cases l with
  | nil => rfl
  | cons a t =>
    rw [rot_cons, prodList_append]
    show prodList t * (a * one) = one
    rw [Monoid.mul_one]
    -- `a * prod t = 1` ⇒ `prod t * a = 1`
    rw [prodList_cons] at h
    exact mul_left_cancel a _ one (by
      rw [← Monoid.mul_assoc, h, Monoid.one_mul, Monoid.mul_one])

omit [Group G] in
/-- 移位 `l.length` 次回到原元組。 -/
theorem iter_rot_length (l : List G) : iter rot l.length l = l := by
  have aux : ∀ (l m : List G), iter rot l.length (l ++ m) = m ++ l := by
    intro l
    induction l with
    | nil => intro m; show m = m ++ []; rw [List.append_nil]
    | cons a t ih =>
      intro m
      show iter rot (t.length + 1) ((a :: t) ++ m) = m ++ a :: t
      rw [iter_succ]
      show iter rot t.length (rot (a :: (t ++ m))) = m ++ a :: t
      rw [rot_cons, List.append_assoc, ih, List.append_assoc]
      rfl
  have h := aux l []
  rwa [List.append_nil, List.nil_append] at h

omit [Group G] in
/-- `t ++ [a] = a :: t` ⇒ `t` 全是 `a`。 -/
theorem eq_replicate_of_append_singleton : ∀ (t : List G) (a : G),
    t ++ [a] = a :: t → t = List.replicate t.length a := by
  intro t
  induction t with
  | nil => intro a _; rfl
  | cons b s ih =>
    intro a h
    have hba : b = a := (List.cons.inj h).1
    have hs : s ++ [a] = a :: s := by
      have h2 := (List.cons.inj h).2
      rw [hba] at h2
      exact h2
    rw [List.length_cons, List.replicate_succ, ← ih a hs, hba]

omit [Group G] in
omit [Group G] in
/-- **移位不動的非空元組是常數元組**。 -/
theorem eq_replicate_of_rot_eq {l : List G} (hl : 0 < l.length) (h : rot l = l) :
    ∃ a, l = List.replicate l.length a := by
  cases l with
  | nil => simp at hl
  | cons a t =>
    refine ⟨a, ?_⟩
    rw [rot_cons] at h
    show a :: t = List.replicate (t.length + 1) a
    rw [List.replicate_succ, eq_replicate_of_append_singleton t a h,
      List.length_replicate]

omit [Group G] in
theorem replicate_append_singleton (a : G) :
    ∀ n, List.replicate n a ++ [a] = List.replicate (n + 1) a := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

omit [Group G] in
/-- 常數元組移位不動。 -/
theorem rot_replicate (a : G) {n : Nat} (hn : 0 < n) :
    rot (List.replicate n a) = List.replicate n a := by
  cases n with
  | zero => omega
  | succ n =>
    show rot (a :: List.replicate n a) = List.replicate (n + 1) a
    rw [rot_cons, replicate_append_singleton]

/-- 乘積為 `1` 的 `p` 元組的型別。 -/
abbrev Tuples (G : Type) [Group G] (p : Nat) : Type :=
  { l : List G // l.length = p ∧ prodList l = one }

/-- 元組上的循環移位。 -/
def rotT (x : Tuples G p) : Tuples G p :=
  ⟨rot x.val, by rw [rot_length]; exact x.property.1, prodList_rot x.property.2⟩

/-- `Cₚ` 以循環移位作用在元組上。 -/
def actT (k : Cyc p) (x : Tuples G p) : Tuples G p := iter rotT k.val x

theorem iter_rotT_val (n : Nat) (x : Tuples G p) :
    (iter rotT n x).val = iter rot n x.val := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iter_succ, iter_succ, ih]; rfl

theorem iter_rotT_p (x : Tuples G p) : iter rotT p x = x := by
  apply Subtype.ext
  rw [iter_rotT_val]
  calc iter rot p x.val = iter rot x.val.length x.val := by rw [x.property.1]
    _ = x.val := iter_rot_length x.val

/-- **移位作用是群作用**。 -/
theorem isAction_actT [NeZero p] : IsAction (actT (G := G) (p := p)) := by
  refine ⟨fun x => rfl, fun a b x => ?_⟩
  show iter rotT ((a.val + b.val) % p) x = iter rotT a.val (iter rotT b.val x)
  rw [iter_mod iter_rotT_p, iter_add]

/-- 元組型別的列舉（由 `tuples` 篩選乘積為 `1` 者）。 -/
noncomputable def elemsT (elems : List G) (p : Nat) : List (Tuples G p) :=
  ((tuples elems p).filter fun l => decide (prodList l = one)).pmap
    (fun l (hl : l.length = p ∧ prodList l = one) => (⟨l, hl.1, hl.2⟩ : Tuples G p))
    (fun _l hl => ⟨length_of_mem_tuples p (List.mem_filter.mp hl).1,
      of_decide_eq_true (List.mem_filter.mp hl).2⟩)

omit [Group G] in
/-- `pmap` 保持不重複（若函數在串列上單射）。 -/
theorem nodup_pmap {α β : Type} {P : α → Prop} {f : (a : α) → P a → β}
    {l : List α} {H : ∀ a, a ∈ l → P a} (hl : l.Nodup)
    (hinj : ∀ a (ha : P a) b (hb : P b), f a ha = f b hb → a = b) :
    (l.pmap f H).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.pmap_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih (List.nodup_cons.mp hl).2⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_pmap.mp hmem
    have hab : a = b := hinj a _ b _ hfb.symm
    exact (List.nodup_cons.mp hl).1 (hab ▸ hb)

theorem isEnum_elemsT {elems : List G} (he : FiniteGroup.IsEnum elems) (p : Nat) :
    IsEnumOf (elemsT elems p) := by
  constructor
  · unfold elemsT
    exact nodup_pmap (List.Pairwise.filter _ (nodup_tuples he p))
      (fun a _ b _ h => congrArg Subtype.val h)
  · intro x
    unfold elemsT
    apply List.mem_pmap.mpr
    exact ⟨x.val, List.mem_filter.mpr ⟨mem_tuples he p x.val x.property.1,
      decide_eq_true x.property.2⟩, Subtype.ext rfl⟩

/-- **`|X| = |G|^(p−1)`**。 -/
theorem length_elemsT {elems : List G} (he : FiniteGroup.IsEnum elems)
    {p : Nat} (hp : 0 < p) :
    (elemsT elems p).length = elems.length ^ (p - 1) := by
  unfold elemsT
  rw [List.length_pmap, ← List.countP_eq_length_filter]
  have hcount := count_tuples_prod he (p - 1) one
  rw [show p - 1 + 1 = p by omega] at hcount
  exact hcount

/-! ## 軌道計數 -/

omit [Group G] in
/-- 計數的 cons 公式。 -/
theorem count_cons {α : Type} (a : α) (l : List α) (P : Set α) :
    count (a :: l) P = (if P a then 1 else 0) + count l P := by
  unfold count
  rw [List.countP_cons]
  by_cases hP : P a <;> simp [hP] <;> omega

omit [Group G] in
/-- 計數至多 1：滿足 `P` 的元素全等於 `a`（串列不重複）。 -/
theorem count_le_one {α : Type} {l : List α} (hl : l.Nodup) {P : Set α} {a : α}
    (h : ∀ x ∈ l, P x → x = a) : count l P ≤ 1 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    rw [count_cons]
    by_cases hP : P x
    · rw [ite_eq_left hP]
      have hzero : count l P = 0 := by
        unfold count
        apply List.countP_eq_zero.mpr
        intro y hy hPy
        have hya : y = a := h y (List.mem_cons_of_mem x hy) (of_decide_eq_true hPy)
        have hxa : x = a := h x (List.mem_cons_self) hP
        exact (List.nodup_cons.mp hl).1 (hya.trans hxa.symm ▸ hy)
      omega
    · rw [ite_eq_right hP, Nat.zero_add]
      exact ih (List.nodup_cons.mp hl).2
        (fun y hy => h y (List.mem_cons_of_mem x hy))

omit [Group G] in
/-- 計數恰 1 且兩元素都滿足 ⇒ 兩元素相等。 -/
theorem eq_of_count_eq_one {α : Type} {l : List α} {P : Set α}
    (hc : count l P = 1) {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (hPa : P a) (hPb : P b) : a = b := by
  induction l with
  | nil => exact absurd ha (by simp)
  | cons x l ih =>
    rw [count_cons] at hc
    by_cases hPx : P x
    · rw [ite_eq_left hPx] at hc
      have hzero : count l P = 0 := by omega
      -- `a, b` 都不能在 `l` 中（否則計數為正），故 `a = x = b`
      have hax : a = x := by
        cases List.mem_cons.mp ha with
        | inl h => exact h
        | inr h => exact absurd (count_pos_of_mem h hPa) (by omega)
      have hbx : b = x := by
        cases List.mem_cons.mp hb with
        | inl h => exact h
        | inr h => exact absurd (count_pos_of_mem h hPb) (by omega)
      exact hax.trans hbx.symm
    · rw [ite_eq_right hPx, Nat.zero_add] at hc
      have ha' : a ∈ l := by
        cases List.mem_cons.mp ha with
        | inl h => exact absurd (h ▸ hPa) hPx
        | inr h => exact h
      have hb' : b ∈ l := by
        cases List.mem_cons.mp hb with
        | inl h => exact absurd (h ▸ hPb) hPx
        | inr h => exact h
      exact ih hc ha' hb'

omit [Group G] in
/-- 唯一滿足者的計數是 1。 -/
theorem count_eq_one_of_unique {α : Type} {l : List α} (hl : l.Nodup) {P : Set α}
    {a : α} (ha : a ∈ l) (hPa : P a) (huniq : ∀ b ∈ l, P b → b = a) :
    count l P = 1 := by
  have hperm : (l.filter (fun x => decide (P x))).Perm [a] := by
    refine (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ hl) (by simp)).mpr
      fun x => ?_
    simp only [List.mem_filter, List.mem_singleton, decide_eq_true_eq]
    exact ⟨fun h => huniq x h.1 h.2, fun h => ⟨h ▸ ha, h ▸ hPa⟩⟩
  unfold count
  rw [List.countP_eq_length_filter, hperm.length_eq]
  rfl

/-- **軌道分割計數**：`|X| = Σ_{代表元} |軌道|`。 -/
theorem length_eq_sum_orbit {X : Type} {act : Cyc p → X → X}
    {elemsX : List X} {reps : List X} (hreps : IsReps act reps) :
    elemsX.length = sumOver reps (fun r => count elemsX (orbit act r)) := by
  have hdouble := double_count reps elemsX (fun r x => x ∈ orbit act r)
  rw [sumOver_congr elemsX (fun x => ?_)] at hdouble
  · rw [sumOver_const, Nat.mul_one] at hdouble
    exact hdouble.symm
  · obtain ⟨r, hr, hxr, huniq⟩ := hreps.2 x
    exact count_eq_one_of_unique hreps.1 hr hxr
      (fun r' hr' hr'x => huniq r' hr' hr'x)

omit [Group G] in
/-- 和的拆分：每項是 `1` 或 `p` ⇒ 和 `= #{項 = 1} + p·(總數 − #{項 = 1})`。 -/
theorem sumOver_one_or {α : Type} {l : List α} {f : α → Nat} (hp : 1 < p)
    (h : ∀ x ∈ l, f x = 1 ∨ f x = p) :
    sumOver l f = count l (fun x => f x = 1) + p * (l.length - count l (fun x => f x = 1)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have hle : count l (fun x => f x = 1) ≤ l.length := List.countP_le_length
    rw [sumOver_cons, ih', count_cons, List.length_cons]
    cases h a (List.mem_cons_self) with
    | inl h1 =>
      rw [ite_eq_left h1, h1,
        show l.length + 1 - (1 + count l (fun x => f x = 1))
          = l.length - count l (fun x => f x = 1) by omega]
      omega
    | inr hp =>
      have hp1 : ¬ (f a = 1) := by rw [hp]; omega
      rw [ite_eq_right hp1, hp, Nat.zero_add]
      have hmul : p * (l.length + 1 - count l (fun x => f x = 1))
          = p + p * (l.length - count l (fun x => f x = 1)) := by
        rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_succ]
        have h2 : p * count l (fun x => f x = 1) ≤ p * l.length :=
          Nat.mul_le_mul_left p hle
        omega
      omega

/-- **階整除**：`aᵏ = 1` ⇒ `a` 的階整除 `k`。 -/
theorem order_dvd_of_pow_eq_one {elems : List G} (he : FiniteGroup.IsEnum elems)
    {a : G} {k : Nat} (hk : npow a k = one) :
    ∃ d, 0 < d ∧ npow a d = one ∧ d ∣ k ∧
      ∀ j, 0 < j → j < d → npow a j ≠ one := by
  obtain ⟨d, hd, had, hmin⟩ := FiniteGroup.exists_order he a
  refine ⟨d, hd, had, ?_, hmin⟩
  have hmod : npow a (k % d) = one := by
    rw [← FiniteGroup.pow_mod had k]; exact hk
  have hkd : k % d = 0 := by
    cases Nat.eq_zero_or_pos (k % d) with
    | inl h => exact h
    | inr h => exact absurd hmod (hmin _ h (Nat.mod_lt _ hd))
  exact Nat.dvd_of_mod_eq_zero hkd

end Cauchy

namespace FiniteGroup

open Group Monoid Cauchy GroupAction

/-- **Cauchy 定理**：有限群的階被質數 `p` 整除 ⇒ 有階恰為 `p` 的元素
（McKay 證明：乘積為 `1` 的 `p` 元組上循環移位的軌道計數）。 -/
theorem cauchy {G : Type} [Group G] {elems : List G} (he : IsEnum elems)
    {p : Nat} (hp : NumberTheory.Prime p) (hdvd : p ∣ elems.length) :
    ∃ a : G, 0 < p ∧ npow a p = one ∧
      ∀ k, 0 < k → k < p → npow a k ≠ one := by
  have hp2 : 2 ≤ p := hp.1
  haveI : NeZero p := ⟨by omega⟩
  -- 元組集合 `X` 與其列舉、代表元
  have heX : IsEnumOf (elemsT elems p) := isEnum_elemsT he p
  obtain ⟨reps, hreps⟩ := exists_reps (act := actT (G := G) (p := p))
    isAction_actT heX
  -- 每條軌道大小是 1 或 p
  have horbit : ∀ r ∈ reps,
      count (elemsT elems p) (orbit actT r) = 1 ∨
      count (elemsT elems p) (orbit actT r) = p := by
    intro r _
    have hos := orbit_stabilizer isAction_actT (isEnum_cyc p) heX r
    rw [List.length_finRange] at hos
    exact hp.2 _ ⟨count (List.finRange p) (stabilizer actT r), hos.symm⟩
  -- 計數：|X| = F + p·(R − F)，F = 大小 1 的軌道數
  generalize hF : count reps (fun r => count (elemsT elems p) (orbit actT r) = 1) = F
  have hcount : (elemsT elems p).length = F + p * (reps.length - F) := by
    rw [length_eq_sum_orbit hreps, sumOver_one_or (by omega) horbit, hF]
  -- p ∣ |X|
  have hdvdX : p ∣ (elemsT elems p).length := by
    rw [length_elemsT he (by omega)]
    have h : elems.length ^ (p - 1) = elems.length ^ (p - 2) * elems.length := by
      rw [← Nat.pow_succ]
      congr 1
      omega
    rw [h]
    exact Nat.dvd_trans hdvd (Nat.dvd_mul_left _ _)
  -- p ∣ F
  have hdvdF : p ∣ F := by
    rw [hcount] at hdvdX
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right p _)).mpr
      (Nat.add_comm F _ ▸ hdvdX)
  -- F ≥ 1：單位元元組的軌道大小 1
  have hx0 : (⟨List.replicate p one, List.length_replicate,
      by rw [prodList_replicate]; exact one_npow p⟩ : Tuples G p) ∈ elemsT elems p :=
    heX.2 _
  obtain ⟨r0, hr0, hxr0, -⟩ := hreps.2 ⟨List.replicate p one, List.length_replicate,
    by rw [prodList_replicate]; exact one_npow p⟩
  have horbit_r0 : count (elemsT elems p) (orbit actT r0) = 1 := by
    have heq : orbit actT r0
        = orbit actT ⟨List.replicate p one, List.length_replicate,
            by rw [prodList_replicate]; exact one_npow p⟩ :=
      (orbit_eq_of_mem isAction_actT hxr0).symm
    rw [count_congr _ (fun x => by rw [heq])]
    -- 單位元元組的軌道是單元集
    apply count_eq_one_of_unique heX.1 hx0
    · exact mem_orbit_self isAction_actT _
    · intro y _ hy
      obtain ⟨k, hk⟩ := hy
      apply Subtype.ext
      rw [← hk]
      show (iter rotT k.val _).val = List.replicate p one
      rw [iter_rotT_val]
      -- 移位常數元組不變（對 k 歸納）
      induction k.val with
      | zero => rfl
      | succ n ih =>
        rw [iter_succ]
        change iter rot n (rot (List.replicate p one)) = List.replicate p one
        rw [rot_replicate one (by omega)]
        exact ih
  have hFpos : 0 < F := hF ▸ count_pos_of_mem hr0 horbit_r0
  have hFge : p ≤ F := by
    obtain ⟨c, hc⟩ := hdvdF
    cases c with
    | zero => omega
    | succ c => rw [hc]; have : p * 1 ≤ p * (c + 1) := Nat.mul_le_mul_left p (by omega); omega
  -- 取大小 1 軌道的代表元 r ≠ 單位元元組
  have hex : ∃ r ∈ reps, count (elemsT elems p) (orbit actT r) = 1 ∧
      r ≠ ⟨List.replicate p one, List.length_replicate,
        by rw [prodList_replicate]; exact one_npow p⟩ := by
    refine by_contra fun hno => ?_
    have hle : F ≤ 1 := by
      rw [← hF]
      apply count_le_one hreps.1
      intro r hr hcount1
      refine by_contra fun hne => hno ⟨r, hr, hcount1, hne⟩
    omega
  obtain ⟨r, hr, hcount1, hrne⟩ := hex
  -- r 移位不動 ⇒ 常數元組 (a, …, a)，aᵖ = 1，a ≠ 1
  have hrot : rotT r = r := by
    have h1 : actT ⟨1, by omega⟩ r = r := by
      apply eq_of_count_eq_one hcount1 (heX.2 _) (heX.2 r)
      · exact ⟨⟨1, by omega⟩, rfl⟩
      · exact mem_orbit_self isAction_actT r
    exact h1
  have hrotval : rot r.val = r.val := congrArg Subtype.val hrot
  obtain ⟨a, ha⟩ := eq_replicate_of_rot_eq (by rw [r.property.1]; omega) hrotval
  rw [r.property.1] at ha
  have hap : npow a p = one := by
    have hprod := r.property.2
    rw [ha, prodList_replicate] at hprod
    exact hprod
  have ha1 : a ≠ one := by
    intro h
    apply hrne
    apply Subtype.ext
    show r.val = List.replicate p one
    rw [ha, h]
  -- a 的階整除 p 且不是 1，故恰為 p
  obtain ⟨d, hd, had, hdvd_p, hmin⟩ := order_dvd_of_pow_eq_one he hap
  have hdp : d = p := by
    cases hp.2 d hdvd_p with
    | inl h1 =>
      exfalso
      apply ha1
      rw [← npow_one a, ← h1]
      exact had
    | inr h => exact h
  exact ⟨a, by omega, hap, fun k hk1 hk2 => hmin k hk1 (by omega)⟩

end FiniteGroup

end Minilib

#print axioms Minilib.FiniteGroup.cauchy
