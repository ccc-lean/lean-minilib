/-
# Minilib.FieldExt

**體擴張的次數與塔律（tower law）**。**本層零新公理**，依賴
`GaussElim`（秩–零化度）與 `Matrix`（`sumFin`）。

設計：不另建向量空間抽象。固定一個域 `L`，**子域** `F` 是 `L` 的子集
（`Subfield L`：含 `0`、`1`，對加、負、乘、非零元取逆封閉）；
擴張 `L/F` 就是把 `L` 看成 `F` 上的向量空間，純量取自子集 `F`。
基底是有限族 `e : Fin n → L`，線性組合 `combo e c = Σᵢ cᵢeᵢ`
（`Matrix.sumFin`），係數要求落在子域裡。

- **線性獨立** `LinIndep F e`、**張成** `Spans F e S`
  （`S ⊆ L`，如中間體的載體或全集）、**基底** `Basis F S n`、
  **次數** `HasDegree F S n`（存在 `n` 元基底）。
- **維度不變性**（`indep_le_of_spans`）：獨立族的元素個數不超過
  張成族的元素個數。證明是計數論證：把獨立族逐個用張成族展開，
  得到係數矩陣；若獨立族較大，齊次方程組（方程數 = 張成族大小、
  未知數 = 獨立族大小，係數在子域 `F` 的元素型別 `F.Elem` 上）
  由 `GaussElim.rank_nullity` 有非零解，給出獨立族的非平凡關係。
  推論：**基底元素個數唯一**（`basis_card_unique`、`degree_unique`），
  次數 `degree` 因此良定義（`degree_spec`）。
- **塔律**（`tower_law`）：`F ⊆ K` 為子域，
  `[K : F] = n`、`[L : K] = m` ⇒ **`[L : F] = n * m`**。
  乘積基底 `{eᵢfⱼ}` 張成（`spans_product`）且獨立
  （`indep_product`），再以 `k ↦ (k / m, k % m)` 重排指標為
  `Fin (n * m)`（`basis_product`）。次數形式見 `degree_tower`。

範圍誠實說明：只處理**有限**擴張（基底存在即有限次數）；
不做代數元、最小多項式、Galois 理論（後續版本）。
-/

import Minilib.GaussElim
import Minilib.Set

set_option autoImplicit false

namespace Minilib

namespace FieldExt

open Ring CommRing Matrix

attribute [local instance] Classical.propDecidable

variable {L : Type} [Field L]

/-! ## 子域 -/

/-- **子域**：域 `L` 的子集，含 `0`、`1`，對加、負、乘與非零元取逆封閉。 -/
structure Subfield (L : Type) [Field L] where
  carrier : Set L
  zero_mem : (0 : L) ∈ carrier
  one_mem : (1 : L) ∈ carrier
  add_mem : ∀ {a b : L}, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  neg_mem : ∀ {a : L}, a ∈ carrier → -a ∈ carrier
  mul_mem : ∀ {a b : L}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  inv_mem : ∀ {a : L}, a ∈ carrier → a ≠ 0 → Field.inv a ∈ carrier

instance : Membership L (Subfield L) where
  mem F a := a ∈ F.carrier

namespace Subfield

variable {F : Subfield L}

/-- 子域對減法封閉。 -/
theorem sub_mem {a b : L} (ha : a ∈ F) (hb : b ∈ F) : a - b ∈ F := by
  rw [sub_eq_add_neg]
  show a + -b ∈ F.carrier
  exact F.add_mem ha (F.neg_mem hb)

/-- **全體 `L` 是自己的子域**（塔的頂端）。 -/
def top : Subfield L where
  carrier := Set.univ
  zero_mem := trivial
  one_mem := trivial
  add_mem _ _ := trivial
  neg_mem _ := trivial
  mul_mem _ _ := trivial
  inv_mem _ _ := trivial

/-- 子域的元素型別 `{x // x ∈ F}`。 -/
def Elem (F : Subfield L) : Type := {x : L // x ∈ F}

/-- **子域的元素型別是域**（運算逐點繼承自 `L`）。
這讓 `GaussElim` 的方程組理論可以直接用在子域係數上。 -/
noncomputable instance : Field F.Elem where
  zero := ⟨0, F.zero_mem⟩
  one := ⟨1, F.one_mem⟩
  add a b := ⟨a.1 + b.1, F.add_mem a.2 b.2⟩
  neg a := ⟨-a.1, F.neg_mem a.2⟩
  mul a b := ⟨a.1 * b.1, F.mul_mem a.2 b.2⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  add_zero a := Subtype.ext (add_zero a.1)
  add_left_neg a := Subtype.ext (add_left_neg a.1)
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  left_distrib a b c := Subtype.ext (left_distrib a.1 b.1 c.1)
  right_distrib a b c := Subtype.ext (right_distrib a.1 b.1 c.1)
  zero_ne_one h := zero_ne_one (congrArg Subtype.val h)
  mul_comm a b := Subtype.ext (mul_comm a.1 b.1)
  inv a := ⟨if h : a.1 = 0 then 0 else Field.inv a.1, by
    by_cases h : a.1 = 0
    · rw [dite_eq_left h]; exact F.zero_mem
    · rw [dite_eq_right h]; exact F.inv_mem a.2 h⟩
  mul_inv_cancel a ha := by
    have ha1 : a.1 ≠ 0 := fun h => ha (Subtype.ext h)
    apply Subtype.ext
    show a.1 * (if h : a.1 = 0 then (0 : L) else Field.inv a.1) = 1
    rw [dite_eq_right ha1]
    exact Field.mul_inv_cancel a.1 ha1

end Subfield

/-! ## 線性組合、獨立、張成、基底 -/

/-- 線性組合 `Σᵢ cᵢeᵢ`。 -/
def combo {n : Nat} (e : Fin n → L) (c : Fin n → L) : L :=
  sumFin n (fun i => c i * e i)

/-- **線性獨立**：子域係數的組合為零 ⇒ 係數全為零。 -/
def LinIndep (F : Subfield L) {n : Nat} (e : Fin n → L) : Prop :=
  ∀ c : Fin n → L, (∀ i, c i ∈ F) → combo e c = 0 → ∀ i, c i = 0

/-- **張成**：`S` 中每個元素都是子域係數的組合。 -/
def Spans (F : Subfield L) {n : Nat} (e : Fin n → L) (S : Set L) : Prop :=
  ∀ x ∈ S, ∃ c : Fin n → L, (∀ i, c i ∈ F) ∧ combo e c = x

/-- **`S` 在 `F` 上的基底**：`n` 個元素、獨立、張成 `S`。 -/
structure Basis (F : Subfield L) (S : Set L) (n : Nat) where
  vec : Fin n → L
  mem : ∀ i, vec i ∈ S
  indep : LinIndep F vec
  spans : Spans F vec S

/-- **`[S : F] = n`**：存在 `n` 元基底（有限擴張的次數敘述）。 -/
def HasDegree (F : Subfield L) (S : Set L) (n : Nat) : Prop :=
  Nonempty (Basis F S n)

/-- 張成全集的族非空（`1 ≠ 0` 必須被張成）。 -/
theorem spans_univ_pos {F : Subfield L} {n : Nat} {e : Fin n → L}
    (h : Spans F e Set.univ) : 0 < n := by
  cases n with
  | zero =>
    obtain ⟨c, -, hc⟩ := h 1 trivial
    exact False.elim (zero_ne_one hc)
  | succ n => exact Nat.succ_pos n

/-- 單元族的組合就是那一項。 -/
theorem combo_one (e c : Fin 1 → L) : combo e c = c 0 * e 0 := by
  show (0 : L) + c (Fin.last 0) * e (Fin.last 0) = c 0 * e 0
  rw [zero_add, show Fin.last 0 = (0 : Fin 1) from Fin.ext rfl]

/-- **子域在自己之上的基底是 `{1}`**，次數為 1
（取 `F = Subfield.top` 即 `[L : L] = 1`）。 -/
def basis_one (F : Subfield L) : Basis F F.carrier 1 where
  vec := fun _ => 1
  mem _ := F.one_mem
  indep c _ hc i := by
    rw [combo_one] at hc
    have h : c 0 * 1 = 0 := hc
    rw [Ring.mul_one] at h
    have hi : i = 0 := Fin.ext (by omega)
    rw [hi]; exact h
  spans x hx := ⟨fun _ => x, fun _ => hx, by
    rw [combo_one]; show x * 1 = x; exact Ring.mul_one x⟩

/-! ## 維度不變性（計數論證） -/

/-- 子域元素型別上的有限和，取 `val` 後是 `L` 上的有限和。 -/
theorem sumFin_val {F : Subfield L} :
    ∀ (n : Nat) (g : Fin n → F.Elem),
      (sumFin n g).1 = sumFin n (fun i => (g i).1)
  | 0, _ => rfl
  | n + 1, g => by
    show (sumFin n (fun i => g i.castSucc) + g (Fin.last n)).1 = _
    show (sumFin n (fun i => g i.castSucc)).1 + (g (Fin.last n)).1 = _
    rw [sumFin_val n (fun i => g i.castSucc)]
    rfl

/-- 階梯形的主元數不超過列數。 -/
theorem echelon_le_length {F : Type} [Field F] {n r : Nat}
    {sys : GaussElim.Sys n F} (h : GaussElim.Echelon n r sys) :
    r ≤ sys.length := by
  induction h with
  | zero sys => exact Nat.zero_le _
  | skip _ _ ih =>
    unfold GaussElim.tailSys at ih
    simp only [List.length_map] at ih
    exact ih
  | pivot _ _ _ ih =>
    unfold GaussElim.tailSys at ih
    simp only [List.length_map] at ih
    simp only [List.length_cons]
    omega

/-- 列運算保持列數。 -/
theorem rowOp_length {F : Type} [Field F] {n : Nat}
    {sys sys' : GaussElim.Sys n F} (h : GaussElim.RowOp sys sys') :
    sys.length = sys'.length := by
  cases h with
  | perm hp => exact hp.length_eq
  | scale pre post r c _ =>
    simp only [List.length_append, List.length_cons]
  | addMul pre p rest coeff =>
    simp only [List.length_append, List.length_cons, List.length_map]

/-- 列運算的傳遞閉包保持列數。 -/
theorem rowEquiv_length {F : Type} [Field F] {n : Nat}
    {sys sys' : GaussElim.Sys n F} (h : GaussElim.RowEquiv sys sys') :
    sys.length = sys'.length := by
  induction h with
  | refl => rfl
  | step hop _ ih => exact (rowOp_length hop).trans ih

/-- **秩不超過方程個數**（`GaussElim.rank_le` 只給不超過未知數個數）。 -/
theorem rank_le_length {F : Type} [Field F] {n : Nat}
    (sys : GaussElim.Sys n F) : GaussElim.rank sys ≤ sys.length := by
  obtain ⟨sys', hequiv, hechelon, -⟩ := GaussElim.rank_spec sys
  have h1 := echelon_le_length hechelon
  have h2 := rowEquiv_length hequiv
  omega

/-- **維度不變性的核心（Steinitz 計數形式）**：
獨立族的元素個數不超過張成族的元素個數。
若獨立族較大，把它逐個用張成族展開，係數矩陣給出方程數少於
未知數的齊次方程組（係數在子域上），由秩–零化度有非零解，
即獨立族的非平凡線性關係，矛盾。 -/
theorem indep_le_of_spans {F : Subfield L} {S : Set L} {n m : Nat}
    {e : Fin n → L} {f : Fin m → L}
    (heS : ∀ i, e i ∈ S) (hindep : LinIndep F e) (hspans : Spans F f S) :
    n ≤ m := by
  cases em (n ≤ m) with
  | inl h => exact h
  | inr hnm =>
    exfalso
    have hmn : m < n := by omega
    -- 把每個 e i 用 f 展開：e i = Σⱼ a i j * f j，a i j ∈ F
    have hex : ∀ i, ∃ c : Fin m → L, (∀ j, c j ∈ F) ∧ combo f c = e i :=
      fun i => hspans (e i) (heS i)
    let a : Fin n → Fin m → L := fun i => Classical.choose (hex i)
    have haF : ∀ i j, a i j ∈ F :=
      fun i => (Classical.choose_spec (hex i)).1
    have ha : ∀ i, combo f (a i) = e i :=
      fun i => (Classical.choose_spec (hex i)).2
    -- 齊次方程組：m 條方程、n 個未知數，係數在 F.Elem 上
    let sys : GaussElim.Sys n F.Elem :=
      (List.finRange m).map (fun j => (fun i => ⟨a i j, haF i j⟩, 0))
    have hsys_len : sys.length = m := by
      simp [sys, List.length_map, List.length_finRange]
    obtain ⟨k, φ, hk, hinj, hadd, -, hhom⟩ := GaussElim.rank_nullity sys
    have hrank : GaussElim.rank sys ≤ m := by
      have h := rank_le_length sys
      omega
    have hk0 : 0 < k := by omega
    -- 取非零自由變數，得到非零齊次解 x
    let t : Fin k → F.Elem := fun i => if i = ⟨0, hk0⟩ then 1 else 0
    have ht : t ≠ GaussElim.vzero := by
      intro h
      have h1 := congrFun h ⟨0, hk0⟩
      simp only [t, ite_eq_left] at h1
      exact zero_ne_one h1.symm
    have hx : φ t ≠ GaussElim.vzero := by
      intro h
      apply ht
      apply hinj
      rw [h, GaussElim.phi_zero hadd]
    have hsol : GaussElim.HomSol sys (φ t) := (hhom (φ t)).mpr ⟨t, rfl⟩
    -- 係數 c i = (φ t i).1 ∈ F，不全為零
    obtain ⟨i₀, hi₀⟩ : ∃ i, (φ t i).1 ≠ 0 := by
      cases em (∃ i, (φ t i).1 ≠ 0) with
      | inl h => exact h
      | inr h =>
        exfalso
        apply hx
        funext i
        apply Subtype.ext
        show (φ t i).1 = (0 : F.Elem).1
        cases em ((φ t i).1 = 0) with
        | inl h0 => exact h0
        | inr h0 => exact absurd ⟨i, h0⟩ h
    -- 但 Σᵢ c i * e i = Σⱼ (Σᵢ a i j * c i) * f j = 0，與獨立矛盾
    have hcombo : combo e (fun i => (φ t i).1) = 0 := by
      have hrow : ∀ j : Fin m, sumFin n (fun i => a i j * (φ t i).1) = 0 := by
        intro j
        have hmem : (fun i => (⟨a i j, haF i j⟩ : F.Elem), (0 : F.Elem)) ∈ sys :=
          List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
        have hdot := hsol _ hmem
        have hval := congrArg Subtype.val hdot
        rw [GaussElim.dot, sumFin_val] at hval
        exact hval
      calc combo e (fun i => (φ t i).1)
          = sumFin n (fun i => (φ t i).1 * combo f (a i)) := by
            apply sumFin_congr
            intro i
            rw [ha i]
        _ = sumFin n (fun i => sumFin m (fun j => (φ t i).1 * (a i j * f j))) := by
            apply sumFin_congr
            intro i
            exact mul_sumFin m _ _
        _ = sumFin m (fun j => sumFin n (fun i => (φ t i).1 * (a i j * f j))) :=
            sumFin_comm n m _
        _ = sumFin m (fun j => (sumFin n (fun i => a i j * (φ t i).1)) * f j) := by
            apply sumFin_congr
            intro j
            rw [sumFin_mul]
            apply sumFin_congr
            intro i
            grind
        _ = 0 := by
            rw [← sumFin_zero m]
            apply sumFin_congr
            intro j
            rw [hrow j, zero_mul]
    exact hi₀ (hindep _ (fun i => (φ t i).2) hcombo i₀)

/-- **基底元素個數唯一**。 -/
theorem basis_card_unique {F : Subfield L} {S : Set L} {n m : Nat}
    (b₁ : Basis F S n) (b₂ : Basis F S m) : n = m :=
  Nat.le_antisymm
    (indep_le_of_spans b₁.mem b₁.indep b₂.spans)
    (indep_le_of_spans b₂.mem b₂.indep b₁.spans)

/-- **次數唯一**：`HasDegree F S n` 與 `HasDegree F S m` ⇒ `n = m`。 -/
theorem degree_unique {F : Subfield L} {S : Set L} {n m : Nat}
    (hn : HasDegree F S n) (hm : HasDegree F S m) : n = m :=
  basis_card_unique (Classical.choice hn) (Classical.choice hm)

/-- **次數** `[S : F]`：有有限基底時取其元素個數（由唯一性良定義），
否則為 0。 -/
noncomputable def degree (F : Subfield L) (S : Set L) : Nat :=
  if h : ∃ n, HasDegree F S n then Classical.choose h else 0

/-- 有 `n` 元基底時 `degree F S = n`。 -/
theorem degree_spec {F : Subfield L} {S : Set L} {n : Nat}
    (hn : HasDegree F S n) : degree F S = n := by
  unfold degree
  rw [dite_eq_left ⟨n, hn⟩]
  exact degree_unique (Classical.choose_spec ⟨n, hn⟩) hn

/-! ## 塔律：乘積基底 -/

/-- 子域元素之和仍在子域中。 -/
theorem sumFin_mem {F : Subfield L} :
    ∀ (n : Nat) (g : Fin n → L), (∀ i, g i ∈ F) → sumFin n g ∈ F
  | 0, _, _ => F.zero_mem
  | n + 1, g, hg => by
    show sumFin n (fun i => g i.castSucc) + g (Fin.last n) ∈ F.carrier
    exact F.add_mem (sumFin_mem n _ (fun i => hg i.castSucc)) (hg (Fin.last n))

/-- **乘積族張成**：`e` 張成 `K`（在 `F` 上）、`f` 張成 `L`（在 `K` 上）
⇒ `{eᵢfⱼ}` 張成 `L`（在 `F` 上）。組合以二重和呈現。 -/
theorem spans_product {F K : Subfield L} {n m : Nat}
    {e : Fin n → L} {f : Fin m → L}
    (he : Spans F e K.carrier) (hf : Spans K f Set.univ) :
    ∀ x : L, ∃ c : Fin n → Fin m → L, (∀ i j, c i j ∈ F) ∧
      sumFin n (fun i => sumFin m (fun j => c i j * (e i * f j))) = x := by
  intro x
  obtain ⟨d, hdK, hd⟩ := hf x trivial
  have hex : ∀ j, ∃ c : Fin n → L, (∀ i, c i ∈ F) ∧ combo e c = d j :=
    fun j => he (d j) (hdK j)
  let c' : Fin m → Fin n → L := fun j => Classical.choose (hex j)
  have hc'F : ∀ j i, c' j i ∈ F :=
    fun j => (Classical.choose_spec (hex j)).1
  have hc' : ∀ j, combo e (c' j) = d j :=
    fun j => (Classical.choose_spec (hex j)).2
  refine ⟨fun i j => c' j i, fun i j => hc'F j i, ?_⟩
  calc sumFin n (fun i => sumFin m (fun j => c' j i * (e i * f j)))
      = sumFin m (fun j => sumFin n (fun i => c' j i * (e i * f j))) :=
        sumFin_comm n m _
    _ = sumFin m (fun j => (sumFin n (fun i => c' j i * e i)) * f j) := by
        apply sumFin_congr
        intro j
        rw [sumFin_mul]
        apply sumFin_congr
        intro i
        grind
    _ = combo f d := by
        apply sumFin_congr
        intro j
        rw [← hc' j]
        rfl
    _ = x := hd

/-- **乘積族獨立**：`e` 在 `F` 上獨立（且 `eᵢ ∈ K`）、`f` 在 `K` 上獨立、
`F ⊆ K` ⇒ `{eᵢfⱼ}` 在 `F` 上獨立。
先按 `j` 分組，`fⱼ` 的係數 `Σᵢ cᵢⱼeᵢ ∈ K`，由 `f` 獨立得其為零，
再由 `e` 獨立得每個 `cᵢⱼ = 0`。 -/
theorem indep_product {F K : Subfield L} (hFK : ∀ a, a ∈ F → a ∈ K)
    {n m : Nat} {e : Fin n → L} {f : Fin m → L}
    (heK : ∀ i, e i ∈ K) (he : LinIndep F e) (hf : LinIndep K f) :
    ∀ c : Fin n → Fin m → L, (∀ i j, c i j ∈ F) →
      sumFin n (fun i => sumFin m (fun j => c i j * (e i * f j))) = 0 →
      ∀ i j, c i j = 0 := by
  intro c hcF hsum i j
  have hgroup : combo f (fun j => sumFin n (fun i => c i j * e i)) = 0 := by
    calc combo f (fun j => sumFin n (fun i => c i j * e i))
        = sumFin m (fun j => sumFin n (fun i => c i j * (e i * f j))) := by
          apply sumFin_congr
          intro j
          rw [sumFin_mul]
          apply sumFin_congr
          intro i
          grind
      _ = sumFin n (fun i => sumFin m (fun j => c i j * (e i * f j))) :=
          (sumFin_comm n m _).symm
      _ = 0 := hsum
  have hcoeff : ∀ j, sumFin n (fun i => c i j * e i) ∈ K := by
    intro j
    apply sumFin_mem
    intro i
    show c i j * e i ∈ K.carrier
    exact K.mul_mem (hFK _ (hcF i j)) (heK i)
  have hj : sumFin n (fun i => c i j * e i) = 0 :=
    hf _ hcoeff hgroup j
  exact he (fun i => c i j) (fun i => hcF i j) hj i

/-! ## 指標重排：`Fin (n * m)` 與二重和 -/

/-- 有限和的切分（以自然數指標呈現，避開 `Fin` 強制轉換）。 -/
theorem sumFin_add_split (g : Nat → L) :
    ∀ (a b : Nat), sumFin (a + b) (fun k => g k.val)
      = sumFin a (fun i => g i.val) + sumFin b (fun j => g (a + j.val))
  | a, 0 => by
    show sumFin a (fun k => g k.val) = sumFin a (fun i => g i.val) + 0
    rw [add_zero]
  | a, b + 1 => by
    have h1 : sumFin (a + (b + 1)) (fun k => g k.val)
        = sumFin (a + b) (fun k => g k.val) + g (a + b) := rfl
    have h2 : sumFin (b + 1) (fun j => g (a + j.val))
        = sumFin b (fun j => g (a + j.val)) + g (a + b) := rfl
    rw [h1, h2, sumFin_add_split g a b]
    grind

/-- **二重和 = `Fin (n * m)` 上的和**（列優先：指標 `i * m + j`）。 -/
theorem sumFin_mul_split (g : Nat → L) :
    ∀ (n m : Nat), sumFin (n * m) (fun k => g k.val)
      = sumFin n (fun i => sumFin m (fun j => g (i.val * m + j.val)))
  | 0, m => by rw [Nat.zero_mul]; rfl
  | n + 1, m => by
    have hmul : (n + 1) * m = n * m + m := Nat.succ_mul n m
    rw [hmul, sumFin_add_split g (n * m) m, sumFin_mul_split g n m]
    rfl

/-- 指標界限：`i * m + j < n * m`（`i < n`、`j < m`）。 -/
theorem mul_add_lt {n m : Nat} (i : Fin n) (j : Fin m) :
    i.val * m + j.val < n * m :=
  calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
    _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
    _ ≤ n * m := Nat.mul_le_mul_right m i.isLt

/-- 指標界限：`(k / m) * m + k % m < n * m`（等於 `k`）。 -/
theorem div_mul_add_mod_lt {n m : Nat} (k : Fin (n * m)) :
    (k.val / m) * m + k.val % m < n * m := by
  rw [Nat.mul_comm (k.val / m) m, Nat.div_add_mod]
  exact k.isLt

/-- 乘積族以 `Fin (n * m)` 指標呈現：`k ↦ e_{k/m} * f_{k%m}`。 -/
def prodVec {n m : Nat} (hm : 0 < m) (e : Fin n → L) (f : Fin m → L) :
    Fin (n * m) → L :=
  fun k => e ⟨k.val / m, (Nat.div_lt_iff_lt_mul hm).mpr k.isLt⟩
    * f ⟨k.val % m, Nat.mod_lt k.val hm⟩

/-- `(i * m + j) / m = i`（`j < m`）。 -/
theorem mul_add_div_eq {i j m : Nat} (hj : j < m) (hm : 0 < m) :
    (i * m + j) / m = i := by
  rw [Nat.mul_comm i m, Nat.add_comm (m * i) j, Nat.add_mul_div_left j i hm,
    Nat.div_eq_of_lt hj, Nat.zero_add]

/-- `(i * m + j) % m = j`（`j < m`）。 -/
theorem mul_add_mod_eq {i j m : Nat} (hj : j < m) :
    (i * m + j) % m = j := by
  rw [Nat.mul_comm i m, Nat.add_comm (m * i) j, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hj]

/-- 乘積族的組合 = 二重和（係數同樣以 `k ↦ (k/m, k%m)` 重排）。 -/
theorem combo_prodVec {n m : Nat} (hm : 0 < m) (e : Fin n → L) (f : Fin m → L)
    (c : Fin n → Fin m → L) :
    combo (prodVec hm e f)
        (fun k => c ⟨k.val / m, (Nat.div_lt_iff_lt_mul hm).mpr k.isLt⟩
          ⟨k.val % m, Nat.mod_lt k.val hm⟩)
      = sumFin n (fun i => sumFin m (fun j => c i j * (e i * f j))) := by
  let g : Nat → L := fun t =>
    if h : t < n * m then
      c ⟨t / m, (Nat.div_lt_iff_lt_mul hm).mpr h⟩ ⟨t % m, Nat.mod_lt t hm⟩
        * (e ⟨t / m, (Nat.div_lt_iff_lt_mul hm).mpr h⟩
          * f ⟨t % m, Nat.mod_lt t hm⟩)
    else 0
  have hL : combo (prodVec hm e f)
        (fun k => c ⟨k.val / m, (Nat.div_lt_iff_lt_mul hm).mpr k.isLt⟩
          ⟨k.val % m, Nat.mod_lt k.val hm⟩)
      = sumFin (n * m) (fun k => g k.val) := by
    apply sumFin_congr
    intro k
    show _ = g k.val
    unfold g
    rw [dite_eq_left k.isLt]
    rfl
  rw [hL, sumFin_mul_split g n m]
  apply sumFin_congr
  intro i
  apply sumFin_congr
  intro j
  have hlt : i.val * m + j.val < n * m := mul_add_lt i j
  show g (i.val * m + j.val) = c i j * (e i * f j)
  unfold g
  rw [dite_eq_left hlt]
  simp only [mul_add_div_eq j.isLt hm, mul_add_mod_eq j.isLt]

/-- **乘積基底**：`e` 是 `K/F` 的基底、`f` 是 `L/K` 的基底
⇒ `prodVec e f` 是 `L/F` 的基底（`n * m` 個元素）。 -/
def basis_product {F K : Subfield L} (hFK : ∀ a, a ∈ F → a ∈ K)
    {n m : Nat} (b₁ : Basis F K.carrier n) (b₂ : Basis K Set.univ m) :
    Basis F Set.univ (n * m) where
  vec := prodVec (spans_univ_pos b₂.spans) b₁.vec b₂.vec
  mem _ := trivial
  indep c hcF hc k := by
    have hm : 0 < m := spans_univ_pos b₂.spans
    -- 把係數重排為 c' i j = c (i * m + j)，套用 indep_product
    have hsum : sumFin n (fun i => sumFin m (fun j =>
        c ⟨i.val * m + j.val, mul_add_lt i j⟩
        * (b₁.vec i * b₂.vec j))) = 0 := by
      have h := combo_prodVec hm b₁.vec b₂.vec
        (fun i j => c ⟨i.val * m + j.val, mul_add_lt i j⟩)
      rw [← h]
      have hcoeff : (fun k => c ⟨(k.val / m) * m + k.val % m,
          div_mul_add_mod_lt k⟩) = c := by
        funext k
        congr 1
        apply Fin.ext
        show (k.val / m) * m + k.val % m = k.val
        rw [Nat.mul_comm]
        exact Nat.div_add_mod k.val m
      exact (congrArg (combo (prodVec hm b₁.vec b₂.vec)) hcoeff).trans hc
    have hzero := indep_product hFK b₁.mem b₁.indep b₂.indep
      (fun i j => c ⟨i.val * m + j.val, mul_add_lt i j⟩)
      (fun i j => hcF _) hsum
      ⟨k.val / m, (Nat.div_lt_iff_lt_mul hm).mpr k.isLt⟩
      ⟨k.val % m, Nat.mod_lt k.val hm⟩
    have hk : (⟨(k.val / m) * m + k.val % m,
        div_mul_add_mod_lt k⟩ : Fin (n * m)) = k :=
      Fin.ext (by
        show (k.val / m) * m + k.val % m = k.val
        rw [Nat.mul_comm]
        exact Nat.div_add_mod k.val m)
    rw [← hk]
    exact hzero
  spans x _ := by
    have hm : 0 < m := spans_univ_pos b₂.spans
    obtain ⟨c, hcF, hc⟩ := spans_product b₁.spans b₂.spans x
    refine ⟨fun k => c ⟨k.val / m, (Nat.div_lt_iff_lt_mul hm).mpr k.isLt⟩
      ⟨k.val % m, Nat.mod_lt k.val hm⟩, fun k => hcF _ _, ?_⟩
    rw [combo_prodVec hm]
    exact hc

/-- **塔律**：`F ⊆ K`，`[K : F] = n`、`[L : K] = m` ⇒ `[L : F] = n * m`。 -/
theorem tower_law {F K : Subfield L} (hFK : ∀ a, a ∈ F → a ∈ K)
    {n m : Nat} (hn : HasDegree F K.carrier n)
    (hm : HasDegree K Set.univ m) : HasDegree F Set.univ (n * m) :=
  ⟨basis_product hFK (Classical.choice hn) (Classical.choice hm)⟩

/-- **塔律（次數形式）**：`[L : F] = [K : F] * [L : K]`。 -/
theorem degree_tower {F K : Subfield L} (hFK : ∀ a, a ∈ F → a ∈ K)
    {n m : Nat} (hn : HasDegree F K.carrier n)
    (hm : HasDegree K Set.univ m) :
    degree F Set.univ = degree F K.carrier * degree K Set.univ := by
  rw [degree_spec (tower_law hFK hn hm), degree_spec hn, degree_spec hm]

end FieldExt

end Minilib
