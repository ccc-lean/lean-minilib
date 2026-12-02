/-
# Examples

本檔案示範如何使用 minilib 的六個模組，同時作為迴歸測試：
**編譯通過即代表所有範例（定理）皆成立**。

執行測試：
```sh
lake build Examples
```
-/

import Minilib

set_option autoImplicit false

/-! ## 1. 邏輯（`Minilib.Logic`） -/

namespace Examples.Logic

open Minilib

/-- 排中律用於具體命題。 -/
example (P : Prop) : P ∨ ¬ P := em P

/-- 雙重否定消去。 -/
example : ¬ ¬ (2 + 2 = 4) → (2 + 2 = 4) := dne

/-- 德摩根律（合取版）。 -/
example : ¬ (1 = 2 ∧ 1 = 3) → ¬ (1 = 2) ∨ ¬ (1 = 3) := demorgan_and.mp

/-- 逆否命題。 -/
example (h : (1 : Nat) = 2 → (3 : Nat) = 4) : ¬ (3 = 4) → ¬ (1 = 2) :=
  contraposition h

/-- `¬∀ ↔ ∃¬`。 -/
example : ¬ (∀ n : Nat, n + 1 = n) ↔ ∃ n : Nat, ¬ (n + 1 = n) := not_forall

/-- Peano 歸納。 -/
example : ∀ n : Nat, n = n := peano_induction rfl (fun _ _ => rfl)

end Examples.Logic

/-! ## 2. 集合（`Minilib.Set`） -/

namespace Examples.Set

open Minilib Set

/-- 偶數集。 -/
def evens : Set Nat := fun n => n % 2 = 0

/-- 奇數集。 -/
def odds : Set Nat := fun n => n % 2 = 1

/-- 屬於集合＝謂詞成立，可直接 `rfl` 計算。 -/
example : 4 ∈ evens := rfl

/-- 不屬於：先脫去 `Membership` 包裝，交給 `omega` 處理餘式。 -/
example : 5 ∉ evens := fun h => by
  have h' : (5 : Nat) % 2 = 0 := h
  omega

/-- 聯集：屬於其一即可。 -/
example : 4 ∈ evens ∪ odds := Or.inl rfl

/-- 交集：兩個條件都要成立。 -/
example : 4 ∈ evens ∩ univ := ⟨rfl, trivial⟩

/-- 補集：`5 ∈ evensᶜ` 表示 `5 ∉ evens`。 -/
example : 5 ∈ compl evens := fun h => by
  have h' : (5 : Nat) % 2 = 0 := h
  omega

/-- 原像：`3` 映到 `5`，屬於 `{5}` 的原像。 -/
example : (3 : Nat) ∈ preimage (fun n => n + 2) (singleton 5) := rfl

/-- 映像對子集單調。 -/
example (s t : Set Nat) (h : s ⊆ t) :
    image (fun n : Nat => n + 1) s ⊆ image (fun n : Nat => n + 1) t := image_mono h

/-- 映像：把 `{1}` 平移一格得到 `{2}`。 -/
example : 2 ∈ image (fun n : Nat => n + 1) (singleton 1) := ⟨1, rfl, rfl⟩

/-- 映像的否定：`3` 不在 `{1}` 的平移像中。 -/
example : 3 ∉ image (fun n : Nat => n + 1) (singleton 1) := by
  intro h
  cases h with
  | intro a ha =>
    cases ha with
    | intro ha hab =>
      have h1 : a = 1 := ha
      have h2 : a + 1 = 3 := hab
      omega

/-- 用外延性證明集合等式：`{1} + 1 的映像 = {2}`。 -/
example : image (fun n : Nat => n + 1) (singleton 1) = singleton 2 := by
  refine ext fun b => ?_
  show b ∈ image (fun n : Nat => n + 1) (singleton 1) ↔ b = 2
  constructor
  · intro h
    cases h with
    | intro a ha =>
      cases ha with
      | intro ha hab =>
        have h1 : a = 1 := ha
        calc b = (fun n : Nat => n + 1) a := hab.symm
          _ = (fun n : Nat => n + 1) 1 := by rw [h1]
          _ = 2 := rfl
  · intro h
    exact ⟨1, rfl, by rw [h]⟩

/-- 合成保持雙射；雙射 ⇔ 有雙邊反函數。 -/
example (f : Nat → Nat) (g : Nat → Nat) (hf : Fn.Bijective f) (hg : Fn.Bijective g) :
    Fn.Bijective (fun x => g (f x)) := Fn.bijective_comp hg hf

/-- **Cantor 定理**：`ℕ` 到 `Set ℕ` 沒有滿射。 -/
example (f : Nat → Set Nat) : ¬ Function.Surjective f := Fn.cantor f

/-- **Schröder–Bernstein**：兩個方向都有單射 ⇒ 有雙射。 -/
example (f : Nat → Bool) (g : Bool → Nat) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ h : Nat → Bool, Fn.Bijective h := SetTheory.schroeder_bernstein hf hg

/-- **Knaster–Tarski**：單調映射 `Set α → Set α` 的最小不動點。 -/
example (F : Set Nat → Set Nat) (hF : SetTheory.Monotone F) :
    F (SetTheory.lfp F) = SetTheory.lfp F := SetTheory.lfp_fixed hF

end Examples.Set

/-! ## 3. 代數（`Minilib.Algebra`）

core 已內建 `Mul Nat`/`Mul Int` 實例，為避免衝突，示範時用自訂的小型型別。
-/

namespace Examples.Algebra

open Minilib

/-! ### 3.1 二元素群：`{e, a}`，其中 `a * a = e` -/

/-- 兩個元素的型別。 -/
inductive Two where
  | e | a

instance : Mul Two := ⟨fun x y =>
  match x, y with
  | .e, y => y
  | .a, .e => .a
  | .a, .a => .e⟩

/-- 以乘法表接上么半群類別（證明全是窮舉＋計算）。 -/
instance : Monoid Two where
  one := .e
  mul_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  one_mul := by intro x; cases x <;> rfl
  mul_one := by intro x; cases x <;> rfl

/-- 加上反元素即成群（每個元素自己就是自己的反元素）。 -/
instance : Group Two where
  inv x := x
  mul_left_inv := by intro x; cases x <;> rfl

open Two in
/-- 庫存定理直接可用：`a * a⁻¹ = e`。 -/
example : a * Group.inv a = e := Group.mul_right_inv a

open Two in
/-- 庫存定理直接可用：左消去律。 -/
example (x y : Two) (h : e * x = e * y) : x = y := Group.mul_left_cancel e x y h

/-! ### 3.1.5 群同態 -/

/-- **同態是單射 ⇔ 核只有單位元**；核是子群。 -/
example {G H : Type} [Group G] [Group H] (f : G → H) (hf : GroupHom.IsHom f) :
    Function.Injective f ↔ ∀ a, f a = Monoid.one → a = Monoid.one := GroupHom.injective_iff_ker hf
example {G H : Type} [Group G] [Group H] (f : G → H) (hf : GroupHom.IsHom f) :
    GroupHom.IsSubgroup (GroupHom.ker f) := GroupHom.ker_isSubgroup hf

/-! ### 3.2 包裝的整數：環實例的撰寫示範 -/

/-- 包裝一層整數（避免與 core 的 `Int` 實例衝突）。 -/
structure MulInt where
  val : Int

namespace MulInt

instance : Zero MulInt := ⟨⟨0⟩⟩

instance : One MulInt := ⟨⟨1⟩⟩

instance : Add MulInt := ⟨fun a b => ⟨a.val + b.val⟩⟩

instance : Mul MulInt := ⟨fun a b => ⟨a.val * b.val⟩⟩

instance : Neg MulInt := ⟨fun a => ⟨-a.val⟩⟩

/-- 把環公理逐條化約到 `Int` 的既有事實。 -/
instance : Ring MulInt where
  add_assoc a b c := congrArg MulInt.mk (Int.add_assoc a.val b.val c.val)
  add_comm a b := congrArg MulInt.mk (Int.add_comm a.val b.val)
  add_zero a := congrArg MulInt.mk (Int.add_zero a.val)
  add_left_neg a := congrArg MulInt.mk (Int.add_left_neg a.val)
  mul_assoc a b c := congrArg MulInt.mk (Int.mul_assoc a.val b.val c.val)
  one_mul a := congrArg MulInt.mk (Int.one_mul a.val)
  mul_one a := congrArg MulInt.mk (Int.mul_one a.val)
  left_distrib a b c := congrArg MulInt.mk (Int.mul_add a.val b.val c.val)
  right_distrib a b c := congrArg MulInt.mk (Int.add_mul a.val b.val c.val)
  zero_ne_one := fun h => absurd (MulInt.mk.inj h) (by decide)

open Ring in
/-- 環定理直接可用：加法消去律。 -/
example (a x y : MulInt) (h : a + x = a + y) : x = y := add_left_cancel a x y h

open Ring in
/-- 環定理直接可用：`0 * a = 0`。 -/
example (a : MulInt) : 0 * a = 0 := zero_mul a

open Ring in
/-- 環定理直接可用：`a - a = 0`，並且可用字面值 `0`。 -/
example (a : MulInt) : a - a = 0 := sub_self a

open Ring in
/-- 封閉計算也可行。 -/
example : (MulInt.mk 2 - MulInt.mk 5) + MulInt.mk 5 = MulInt.mk 2 := rfl

end MulInt

/-- `ring_ac`：交換環恆等式的迷你正規化。 -/
example {R : Type} [CommRing R] (a b c : R) : (a + b) * c = c * b + a * c := by ring_ac

/-- `ring_ac_cancel`：左邊展開出 `a*b` 與 `-(a*b)`，指名消去。 -/
example {R : Type} [CommRing R] (a b : R) : (a + b) * (a - b) = a * a - b * b := by
  ring_ac_cancel (a * b)

/-- **二項式定理**（任意交換環）。 -/
example {R : Type} [CommRing R] (a b : R) (n : Nat) :
    npow (a + b) n = Binomial.sumRange (Binomial.term a b n) (n + 1) := Binomial.binomial a b n

/-- **等比數列求和**：`(1 − r)·Σ_{k<n} rᵏ = 1 − rⁿ`。 -/
example {R : Type} [CommRing R] (r : R) (n : Nat) :
    (1 - r) * Binomial.sumRange (fun k => npow r k) n = 1 - npow r n := Binomial.geom_sum r n

/-- **Vieta 公式**與二次式的因式分解（任意域）。 -/
example {F : Type} [Field F] (t a b c d x : F) (ht : t = 1 + 1) (h2 : t ≠ 0) (ha : a ≠ 0)
    (hd : b * b - t * t * a * c = d * d) :
    a * x * x + b * x + c = a * ((x - (-b + d) / (t * a)) * (x - (-b - d) / (t * a))) :=
  Field.quadratic_factor ht h2 ha hd x

/-- Pascal 三角形：`C(4, 2) = 6`。 -/
example : Binomial.choose 4 2 = 6 := rfl

/-- **矩陣乘法結合律**與 `(AB)ᵀ = BᵀAᵀ`（任意 `n`、任意交換環）。 -/
example {R : Type} [CommRing R] (n : Nat) (A B C : Matrix.Mat n R) :
    A * B * C = A * (B * C) := Matrix.mul_assoc A B C
example {R : Type} [CommRing R] (n : Nat) (A B : Matrix.Mat n R) :
    Matrix.transpose (A * B) = Matrix.transpose B * Matrix.transpose A := Matrix.transpose_mul A B

/-- **2×2 Cayley–Hamilton**：`A² + det(A)·I = tr(A)·A`。 -/
example {R : Type} [CommRing R] (A : Matrix.Mat 2 R) :
    A * A + Matrix.smul (Matrix.det2 A) Matrix.one = Matrix.smul (Matrix.trace A) A :=
  Matrix.cayley_hamilton2 A

/-- **`tr(AB) = tr(BA)`**。 -/
example {R : Type} [CommRing R] (n : Nat) (A B : Matrix.Mat n R) :
    Matrix.trace (A * B) = Matrix.trace (B * A) := Matrix.trace_mul_comm A B

/-- 2×2：**`det(AB) = det A · det B`**、伴隨矩陣公式。 -/
example {R : Type} [CommRing R] (A B : Matrix.Mat 2 R) :
    Matrix.det2 (A * B) = Matrix.det2 A * Matrix.det2 B := Matrix.det2_mul A B
example {R : Type} [CommRing R] (A : Matrix.Mat 2 R) :
    A * Matrix.adj2 A = Matrix.smul (Matrix.det2 A) Matrix.one := Matrix.mul_adj2 A

end Examples.Algebra

/-! ## 4. 微積分（`Minilib.Calculus`） -/

namespace Examples.Calculus

open Minilib LinearOrderedField Real

/-- 平方非負。 -/
example (a : Real) : 0 ≤ a * a := sq_nonneg a

/-- `0 < 1`。 -/
example : (0 : Real) < 1 := zero_lt_one

/-- 自然數嵌入保持正性：`0 < 2`（`natCast` 讓小字面值可用）。 -/
example : (0 : Real) < 2 := natCast_pos 2 (by decide)

/-- 嵌入保持 ≤ 與單射。 -/
example (m n : Nat) (h : m ≤ n) : natCast m ≤ natCast n := natCast_le_natCast h

example (m n : Nat) (h : natCast m = natCast n) : m = n := natCast_inj h

/-- 完備性公理的用法：單元集 `{1}` 的最小上界存在，且恰好是 `1`
（`Real` 目前僅支援 `0`、`1` 字面值）。 -/
example : ∃ L : Real,
    (∀ x ∈ Set.singleton 1, x ≤ L) ∧ L ≤ 1 ∧ 1 ≤ L := by
  have ⟨L, hmem, hbdd⟩ :=
    completeness (Set.singleton (1 : Real))
      (⟨(1 : Real), rfl⟩ : ∃ x : Real, x ∈ Set.singleton 1)
      (⟨(1 : Real), fun x hx => by rw [hx]; exact le_refl 1⟩ :
        ∃ b : Real, ∀ x ∈ Set.singleton 1, x ≤ b)
  exact ⟨L, hmem, hbdd 1 fun x hx => by rw [hx]; exact le_refl 1, hmem 1 rfl⟩

/-- √2 的存在性（完備性第二次兌現）。 -/
example : ∃ L : Real, Ring.sq L = 2 := sqrt2_exists

/-- 三角不等式 `|a+b| ≤ |a|+|b|`。 -/
example (a b : Real) : abs (a + b) ≤ abs a + abs b := abs_triangle a b

/-- `|x| ≤ y ↔ -y ≤ x ∧ x ≤ y`（ε-δ 樞紐）。 -/
example (x y : Real) : abs x ≤ y ↔ -y ≤ x ∧ x ≤ y := abs_le

/-- `min` 的界與 `lt_min`。 -/
example (a b : Real) : min a b ≤ a ∧ min a b ≤ b := ⟨min_le_left a b, min_le_right a b⟩

example (a b c : Real) (hb : a < b) (hc : a < c) : a < min b c := lt_min hb hc

/-- ε/2 彈藥：`half ε + half ε = ε` 且 `half ε < ε`。 -/
example (ε : Real) : half ε + half ε = ε := half_add ε

example (ε : Real) (h : 0 < ε) : half ε < ε := half_lt_self h

/-- ε-δ 極限：常函數。 -/
example (c a : Real) : TendsTo (fun _ => c) a c := lim_const c a

/-- ε-δ 極限對加法封閉。 -/
example (f g : Real → Real) (a L M : Real)
    (hf : TendsTo f a L) (hg : TendsTo g a M) :
    TendsTo (fun x => f x + g x) a (L + M) := lim_add hf hg

/-- 極限唯一。 -/
example (f : Real → Real) (a L M : Real)
    (hL : TendsTo f a L) (hM : TendsTo f a M) : L = M := lim_unique hL hM

/-- 極限對乘法封閉。 -/
example (f g : Real → Real) (a L M : Real)
    (hf : TendsTo f a L) (hg : TendsTo g a M) :
    TendsTo (fun x => f x * g x) a (L * M) := lim_mul hf hg

/-- 常函數的導數為零。 -/
example (c a : Real) : HasDerivAt (fun _ => c) a 0 := deriv_const c a

/-- 恆等函數的導數為一。 -/
example (a : Real) : HasDerivAt (fun x => x) a 1 := deriv_id a

/-- 導數對加法封閉。 -/
example (f g : Real → Real) (a f' g' : Real)
    (hf : HasDerivAt f a f') (hg : HasDerivAt g a g') :
    HasDerivAt (fun x => f x + g x) a (f' + g') := deriv_add hf hg

/-- 可微 ⇒ 連續。 -/
example (f : Real → Real) (a f' : Real) (hf : HasDerivAt f a f') :
    TendsTo f a (f a) := deriv_continuous hf

/-- 導數乘法法則。 -/
example (f g : Real → Real) (a f' g' : Real)
    (hf : HasDerivAt f a f') (hg : HasDerivAt g a g') :
    HasDerivAt (fun x => f x * g x) a (f' * g a + f a * g') :=
  deriv_mul hf hg

/-- 導數對減法封閉。 -/
example (f g : Real → Real) (a f' g' : Real)
    (hf : HasDerivAt f a f') (hg : HasDerivAt g a g') :
    HasDerivAt (fun x => f x - g x) a (f' - g') := deriv_sub hf hg

/-- 導數常數倍法則。 -/
example (c : Real) (f : Real → Real) (a f' : Real)
    (hf : HasDerivAt f a f') :
    HasDerivAt (fun x => c * f x) a (c * f') := deriv_const_mul c hf

/-- 鏈式法則。 -/
example (f g : Real → Real) (a f' g' : Real)
    (hf : HasDerivAt f a f') (hg : HasDerivAt g (f a) g') :
    HasDerivAt (fun x => g (f x)) a (g' * f') := deriv_comp hf hg

/-- 連續對乘法封閉。 -/
example (f g : Real → Real) (a : Real)
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x => f x * g x) a := continuousAt_mul hf hg

/-- 連續的合成。 -/
example (f g : Real → Real) (a : Real)
    (hf : ContinuousAt f a) (hg : ContinuousAt g (f a)) :
    ContinuousAt (fun x => g (f x)) a := continuousAt_comp hf hg

/-- 可微 ⇒ 連續。 -/
example (f : Real → Real) (a f' : Real) (hf : HasDerivAt f a f') :
    ContinuousAt f a := continuousAt_of_deriv hf

/-- 連續函數在閉區間上有上界。 -/
example (f : Real → Real) (a b : Real) (hab : a ≤ b) (hcont : ContinuousOn f a b) :
    ∃ B, ∀ x, a ≤ x → x ≤ b → f x ≤ B :=
  RealAnalysis.continuousOn_bddAbove hab hcont

/-- 極值定理：連續函數在閉區間上取得最大值。 -/
example (f : Real → Real) (a b : Real) (hab : a ≤ b) (hcont : ContinuousOn f a b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → f y ≤ f x :=
  RealAnalysis.EVT hab hcont

/-- 極值定理：連續函數在閉區間上取得最小值。 -/
example (f : Real → Real) (a b : Real) (hab : a ≤ b) (hcont : ContinuousOn f a b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → f x ≤ f y :=
  RealAnalysis.EVT_min hab hcont

/-- 中間值定理。 -/
example (f : Real → Real) (a b c : Real)
    (hab : a ≤ b) (hcont : ContinuousOn f a b)
    (hfa : f a ≤ c) (hfc : c ≤ f b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ f x = c := RealAnalysis.IVT hab hcont hfa hfc

/-- Rolle 定理。 -/
example (g g' : Real → Real) (a b : Real) (hab : a < b)
    (hcont : ContinuousOn g a b)
    (hdiff : ∀ x, a < x → x < b → HasDerivAt g x (g' x))
    (hend : g a = g b) :
    ∃ c, a < c ∧ c < b ∧ g' c = 0 :=
  RealAnalysis.rolle hab hcont hdiff hend

/-- 均值定理（MVT）。 -/
example (f f' : Real → Real) (a b : Real) (hab : a < b)
    (hcont : ContinuousOn f a b)
    (hdiff : ∀ x, a < x → x < b → HasDerivAt f x (f' x)) :
    ∃ c, a < c ∧ c < b ∧ f' c = (f b - f a) / (b - a) :=
  RealAnalysis.MVT hab hcont hdiff

/-- **Darboux 定理**：導函數具有中間值性質。 -/
example (f f' : Minilib.Real → Minilib.Real) (a b c : Minilib.Real) (hab : a < b)
    (hf : ∀ x, a ≤ x → x ≤ b → HasDerivAt f x (f' x)) (hca : f' a < c) (hcb : c < f' b) :
    ∃ x, a < x ∧ x < b ∧ f' x = c := RealAnalysis.darboux hab hf hca hcb

/-- **一維不動點定理**：連續的 `f : [a, b] → [a, b]` 有不動點。 -/
example (f : Minilib.Real → Minilib.Real) (a b : Minilib.Real) (hab : a ≤ b) (hcont : ContinuousOn f a b)
    (hmap : ∀ x, a ≤ x → x ≤ b → a ≤ f x ∧ f x ≤ b) : ∃ c, a ≤ c ∧ c ≤ b ∧ f c = c :=
  RealAnalysis.fixed_point hab hcont hmap

/-- **Heine–Cantor**：閉區間上連續 ⇒ 均勻連續。 -/
example (f : Minilib.Real → Minilib.Real) (a b : Minilib.Real) (hab : a ≤ b)
    (hcont : ContinuousOn f a b) : RealAnalysis.UniformContinuousOn f a b :=
  RealAnalysis.heine_cantor hab hcont

/-- **導數非負 ⇒ 遞增**；**導數為零 ⇒ 常數**。 -/
example (f f' : Minilib.Real → Minilib.Real) (a b : Minilib.Real) (hcont : ContinuousOn f a b)
    (hdiff : ∀ t, a < t → t < b → HasDerivAt f t (f' t)) (hpos : ∀ t, a < t → t < b → 0 ≤ f' t) :
    ∀ x y, a ≤ x → x ≤ y → y ≤ b → f x ≤ f y :=
  RealAnalysis.monotone_of_deriv_nonneg hcont hdiff hpos

/-- **`(xⁿ)' = n·xⁿ⁻¹`**。 -/
example (n : Nat) (a : Minilib.Real) :
    HasDerivAt (fun x => npow x n) a (natCast n * npow a (n - 1)) := RealAnalysis.deriv_npow n a

/-- **Bernoulli 不等式**；**反向三角不等式**。 -/
example (x : Minilib.Real) (hx : -1 ≤ x) (n : Nat) : 1 + natCast n * x ≤ npow (1 + x) n :=
  Real.bernoulli hx n
example (a b : Minilib.Real) : abs (abs a - abs b) ≤ abs (a - b) := abs_abs_sub_le a b

/-- **L'Hôpital 法則（0/0 型）**。 -/
example (f g f' g' : Minilib.Real → Minilib.Real) (a L δ0 : Minilib.Real) (hδ0 : 0 < δ0)
    (hf : ∀ t, LinearOrderedField.abs (t - a) < δ0 → HasDerivAt f t (f' t))
    (hg : ∀ t, LinearOrderedField.abs (t - a) < δ0 → HasDerivAt g t (g' t))
    (hg' : ∀ t, t ≠ a → LinearOrderedField.abs (t - a) < δ0 → g' t ≠ 0)
    (hfa : f a = 0) (hga : g a = 0) (hlim : TendsTo (fun x => f' x / g' x) a L) :
    TendsTo (fun x => f x / g x) a L :=
  RealAnalysis.lhopital hδ0 hf hg hg' hfa hga hlim

/-- **商的求導法則**：`(f/g)' = (f'g − fg')/g²`。 -/
example (f g : Minilib.Real → Minilib.Real) (a f' g' : Minilib.Real) (hf : HasDerivAt f a f')
    (hg : HasDerivAt g a g') (ha : g a ≠ 0) :
    HasDerivAt (fun x => f x / g x) a ((f' * g a - f a * g') * (Field.inv (g a) * Field.inv (g a))) :=
  deriv_div hf hg ha

/-- **反函數的導數**：`g'(f a) = 1/f'(a)`。 -/
example (f g : Minilib.Real → Minilib.Real) (a f' : Minilib.Real) (hf : HasDerivAt f a f') (hf' : f' ≠ 0)
    (hfg : ∀ y, f (g y) = y) (hga : g (f a) = a) (hgc : ContinuousAt g (f a)) :
    HasDerivAt g (f a) (Field.inv f') := deriv_inverse hf hf' hfg hga hgc

/-- **二階 Taylor 定理**：`2(f(x) − f(a) − f'(a)(x − a)) = f''(ξ)(x − a)²`。 -/
example (f f' f'' : Minilib.Real → Minilib.Real) (a x : Minilib.Real) (hax : a < x)
    (hf : ∀ t, a ≤ t → t ≤ x → HasDerivAt f t (f' t))
    (hf2 : ∀ t, a ≤ t → t ≤ x → HasDerivAt f' t (f'' t)) :
    ∃ ξ, a < ξ ∧ ξ < x ∧ 2 * (f x - f a - f' a * (x - a)) = f'' ξ * ((x - a) * (x - a)) :=
  RealAnalysis.taylor2 hax hf hf2

/-- **二階導數非負 ⇒ 凸**；Jensen 中點形式。 -/
example (f f' f'' : Minilib.Real → Minilib.Real) (a b : Minilib.Real) (hcont : ContinuousOn f a b)
    (hdiff : ∀ t, a < t → t < b → HasDerivAt f t (f' t))
    (hdiff2 : ∀ t, a < t → t < b → HasDerivAt f' t (f'' t))
    (hpos : ∀ t, a < t → t < b → 0 ≤ f'' t) : RealAnalysis.ConvexOn f a b :=
  RealAnalysis.convex_of_deriv2_nonneg hcont hdiff hdiff2 hpos

/-- **夾擠定理**。 -/
example (f g h : Minilib.Real → Minilib.Real) (a L : Minilib.Real)
    (hfg : ∀ x, x ≠ a → f x ≤ g x) (hgh : ∀ x, x ≠ a → g x ≤ h x)
    (hf : TendsTo f a L) (hh : TendsTo h a L) : TendsTo g a L := tendsTo_squeeze hfg hgh hf hh

end Examples.Calculus

/-! ## 5. 幾何（`Minilib.Geometry`） -/

namespace Examples.Geometry

open Minilib Point Ring Field

/-- 距離平方的對稱性。 -/
example : distSq (0, 0) (1, 1) = distSq (1, 1) (0, 0) := distSq_comm _ _

/-- 距離平方的自反性。 -/
example (p : Point) : distSq p p = 0 := distSq_self p

/-- 退化情形的共線。 -/
example (p q : Point) : collinear p p q := collinear_self p q

/-- 共線的另兩個退化情形。 -/
example (p q : Point) : collinear p q p := collinear_left p q

example (p q : Point) : collinear p q q := collinear_right p q

/-- 距離平方為零等價於兩點相同。 -/
example (p : Point) : distSq p p = 0 ↔ p = p := distSq_eq_zero_iff p p

/-- 距離平方即差向量與自己的內積。 -/
example (p q : Point) : distSq p q = dot (subP p q) (subP p q) :=
  distSq_eq_dot_self p q

/-- 距離平方非負。 -/
example (p q : Point) : 0 ≤ distSq p q := distSq_nonneg p q

/-- 內積交換。 -/
example (u v : Point) : dot u v = dot v u := dot_comm u v

/-- 畢氏定理。 -/
example (p q r : Point) (h : dot (subP p q) (subP r q) = 0) :
    distSq p r = distSq p q + distSq q r := pythagoras p q r h

/-- 平行四邊形定律。 -/
example (u w : Point) :
    dot (u + w) (u + w) + dot (u + pneg w) (u + pneg w)
      = (dot u u + dot u u) + (dot w w + dot w w) :=
  parallelogram u w

/-- 縮放不破壞共線性。 -/
example (c : Real) (p q r : Point) (h : collinear p q r) :
    collinear (scale c p) (scale c q) (scale c r) := collinear_scale c p q r h

/-- 中點的差向量是半個差向量。 -/
example (p q : Point) : subP p (midpoint p q) = scale (inv 2) (subP p q) :=
  subP_midpoint_left p q

/-- 逆畢氏定理。 -/
example (p q r : Point) (h : distSq p r = distSq p q + distSq q r) :
    dot (subP p q) (subP r q) = 0 := pythagoras_converse p q r h

/-- 庫存定理：零向量在左邊的外積為零。 -/
example (u : Point) : cross zero u = 0 := cross_zero_left u

/-- 用本庫自己證一個新定理：零向量在右邊的外積也是零。 -/
example (u : Point) : cross u zero = 0 := by
  simp only [cross, zero]
  rw [mul_zero, mul_zero, sub_self]

/-- **Thales 定理**：直徑所對的圓周角是直角。 -/
example (A B C : Point) (h : distSq C (midpoint A B) = distSq A (midpoint A B)) :
    dot (subP A C) (subP B C) = 0 := thales A B C h

/-- **中線長公式（Apollonius）**：`|PA|² + |PB|² = 2|PM|² + 2|AM|²`。 -/
example (P A B : Point) :
    distSq P A + distSq P B = 2 * distSq P (midpoint A B) + 2 * distSq A (midpoint A B) :=
  apollonius P A B

/-- **餘弦定理（向量形式）**。 -/
example (p q r : Point) :
    distSq p r = distSq p q + distSq r q - 2 * dot (subP p q) (subP r q) := law_of_cosines p q r

end Examples.Geometry

/-! ## 6. 機率（`Minilib.ProbStat`） -/

namespace Examples.ProbStat

open Minilib ProbSpace Set Ring Stats Real

/-- 公理：空事件機率為零。 -/
example (Ω : Type) [ProbSpace Ω] : P (∅ : Set Ω) = 0 := p_empty

/-- 公理：全集機率為一。 -/
example (Ω : Type) [ProbSpace Ω] : P (univ : Set Ω) = 1 := p_full

/-- 公理：機率非負。 -/
example (Ω : Type) [ProbSpace Ω] (s : Set Ω) : 0 ≤ P s := p_nonneg s

/-- 庫存定理：補集公式。 -/
example (Ω : Type) [ProbSpace Ω] (s : Set Ω) : P (compl s) = 1 - P s := p_compl s

/-- 結合環層引理推論：`P s + P sᶜ = 1`。 -/
example (Ω : Type) [ProbSpace Ω] (s : Set Ω) : P s + P (compl s) = 1 := by
  rw [p_compl, add_comm, sub_eq_add_neg, add_assoc, add_left_neg, add_zero]

/-- 具體模型：非空列表上的均勻分佈滿足全部五條公理。 -/
noncomputable example (xs : List Nat) (h : xs ≠ []) : ProbSpace Nat :=
  uniformProbSpace xs h

/-- 在模型上使用庫存定理：均勻分佈也滿足 `P s + P sᶜ = 1`。
    用 `@` 顯式提供模型實例，再以歸屬後的等式改寫。 -/
example (xs : List Nat) (h : xs ≠ []) (s : Set Nat) :
    uniform xs s + uniform xs (compl s) = 1 := by
  have h1 : uniform xs (compl s) = 1 - uniform xs s :=
    @p_compl Nat (uniformProbSpace xs h) s
  rw [h1, add_comm, sub_eq_add_neg, add_assoc, add_left_neg, add_zero]

/-- 模型上的容斥公式。 -/
example (xs : List Nat) (h : xs ≠ []) (s t : Set Nat) :
    uniform xs (s ∪ t) = uniform xs s + uniform xs t - uniform xs (s ∩ t) :=
  @p_union Nat (uniformProbSpace xs h) s t

/-- 模型上的單調性。 -/
example (xs : List Nat) (h : xs ≠ []) (s t : Set Nat) (hst : s ⊆ t) :
    uniform xs s ≤ uniform xs t :=
  @p_mono Nat (uniformProbSpace xs h) s t hst

/-- 模型上的差集公式。 -/
example (xs : List Nat) (h : xs ≠ []) (s t : Set Nat) :
    uniform xs (s \ t) = uniform xs s - uniform xs (s ∩ t) :=
  @p_diff Nat (uniformProbSpace xs h) s t

/-- 交集機率不超過任一事件。 -/
example (Ω : Type) [ProbSpace Ω] (s t : Set Ω) : P (s ∩ t) ≤ P s :=
  p_inter_le_left s t

/-- 差集機率不超過被減事件。 -/
example (Ω : Type) [ProbSpace Ω] (s t : Set Ω) : P (t \ s) ≤ P t :=
  p_diff_le s t

/-- 條件機率不超過一。 -/
example (Ω : Type) [ProbSpace Ω] (s t : Set Ω) (ht : P t ≠ 0) :
    p_cond s t ht ≤ 1 := p_cond_le_one s t ht

/-- Bayes 定理。 -/
example (Ω : Type) [ProbSpace Ω] (s t : Set Ω) (hs : P s ≠ 0) (ht : P t ≠ 0) :
    p_cond s t ht = p_cond t s hs * P s / P t := bayes s t hs ht

/-- 條件機率的可加性。 -/
example (Ω : Type) [ProbSpace Ω] (s₁ s₂ t : Set Ω) (h : Disjoint s₁ s₂)
    (ht : P t ≠ 0) :
    p_cond (s₁ ∪ s₂) t ht = p_cond s₁ t ht + p_cond s₂ t ht :=
  p_cond_add s₁ s₂ t h ht

/-- 獨立性與條件機率的等價。 -/
example (Ω : Type) [ProbSpace Ω] (s t : Set Ω) (ht : P t ≠ 0) :
    Independent s t ↔ p_cond s t ht = P s := independent_iff_cond s t ht

/-- 變異數非負。 -/
example (xs : List Real) : 0 ≤ variance xs := variance_nonneg xs

/-- 變異數計算公式：E[X²] − E[X]²。 -/
example (xs : List Real) (h : xs ≠ []) :
    variance xs = mean (xs.map (fun x => Ring.sq x)) - Ring.sq (mean xs) :=
  variance_eq xs h

/-- 非負資料的平均數非負。 -/
example (xs : List Real) (h : xs ≠ []) (h2 : ∀ x ∈ xs, (0 : Real) ≤ x) :
    0 ≤ mean xs := mean_nonneg h h2

/-- 非空常數列表的平均數就是該常數。 -/
example (xs : List Real) (h : xs ≠ []) (c : Real) :
    mean (xs.map fun _ => c) = c := mean_map_const h c

/-- 逐點不超過則平均數不超過。 -/
example (xs : List Real) (h : xs ≠ []) (f g : Real → Real)
    (hf : ∀ x ∈ xs, f x ≤ g x) : mean (xs.map f) ≤ mean (xs.map g) :=
  mean_mono h hf

/-- 全非負且總和為零，則每項為零。 -/
example (xs : List Real) (h : ∀ x ∈ xs, (0 : Real) ≤ x) (hz : listSum xs = 0) :
    ∀ x ∈ xs, x = 0 := listSum_eq_zero h hz

/-- 機率不超過一。 -/
example (Ω : Type) [ProbSpace Ω] (s : Set Ω) : P s ≤ 1 := p_le_one s

/-- Archimedean 性質：每個實數小於某個自然數的嵌入。 -/
example (x : Real) : ∃ n : Nat, x < natCast n := archimedean x

/-- 上確界刻劃：sup 與上界差 ε 內必有集合元素。 -/
example (s : Set Real) (L ε : Real) (hε : 0 < ε)
    (hne : ∃ x, x ∈ s) (hbd : ∃ b, ∀ x ∈ s, x ≤ b)
    (hL : (∀ x ∈ s, x ≤ L) ∧ (∀ b, (∀ x ∈ s, x ≤ b) → L ≤ b)) :
    ∃ x, x ∈ s ∧ L - ε < x := exists_lt_of_sup hε hne hbd hL

/-- 均勻分佈：命中樣本點的事件機率嚴格為正。 -/
example (xs : List Nat) (h : xs ≠ []) (s : Set Nat)
    (hs : ∃ x, x ∈ xs ∧ s x) : 0 < uniform xs s := uniform_pos h hs

/-- Markov 不等式。 -/
example (xs : List Nat) (h : xs ≠ []) (f : Nat → Real)
    (hpos : ∀ x ∈ xs, (0 : Real) ≤ f x) (c : Real) (hc : 0 < c) :
    uniform xs (fun x => c ≤ f x) ≤ expectation xs f / c :=
  markov xs h f hpos c hc

/-- Chebyshev 不等式（平方形式）。 -/
example (xs : List Real) (h : xs ≠ []) (c : Real) (hc : 0 < c) :
    uniform xs (fun x => c ≤ Ring.sq (x - mean xs)) ≤ variance xs / c :=
  chebyshev xs h c hc

/-- 平均數平移不變性。 -/
example (xs : List Real) (h : xs ≠ []) (c : Real) :
    mean (xs.map fun x => x + c) = mean xs + c := mean_add_const h c

/-- 變異數：`Var(X + c) = Var(X)`、`Var(cX) = c²·Var(X)`；Boole 不等式。 -/
example (xs : List Minilib.Real) (hne : xs ≠ []) (c : Minilib.Real) :
    variance (xs.map fun x => x + c) = variance xs := variance_add_const hne c
example (xs : List Minilib.Real) (c : Minilib.Real) :
    variance (xs.map fun x => c * x) = c * c * variance xs := variance_const_mul xs c

/-- **期望值的線性性**。 -/
example (xs : List Nat) (f g : Nat → Minilib.Real) :
    expectation xs (fun x => f x + g x) = expectation xs f + expectation xs g :=
  expectation_add xs f g

end Examples.ProbStat

/-! ## 7. 複數與多項式（`Minilib.Complex`、`Minilib.Polynomial`） -/

namespace Examples.Complex

open Minilib Complex Ring

/-- `i² = −1`。 -/
example : I * I = -1 := I_mul_I

/-- 複數是域：非零元有乘法反元素（`Algebra` 層定理直接可用）。 -/
example (z : Complex) (hz : z ≠ 0) : z * Field.inv z = 1 := Field.mul_inv_cancel z hz

/-- 域定理自動適用：複數無零因子。 -/
example (z w : Complex) (h : z * w = 0) : z = 0 ∨ w = 0 := Field.mul_eq_zero z w h

/-- `z · conj z = |z|²`，且模平方乘法性。 -/
example (z : Complex) : z * conj z = ofReal (normSq z) := mul_conj z
example (z w : Complex) : normSq (z * w) = normSq z * normSq w := normSq_mul z w

/-- 共軛保乘法。 -/
example (z w : Complex) : conj (z * w) = conj z * conj w := conj_mul z w

/-- 多項式 `x² + 1` 以 `i` 為根。 -/
example : Poly.eval ([1, 0, 1] : Poly Complex) I = 0 := by
  simp only [Poly.eval_cons, Poly.eval_nil, mul_zero, add_zero, zero_add, mul_one, I_mul_I,
    add_right_neg]

/-- 因式定理：`x² + 1 = (x − i)·q(x)`。 -/
example (x : Complex) :
    Poly.eval ([1, 0, 1] : Poly Complex) x
      = (x - I) * Poly.eval (Poly.divLin [1, 0, 1] I) x :=
  Poly.factor_of_root (by
    simp only [Poly.eval_cons, Poly.eval_nil, mul_zero, add_zero, zero_add, mul_one, I_mul_I,
      add_right_neg]) x

/-- 求值保乘法：`(p·q)(x) = p(x)·q(x)`。 -/
example (p q : Poly Complex) (x : Complex) :
    Poly.eval (Poly.mul p q) x = Poly.eval p x * Poly.eval q x := Poly.eval_mul p q x

/-- 模長乘法性與三角不等式。 -/
example (z w : Complex) : Complex.abs (z * w) = Complex.abs z * Complex.abs w := abs_mul z w
example (z w : Complex) : Complex.abs (z + w) ≤ Complex.abs z + Complex.abs w := abs_add z w

/-- **複數平方根**：`√z · √z = z`（每個複數都有平方根）。 -/
example (z : Complex) : csqrt z * csqrt z = z := csqrt_mul_self z

/-- **實係數多項式的根成對出現**：`z` 是根 ⇒ `z̄` 也是根。 -/
example (p : List Minilib.Real) (z : Complex) (h : Poly.eval (realPoly p) z = 0) :
    Poly.eval (realPoly p) (conj z) = 0 := conj_root h

/-- 單位複數的倒數是共軛。 -/
example (z : Complex) (h : Complex.abs z = 1) : Field.inv z = conj z := inv_eq_conj h

/-- **每個複係數二次方程都有根**。 -/
example (a b c : Complex) (ha : a ≠ 0) : ∃ x, a * x * x + b * x + c = 0 :=
  quadratic_has_root ha

end Examples.Complex

/-! ## 8. 平方根與距離（`Minilib.Sqrt`） -/

namespace Examples.Sqrt

open Minilib Real

/-- 平方根：`√a · √a = a`，且非負平方根唯一。 -/
example (a : Minilib.Real) (ha : 0 ≤ a) : sqrt a * sqrt a = a := mul_self_sqrt ha
example : sqrt 2 * sqrt 2 = 2 := mul_self_sqrt_two

/-- `√(ab) = √a √b`。 -/
example (a b : Minilib.Real) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sqrt (a * b) = sqrt a * sqrt b := sqrt_mul ha hb

/-- Cauchy–Schwarz（二維）。 -/
example (a b c d : Minilib.Real) :
    a * c + b * d ≤ sqrt (a * a + b * b) * sqrt (c * c + d * d) := cauchy_schwarz a b c d

/-- 平面距離的三角不等式。 -/
example (p q r : Point) : Point.dist p r ≤ Point.dist p q + Point.dist q r :=
  Point.dist_triangle p q r

/-- **二次方程求根公式**。 -/
example (a b c x : Minilib.Real) (ha : a ≠ 0) (hD : 0 ≤ b * b - 4 * a * c) :
    a * x * x + b * x + c = 0 ↔
      x = (-b + sqrt (b * b - 4 * a * c)) / (2 * a) ∨
      x = (-b - sqrt (b * b - 4 * a * c)) / (2 * a) := quadratic_formula ha hD

/-- **√2 是無理數**；**算幾不等式**。 -/
example (p q : Nat) (hq : q ≠ 0) : natCast p * Field.inv (natCast q) ≠ sqrt 2 :=
  sqrt_two_irrational p q hq
example (a b : Minilib.Real) (ha : 0 ≤ a) (hb : 0 ≤ b) : 2 * sqrt (a * b) ≤ a + b := am_gm ha hb

/-- 算術核心：`p² = 2q²` 沒有正整數解。 -/
example (p q : Nat) (hq : q ≠ 0) : p * p ≠ 2 * q * q := NumberTheory.no_sqrt_two p q hq

/-- **Euclid 引理**；**對每個質數 `p`，√p 是無理數**。 -/
example (p a b : Nat) (hp : NumberTheory.Prime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b :=
  NumberTheory.euclid_lemma hp h
example (p x y : Nat) (hp : NumberTheory.Prime p) (hy : y ≠ 0) :
    natCast x * Field.inv (natCast y) ≠ sqrt (natCast p) := sqrt_prime_irrational hp x y hy

/-- **費馬小定理**：`p ∣ aᵖ − a`；以及 `p ∣ C(p, k)`（`0 < k < p`）。 -/
example (p a : Nat) (hp : NumberTheory.Prime p) : (p : Int) ∣ (a : Int) ^ p - a :=
  NumberTheory.fermat_little hp a
example : (7 : Int) ∣ (3 : Int) ^ 7 - 3 := by decide

/-- **Bézout 恆等式**；**中國剩餘定理**。 -/
example (a b : Nat) : ∃ x y : Int, x * a + y * b = (Nat.gcd a b : Int) := NumberTheory.bezout a b
example (m n : Nat) (h : Nat.gcd m n = 1) (a b : Int) :
    ∃ x : Int, (m : Int) ∣ x - a ∧ (n : Int) ∣ x - b := NumberTheory.crt h a b

/-- **算術基本定理**：質因數分解存在，且在排列意義下唯一。 -/
example (n : Nat) (h : 1 ≤ n) :
    ∃ l : List Nat, (∀ p ∈ l, NumberTheory.Prime p) ∧ NumberTheory.prodL l = n :=
  NumberTheory.exists_prime_factorization n h
example (l₁ l₂ : List Nat) (h₁ : ∀ p ∈ l₁, NumberTheory.Prime p) (h₂ : ∀ p ∈ l₂, NumberTheory.Prime p)
    (h : NumberTheory.prodL l₁ = NumberTheory.prodL l₂) : l₁.Perm l₂ :=
  NumberTheory.prime_factorization_unique h₁ h₂ h

/-- **質數有無限多個**（Euclid）；每個 `n ≥ 2` 都有質因數。 -/
example (n : Nat) : ∃ p, n < p ∧ NumberTheory.Prime p := NumberTheory.exists_prime_gt n
example (n : Nat) (h : 2 ≤ n) : ∃ p, NumberTheory.Prime p ∧ p ∣ n := NumberTheory.exists_prime_dvd n h

end Examples.Sqrt

/-! ## 9. 多項式與微積分（`Minilib.PolyCalculus`） -/

namespace Examples.PolyCalculus

open Minilib Poly

/-- 多項式可微：`d/dx (x²) = 2x` 的形式導數版本。 -/
example (a : Minilib.Real) :
    LinearOrderedField.HasDerivAt (fun x => eval ([0, 0, 1] : Poly Minilib.Real) x) a
      (eval (derivPoly ([0, 0, 1] : Poly Minilib.Real)) a) := deriv_eval _ a

/-- **奇次實多項式必有實根**：`x³ − x − 1`（`q = [−1, −1, 0]`，首項 `1`）。 -/
example : ∃ x, eval (([-1, -1, 0] : List Minilib.Real) ++ [1]) x = 0 :=
  RealAnalysis.odd_degree_root _ (Ne.symm LinearOrderedField.zero_lt_one.right) (by decide)

/-- **根的個數**：首項非零的 `n` 次多項式至多 `n` 個相異根（任何域，例如複數）。 -/
example (q : List Complex) (k : Complex) (hk : k ≠ 0) (rs : List Complex) (hnd : rs.Nodup)
    (hroot : ∀ r ∈ rs, eval (q ++ [k]) r = 0) : rs.length ≤ q.length :=
  card_roots_le q.length q k rfl hk rs hnd hroot

end Examples.PolyCalculus

/-! ## 10. 數列（`Minilib.Sequence`） -/

namespace Examples.Sequence

open Minilib LinearOrderedField RealAnalysis Real

/-- `1/(n+1) → 0`。 -/
example : SeqTendsTo (fun n => Field.inv (natCast n + 1)) 0 := seq_inv_nat

/-- **單調收斂定理**。 -/
example (u : Nat → Minilib.Real) (hmono : ∀ n, u n ≤ u (n + 1)) (hbd : ∃ B, ∀ n, u n ≤ B) :
    ∃ L, SeqTendsTo u L ∧ ∀ n, u n ≤ L := monotone_convergence hmono hbd

/-- 數列極限唯一。 -/
example (u : Nat → Minilib.Real) (L M : Minilib.Real) (hL : SeqTendsTo u L)
    (hM : SeqTendsTo u M) : L = M := seq_unique hL hM

/-- **連續的數列刻劃**：函數極限與數列極限接軌。 -/
example (f : Minilib.Real → Minilib.Real) (a : Minilib.Real) :
    ContinuousAt f a ↔
      ∀ u : Nat → Minilib.Real, SeqTendsTo u a → SeqTendsTo (fun n => f (u n)) (f a) :=
  continuousAt_iff_seq

/-- **Cauchy 判準**：實數列收斂 ⇔ Cauchy；**Bolzano–Weierstrass**（聚點形式）。 -/
example (u : Nat → Minilib.Real) : IsCauchy u ↔ ∃ L, SeqTendsTo u L := cauchy_iff
example (u : Nat → Minilib.Real) (B : Minilib.Real) (hB : ∀ n, abs (u n) ≤ B) :
    ∃ L, ∀ ε, 0 < ε → ∀ N, ∃ n, N ≤ n ∧ abs (u n - L) < ε := bolzano_weierstrass hB

end Examples.Sequence

/-! ## 13. 級數與 `exp`（`Minilib.Series`） -/

namespace Examples.Series

open Minilib Series

/-- **比較判別法**。 -/
example (u v : Nat → Minilib.Real) (T : Minilib.Real) (h0 : ∀ n, 0 ≤ u n) (hle : ∀ n, u n ≤ v n)
    (hv : HasSum v T) : ∃ S, HasSum u S ∧ S ≤ T := hasSum_of_le h0 hle hv

/-- **絕對收斂 ⇒ 收斂**。 -/
example (u : Nat → Minilib.Real) (T : Minilib.Real)
    (h : HasSum (fun n => LinearOrderedField.abs (u n)) T) : ∃ S, HasSum u S := hasSum_of_abs h

/-- `exp x = Σ xⁿ/n!` 對所有實數收斂；`exp 0 = 1`；`x ≥ 0` 時 `1 + x ≤ exp x`。 -/
example (x : Minilib.Real) : HasSum (expTerm x) (exp x) := hasSum_exp x
example : exp 0 = 1 := exp_zero
example (x : Minilib.Real) (hx : 0 ≤ x) : 1 + x ≤ exp x := one_add_le_exp hx

/-- **等差數列求和**（Gauss）：`2·(0 + 1 + ⋯ + n) = n(n + 1)`。 -/
example (n : Nat) :
    2 * partialSum (fun k => natCast k) (n + 1) = natCast n * (natCast n + 1) := gauss_sum n

/-- **幾何級數**：`|r| < 1` ⇒ `Σ rⁿ = 1/(1 − r)`；**調和級數發散**。 -/
example (r : Minilib.Real) (hr : LinearOrderedField.abs r < 1) :
    HasSum (fun k => npow r k) (Field.inv (1 - r)) := hasSum_geom hr
example : ¬ ∃ S, HasSum harm S := harmonic_diverges

/-- 奇數和 `= n²`；平方和 `6·Σ k² = n(n + 1)(2n + 1)`。 -/
example (n : Nat) : partialSum (fun k => 2 * natCast k + 1) n = natCast n * natCast n := sum_odd n
example (n : Nat) : 6 * partialSum (fun k => natCast k * natCast k) (n + 1)
    = natCast n * (natCast n + 1) * (2 * natCast n + 1) := sum_sq n

/-- **n 維 Cauchy–Schwarz**：`(Σ aᵢbᵢ)² ≤ (Σ aᵢ²)(Σ bᵢ²)`。 -/
example (a b : Nat → Minilib.Real) (n : Nat) :
    partialSum (fun k => a k * b k) n * partialSum (fun k => a k * b k) n
      ≤ partialSum (fun k => a k * a k) n * partialSum (fun k => b k * b k) n :=
  cauchy_schwarz_sum a b n

/-- **交錯級數判別法（Leibniz）**。 -/
example (a : Nat → Minilib.Real) (h0 : ∀ n, 0 ≤ a n) (hdec : ∀ n, a (n + 1) ≤ a n)
    (hlim : LinearOrderedField.SeqTendsTo a 0) : ∃ S, HasSum (fun k => npow (-1) k * a k) S :=
  alternating_series h0 hdec hlim

/-- **壓縮映射定理**：迭代收斂到不動點，且不動點唯一。 -/
example (f : Minilib.Real → Minilib.Real) (k x0 : Minilib.Real) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hlip : ∀ x y, LinearOrderedField.abs (f x - f y) ≤ k * LinearOrderedField.abs (x - y)) :
    ∃ L, LinearOrderedField.SeqTendsTo (Contraction.iter f x0) L ∧ f L = L :=
  Contraction.contraction_fixed hk0 hk1 hlip x0

end Examples.Series

/-! ## 11. 向量微積分（`Minilib.VectorCalculus`） -/

namespace Examples.VectorCalculus

open Minilib Point

/-- 直線 `s ↦ p + s·v` 的速度是 `v`。 -/
example (p v : Point) (t : Minilib.Real) : HasCurveDeriv (fun s => p + scale s v) t v :=
  curve_line p v t

/-- **圓上的切向量垂直於半徑**。 -/
example (γ : Minilib.Real → Point) (t R : Minilib.Real) (v : Point)
    (hR : ∀ s, dot (γ s) (γ s) = R) (hγ : HasCurveDeriv γ t v) : dot (γ t) v = 0 :=
  tangent_perp_radius hR hγ

/-- `∇(xy) = (y, x)`；旋轉場 `(−y, x)` 的旋度是 2。 -/
example (p : Point) : HasGrad (fun q => q.1 * q.2) p (p.2, p.1) := grad_xy p
example (p : Point) : HasCurl (fun q => (-q.2, q.1)) p (1 + 1) := curl_rot p

/-- **Schwarz 定理**：混合偏導可交換。 -/
example (f fx fy fxy fyx : Point → Minilib.Real) (p : Point) (r : Minilib.Real) (hr : 0 < r)
    (hfx : ∀ q, boxDist q p < r → HasPartialX f q (fx q))
    (hfy : ∀ q, boxDist q p < r → HasPartialY f q (fy q))
    (hfxy : ∀ q, boxDist q p < r → HasPartialY fx q (fxy q))
    (hfyx : ∀ q, boxDist q p < r → HasPartialX fy q (fyx q))
    (hc1 : LinearOrderedField.ContinuousAt fxy p) (hc2 : LinearOrderedField.ContinuousAt fyx p) : fxy p = fyx p :=
  schwarz hr hfx hfy hfxy hfyx hc1 hc2

end Examples.VectorCalculus

/-! ## 12. 全微分（`Minilib.FDeriv`） -/

namespace Examples.FDeriv

open Minilib Point

/-- `xy` 的全微分是 `(y, x)`（C¹ 判準）。 -/
example (p : Point) : HasFDerivAt (fun q => q.1 * q.2) p (p.2, p.1) := fderiv_xy p

/-- 全微分 ⇒ 梯度存在。 -/
example (f : Point → Minilib.Real) (p g : Point) (hf : HasFDerivAt f p g) : HasGrad f p g :=
  fderiv_grad hf

/-- **曲線上的鏈式法則**：沿直線 `s ↦ p + s·v` 走，`xy` 的變化率是 `∇(xy) · v`。 -/
example (p v : Point) (t : Minilib.Real) :
    LinearOrderedField.HasDerivAt (fun s => (p + scale s v).1 * (p + scale s v).2) t
      (dot ((p + scale t v).2, (p + scale t v).1) v) :=
  fderiv_comp_curve (f := fun q => q.1 * q.2) (fderiv_xy _) (curve_line p v t)

end Examples.FDeriv

/-! ## 11. 公理稽核

編譯時的 `#print axioms` 輸出可確認每個結果依賴哪些公理。
-/

#print axioms Minilib.em
#print axioms Minilib.Ring.mul_zero
#print axioms Minilib.LinearOrderedField.sq_nonneg
#print axioms Minilib.Real.sqrt2_exists
#print axioms Minilib.Complex.normSq_mul
#print axioms Minilib.Poly.eval_eq_divLin
#print axioms Minilib.LinearOrderedField.abs_triangle
#print axioms Minilib.LinearOrderedField.lim_add
#print axioms Minilib.LinearOrderedField.abs_mul
#print axioms Minilib.LinearOrderedField.lim_mul
#print axioms Minilib.LinearOrderedField.lim_unique
#print axioms Minilib.LinearOrderedField.deriv_id
#print axioms Minilib.LinearOrderedField.deriv_add
#print axioms Minilib.LinearOrderedField.deriv_continuous
#print axioms Minilib.LinearOrderedField.deriv_mul
#print axioms Minilib.LinearOrderedField.deriv_comp
#print axioms Minilib.LinearOrderedField.continuousAt_comp
#print axioms Minilib.LinearOrderedField.continuousAt_of_deriv
#print axioms Minilib.RealAnalysis.continuousOn_bddAbove
#print axioms Minilib.RealAnalysis.EVT
#print axioms Minilib.RealAnalysis.EVT_min
#print axioms Minilib.RealAnalysis.IVT
#print axioms Minilib.LinearOrderedField.fermat
#print axioms Minilib.RealAnalysis.rolle
#print axioms Minilib.RealAnalysis.MVT
#print axioms Minilib.ProbSpace.p_compl
#print axioms Minilib.Real.sqrt_add_le
#print axioms Minilib.RealAnalysis.odd_degree_root
#print axioms Minilib.Poly.card_roots_le
#print axioms Minilib.Real.quadratic_formula
#print axioms Minilib.RealAnalysis.monotone_convergence
#print axioms Minilib.RealAnalysis.continuousAt_iff_seq
#print axioms Minilib.Point.tangent_perp_radius
#print axioms Minilib.Point.schwarz
#print axioms Minilib.Point.fderiv_comp_curve
#print axioms Minilib.Point.fderiv_of_continuous_partials
#print axioms Minilib.Complex.quadratic_has_root
#print axioms Minilib.RealAnalysis.heine_cantor
#print axioms Minilib.Series.exp_summable
#print axioms Minilib.RealAnalysis.monotone_of_deriv_nonneg
#print axioms Minilib.NumberTheory.no_sqrt_two
#print axioms Minilib.Fn.cantor
#print axioms Minilib.NumberTheory.exists_prime_gt
#print axioms Minilib.LinearOrderedField.deriv_div
#print axioms Minilib.Complex.conj_root
#print axioms Minilib.Binomial.binomial
#print axioms Minilib.Point.law_of_cosines
#print axioms Minilib.RealAnalysis.lhopital
#print axioms Minilib.Matrix.mul_assoc
#print axioms Minilib.Matrix.det2_mul
#print axioms Minilib.Point.apollonius
#print axioms Minilib.NumberTheory.fermat_little
#print axioms Minilib.RealAnalysis.cauchy_iff
#print axioms Minilib.Series.harmonic_diverges
#print axioms Minilib.GroupHom.injective_iff_ker
#print axioms Minilib.LinearOrderedField.deriv_inverse
#print axioms Minilib.RealAnalysis.convex_of_deriv2_nonneg
#print axioms Minilib.NumberTheory.prime_factorization_unique
#print axioms Minilib.RealAnalysis.taylor2
#print axioms Minilib.SetTheory.lfp_fixed
#print axioms Minilib.SetTheory.schroeder_bernstein
#print axioms Minilib.Contraction.contraction_fixed
#print axioms Minilib.Series.cauchy_schwarz_sum
#print axioms Minilib.Real.sqrt_two_irrational
