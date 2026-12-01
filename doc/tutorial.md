# minilib 教程：從零公理到畢氏定理與 Bayes

這是一本**設計導向**的教程。每一章說明一個模組為什麼這樣設計、
它引入了什麼公理、以及它產生了哪些定理。

每個關鍵定理都給出 **Lean 程式**與對應的 **TeX 數學敘述**兩種寫法，
方便對照閱讀：Lean 版是可編譯、可稽核的；TeX 版是教科書的傳統表述。

- 使用說明見 [`../README.md`](../README.md)
- 分層見 [README](../README.md#模組)，路線圖見 [`roadmap.md`](roadmap.md)
- 公理清單見 [`axioms.md`](axioms.md)
- 定理總覽見 [`theorems.md`](theorems.md)
- 證明技巧與開發流程見 [`dev-guide.md`](dev-guide.md)

> 排版說明：本文行內數學用 `$...$`；若內容含 markdown 特殊字元
> （例如 Lean 識別子裡的下劃線），改用 GitHub 的 `` $`...`$ `` 形式，
> 且前後留白，避免與 markdown 的強調語法衝突。

---

## 1. 總論（Overview）

### 1.1 目標與三條設計原則

minilib 是一個極小的 Lean 4 函式庫，涵蓋邏輯、集合、代數、幾何、
微積分、機率統計六個領域。它有三條不可妥協的原則。

**原則一：不依賴 Mathlib。**
只用 Lean 4 core（kernel 加上 `Init`）。整個函式庫約 5,000 行，
編譯產物約 3.6 MB，規模小到可以考慮讓純前端（WASM）的 Lean 檢查器離線載入。
代價是沒有 `ring`、`linarith`、`simp_arith` 等自動化 tactic，
每一條定理都要手寫證明。

**原則二：公理透明。**
每個模組檔頭列出自己引入的公理；使用者可以隨時稽核任何定理：

```lean
#print axioms Minilib.ProbSpace.p_compl
-- 依賴：propext, Minilib.Real, Minilib.em, instLinearOrderedFieldReal, Quot.sound
```

若某定理意外混入 `sorryAx`，這裡會立刻現形。

**原則三：分層依賴。**
上層只依賴下層：

```mermaid
flowchart LR
  Logic["Logic<br/>公理：em"] --> Set["Set<br/>公理：無"]
  Logic --> Algebra["Algebra<br/>公理：類別欄位"]
  Set --> Algebra
  Set --> Calc["Calculus（Order／Real／Limits／RealAnalysis）<br/>公理：Real, 有序域, 完備性"]
  Algebra --> Calc
  Calc --> Geo["Geometry<br/>公理：無"]
  Set --> Prob["ProbStat<br/>公理：類別欄位"]
  Calc --> Prob
```

只要「邏輯加上機率」時不必載入微積分。

### 1.2 全庫公理總表

| 層 | 公理 | 說明 |
|---|---|---|
| Logic | `em` | 排中律，全庫唯一的邏輯公理 |
| Set | 無 | 集合等於謂詞，全部運算是定義 |
| Algebra | 類別欄位 | `Monoid`／`Group`／`Ring`／`CommRing`／`Field` 的欄位即公理 |
| Calculus | `Real`、`instLinearOrderedFieldReal`、`completeness` | 實數直接公理化 |
| Geometry | 無 | 點等於 `Real × Real` |
| ProbStat | 類別欄位 | `ProbSpace` 的五個欄位 |

注意 `Algebra` 與 `ProbStat` 的公理是**類別欄位**而不是 `axiom` 宣告。
這讓「公理」與「使用者定義的具體實例」共用同一套機制：
公理化一個結構之後，任何人都能用 `instance` 把它接到自己的型別上。

### 1.3 本書的閱讀順序與依賴順序

第 2 章講集合、第 3 章講邏輯，但依賴方向是 Logic 到 Set。
同理第 5 章講幾何、第 6 章講微積分，而依賴方向是 Calculus 到 Geometry。
這是有意的：先講使用者最常碰到的物件，再回頭補上它們的公理基礎。

### 1.4 動手

```sh
lake build          # 建置全庫
lake build Examples # 編譯所有範例，即回歸測試
```

`Examples.lean` 每一條 `example` 都是一條可執行斷言；編譯通過即代表
所有被引用的定理都成立。

---

## 2. 集合（Set）

檔案 `Minilib/Set.lean`　公理：**零**

### 2.1 關鍵設計：集合就是謂詞

```lean
abbrev Set (α : Type u) := α → Prop
```

$$
\mathrm{Set}(\alpha) \;:=\; \alpha \to \mathrm{Prop}
$$

這是整個函式庫最重要的簡化。通常「集合」是一個獨立型別，
需要額外的公理（外延性、ZFC 選擇公理等）。本庫直接把集合定義為**謂詞**：

- 「 $`a \in s`$ 」等於「 $`s\,a`$ 成立」，零成本；
- 外延性變成 `funext` 加上 `propext` 的推論；
- 不需要任何集合論公理。

配套的兩個實例讓 `∈` 與 `⊆` 有正確的語法：

```lean
instance : Membership α (Set α) where
  mem s a := s a

instance : HasSubset (Set α) where
  Subset s t := ∀ ⦃a⦄, a ∈ s → a ∈ t
```

### 2.2 為什麼不會有羅素悖論

把集合定義成謂詞，人們自然會擔心：**會不會造出羅素悖論**
（那個「所有不屬於自己的集合所成的集合」）？

答案是**不會**，而且擋下它的不是任何公理，而是 Lean 的型別系統本身。
以下是四道獨立的防線，每一道都可實測。

**防線一：`Membership` 實例的兩端用同一個索引。**
實例是 `Membership α (Set α)`，元素型與容器型被綁在**同一個** `α` 上。
所以要寫 `s ∈ s`（其中 `s : Set α`），需要一個
`Membership (Set α) (Set α)` 的實例，而現有實例只提供 `Membership α (Set α)`。
型別檢查直接失敗：

```lean
example (s : Set Nat) : s ∉ s := by
  intro h
  exact h h
-- error: failed to synthesize instance of type class
--   Membership (Set Nat) (Set Nat)
```

注意這個錯誤的意義：它**不是**「命題為假」，而是「這句話不合法」。
羅素悖論要求 `R ∈ R` 是一句**合法**的句子；在本庫它連句子都不是。

**防線二：`Set` 不是冪等的。**
`Set` 是 `abbrev`，展開就是 `α → Prop`，所以

$$
\mathrm{Set}(\mathrm{Set}\,\alpha) \;=\; (\alpha \to \mathrm{Prop}) \to \mathrm{Prop}
\;\ne\; \alpha \to \mathrm{Prop} \;=\; \mathrm{Set}\,\alpha
$$

「所有集合的集合」住在**高一層**的型別裡，因此無法反過來把自己包含進去。
這正是 ZF 中「類」與「集合」分層的效果，但這裡是**免費**的——
不需要任何公理。

這個分層是**可觀察**的：`s : Set Nat` 可以是 `S : Set (Set Nat)` 的元素
（因為成員關係就是函數套用 `S s`），但 `S ∈ S` 不合法：

```lean
example (s : Set Nat) (S : Set (Set Nat)) : s ∈ S ↔ S s := Iff.rfl   -- 合法
example (S : Set (Set Nat)) : S ∉ S := by
  intro h
  exact h h
-- error: failed to synthesize instance of type class
--   Membership (Set (Set Nat)) (Set (Set Nat))
```

換句話說，你可以把集合放進「集合的集合」，但那個「集合的集合」
放不進自己。

**防線三：kernel 的正性檢查。**
真正的羅素悖論需要一個自指的資料型別
（`U` 的元素是 `U → Prop`）。Lean 直接拒絕：

```lean
inductive U where
  | mk : (U → Prop) → U
-- error: (kernel) arg #1 of 'U.mk' has a non positive occurrence
--   of the datatypes being declared
```

**防線四：宇宙分層與 `Prop` 的非自套用性。**

宇宙是分層的，所以「所有型別的集合」住在**更高一層**：

```lean
#check Set (Type 0)   -- Set (Type 0) : Type 1
```

`Set (Type 0)` 的型別是 `Type 1`，不是 `Type 0`，
所以它不是 `Type 0` 的成員——「萬有集合」裝不進自己。
這正是用宇宙層級防止 Girard 悖論 / type-in-type 的機制。

另外，`Prop` 是非消去性的（impredicative），所以 `∀ A : Prop, A` 是 `Prop`；
但 `Prop → Prop` 本身**不是** `Prop`，命題因此不能自我套用：

```lean
example : Prop := ∀ A : Prop, A   -- OK
example : Prop := Prop → Prop     -- error: Type mismatch
```

這擋掉了「在命題層做對角化」的變體（那會是 Girard 悖論一類的問題）。

**綜合起來**：羅素悖論的根源是「一個可以包含自己的全集」。
本庫的 `Set` 沒有這種東西——`Set α` 只是 `α` 上的謂詞，
而 `α` 是使用者給定的一個**具體**型別，不是「所有型別」。
全集有，但住在別的層；自指型別則被 kernel 擋在門外。

順帶一提，這也說明為什麼 `Set` 層**不需要**任何公理：
`Set.ext` 用到的 `propext` 與 `Quot.sound` 是 Lean core 的內建定理／公理，
不是本庫引入的。

### 2.3 運算全是定義

```lean
def empty : Set α := fun _ => False
def univ  : Set α := fun _ => True
def union (s t : Set α) : Set α := fun a => a ∈ s ∨ a ∈ t
def inter (s t : Set α) : Set α := fun a => a ∈ s ∧ a ∈ t
def compl (s : Set α) : Set α := fun a => ¬ a ∈ s
def diff  (s t : Set α) : Set α := fun a => a ∈ s ∧ ¬ a ∈ t
def singleton (a : α) : Set α := fun x => x = a
def image (f : α → β) (s : Set α) : Set β := fun b => ∃ a, a ∈ s ∧ f a = b
def preimage (f : α → β) (t : Set β) : Set α := fun a => f a ∈ t
```

對應的數學記號是 $`s \cup t`$ 、 $`s \cap t`$ 、 $`s^c`$ 、 $`s \setminus t`$ 、 $`\{a\}`$ 。
映像的記號是 $`f[s]`$ ，原像是 $`f^{-1}[t]`$ 。
這些定義透過 `Union`、`Inter`、`SDiff`、`EmptyCollection` 實例獲得中綴記號。

### 2.4 外延性與零成本定理

```lean
theorem ext {s t : Set α} (h : ∀ a, a ∈ s ↔ a ∈ t) : s = t := by
  apply funext
  intro a
  exact propext (h a)
```

$$
\bigl(\forall a.\; a \in s \leftrightarrow a \in t\bigr) \;\Longrightarrow\; s = t
$$

外延性不是公理，而是 `funext`（函數外延）與 `propext`（命題外延）的組合；
這兩條本來就是 Lean kernel 的內建定理。

**零成本定理**模式：因為運算直接用 `∨`、`∧`、`¬` 定義，
對應的成員關係引理是 `Iff.rfl`，證明空缺。

```lean
theorem mem_union {s t : Set α} {a : α} : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t := Iff.rfl
theorem mem_inter {s t : Set α} {a : α} : a ∈ s ∩ t ↔ a ∈ s ∧ a ∈ t := Iff.rfl
theorem mem_compl {s : Set α} {a : α} : a ∈ compl s ↔ ¬ a ∈ s := Iff.rfl
theorem mem_diff  {s t : Set α} {a : α} : a ∈ s \ t ↔ a ∈ s ∧ ¬ a ∈ t := Iff.rfl
theorem mem_image {f : α → β} {s : Set α} {b : β} :
    b ∈ image f s ↔ ∃ a, a ∈ s ∧ f a = b := Iff.rfl
```

$$
a \in s \cup t \;\leftrightarrow\; a \in s \vee a \in t
\qquad
a \in s^c \;\leftrightarrow\; a \notin s
$$

之後所有集合等式都是「外延性加上逐點邏輯」。

```lean
theorem inter_self (s : Set α) : s ∩ s = s :=
  ext fun _a => ⟨fun h => h.left, fun h => ⟨h, h⟩⟩
```

$$
s \cap s = s
$$

### 2.5 代數律

集合層提供完整的布林代數：冪等律、單位律、吸收律、交換律、結合律、
分配律、雙重否定律。

```lean
theorem union_inter_self (s t : Set α) : s ∪ (s ∩ t) = s :=
  ext fun _a => ⟨fun h => h.elim id fun hst => hst.left, fun h => Or.inl h⟩
```

$$
s \cup (s \cap t) = s
$$

分配律的兩個方向要分開證：右版本由左版本加上交換律導出，
而不是重複一次分案分析。

```lean
theorem inter_distrib_right (s t u : Set α) : (t ∪ u) ∩ s = (t ∩ s) ∪ (u ∩ s) := by
  rw [inter_comm (t ∪ u) s, inter_distrib_left s t u, inter_comm s t, inter_comm s u]
```

$$
(t \cup u) \cap s = (t \cap s) \cup (u \cap s)
$$

### 2.6 唯一需要經典邏輯的地方

集合層雖然零公理，但其中一部分恆等式隱含依賴排中律（下一章的 `em`）：
`compl_inter`、`compl_compl`、`union_compl` 與 `eq_union_diff`。

```lean
theorem union_compl (s : Set α) : s ∪ compl s = univ :=
  ext fun a => ⟨fun _h => trivial, fun _ => em (a ∈ s)⟩
```

$$
s \cup s^c = \mathrm{univ}
$$

注意不是全部：`compl_union` 與 `inter_compl_self` 只需直覺主義即可證。
這是刻意留下的**唯一的邏輯接縫**，`Set.lean` 因此 `import Minilib.Logic`。

### 2.7 映像與原像

```lean
theorem image_union (f : α → β) (s t : Set α) :
    image f (s ∪ t) = image f s ∪ image f t
theorem preimage_compl (f : α → β) (t : Set β) :
    preimage f (compl t) = compl (preimage f t)
```

$$
f[s \cup t] = f[s] \cup f[t], \qquad f^{-1}[t^c] = (f^{-1}[t])^c
$$

兩個單調性引理 `image_mono` 與 `preimage_mono` 是後續章節
（機率的 `p_mono`）的直接模板。

---

## 3. 邏輯（Logic）

檔案 `Minilib/Logic.lean`　公理：**一條**

### 3.1 為什麼只有排中律

Lean 的 `Prop` 本身是直覺主義的。要做古典推理只需要一條公理。

```lean
axiom em (p : Prop) : p ∨ ¬ p
```

$$
\forall p.\; p \vee \neg p
$$

有了它，**反證法**與**雙重否定消去**全部衍生。

```lean
theorem by_contra {p : Prop} (h : ¬ p → False) : p := by
  cases em p with
  | inl hp => exact hp
  | inr hnp => exact absurd hnp h

theorem dne {p : Prop} (h : ¬ ¬ p) : p := by
  refine by_contra fun hn => h ?_
  exact fun hp => hn hp
```

$$
(\neg p \to \bot) \;\Longrightarrow\; p,
\qquad
\neg\neg p \;\Longrightarrow\; p
$$

後面所有章節，尤其機率的單調性與域的無零因子，都會回到這兩條。

### 3.2 命題邏輯的結構

本庫把標準邏輯定律補齊為**定理**，並註明哪些需要排中律。

| 定理 | 需要 `em`？ |
|---|---|
| `and_comm`、`and_assoc` | 否 |
| `or_comm`、`or_assoc` | 否 |
| `demorgan_or` | 否 |
| `demorgan_and` | **是** |
| `contraposition` | 否 |
| `not_imp` | **是** |
| `not_forall` | **是** |

對應的數學寫法如下。

$$
p \wedge q \;\leftrightarrow\; q \wedge p,
\qquad
p \vee q \;\leftrightarrow\; q \vee p
$$

$$
\neg(p \vee q) \;\leftrightarrow\; \neg p \wedge \neg q,
\qquad
\neg(p \wedge q) \;\leftrightarrow\; \neg p \vee \neg q
$$

$$
(p \to q) \;\Longrightarrow\; (\neg q \to \neg p),
\qquad
\neg(p \to q) \;\leftrightarrow\; p \wedge \neg q
$$

「需要 `em`」這件事在檔頭與 `axioms.md` 都明示，
是本庫公理透明承諾的一部分。

### 3.3 量詞分配律

```lean
theorem forall_and_distrib {α : Sort u} {p q : α → Prop} :
    (∀ x, p x ∧ q x) ↔ (∀ x, p x) ∧ (∀ x, q x)

theorem exists_or_distrib {α : Sort u} {p q : α → Prop} :
    (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x)
```

$$
(\forall x.\; P(x) \wedge Q(x)) \;\leftrightarrow\;
  (\forall x.\; P(x)) \wedge (\forall x.\; Q(x))
$$

$$
(\exists x.\; P(x) \vee Q(x)) \;\leftrightarrow\;
  (\exists x.\; P(x)) \vee (\exists x.\; Q(x))
$$

這些引理看似平凡，但在沒有 Mathlib 的環境裡是**必備地基**：
第 6 章的 Archimedean 性質證明裡，`not_forall` 就扮演關鍵角色。

### 3.4 Peano 公理：不需要自己寫

歸納公理由 Lean core 的 `Nat` 型別免費提供。

```lean
theorem succ_ne_zero (n : Nat) : n + 1 ≠ 0 := Nat.succ_ne_zero n
theorem peano_induction {P : Nat → Prop} (h0 : P 0) (hs : ∀ n, P n → P (n + 1)) :
    ∀ n, P n := Nat.rec h0 hs
```

$$
\mathsf{succ}(n) \neq 0,
\qquad
\bigl(P(0) \wedge \forall n.\; P(n) \to P(\mathsf{succ}(n))\bigr)
  \to \forall n.\; P(n)
$$

所以 Peano 公理這一欄在本庫是空的，kernel 已保證。

---

## 4. 代數（Algebra）

檔案 `Minilib/Algebra.lean`　公理：**類別欄位**

### 4.1 類別欄位即公理

```lean
class Monoid (G : Type) extends Mul G where
  one : G
  mul_assoc : ∀ a b c : G, a * b * c = a * (b * c)
  one_mul : ∀ a : G, one * a = a
  mul_one : ∀ a : G, a * one = a

class Group (G : Type) extends Monoid G where
  inv : G → G
  mul_left_inv : ∀ a : G, inv a * a = one
```

$$
\mathsf{Group}(G): \quad e \cdot a = a,\; a \cdot e = a,\; (ab)c = a(bc),\; a^{-1}a = e
$$

**關鍵取捨**：`Group` 只公理化左反元素 $`a^{-1}a = e`$ 。
右反元素 $`a a^{-1} = e`$ 、消去律、 $`a^{-1}a^{-1} = a`$ 全部是**定理**。
公理越少，信任面越小。

```lean
theorem mul_right_inv (a : G) : a * inv a = one :=
  mul_left_cancel (inv a) (a * inv a) one
    (by rw [← mul_assoc, mul_left_inv, one_mul, mul_one])
```

$$
a \cdot a^{-1} = e
$$

### 4.2 唯一性引理模式

本庫最有價值的可重用模式：**先證一個通用唯一性引理，其餘定理一行搞定**。

```lean
theorem inv_unique {a b c : G} (h1 : b * a = one) (h2 : a * c = one) : b = c := ...
theorem inv_inv (a : G) : inv (inv a) = a :=
  inv_unique (mul_left_inv (inv a)) (mul_left_inv a)
```

$$
\bigl(b \cdot a = e \wedge a \cdot c = e\bigr) \;\Longrightarrow\; b = c
\qquad\Longrightarrow\qquad a^{-1}{}^{-1} = a
$$

環層同理。

```lean
theorem neg_unique {a b : R} (h : b + a = 0) : b = -a
theorem neg_neg (a : R) : - -a = a := (neg_unique (add_right_neg a)).symm
```

$$
\bigl(b + a = 0\bigr) \;\Longrightarrow\; b = -a
\qquad\Longrightarrow\qquad -(-a) = a
$$

之後 `neg_add`、`neg_mul`、`mul_neg`、`neg_sub`、`sub_swap` 等
十幾條負號搬移引理全部由 `neg_unique` 一個填空得到。

### 4.3 環與域

```lean
class Ring (R : Type) extends Zero R, One R, Add R, Mul R, Neg R where
  add_assoc  : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm   : ∀ a b : R, a + b = b + a
  add_zero   : ∀ a : R, a + 0 = a
  add_left_neg : ∀ a : R, -a + a = 0
  mul_assoc  : ∀ a b c : R, a * b * c = a * (b * c)
  one_mul    : ∀ a : R, 1 * a = a
  mul_one    : ∀ a : R, a * 1 = a
  left_distrib  : ∀ a b c : R, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : R, (a + b) * c = a * c + b * c
  zero_ne_one : (0 : R) ≠ 1
```

$$
\mathsf{Ring}(R): \quad (a+b)+c = a+(b+c),\; a+b = b+a,\; a+0 = a,\; -a+a = 0,\; \dots
$$

`CommRing` 加 `mul_comm`；`Field` 加 `inv` 與 `mul_inv_cancel`。

```lean
class Field (F : Type) extends CommRing F where
  inv : F → F
  mul_inv_cancel : ∀ a : F, a ≠ 0 → a * inv a = 1
```

$$
\mathsf{Field}(F): \quad \forall a \neq 0.\; a \cdot a^{-1} = 1
$$

由此推出無零因子與平方無零根。

```lean
theorem mul_eq_zero (a b : F) (h : a * b = 0) : a = 0 ∨ b = 0
theorem sq_eq_zero {a : F} (h : sq a = 0) : a = 0
```

$$
ab = 0 \;\Longrightarrow\; (a = 0 \vee b = 0)
\qquad\Longrightarrow\qquad a^2 = 0 \;\Longrightarrow\; a = 0
$$

### 4.4 平方展開

這是第 5 章畢氏定理的磚塊。

```lean
def sq (a : R) : R := a * a

theorem sq_add (a b : R) : sq (a + b) = sq a + b * a + (a * b + sq b)
theorem sq_sub (a b : R) : sq (a - b) = sq a + -(b * a) + (-(a * b) + sq b)
```

$$
(a+b)^2 = a^2 + ba + (ab + b^2),
\qquad
(a-b)^2 = a^2 - ba - ab + b^2
$$

展開式刻意**不用字面值 2**，因為 2 在一般環裡沒有意義。
寫成 $`\mathrm{sq}\,a + b \ast a + (a \ast b + \mathrm{sq}\,b)`$ 是同義的。

### 4.5 字面值陷阱

`0` 與 `1` 來自 core 的 `Zero` 與 `One`，但為了讓類別欄位與定理用
**同一個詞項**，必須在類別之前宣告 `OfNat` 實例。

```lean
scoped instance {R : Type} [Zero R] : OfNat R 0 := ⟨Zero.zero⟩
scoped instance {R : Type} [One R]  : OfNat R 1 := ⟨One.one⟩
```

否則 `rw [add_zero]` 會失敗：`Zero.zero` 與 `@OfNat.ofNat R 0 inst`
是兩個不同常數，而 `rw` 做的是**語法匹配**，def-eq 也救不了。
詳見 [`dev-guide.md`](dev-guide.md) 第 2.5 節。

---

## 5. 幾何（Geometry）

檔案 `Minilib/Geometry.lean`　公理：**零**，全部由 `Real` 推得

### 5.1 座標化：把幾何變成代數

不使用公理化歐氏幾何（點、直線、平行公理系統龐大且難用），
而是**座標化**：點就是實數有序對。

```lean
def Point := Real × Real
```

$$
P \;:=\; \mathbb{R} \times \mathbb{R}
$$

### 5.2 距離平方：避開開方

```lean
noncomputable def distSq (p q : Point) : Real :=
  sq (p.1 - q.1) + sq (p.2 - q.2)
```

$$
d^2(p,q) = (p_x - q_x)^2 + (p_y - q_y)^2
$$

為什麼不用 $`\sqrt{\cdot}`$ ？因為實數開方的**存在性**本身需要從
Dedekind 完備性另證，成本遠高於收益。
以平方距離表達，畢氏定理變成純代數等式。

### 5.3 內積與外積

```lean
noncomputable def dot (u v : Point) : Real := u.1 * v.1 + u.2 * v.2
noncomputable def cross (u v : Point) : Real := u.1 * v.2 - u.2 * v.1
```

$$
u \cdot v = u_x v_x + u_y v_y, \qquad u \times v = u_x v_y - u_y v_x
$$

外積是二維的純量行列式。

### 5.4 共線性

```lean
def collinear (p q r : Point) : Prop := cross (subP q p) (subP r p) = 0
```

$$
(p, q, r) \text{ 共線} \;\Longleftrightarrow\; (q - p) \times (r - p) = 0
$$

這是「兩向量平行等價於行列式為零」的座標版本，也是外積的第一個用途。

### 5.5 畢氏定理

預備關鍵等式：**距離平方就是差向量與自己的內積**。

```lean
theorem distSq_eq_dot_self (p q : Point) :
    distSq p q = dot (subP p q) (subP p q) := rfl
```

$$
d^2(p,q) = (p - q) \cdot (p - q)
$$

分解技巧是 $`p - r = (p - q) + (-(r - q))`$ ，再套用垂直分解引理。

```lean
theorem dot_add_pneg_self (u w : Point) (h : dot u w = 0) :
    dot (u + pneg w) (u + pneg w) = dot u u + dot w w
```

$$
u \perp w \;\Longrightarrow\; \lVert u - w\rVert^2 = \lVert u\rVert^2 + \lVert w\rVert^2
$$

於是畢氏定理成立。

```lean
theorem pythagoras (p q r : Point) (h : dot (subP p q) (subP r q) = 0) :
    distSq p r = distSq p q + distSq q r
```

$$
(p - q) \cdot (r - q) = 0 \;\Longrightarrow\;
  d^2(p,r) = d^2(p,q) + d^2(q,r)
$$

### 5.6 平行四邊形定律

```lean
theorem parallelogram (u w : Point) :
    dot (u + w) (u + w) + dot (u + pneg w) (u + pneg w)
      = (dot u u + dot u u) + (dot w w + dot w w)
```

$$
\lVert u+w\rVert^2 + \lVert u-w\rVert^2 = 2\lVert u\rVert^2 + 2\lVert w\rVert^2
$$

它的證明用了一條純代數的配對消去引理（在 `CommRing` 層）。

```lean
theorem pair_neg_pair (x : R) : (x + x) + ((-x) + (-x)) = 0
```

$$
(x + x) + ((-x) + (-x)) = 0
$$

### 5.7 相似性：縮放不破壞共線

```lean
theorem distSq_scale (c : Real) (p q : Point) :
    distSq (scale c p) (scale c q) = c * c * distSq p q
theorem collinear_scale (c : Real) (p q r : Point) (h : collinear p q r) :
    collinear (scale c p) (scale c q) (scale c r)
```

$$
d^2(cp, cq) = c^2\, d^2(p,q)
\qquad
(p,q,r) \text{ 共線} \;\Longrightarrow\; (cp,cq,cr) \text{ 共線}
$$

---

## 6. 微積分（Calculus）

檔案 `Minilib/Order.lean`、`Real.lean`、`Limits.lean`、`RealAnalysis.lean`（v0.26 由 `Calculus.lean` 拆出）　公理：**三條**（全在 `Real.lean`）

### 6.1 最大的一個設計決定：實數直接公理化

從有理數構造實數（Cauchy 列或 Dedekind 割切）是 Mathlib 中最龐大的部分之一。
本庫直接宣告。

```lean
axiom Real : Type
axiom instLinearOrderedFieldReal : LinearOrderedField Real
axiom completeness (s : Set Real) :
    (∃ x, x ∈ s) → (∃ b, ∀ x ∈ s, x ≤ b) →
    ∃ L, (∀ x ∈ s, x ≤ L) ∧ (∀ b, (∀ x ∈ s, x ≤ b) → L ≤ b)
```

$$
\mathrm{Real} \text{ 是線性有序域},
\qquad
\forall s \neq \varnothing.\; \mathrm{bdd}\,s \Rightarrow \exists L.\; \sup s = L
$$

**代價**：所有用到 `Real` 的定義都必須標 `noncomputable`，因為 `Real` 不透明。
**收穫**：微積分層不需要任何額外的公理。

### 6.2 序結構由類別給出

```lean
class LinearOrderedField (F : Type) extends Field F, LE F where
  le_refl : ∀ a : F, a ≤ a
  le_trans : ∀ a b c : F, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : F, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : F, a ≤ b ∨ b ≤ a
  add_le_add_left : ∀ {a b : F}, a ≤ b → ∀ c : F, c + a ≤ c + b
  mul_le_mul_left : ∀ {a b : F}, a ≤ b → ∀ c : F, 0 ≤ c → c * a ≤ c * b
  zero_le_one : (0 : F) ≤ 1
```

嚴格序 `<` 從 `≤` **定義**而來，不另設公理。

```lean
instance : LT F := ⟨fun a b => a ≤ b ∧ a ≠ b⟩
```

$$
a < b \;\equiv\; (a \le b \wedge a \neq b)
$$

### 6.3 序引理

沒有 `linarith`，所以序引理要自己蓋。

```lean
theorem add_le_add_right {a b : F} (h : a ≤ b) (c : F) : a + c ≤ b + c
theorem mul_le_mul_right {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c
theorem add_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b
theorem add_eq_zero_of_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 ∧ b = 0
theorem sub_le_self {a b : F} (h : 0 ≤ b) : a - b ≤ a
theorem sub_nonneg {a b : F} (h : b ≤ a) : 0 ≤ a - b
theorem inv_pos {a : F} (h : 0 < a) : 0 < inv a
theorem inv_le_inv {a b : F} (ha : 0 < a) (h : a ≤ b) : inv b ≤ inv a
```

$$
a \le b \;\Longrightarrow\; a + c \le b + c,
\qquad
0 \le a \wedge 0 \le b \;\Longrightarrow\; 0 \le a + b
$$

$$
0 \le a \wedge 0 \le b \wedge a + b = 0 \;\Longrightarrow\; a = 0 \wedge b = 0
$$

$$
0 < a \;\Longrightarrow\; 0 < a^{-1},
\qquad
0 < a \wedge a \le b \;\Longrightarrow\; b^{-1} \le a^{-1}
$$

`add_eq_zero_of_nonneg` 是第 5 章 `distSq_eq_zero_iff` 的關鍵前提。

### 6.4 平方非負

```lean
theorem sq_nonneg (a : F) : 0 ≤ a * a
```

$$
\forall a \in F.\; 0 \le a^2
$$

證明靠 `le_total 0 a` 分兩種符號情況（ $`a \ge 0`$ 或 $`-a \ge 0`$ ），
再套 `mul_le_mul_left`。這是有序域的標準論證，本庫把它手寫出來。

### 6.5 自然數嵌入

```lean
noncomputable def natCast : Nat → Real
  | 0 => 0
  | n + 1 => natCast n + 1

noncomputable instance : OfNat Real 2 := ⟨natCast 2⟩
-- 3 到 9 同理
```

嵌入的基本性質全部零新公理。

```lean
theorem natCast_add (m n : Nat) : natCast (m + n) = natCast m + natCast n
theorem natCast_mul (m n : Nat) : natCast (m * n) = natCast m * natCast n
theorem natCast_le_natCast {m n : Nat} (h : m ≤ n) : natCast m ≤ natCast n
theorem natCast_lt_natCast {m n : Nat} (h : m < n) : natCast m < natCast n
theorem natCast_inj {m n : Nat} (h : natCast m = natCast n) : m = n
```

$$
\iota(m + n) = \iota(m) + \iota(n),
\qquad
m \le n \;\Longrightarrow\; \iota(m) \le \iota(n),
\qquad
\iota \text{ 單射}
$$

`natCast_mul` 是第 7 章 Bayes 定理做分式運算的前置。

### 6.6 完備性的第一次兌現：Archimedean 性質

```lean
theorem archimedean (x : Real) : ∃ n : Nat, x < natCast n
```

$$
\forall x \in \mathbb{R},\; \exists n \in \mathbb{N}.\ x < n
$$

這是 `completeness` 公理第一次被真正使用。證明骨架是取
$`S = \{\iota(n) \mid \iota(n) \le x\}`$ ，由完備性得 $`\sup S = L`$ ；
若 $`L`$ 不是上界，則存在 $`\iota(n) \in S`$ 且 $`\iota(n) > L`$ ，推出矛盾。

此處 `Logic` 層的 `not_forall` 與 `not_imp` 是拆解「 $`L`$ 不是上界」的必備工具。
這說明為什麼邏輯層的量詞定律值得一開始就補齊。

### 6.7 後續：極限、導數與實分析定理

ε-δ 極限、導數（含鏈式法則）、連續性，以及 IVT、EVT、Rolle、MVT 都已完成，
而且**一條新公理都沒加**。極限與導數在任何有序域都成立；
只有 √2、IVT、EVT、MVT 這類定理用到完備性。
設計取捨見 [`dev-guide.md`](dev-guide.md) §4，定理清單見 [`theorems.md`](theorems.md)。

---

## 7. 機率統計（ProbStat）

檔案 `Minilib/ProbStat.lean`　公理：**類別欄位**，共五條

### 7.1 抽象機率空間

```lean
def Set.Disjoint {α : Type} (s t : Set α) : Prop := ∀ a, ¬ (a ∈ s ∧ a ∈ t)

class ProbSpace (Ω : Type) where
  P : Set Ω → Real
  p_nonneg : ∀ s : Set Ω, 0 ≤ P s
  p_empty : P ∅ = 0
  p_full : P Set.univ = 1
  p_add : ∀ s t : Set Ω, Set.Disjoint s t → P s + P t = P (s ∪ t)
```

$$
\begin{aligned}
&\forall s.\; 0 \le P(s) \\
&P(\varnothing) = 0, \qquad P(\Omega) = 1 \\
&\text{若 } s \cap t = \varnothing,\ \text{則 } P(s) + P(t) = P(s \cup t)
\end{aligned}
$$

注意這是**有限可加**版本：`p_add` 只要求不相交，不要求可數可加。
這讓連續與測度論版本留待日後擴充。

### 7.2 推論定理

補集公式是全章最常用的結果。

```lean
theorem p_add_compl (s : Set Ω) : P s + P (compl s) = 1
theorem p_compl (s : Set Ω) : P (compl s) = 1 - P s
```

$$
P(s) + P(s^c) = 1
\qquad\Longleftrightarrow\qquad
P(s^c) = 1 - P(s)
$$

單調性用第 2 章的 `eq_union_diff` 分解子集。

```lean
theorem p_mono {s t : Set Ω} (hsub : s ⊆ t) : P s ≤ P t
```

$$
s \subseteq t \;\Longrightarrow\; P(s) \le P(t)
$$

容斥公式與差集公式。

```lean
theorem p_union (s t : Set Ω) : P (s ∪ t) = P s + P t - P (s ∩ t)
theorem p_diff (s t : Set Ω) : P (s \ t) = P s - P (s ∩ t)
```

$$
P(s \cup t) = P(s) + P(t) - P(s \cap t),
\qquad
P(s \setminus t) = P(s) - P(s \cap t)
$$

其餘有 `p_le_one`（ $`P(s) \le 1`$ ）、`p_inter_le_left` 與 `p_inter_le_right`、
`p_diff_le`。

### 7.3 條件機率與 Bayes

```lean
noncomputable def p_cond (s t : Set Ω) (_ht : P t ≠ 0) : Real :=
  P (s ∩ t) / P t
```

$$
P(s \mid t) = \frac{P(s \cap t)}{P(t)}, \qquad P(t) \neq 0
$$

`p_cond` 的一個設計細節： $`P(t) \neq 0`$ 的前提被收進**獨立的參數** `_ht`
（底線前綴表示刻意不使用，但呼叫時仍須提供，用來鎖住條件）。
因此 $`P(s \mid t)`$ 與 $`P(s \mid t')`$ 是不同的項，條件機率不會
因為前提不同而被 Lean 混淆。

三條核心定理。

```lean
theorem p_cond_le_one (s t : Set Ω) (ht : P t ≠ 0) : p_cond s t ht ≤ 1
theorem p_cond_self (s : Set Ω) (hs : P s ≠ 0) : p_cond s s hs = 1
theorem bayes (s t : Set Ω) (hs : P s ≠ 0) (ht : P t ≠ 0) :
    p_cond s t ht = p_cond t s hs * P s / P t
```

$$
P(s \mid t) \le 1,
\qquad
P(s \mid s) = 1
$$

$$
P(s \mid t) = \frac{P(t \mid s)\, P(s)}{P(t)}
$$

全機率公式（二分割）。

```lean
theorem p_total (s t₁ t₂ : Set Ω) (hcov : t₁ ∪ t₂ = univ) (hdisj : Disjoint t₁ t₂) :
    P s = P (s ∩ t₁) + P (s ∩ t₂)
```

$$
t_1 \cup t_2 = \Omega \wedge t_1 \cap t_2 = \varnothing
  \;\Longrightarrow\; P(s) = P(s \cap t_1) + P(s \cap t_2)
$$

以及條件機率的可加性 `p_cond_add`。

```lean
theorem p_cond_add (s₁ s₂ t : Set Ω) (h : Disjoint s₁ s₂) (ht : P t ≠ 0) :
    p_cond (s₁ ∪ s₂) t ht = p_cond s₁ t ht + p_cond s₂ t ht
```

$$
s_1 \cap s_2 = \varnothing \;\Longrightarrow\;
  P(s_1 \cup s_2 \mid t) = P(s_1 \mid t) + P(s_2 \mid t)
$$

### 7.4 獨立性

```lean
def Independent (s t : Set Ω) : Prop := P (s ∩ t) = P s * P t

theorem independent_symm {s t : Set Ω} (h : Independent s t) : Independent t s
theorem independent_compl_left {s t : Set Ω} (h : Independent s t) : Independent (compl s) t
theorem independent_iff_cond (s t : Set Ω) (ht : P t ≠ 0) :
    Independent s t ↔ p_cond s t ht = P s
```

$$
s \perp\!\!\!\perp t \;\Longleftrightarrow\; P(s \mid t) = P(s)
$$

### 7.5 具體模型：均勻分佈

公理化結構至少要有一個非平凡模型，這是「極小化也要誠信」的底線。
本庫給出**非空有限列表上的均勻分佈**。

```lean
noncomputable def setFilter (s : Set α) : List α → List α
  | [] => []
  | x :: xs => if s x then x :: setFilter s xs else setFilter s xs

noncomputable def uniform (xs : List α) (s : Set α) : Real :=
  natCast (setFilter s xs).length / natCast xs.length
```

```math
P(s) = \frac{\#\{x \in \text{xs} \mid s(x)\}}{|\text{xs}|}
```

三條支撐引理讓證明可行。

```lean
theorem setFilter_empty (xs : List α) : setFilter ∅ xs = []
theorem length_setFilter_univ (xs : List α) : (setFilter Set.univ xs).length = xs.length
theorem length_setFilter_union {s t : Set α} (hd : Set.Disjoint s t) (xs : List α) :
    (setFilter (s ∪ t) xs).length = (setFilter s xs).length + (setFilter t xs).length
```

$$
|\text{setFilter}(s \cup t)\,\text{xs}|
  = |\text{setFilter}(s)\,\text{xs}| + |\text{setFilter}(t)\,\text{xs}|
\qquad (s \cap t = \varnothing)
$$

最後組裝成公理的模型。

```lean
noncomputable def uniformProbSpace (xs : List α) (hne : xs ≠ []) :
    ProbSpace α where
  P := uniform xs
  p_nonneg := ...
  p_empty := uniform_empty xs
  p_full := uniform_full xs hne
  p_add := ...
```

$$
\text{「非空列表上的均勻分佈」} \;\models\; \mathsf{ProbSpace}
$$

這證明了五條機率公理**至少相對一致**。

### 7.6 有限統計

離散資料的統計量與其性質。

```lean
noncomputable def listSum : List Real → Real
  | [] => 0
  | x :: xs => x + listSum xs

noncomputable def mean (xs : List Real) : Real := listSum xs / natCast xs.length
noncomputable def variance (xs : List Real) : Real :=
  mean (xs.map fun x => Ring.sq (x - mean xs))
```

$$
\text{mean}(X) = \frac{1}{n}\sum_{i=1}^{n} X_i,
\qquad
\text{var}(X) = \frac{1}{n}\sum_{i=1}^{n} (X_i - \bar X)^2
$$

關鍵性質。

```lean
theorem mean_nonneg {xs : List Real} (hne : xs ≠ []) (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ mean xs
theorem variance_nonneg (xs : List Real) : 0 ≤ variance xs
theorem variance_eq (xs : List Real) (hne : xs ≠ []) :
    variance xs = mean (xs.map fun x => Ring.sq x) - Ring.sq (mean xs)
```

$$
\mathrm{var}(X) = E[X^2] - (E[X])^2 \ge 0
$$

`variance_eq` 是實務上最常用的變異數計算公式。它的證明鏈極長
（`listSum_congr` 到 `mean_congr` 到 `mean_add_map` 再到負號搬移），
是本庫「長證明靠小引理堆疊」風格的典型樣本。

---

## 8. 結論（Conclusion）

### 8.1 這套設計換來了什麼

| 目標 | 達成方式 | 驗證方式 |
|---|---|---|
| 極小編譯產物 | 只依賴 Lean core | `lake build` 產物約 3.6 MB |
| 公理透明 | 公理集中於每層檔頭與 `axioms.md` | `#print axioms` 稽核 |
| 分層可選載入 | `Set` 與 `Geometry` 零公理 | 看 `import` 行 |
| 教學可用性 | 每個模組都有可執行範例 | `lake build Examples` |
| 公理相對一致 | 提供 `uniformProbSpace` 模型 | 編譯 `ProbSpace` 實例 |

### 8.2 目前狀態

已完成：邏輯、集合、代數、微積分骨架（含 Archimedean 性質）、
幾何（含畢氏定理與平行四邊形定律）、機率（含 Bayes 與全機率公式）、
有限統計（平均數與變異數）。

之後又完成了 ε-δ 極限與導數、IVT／EVT／Rolle／MVT、複數域與多項式因式定理；
待辦見 [`roadmap.md`](roadmap.md)。

### 8.3 給新貢獻者的三條實務提醒

1. **選對層**：只用環公理就放 `Algebra`，只用序與域公理就放 `Order`／`Limits`，用到完備性才放 `Real`／`RealAnalysis`。
   上層定理不得在下層重複。
2. **寫完即稽核**：用 `#print axioms Minilib.你的定理` 確認依賴的公理
   與該層檔頭宣告一致。
3. **在 `Examples.lean` 加一個具體實例**：這既是使用說明，也是回歸測試。

更詳細的證明套路（`cases`、`calc`、唯一性引理模式、`simp only` 展開、
`congrArg` 技巧）見 [`dev-guide.md`](dev-guide.md)。
