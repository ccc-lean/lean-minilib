# Lean-minilib 問答

## 問：這裡的 funext 和 propext 是什麼意思？

```lean
theorem ext {s t : Set α} (h : ∀ a, a ∈ s ↔ a ∈ t) : s = t := by
  apply funext
  intro a
  exact propext (h a)
```

$$
\bigl(\forall a.\; a \in s \leftrightarrow a \in t\bigr) \;\Longrightarrow\; s = t
$$

答：

在這段證明中，`funext` 和 `propext` 是 Lean 內建的兩個「外延性（Extensionality）」原則，分別用來處理**函數相等**與**命題相等**。

因為在 `minilib` 裡，`Set α` 的本質是 `α → Prop`（一個把元素映到命題的函數），所以要證明兩個集合 `s` 和 `t` 相等（`s = t`），剛好需要拆成兩層來證：

1. **先把「兩個函數相等」化約成「對每個輸入的輸出都相等」** $`\longrightarrow`$ 用 `funext`
2. **再把「兩個命題相等」化約成「兩個命題互相蘊含（等價）」** $`\longrightarrow`$ 用 `propext`

---

### 1. `funext`（Function Extensionality，函數外延性）

* **直覺意義**：如果兩個函數 `f` 和 `g` 對所有輸入 `x` 都有 `f x = g x`，那麼這兩個函數本身就是相等的（`f = g`）。
* **型別簽章（簡化版）**：
  ```lean
  funext : (∀ x, f x = g x) → f = g
  ```
* **為什麼需要它**：
  在純型別論中，兩個計算過程不同的函數（例如 `fun x => x + 1` 與 `fun x => 1 + x`），即使對每個輸入結果都一樣，也不會自動被視為「同一個函數」，必須靠 `funext` 才能從「逐點相等」推得「函數相等」。

---

### 2. `propext`（Propositional Extensionality，命題外延性）

* **直覺意義**：如果兩個命題 `P` 和 `Q` 在邏輯上互相等價（`P ↔ Q`），那麼它們在 Lean 裡就是同一個命題（`P = Q`）。
* **型別簽章**：
  ```lean
  propext : (P ↔ Q) → P = Q
  ```
* **為什麼需要它**：
  邏輯等價 `↔`（若且唯若）不等於型別論裡的等號 `=`。沒有 `propext` 的話，你知道 `a ∈ s ↔ a ∈ t`（兩邊真假值完全一致），但你還是沒辦法推得 `s a = t a`。`propext` 就是把 `↔` 升級成 `=` 的橋樑。

---

### 3. 逐行看懂 `ext` 是怎麼運作的

回頭看這三行證明，每一步的目標（Goal）變化如下：

```lean
theorem ext {s t : Set α} (h : ∀ a, a ∈ s ↔ a ∈ t) : s = t := by
  -- 目前目標：s = t  （型別是 α → Prop）
  apply funext
  -- 目標變成：∀ (x : α), s x = t x

  intro a
  -- 取出一個任意元素 a : α，目標變成：s a = t a （兩邊都是 Prop）

  exact propext (h a)
  -- h a 的型別是 a ∈ s ↔ a ∈ t，展開定義就是 s a ↔ t a
  -- 透過 propext，就把 s a ↔ t a 轉成 s a = t a，剛好完成目標！
```

---

### 小補充：和教程第 1.1 節 `#print axioms` 的對應

你可能注意到教程 1.1 節有這一行輸出：
```lean
-- 依賴：propext, Minilib.Real, Minilib.em, instLinearOrderedFieldReal, Quot.sound
```
這裡出現了 `propext` 和 `Quot.sound`，卻沒有出現 `funext`，原因是：
* `propext` 在 Lean 4 中是直接內建的公理（`axiom`）。
* `funext` 在 Lean 4 中**不是**獨立公理，而是用商型別（Quotient）的公理 `Quot.sound` 推導出來的**定理**。所以只要用到集合外延性 `ext`，背後就會連帶依賴 `propext` 和 `Quot.sound`。

## 問: 這種設計會有羅素集合悖論嗎？

答：

**不會。** 這套設計從根本上就避開了羅素悖論（Russell's Paradox），原因不在於它補了什麼集合論公理，而在於 **Lean 的依賴型別論（Dependent Type Theory）直接讓「自我包含」變成型別錯誤**。

以下從「為什麼寫不出來」以及「就算想繞道也會被什麼機制擋掉」兩個層面說明。

> 同一題目的教科書版本（附完整可編譯的程式碼與逐條防線）見
> [`tutorial.md` 第 2.2 節](tutorial.md#22-為什麼不會有羅素悖論)。

---

### 1. 直接原因：`x ∈ x` 在型別檢查階段就過不了

在樸素集合論中，羅素悖論需要構造集合：

$$
R = \{ x \mid x \notin x \}
$$

然後問 $`R \in R`$ 是否成立，進而導出 $`R \in R \leftrightarrow R \notin R`$ 的矛盾。

但在 `minilib` 的設計中：
```lean
abbrev Set (α : Type u) := α → Prop

instance : Membership α (Set α) where
  mem s a := s a
```
注意 `∈` 的兩邊**不是同一個層級的東西**：
- 左邊的元素 `a` 必須是型別 `α`；
- 右邊的集合 `s` 必須是型別 `Set α`（也就是 `α → Prop`）。

如果想寫 `R ∈ R`（或 `fun x => ¬ (x ∈ x)`），編譯器會要求 `R` **同時**具有型別 `α` 與 `α → Prop`，也就是必須滿足 `α = (α → Prop)`。這在 Lean 的型別系統中是不可能成立的，因此「羅素集合」連語法都無法通過型別檢查，根本構造不出來。

---

### 2. 如果試圖繞道構造「萬有集合」呢？

在型別論裡，數學家確實研究過「能不能換個方式把羅素悖論偷渡進來」。針對 `minilib` 的設計，有三種常見的繞道嘗試，全部都會被 Lean kernel 擋住：

1. **嘗試 A：用 `Set (Set α)` 往上包**
   - 如果 `s : Set α`，那裝著 `s` 的集合型別是 `Set (Set α)`，它和 `Set α` 是不同型別。
   - 你可以有 `s ∈ S`（其中 `S : Set (Set α)`），但永遠不能寫 `S ∈ S`。這就像在型別上自動強制了階層（類似羅素當年為了解決悖論提出的**型別論（Ramified Type Theory）**）。

2. **嘗試 B：試圖構造「所有型別的集合」`Set (Type u)`**
   - 有人會想：如果把 `α` 取成 `Type u`，那麼 `R : Set (Type u)` 是不是就能放進自己了？
   - 答案是不行。在 Lean 中，`Type u` 本身的型別是更高一層的宇宙 `Type (u + 1)`；因此 `Set (Type u)`（即 `Type u → Prop`）的型別也在 `Type (u + 1)`，而**不在 `Type u` 裡**。
   - 因為 `R` 不是 `Type u` 的成員，你仍然不能寫 `R ∈ R`。這靠的是 Lean 的**宇宙層級（Universe Hierarchy）**，專門用來防止 Girard's Paradox / Type-in-Type 悖論。

3. **嘗試 C：用 `inductive` 硬把 `Set V` 塞回 `V`**
   - 另一種偷渡法是定義一個型別 `V`，強迫每個「`V` 的子集」都能對應回一個 `V` 的元素：
     ```lean
     inductive V : Type
       | mk : (V → Prop) → V
     ```
     只要有這個定義，就能在 Lean 裡重現康托爾對角線論證與羅素悖論（因為 `V → Prop` 嵌入了 `V`）。
   - 但 Lean 的 kernel 強制要求歸納型別必須滿足**嚴格正性檢查（Strict Positivity Check）**：`V` 不能出現在構造子參數函式箭號的左邊（負位置 `(V → Prop) → V`）。這段程式碼會直接被 Lean 拒絕編譯。

---

### 3. 順帶一提：這種設計唯一要小心的不是羅素悖論，而是自訂 `axiom`

既然 `Set` 層（加上 `Logic` 層的 `em`）在型別論與經典邏輯下都是安全的，整個 `minilib` 中**唯一可能意外引入矛盾的地方**，只剩下第 6 章的 `axiom` 宣告：
- `Real`、`instLinearOrderedFieldReal`、`completeness`

不過這三條合起來剛好就是數學上標準的「**完備線性有序域**」（也就是實數 $`\mathbb{R}`$ 的二階公理化），在標準集合論（ZFC）中有真實模型存在，本身是一致的。只要後續擴充（例如做極限與導數）遵守文中說的「不再新增 `axiom`」，整個 `minilib` 就不會出現羅素悖論或公理矛盾。