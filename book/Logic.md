# Logic.md — `Minilib.Logic` 程式解說與數學證明對照

本文件解說 `Minilib.Logic` 模組的 Lean 4 實作，並將各核心定理的 Lean 證明項（Proof Term / Tactic）與標準 TeX 數學證明進行對照。

---

## 1. 架構與依賴總覽

在 Lean 4 中，`Prop` 是命題宇宙（Proof Irrelevance，所有同一命題的證明在定義上皆視為等價）。本模組僅宣告一個公理 `em`（排中律），其餘邏輯規則與自然數 Peano 性質皆以定理形式推導，並透過 `Nat` 的內建結構與歸納原理對接。

```mermaid
flowchart TD
    EM["axiom em: p ∨ ¬p"] --> BC["by_contra"]
    BC --> DNE["dne: ¬¬p → p"]
    DNE --> NN["not_not: ¬¬p ↔ p"]
    DNE --> DMA["demorgan_and"]
    DNE --> NIMP["not_imp"]
    DNE --> NFALL["not_forall"]

    IMP["imp_refl / imp_trans"] --> CONTRA["contraposition"]
    ANDOR["and_comm / and_assoc / or_comm / or_assoc"] --> DIST["and_or_distrib_left / or_and_distrib_left"]
    QNT["forall_and_distrib / exists_or_distrib"]

    NAT["Nat / Nat.succ_ne_zero / Nat.rec"] --> PEANO["succ_ne_zero / peano_induction"]

```

---

## 2. 經典公理與否定消去

### 2.1 排中律、反證法與雙重否定消去

| 項目 | Lean 4 宣告與證明 | TeX 數學表述與證明 |
| --- | --- | --- |
| **排中律** | `axiom em (p : Prop) : p ∨ ¬ p` | **公理（LEM）**：對任意命題 $`p`$ ， $`p \lor \neg p`$ 成立。 |
| **反證法** | `theorem by_contra {p : Prop} (h : ¬ p → False) : p` | 假設 $`\neg p \to \bot`$ 。由排中律得 $`p`$ 或 $`\neg p`$ ：若 $`p`$ 成立則直接得證；若 $`\neg p`$ 成立，套用 $`h`$ 得 $`\bot`$ （矛盾），由爆炸原理（ `absurd` ）推出 $`p`$ 。 |
| **雙重否定消去** | `theorem dne {p : Prop} (h : ¬ ¬ p) : p` | 假設 $`\neg \neg p`$ 。欲證 $`p`$ ，改以 `by_contra` 假設 $`\neg p`$ ；此時 $`\neg p`$ 與 $`h : \neg(\neg p)`$ 矛盾，故 $`p`$ 成立。 |
| **雙重否定等價** | `theorem not_not {p : Prop} : ¬ ¬ p ↔ p` | 左向由 `dne` 得 $`\neg\neg p \to p`$ ；右向給定 $`p`$ 與 $`\neg p`$ ，直接函數應用 $`h_n\ h_p`$ 導出 $`\bot`$ ，故 $`\neg\neg p`$ 成立。 |

---

## 3. 蘊含、合取、析取與分配律

### 3.1 蘊含與逆否命題

* **`imp_refl`**： $`p \to p`$ 對應恆等函數 `id`（ $`\lambda x.\ x`$ ）。
* **`imp_trans`**：假設 $`h_1 : p \to q`$ 與 $`h_2 : q \to r`$ ，對任意 $`h_p : p`$ ，以複合函數 $`h_2(h_1(h_p))`$ 得到 $`r`$ 。
* **`contraposition`**：假設 $`h : p \to q`$ ，欲證 $`\neg q \to \neg p`$ 。令 $`h_{nq} : \neg q`$ （即 $`q \to \bot`$ ）與 $`h_p : p`$ ，由 $`h(h_p)`$ 得 $`q`$ ，再交給 $`h_{nq}`$ 得 $`\bot`$ ，即 $`\neg p`$ 。

### 3.2 合取、析取與分配律對照

| 定理名稱 | 邏輯命題 | Lean 證明要點 | TeX 數學證明 |
| --- | --- | --- | --- |
| `and_comm` | $`p \land q \leftrightarrow q \land p`$ | 交換序對左右分量 `⟨h.right, h.left⟩` | 若 $`p \land q`$ ，則 $`q`$ 且 $`p`$ ，即 $`q \land p`$ ；反之亦然。 |
| `and_assoc` | $`(p \land q) \land r \leftrightarrow p \land (q \land r)`$ | 重新巢狀建構序對 | 由合取結合性，左右兩側皆等價於 $`p`$ 、 $`q`$ 、 $`r`$ 同時成立。 |
| `or_comm` | $`p \lor q \leftrightarrow q \lor p`$ | `Or.symm` 交換左右注入 | 若 $`p \lor q`$ ，分 $`p`$ 真與 $`q`$ 真兩種情況交換析取順序。 |
| `or_assoc` | $`(p \lor q) \lor r \leftrightarrow p \lor (q \lor r)`$ | `cases` 分解 `Or.inl` 與 `Or.inr` | 對三元析取做分情況討論，重新以左或右注入組合。 |
| `and_or_distrib_left` | $`p \land (q \lor r) \leftrightarrow (p \land q) \lor (p \land r)`$ | 反向用 `(em q).elim` 搭配 `Or.resolve_left` | 設 $`p`$ 且 $`(q \lor r)`$ 。依排中律分 $`q`$ 真或 $`\neg q`$ 真：若 $`\neg q`$ ，則由 $`q \lor r`$ 消去 $`q`$ 得 $`r`$ ，故得 $`p \land r`$ 。 |
| `or_and_distrib_left` | $`p \lor (q \land r) \leftrightarrow (p \lor q) \land (p \lor r)`$ | 反向用 `(em p).elim` 分 $`p`$ 與 $`\neg p`$ | 設 $`(p \lor q) \land (p \lor r)`$ 。若 $`p`$ 成立則得左析取；若 $`\neg p`$ 成立，則兩邊皆消去 $`p`$ 得 $`q`$ 與 $`r`$ ，即 $`q \land r`$ 。 |

---

## 4. 德摩根律與否定蘊含

在直覺主義邏輯中， $`\neg(p \lor q) \leftrightarrow \neg p \land \neg q`$ 不需排中律即可證明；但 $`\neg(p \land q) \leftrightarrow \neg p \lor \neg q`$ 與 $`\neg(p \to q) \leftrightarrow p \land \neg q`$ 則需要經典邏輯（排中律 / 雙重否定消去）。

### 4.1 `demorgan_and` 對照

* **Lean 實作**：
```lean
theorem demorgan_and {p q : Prop} : ¬ (p ∧ q) ↔ ¬ p ∨ ¬ q :=
  ⟨fun h => by
    cases em (¬ p) with
    | inl hnp => exact Or.inl hnp
    | inr hnp =>
      exact Or.inr fun hq =>
        h ⟨dne fun hnpp => hnp fun hp => hnpp hp, hq⟩,
   fun h hpq => by
    cases h with
    | inl hnp => exact hnp hpq.left
    | inr hnq => exact hnq hpq.right⟩

```


* **TeX 數學證明**：
* $`(\Rightarrow)`$ 假設 $`\neg(p \land q)`$ 。由排中律考慮 $`\neg p`$ 與 $`\neg\neg p`$ ：若 $`\neg p`$ 成立，則 $`\neg p \lor \neg q`$ 成立；若 $`\neg\neg p`$ 成立，假設 $`q`$ 成立，則由雙重否定消去得 $`p`$ ，從而得到 $`p \land q`$ ，與 $`\neg(p \land q)`$ 矛盾，故 $`\neg q`$ 成立，得 $`\neg p \lor \neg q`$ 。
* $`(\Leftarrow)`$ 假設 $`\neg p \lor \neg q`$ 且 $`p \land q`$ 同時成立。若 $`\neg p`$ 成立，與 $`p`$ 矛盾；若 $`\neg q`$ 成立，與 $`q`$ 矛盾。故 $`\neg(p \land q)`$ 成立。



### 4.2 `not_imp` 對照

* **Lean 實作**：
```lean
theorem not_imp {p q : Prop} : ¬ (p → q) ↔ p ∧ ¬ q :=
  ⟨fun h =>
    have hp : p := dne fun hnp => h fun hp => absurd hp hnp
    have hnq : ¬ q := fun hq => h fun _ => hq
    ⟨hp, hnq⟩,
   fun h hi => h.right (hi h.left)⟩

```


* **TeX 數學證明**：
* $`(\Rightarrow)`$ 假設 $`\neg(p \to q)`$ 。
1. 證 $`p`$ ：若 $`\neg p`$ 成立，則對任意 $`p`$ 皆可由爆炸原理推出 $`q`$ ，即 $`p \to q`$ ，與假設矛盾；由雙重否定消去得 $`p`$ 。
2. 證 $`\neg q`$ ：若 $`q`$ 成立，則常數函數 $`\_ \mapsto q`$ 給出 $`p \to q`$ ，與假設矛盾；故 $`\neg q`$ 。
合併得 $`p \land \neg q`$ 。


* $`(\Leftarrow)`$ 設 $`p \land \neg q`$ 且 $`f : p \to q`$ 。由 $`f(p)`$ 得 $`q`$ ，與 $`\neg q`$ 矛盾，故 $`\neg(p \to q)`$ 。



---

## 5. 量詞分配與 `¬∀x, P(x) ↔ ∃x, ¬P(x)`

### 5.1 全稱與存在分配律

* **`forall_and_distrib`**： $`(\forall x,\ p(x) \land q(x)) \leftrightarrow (\forall x,\ p(x)) \land (\forall x,\ q(x))`$ 。逐點取出左右分量或逐點組合序對即可，屬於構造性等價。
* **`exists_or_distrib`**： $`(\exists x,\ p(x) \lor q(x)) \leftrightarrow (\exists x,\ p(x)) \lor (\exists x,\ q(x))`$ 。透過 `Exists.elim` 解構見證者 $`x`$ 與證明，再分別套用 `Or.inl` 或 `Or.inr` 。

### 5.2 `not_forall` 對照

* **Lean 實作**：
```lean
theorem not_forall {α : Sort u} {p : α → Prop} :
    ¬ (∀ x, p x) ↔ ∃ x, ¬ p x :=
  ⟨fun h => by
    cases em (∃ x, ¬ p x) with
    | inl hex => exact hex
    | inr hnex =>
      exact absurd (fun x => dne fun hnp => hnex ⟨x, hnp⟩) h,
   fun ⟨x, hnp⟩ hall => hnp (hall x)⟩

```


* **TeX 數學證明**：
* $`(\Rightarrow)`$ 假設 $`\neg(\forall x,\ p(x))`$ 。由排中律對 $`\exists x,\ \neg p(x)`$ 分情況：若存在 $`x`$ 使得 $`\neg p(x)`$ ，命題直接得證；若 $`\neg(\exists x,\ \neg p(x))`$ ，則對任一 $`x`$ ，若 $`\neg p(x)`$ 成立便得到 $`\exists x,\ \neg p(x)`$ 的見證，產生矛盾，故由雙重否定消去得 $`p(x)`$ 。因 $`x`$ 為任意，得 $`\forall x,\ p(x)`$ ，與 $`\neg(\forall x,\ p(x))`$ 矛盾，故 $`\exists x,\ \neg p(x)`$ 成立。
* $`(\Leftarrow)`$ 若存在 $`a`$ 使得 $`\neg p(a)`$ ，且假設 $`\forall x,\ p(x)`$ 成立，則取 $`x = a`$ 得 $`p(a)`$ ，與 $`\neg p(a)`$ 矛盾，故 $`\neg(\forall x,\ p(x))`$ 成立。



---

## 6. Peano 公理對接（內建 `Nat`）

本模組將自然數的後繼非零與數學歸納法直接對接到 Lean 核心的 `Nat` 型別：

| 定理 | Lean 實作 | TeX 數學說明 |
| --- | --- | --- |
| **`succ_ne_zero`** | `theorem succ_ne_zero (n : Nat) : n + 1 ≠ 0 := Nat.succ_ne_zero n` | 對任意自然數 $`n \in \mathbb{N}`$ ， $`n + 1 \neq 0`$ （Peano 公理： $`0`$ 不是任何自然數的後繼）。 |
| **`peano_induction`** | `theorem peano_induction {P : Nat → Prop} (h0 : P 0) (hs : ∀ n, P n → P (n + 1)) : ∀ n, P n := Nat.rec h0 hs` | 若基底 $`P(0)`$ 成立，且對所有 $`n \in \mathbb{N}`$ 有 $`P(n) \implies P(n+1)`$ ，則對所有 $`n \in \mathbb{N}`$ 皆有 $`P(n)`$ 成立（由結構遞歸算子 `Nat.rec` 實現）。 |

```
