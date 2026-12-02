# minilib 路線圖（2026-12 重新規劃，v0.24 之後）

這份文件盤點專案目前的狀況，找出問題，再排出接下來的工作順序。
已完成的版本見 [`changelog.md`](changelog.md)。

---

## 1. 現況盤點（v0.24 實測）

| 指標 | 數值 | 備註 |
|---|---|---|
| 函式庫行數 | 約 5,000 行（8 個模組） | `Calculus.lean` 一檔 2,317 行，佔 **45%** |
| 定理數 | 465 條（v0.25 公理稽核實測） | 無 `sorryAx` |
| 公理 | 4 條（`em`、`Real`、有序域、完備性）＋類別欄位 | 一直守住，是本庫最大的資產 |
| 編譯產物 `.olean` | **3.6 MB** | 當時 README 宣稱「小於 1 MB」，已不成立（v0.25 修正） |
| 最長證明 | `EVT` 182 行、`sqrt2_exists` 155 行、`continuousOn_bddAbove` 132 行 | 都是手寫 `rw` 長鏈（`scripts/budget.sh` 實測） |
| 測試 | `Examples.lean` 編譯成功即通過；CI 只跑 `lake build Examples` | 沒有自動化的公理稽核 |

### 做得好的地方（要保留）

- **公理透明**：4 條公理，每層的公理都寫在檔頭與 `axioms.md`。
- **分層清楚**：上層只依賴下層，`Polynomial` 只依賴 `Algebra`。
- **招牌定理有份量**：Bayes、畢氏、√2、IVT／EVT／MVT、複數域、因式定理。
- **文件多**：教程、開發者指南、問答都有。

### 問題（依嚴重程度排序）

1. **信任機制靠人工。** 「零 `sorry`、只用 4 條公理」只靠人眼看
   `#print axioms` 的輸出，CI 沒有把關。這是本庫的核心承諾，必須自動化。
2. **文件與事實不符。**
   - 「編譯產物 < 1 MB」不成立（實測 3.6 MB），README、dev-guide、教程都這樣寫。
   - 舊 `architecture.md` 仍把 Calculus／Geometry／ProbStat 標為「🚧 骨架（待補）」。
   - `axioms.md` 說「條件機率、Bayes 等為待補定理」；`dev-guide.md` 說「尚無具體實例」。
   - `lakefile.toml` 版本仍是 `0.1.0`，`Main.lean` 的訊息停在 v0.2。
3. **`Calculus.lean` 太大，名稱也不對題。** 裡面其實有四塊：
   泛型有序域引理（不需 `Real`）、實數公理與 √2、ε-δ 極限／導數／連續（泛型）、
   實分析大定理（需要完備性）。全部擠在一個檔裡，看不出
   「哪些定理真正用到完備性」——而這正是公理透明最該讓讀者看見的事。
4. **證明工程成本高。** 沒有 `ring`／`linarith`，長證明都是手寫 `rw` 鏈。
   v0.24 的 `ring_ac` 已經證明「小型正規化 tactic」很有效（複數域的環公理每條只要一行），
   但舊證明還沒用上，`ring_ac` 也還不會消去 `x + -x`。
5. **有重複定義。** `Point.sq` 與 `Ring.sq` 重複，`Point.sq_eq_zero` 與 `Field.sq_eq_zero` 重複。
6. **「極小」沒有量化的界線。** 沒有行數或產物大小的預算，只能靠自律。
7. **舊 `roadmap.md` 混合了歷史與計畫**（228 行），未來方向被歷史紀錄淹沒；另有幾份過時或內部用的文件。

---

## 2. 原則（重申並量化）

1. **公理透明是第一優先**，而且要由 CI 自動把關，不靠人工。
2. **架構清楚、容易閱讀**（2026-12 起取代原本的「總行數 8,000 行」上限）：
   總行數**不設上限**，只要模組分得清楚、每一塊都讀得懂。具體規則：

   | 規則 | 標準 | 理由 |
   |---|---|---|
   | 公理 | 4 條＋類別欄位，**不再增加** | 公理透明 |
   | 依賴方向 | 上層只依賴下層，沒有循環；新主題開新模組 | 讀者可以只讀需要的那幾層 |
   | 模組檔頭 | 寫明內容、新增的公理、依賴哪些層、刻意不做什麼 | 打開檔案就知道它在做什麼 |
   | 單一檔案 | ≤ 1,000 行，接近時依主題拆分（彙總檔保留舊的 `import`） | 一個檔案一個主題 |
   | 單一證明 | ≤ 120 行，超過就抽出有名字的引理 | 長證明難讀，也難重用 |
   | 總行數 | 只記錄，不設限 | 規模由架構控制，而不是由數字控制 |

3. **先整理，再擴充。** 新數學只在「工程整頓」完成後才加。
4. **擴充的標準**：簡單 × 重要 × **與既有層接軌**（優先選能把兩層接起來的定理）。

---

## 3. 階段規劃

```mermaid
flowchart LR
  A["A 信任與文件<br/>v0.25"] --> B["B 拆分 Calculus<br/>v0.26"]
  B --> C["C 證明壓縮<br/>v0.27"]
  C --> D["D 數學擴充<br/>v0.28+"]
  A --> E["E 文件體系<br/>（並行）"]
```

### 階段 A：信任與文件修正（v0.25，✅ 完成）

工作量小，但直接關係到本庫的承諾。

- [x] **自動公理稽核**：`scripts/AxiomAudit.lean`，
  對 `Minilib` 的**每一條**定理跑 `#print axioms`（v0.33 起也含定義與實例），只要出現
  `sorryAx` 或白名單以外的公理就讓 CI 失敗。
  白名單：`propext`、`Quot.sound`、`Classical.choice`、`Minilib.em`、`Minilib.Real`、
  `Minilib.instLinearOrderedFieldReal`、`Minilib.completeness`。
- [x] **CI 改成 `lake build`**（建全部目標，不只 `Examples`），並加上預算檢查
  （`scripts/budget.sh`：行數、`.olean` 大小）。超過預算時先警告，不擋 merge。
- [x] **修正不實文件**：`.olean` 大小改成實測值、
  `axioms.md` 與 `dev-guide.md` 的過時句子、`lakefile.toml` 版本號、`Main.lean` 訊息。
- [x] **文件整併**：刪除 `architecture.md`（模組表與依賴圖併入 README）、
  `limits-design.md`（設計決策併入 `dev-guide.md`）、`prompts.md`、`tools.md`（併入 README）；
  路線圖與版本歷史分成 `roadmap.md`／`changelog.md`。
- [x] **消除重複**：`Geometry` 改用 `Ring.sq`、`Field.sq_eq_zero`，刪掉 `Point.sq*`。

**完成標準**：CI 綠燈且包含公理稽核；`grep` 不到「待補／🚧／< 1 MB」這類過時說法。

### 階段 B：拆分 `Calculus.lean`（v0.26，✅ 完成）

純搬移，不改任何定理敘述；靠階段 A 的稽核確認拆分前後每條定理的公理依賴完全相同。

```mermaid
flowchart TD
  Algebra --> Order["Order.lean<br/>泛型有序域：序引理、abs、min/max、half<br/>（零公理）"]
  Order --> Real["Real.lean<br/>Real 公理、natCast、Archimedean、√2"]
  Order --> Limits["Limits.lean<br/>TendsTo、導數、連續（泛型 F）"]
  Real --> RA["RealAnalysis.lean<br/>IVT、EVT、Fermat、Rolle、MVT<br/>（唯一用到 completeness 的地方）"]
  Limits --> RA
```

- [x] `Minilib/Calculus.lean` 保留為**匯入彙總檔**（import 上面四個），既有使用者不受影響。
- [x] 每個新檔頭寫明「本檔新增哪些公理、哪些定理用到完備性」。
- [x] `ProbStat.lean`（938 行）已於 v0.77 拆成 `Prob`（機率公理、Bayes、獨立性）、`Stats`（有限統計，不依賴機率）、
  `DiscreteProb`（均勻模型、n-ary 全機率、期望值、Markov、Chebyshev；依賴前兩者），`ProbStat` 保留為彙總檔。
  848 條定理的公理依賴逐條不變。
- [x] `Geometry`／`ProbStat`／`Complex` 改為只匯入 `Minilib.Real`（它們都不需要極限）。

實測：拆分前後 464 條定理的公理依賴逐行相同；最大檔案 864 行（`ProbStat`）。

**完成標準**：每個檔案 ≤ 1,000 行；拆分前後公理稽核輸出逐行相同。

### 階段 C：證明工程與壓縮（v0.27，✅ 完成）

- [x] **`ring_ac` 消去**：實驗確認 simp 的有序改寫不會把 `t` 和 `-t` 排在一起，
  所以消去規則無效；真正的正規化器需要 `import Lean`（會讓每個下游模組載入整個 Lean 環境，
  違反極小原則），**決定不做**。改為 `ring_ac_cancel t`／`ring_ac_cancel_left t`：
  由使用者指出要消去的項，巨集自動補上 `t + -t` 再 `ring_ac`。
  已用在 `Complex.normSq_mul`、`Complex` 的 `mul_inv_cancel`、`Poly.eval_eq_divLin`。
- [x] **小型序 tactic**：評估後決定不做（見 §5）。
- [x] **重寫超標證明**：實測只有 3 條超過 120 行（v0.24 時目測的 6 條是粗估）。
  - `continuousOn_bddAbove`（132 行）與 `EVT`（182 行）重複同一段 sup 延拓論證 →
    抽出 **`bound_extend`**（有界延拓原理），兩者各剩約 10 與 30 行。
  - `sqrt2_exists`（155 行）→ 拆成 `sqrt2_not_lt`、`sqrt2_not_gt` 兩步。
  - `Order` 新增 `lt_add_of_pos`、`abs_sub_self_lt`、`abs_sub_lt_of_mem`。

實測：`RealAnalysis` 631 → 397 行（−37%），函式庫總行數 4,965 → 約 4,770；
所有既有定理的公理依賴不變。原訂「`Calculus` 系列 −20%」只達成約 −10%，
其餘長證明（`rolle` 等）未超過 120 行，不為壓行數而重寫。
附帶發現：`sqrt2_not_lt`／`sqrt2_not_gt` 本身**不需要完備性**，完備性只用在取 sup。

### 階段 D：數學擴充（v0.28 起，依「簡單 × 重要 × 接軌」排序）

| 順序 | 項目 | 為什麼重要 | 接起哪些層 | 估計行數 |
|---|---|---|---|---|
| D1 ✅ v0.28 | **非負實數開方** `sqrt`（把 `sqrt2_exists` 一般化成 `∀ a ≥ 0, ∃! r ≥ 0, r² = a`） | 解鎖距離、模長、求根公式 | Real → Geometry、Complex | 150 |
| D2 ✅ v0.28 | `Complex.abs`、`Geometry.dist`、三角不等式 | 「距離平方」的權宜之計終於可以升級 | Complex、Geometry | 120 |
| D3 ✅ v0.29 | **多項式 ↔ 微積分橋接**：`continuousAt_eval`、形式導數 `derivPoly` 與 `HasDerivAt (eval p)` | 多項式第一次和分析接軌；所有多項式都可微 | Polynomial → Limits | 120 |
| D4 ✅ v0.29 | **奇次實多項式必有實根**（D3＋IVT） | 招牌定理，而且直接消費 IVT | Polynomial、RealAnalysis | 100 |
| D5 ✅ v0.30 | 多項式第二波：真次數（去掉尾端 0）、**域上 n 次多項式至多 n 個根** | 補齊多項式的基本面 | Polynomial、Algebra | 150 |
| D6 ✅ v0.30 | 二次方程求根公式（實係數，判別式 ≥ 0；複數版用 D1） | 教學價值高 | D1、Complex、Polynomial | 80 |
| D7 ✅ v0.31 | 數列極限與**單調收斂定理**（由完備性） | 級數、`exp` 的前置；分析基本功 | RealAnalysis | 200 |

合計約 900 行。

實作備註：
- D5 沒有另做「去掉尾端 0」的正規化次數，而是把多項式寫成 `q ++ [k]`（`k ≠ 0`），
  次數就是 `q.length`；D4 也用同一種寫法。
- D6 只做實係數、判別式 ≥ 0 的版本；複數版需要複數開方，暫不做。

**繼續暫緩**：Riemann 積分與 FTC（工作量大，宜獨立成一組模組規劃）、代數基本定理 FTA、測度論。
D7 完成後再重新評估 FTC。

### 階段 E：文件體系（v0.32，✅ 完成）

- [x] `roadmap.md` 拆成 **`changelog.md`**（版本歷史）與精簡的 `roadmap.md`（只放未來工作）——v0.25 完成。
- [x] `theorems.md` **由原始碼自動產生**（`scripts/gen_theorems.py`，名稱＋docstring 首行），
  CI 以 `--check` 確認與原始碼同步（原人工清單寫「約 180 條」，實際 465 條）。
- [x] `tutorial.md` 新增第 8 章「擴充：多項式、複數、平方根與數列」（Lean ↔ TeX 對照）。
  初稿由便宜模型（agge／MiniMax）產生，Lean 片段逐行比對原始碼、內容人工審閱修正。
- [x] `prompts.md`、`tools.md` 已刪除或併入 README（v0.25）。

---

## 4. 衡量指標

每個版本發布時，在 `changelog.md` 記錄下列指標：

| 指標 | 目標方向 |
|---|---|
| 公理稽核（CI） | 永遠綠燈 |
| 最大檔案 ／ 最長證明 | 不超過 §2 的上限 |
| 總行數 | 只記錄趨勢 |
| `.olean` 總大小 | 記錄趨勢，避免暴增 |
| 招牌定理數 | 只增不減 |
| 文件過時句子數（grep 待補／🚧） | 0 |

---

## 5. 現況與下一步（2026-12，v0.77 之後）

### 現況

v0.25–v0.77 共約 50 版，每版一個主題、各自 commit。目前：

| 指標 | 數值 |
|---|---|
| 模組 | 27 個（另有 `Calculus`、`ProbStat` 兩個匯入彙總檔） |
| 函式庫行數 | 約 9,800（最大檔案 814 行） |
| 定理 | 848 條，另有 285 個定義／實例／結構 |
| 公理 | 仍是 4 條（`em`、`Real`、有序域、完備性）＋類別欄位 |

各版內容見 [`changelog.md`](changelog.md)。

### 下一輪：短而有價值（v0.78–v0.86）

每版一個主題、各自 commit；順序依「先工程、再簡單 × 重要 × 接軌」。

| 版本 | 內容 | 模組 | 估計行數 |
|---|---|---|---|
| v0.78 ✅ | **工程**：`Examples.lean`（1,069 行，已超過單檔上限）依模組拆成 `Examples/` 目錄；`budget.sh` 也檢查範例檔 | `Examples/` | 搬移為主 |
| v0.79 ✅ | **組合恆等式**：`Σ C(n, k) = 2ⁿ`、`C(n, k) = C(n, n − k)`；**Russell 悖論**（不存在「所有不屬於自己的集合」的集合） | `Binomial`、`Logic` | 60–80 |
| v0.80 ✅ | **鴿籠原理**：`Fin n → Fin m` 單射 ⇒ `n ≤ m`（有限基數的第一塊） | 新模組 `Finite` | 80–120 |
| v0.81 ✅ | **2×2 Cramer 法則**；**三角形外心存在**（三點不共線 ⇒ 有點到三頂點等距） | `Matrix`、`Geometry` | 60–100 |
| v0.82 ✅ | **比值判別法（極限形式）**：`\|aₙ₊₁/aₙ\| → L < 1` ⇒ 收斂（推廣既有的 1/2 版本） | `Series` | 80–120 |
| v0.83 ✅ | **二項分布的期望值** `np`（用二項式定理） | `DiscreteProb` | 100–150 |
| v0.84 ✅ | **環同態與理想**：核是理想、單射 ⇔ 核平凡（仿 `GroupHom`） | 新模組 `RingHom` | 80–100 |
| v0.85 ✅ | **3×3 行列式乘法性**：先證列的多線性與交錯性——一般行列式理論的試點 | `Matrix` | 150–250 |
| v0.86 | **Wilson 定理** `(p − 1)! ≡ −1 (mod p)`（用 Bézout 取模反元素，兩兩配對） | `NumberTheory` | 150–250 |

### 再下一輪：中型專案（每項先寫設計，再分版）

| 專案 | 前置 | 估計行數 | 說明 |
|---|---|---|---|
| **`exp` 的加法公式與 `exp' = exp`** | `Series` | 400–700 | 路線一：級數乘積（Mertens）＋逐項微分。路線二：先證「`f' = f`、`f(0) = 1` 的解唯一」（MVT），再由級數得到 `exp' = exp`，加法公式由唯一性推出。先評估路線二 |
| **Riemann 積分與 FTC** | Heine–Cantor（✅）、`interval_induction`（✅） | 1,200–1,800 | 分割、上下和、細分、連續 ⇒ 可積、FTC 兩部分；拆成 `Integral`、`FTC` 等模組 |
| **有限集合與 Lagrange 定理** | v0.80 鴿籠原理 | 300–500 | 有限集合基數、陪集分割、`\|H\|` 整除 `\|G\|` |
| **一般 `n` 的行列式** | v0.85 的 3×3 試點 | 800–1,500 | 排列與符號、交錯多線性、`det(AB) = det A · det B`、`A·adj(A) = det(A)·I` |

### 暫緩或不做

| 項目 | 理由 |
|---|---|
| 線積分、二重積分、Green／Stokes（向量微積分第 4 層） | 需先完成 Riemann 積分；之後再評估 |
| 代數基本定理（FTA） | 需複分析或實封閉域理論，工作量大 |
| 測度論、從 ℚ 構造實數、Mathlib 相容層 | 與本庫定位不符：實數直接公理化、不依賴 Mathlib |

### 歷史：階段 F（平面向量微積分，v0.36–v0.39）

| 層 | 內容 | 狀態 |
|---|---|---|
| 1 | 平面曲線導數、內積乘積法則、圓的切線垂直半徑 | ✅ v0.36 |
| 2 | 偏導數、梯度、散度、旋度、Schwarz 定理 | ✅ v0.37 |
| 3 | 全微分、C¹ 判準、曲線上的鏈式法則（前置：v0.38 `Limits` 泛型化） | ✅ v0.39 |
| 4 | 線積分、二重積分、Green／Stokes | 暫緩（見上表） |
