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

## 5. 現況與規劃（2026-12，v1.0 → v1.x）

### 現況

v0.25–v1.0 共約 75 版，每版一個主題、各自 commit。v1.0 時：

| 指標 | 數值 |
|---|---|
| 模組 | 37 個（另有 `Calculus`、`ProbStat` 兩個匯入彙總檔） |
| 函式庫行數 | 約 13,000（單檔 ≤ 1,000 行；比預估的 15,000–17,000 少） |
| 宣告 | 約 1,200 個（定理、定義、實例） |
| 公理 | 仍是 4 條（`em`、`Real`、有序域、完備性）＋類別欄位 |

各版內容見 [`changelog.md`](changelog.md)。v0.86–v1.0 依下表完成；唯一延後的是一般行列式的交錯性與乘法性
（依風險對策移到 v1.x 的擴充階段，見下方「v1.x：引入 tactic」）。

### v1.0 的定義

**v1.0 = 一個涵蓋大學數學主要領域、但每個領域只取「骨幹」的精簡框架。** 具體標準：

1. **領域覆蓋**：下表每一列至少有其「骨幹定理」，不再有整塊空白的領域。
2. **公理不變**：仍只有 4 條公理＋類別欄位；CI 對每個宣告做公理稽核。
3. **可讀性**：單檔 ≤ 1,000 行、單一證明 ≤ 120 行；總行數預估 15,000–17,000，不設上限。
4. **每個模組都有範例**（`Examples/`）、`theorems.md` 同步、`axioms.md` 列出每個模組。
5. **API 收斂**：命名依 `dev-guide.md` §7 全面檢查一次；v1.0 之後改名要走棄用流程。

### 領域覆蓋：現況與缺口

| 領域 | 已有骨幹 | v1.0 前要補的缺口 |
|---|---|---|
| 邏輯與集合論 | 命題／量詞邏輯、集合代數、Cantor、Knaster–Tarski、Schröder–Bernstein、Russell、鴿籠 | **可數性**（`ℕ × ℕ ≃ ℕ`、`ℤ` 可數） |
| 數論 | 算術基本定理、Bézout、CRT、費馬小定理、質數無限 | **Wilson 定理** |
| 群、環、域 | 群同態與核、環同態與理想、域只有平凡理想 | **Lagrange 定理**（有限群） |
| 線性代數 | `n×n` 矩陣環、2×2／3×3 行列式、Cramer、Cayley–Hamilton（2×2） | **一般 `n` 的行列式**與 `det(AB) = det A · det B` |
| 多項式 | 求值同態、因式定理、根數上界、奇次實根 | （v1.0 不再擴充） |
| 實分析 | 極限、導數、IVT／EVT／MVT、Taylor、L'Hôpital、數列、級數 | **`exp`／`log`／`sin`／`cos` 的完整理論**、**Riemann 積分與 FTC** |
| 拓撲 | 只有距離空間上的極限（`DistSpace`） | **度量拓撲**：開集、閉集、連續 ⇔ 開集原像為開、`[a, b]` 的緊緻性 |
| 微分方程 | 無 | **`f' = k·f` 的解唯一**（`exp` 理論的地基） |
| 多變數微積分 | 偏導、梯度、散度、旋度、Schwarz、全微分、鏈式法則 | （線積分與 Green 留到 v1.0 之後） |
| 幾何 | 座標幾何：畢氏、餘弦、Thales、Apollonius、外心 | （v1.0 不再擴充） |
| 複數 | 複數域、模長、平方根、二次方程 | （Euler 公式留到 v1.0 之後） |
| 機率統計 | 機率公理、Bayes、期望值、Markov、Chebyshev、二項分布 | **二項分布變異數**與 **Bernoulli 弱大數法則** |

### 版本規劃（v0.86–v1.0）

依賴順序：分析主線「ODE 唯一性 → `exp` → `log` → 三角函數」與「Riemann 積分 → FTC」互相獨立，
代數、拓撲、機率三條支線可穿插。大項目拆成數版，每版仍各自 commit。

| 版本 | 內容 | 模組 | 估計行數 |
|---|---|---|---|
| v0.86 ✅ | **Wilson 定理** `(p − 1)! ≡ −1 (mod p)`：用費馬小定理取模反元素，對「最大元素」歸納兩兩配對 | `NumberTheory` | 200–300 |
| v0.87 ✅ | **可數性**：Cantor 配對 `ℕ × ℕ → ℕ` 是雙射、`ℤ` 與 `ℕ` 一一對應、可數個可數集的併可數 | `SetTheory` | 150–250 |
| v0.88 ✅ | **`exp' = exp`**：對部分和沿 `t ↦ x + t·h` 用二階 Taylor 定理得一致的二次誤差界，再取極限（不需一般冪級數理論） | 新模組 `Exp` | 200–300 |
| v0.89 ✅ | **`exp` 的加法公式**、`exp(−x)·exp x = 1`、`exp > 0`、嚴格遞增（都由「導數為零 ⇒ 常數」）；**ODE 唯一性**：`f' = k·f` ⇒ `f(x) = f(0)·exp(kx)` | `Exp` | 200–300 |
| v0.90 ✅ | **`log`** 為 `exp` 的反函數、`log' = 1/x`、`log(xy) = log x + log y`、`log 1 = 0` | 新模組 `Log` | 200–350 |
| v0.91 ✅ | **三角函數**：`sin`、`cos` 以級數定義、`sin' = cos`、`cos' = −sin`（同 v0.88 的 Taylor 估計）、`sin² + cos² = 1`、加法公式（由 `y'' = −y` 的能量唯一性） | 新模組 `Trig` | 300–500 |
| v0.92 ✅ | **Riemann 積分（一）**：分割（起點＋遞增串列）、左端點 Riemann 和、局部估計、加細估計、兩個細分割的和相差 `≤ 2ε(b − a)`（共同加細用 core 的 `mergeSort`，免去上下和與 inf／sup） | 新模組 `Integral` | 250–350 |
| v0.93 ✅ | **Riemann 積分（二）**：等分分割、積分定義為等分 Riemann 和的極限（Cauchy）、任意細分割的和都趨近積分、線性、單調、對區間可加 | `Integral` | 300–500 |
| v0.94 ✅ | **微積分基本定理**（兩部分）、分部積分；`∫ exp`、`∫ cos` 為範例 | 新模組 `FTC` | 200–300 |
| v0.95 ✅ | **Lagrange 定理**：有限群以不重複的完整串列列舉、陪集與子群等大（左乘是排列）、對陪集聯集的大小強歸納；推論：質數階群的子群只有平凡子群與整個群 | 新模組 `FiniteGroup` | 120–200 |
| v0.96 ✅ | **一般行列式（一）**：沿第一列 Laplace 展開定義（自訂 `skip` 代替 Mathlib 的 `Fin.succAbove`）、每列線性、零列 ⇒ 0、下三角 ⇒ 對角線乘積、`det I = 1`、`det 2 = det2`、`det 3 = det3` | 新模組 `Det` | 200–300 |
| v0.97 ✅ | **一般行列式（二）**：第一行為零 ⇒ 0、上三角 ⇒ 對角線乘積、列的縮放。**交錯性與 `det(AB)` 依風險對策移到 v1.1（v1.x 規劃改為 v1.8–v1.9）**（Laplace 定義下的交錯性需要雙重和的配對消去，在一般交換環上不能用「`2S = 0 ⇒ S = 0`」） | `Det` | 80–120 |
| v0.98 ✅ | **度量拓撲**：`DistSpace` 上的開集（交、併）、開球、閉集、**連續 ⇔ 開集原像為開**；實數中閉區間是閉集、閉集含數列極限、**Heine–Borel**（聚點形式）、**緊集上的最大值定理** | 新模組 `Topology` | 250–350 |
| v0.99 ✅ | **二項分布變異數** `np(1 − p)`；**Bernoulli 弱大數法則** `P(\|X/n − p\| ≥ ε) ≤ p(1 − p)/(nε²)` | `DiscreteProb` | 200–300 |
| v1.0 ✅ | **發布**：命名全面檢查、文件定稿（README 領域地圖、`axioms.md` 每模組一節）、每模組範例齊全、`lakefile` 版本 `1.0.0` | 全部 | 整理為主 |

風險最高的是 v0.96–v0.97（一般行列式）。對策：

- v0.88 已用「部分和的 Taylor 估計」避開逐項微分；v0.91 的 `sin`／`cos` 沿用同一招。
- 一般行列式若 v0.97 的乘法性超過 700 行，改成先證「列運算對行列式的影響」，用列化簡證乘法性；
  仍做不完就讓 v1.0 只含定義、多線性、交錯性與轉置，乘法性移到 v1.1。

### v1.x：引入 tactic（2026-12 規劃）

v1.0 以前只用 core 的 `simp`／`omega`／`decide` 加自寫的 `ring_ac`。`ring_ac` 不做消去、
項數一多就逾時，很多證明充滿手寫的代數與不等式雜務（`ring_ac_cancel`、`generalize`、
一長串 `add_le_add`／`mul_lt_mul` 的組合）。v1.x 的特色是**引入 tactic**：

- 允許 core 的 `grind`、`omega`、`simp`，也允許 `import Lean` 寫自己的 tactic（只放在專門的 tactic 模組）。
- **仍不引入 Mathlib**；公理仍是 4 條。`grind` 的證明只多用 Lean 標準的 `Classical.choice` 等，都在稽核白名單內。
- 順序：**先簡化既有程式碼**（降低總行數，編譯時間不能變得太久），**再擴充數學內容**。
- 使用政策（何時用 `grind`、關鍵論證仍明寫、編譯時間上限）見 [`dev-guide.md`](dev-guide.md) §5.1。

```mermaid
flowchart LR
  G["v1.1 Grind 橋接"] --> S1["v1.2–v1.7 逐模組簡化"]
  S1 --> D["v1.8–v1.9 一般行列式"]
  S1 --> N["v1.10 Euler 定理"]
  S1 --> C["v1.11 複數指數"]
  D --> E["v1.12–v1.13 伴隨矩陣、轉置；v1.14–v1.15 Cayley–Hamilton"]
  S1 --> V["v1.16 線積分；v1.17+ Fubini 與 Green"]
```

**基準（v1.0）**：函式庫 12,983 行；乾淨重建 19.9 秒（牆鐘，8 核）、CPU 68.5 秒；
最慢的模組 `Matrix` 8.9 秒、`Geometry` 4.2 秒、`RealAnalysis` 3.5 秒、`Convex` 3.3 秒。
**編譯時間上限**：乾淨重建不超過基準的 1.5 倍（30 秒）。每版在 `changelog.md` 記錄行數與編譯時間的前後。

#### 簡化（v1.1–v1.7）

優先處理最冗長、最慢的部分。估計的減少量只是目標，實際數字記在 changelog。

| 版本 | 內容 | 模組 | 目標 |
|---|---|---|---|
| v1.1 ✅ | **`grind` 橋接**：`CommRing` → `Lean.Grind.CommRing`、`LinearOrderedField` → core 的線性序與有序環；範例、公理稽核、tactic 使用政策 | 新模組 `Grind` | 基礎建設 |
| v1.2 ✅ | **矩陣與行列式**：2×2／3×3 恆等式、`det2_mul`、`det3_mul` 改成 `simp only [...]; grind`；`detRows` 的多線性／交錯性引理保留為 API，但每條只剩一行；`sumFin_ite` 用 `Fin.lastCases` 重寫；去掉所有 `generalize` | `Matrix`、`Det` | 實測 −121 行；`Matrix` 8.9 → 1.2 秒；全庫 20.6 → 14.0 秒 |
| v1.3 ✅ | **複數與幾何**：`ring_ac_cancel` 的逐分量恆等式、`csqrt_mul_self`、逆畢氏定理、Apollonius、外心 | `Complex`、`Geometry` | 實測 −100 行；`Geometry` 4.2 → 0.6 秒；全庫 14.0 → 10.7 秒 |
| v1.4 ✅ | **實數、平方根、凸函數**的不等式雜務：`natCast` 引理、Archimedean、√2 存在性、Minkowski、算幾、凸性判準 | `Real`、`Sqrt`、`Convex` | 實測 −278 行（`Real` 492 → 259）；`Convex` 3.3 → 0.7 秒 |
| v1.5 ✅ | **ε-δ 雜務**：極限與連續的四則、Fermat、IVT、Rolle、MVT、Darboux、Heine–Cantor、數列、級數、壓縮映射 | `Limits`、`RealAnalysis`、`Sequence`、`Series`、`Contraction` | 實測 −548 行（`Limits` 823 → 567、`RealAnalysis` 814 → 583） |
| v1.6 ✅ | **`exp`／`log`／三角函數、Riemann 積分、FTC、`Topology.exists_max`** | `Exp`、`Log`、`Trig`、`Integral`、`FTC`、`Topology` | 實測只 −30 行：這些模組寫於 v0.88–v0.98，結構已緊湊；剩下的長證明（`rsum_refine`）主要是串列推理，`grind` 幫不上 |
| v1.7 ✅ | **其餘模組**：數論（`choose_absorb`、Bézout、CRT 去掉 `generalize`）、離散機率（`binom_var`、弱大數法則）、機率（`p_union` 45 → 10 行）、向量微積分、全微分、多項式；`Binomial`、`Polynomial` 改依賴 `Grind`。`ring_ac` 只剩 `Algebra`、`Order` 內部使用（兩者在 `Grind` 之前），保留 | 其餘 | 實測 −71 行 |

**簡化階段總結（v1.1–v1.7）**

| 指標 | v1.0 | v1.7 | 變化 |
|---|---|---|---|
| 函式庫行數 | 12,983 | 11,998 | −985（−7.6%；含新增的 `Grind` 模組 +163） |
| 乾淨重建（牆鐘，8 核） | 19.9 秒 | 8.4 秒 | −58% |
| 最慢的模組 | `Matrix` 8.9 秒 | `Limits` 1.9 秒 | |
| `ring_ac` 使用處 | 254 | 29（只在 `Algebra`、`Order`） | |

總行數只降 7.6%，因為 v0.86 以後的模組本來就緊湊、定義與敘述佔了大半；
但**長證明**縮短很多：`IVT` 112 → 38 行、`rolle` 115 → 40、`fermat` 103 → 30、`archimedean` 71 → 20、
`sqrt2_not_lt` 75 → 15、`pythagoras_converse` 37 → 5、`p_union` 45 → 10。
編譯時間主要省在大型代數展開（`Matrix`、`Geometry`）：`grind` 的環正規化比 `ring_ac` 的 simp 有序改寫快得多。

不改的：`Order`（在 `Grind` 之前，是橋接本身的依據）、`Algebra`（`ring_ac` 的家）、
本庫文件明說「不用任何公理」的定理（例如 `SetTheory` 的可數性配對，見 `axioms.md` §3.5）。

#### 擴充（v1.8 起）

| 版本 | 內容 | 模組 | 前置 | 估計行數 |
|---|---|---|---|---|
| v1.8 ✅ | **一般行列式的交錯性**：兩列相同 ⇒ `det = 0`、交換兩列變號、列運算不變。前兩列相同時沿第 0、1 列展開兩次，雙重和依 `(j, l) ↔ (l, j)` 配對相消（`sumFin_sumFin_antisymm`），任意交換環（含特徵 2）都成立。轉置不變在 v1.13 完成 | `Det` | v1.2 | 實測 +248 行 |
| v1.9 ✅ | **`det(AB) = det A · det B`**：證明多線性交錯函數由 `D(I)` 決定（展開第 0 列、列運算清掉一行、歸納到子式；符號由 `j` 次交換得 `(−1)ʲ`），再套用到 `A ↦ det(AB)`。不需要排列與 Leibniz 公式 | 新模組 `DetMul` | v1.8 | 實測 325 行 |
| v1.10 ✅ | **Euler 定理** `a^φ(n) ≡ 1 (mod n)`：`k ↦ a·k mod n` 是與 `n` 互質剩餘的排列（core 的 `List.Perm`；反函數用 Bézout 的模反元素），乘積比較後消去；`φ(p) = p − 1`，費馬小定理成為特例 | `NumberTheory` | — | 實測 +143 行 |
| v1.11 ✅ | **複數指數**：`cexp z = e^{Re z}(cos Im z + i sin Im z)`、**加法公式**、`cexp ≠ 0`、在實軸上是 `exp`、**Euler 公式** `e^{iy} = cos y + i sin y`、`\|e^{iy}\| = 1`、`\|e^z\| = e^{Re z}`、**De Moivre**、`cis` 是 `z' = i·z`、`z(0) = 1` 的唯一解（能量法）。極座標（輻角）需要 `π` 與 `cos` 的零點，移到之後 | 新模組 `CExp` | v0.91 | 實測 138 行 |
| v1.12 ✅ | **伴隨矩陣**（Cayley–Hamilton 的前置）：沿任意列的 Laplace 展開、`adj A`、`A · adj A = det A · I`、域上可逆 ⇔ `det A ≠ 0`。原計畫的特徵多項式需要「多項式係數的矩陣」，而 `Poly` 沒有正規化、不是環，所以先做這一步 | 新模組 `Adjugate` | v1.9 | 實測 163 行 |
| v1.13 ✅ | **轉置不變** `det Aᵀ = det A`：行的多線性、相鄰兩行相同 ⇒ 0、交換相鄰兩行變號（都對 `n` 歸納），再用 v1.9 的唯一性；推論沿行展開、`adj A · A = det A · I`、域上右反矩陣也是左反矩陣 | 新模組 `Transpose` | v1.12 | 實測 289 行 |
| v1.14 ✅ | **形式冪級數環** `PS R := ℕ → R`：卷積乘法、交換環實例（結合律化成三重和）、單項式平移、`C` 是環同態、次數上界。給 Cayley–Hamilton 一個「多項式係數」的交換環，避開 `Poly` 沒有正規化的問題 | 新模組 `PowerSeries` | — | 實測 337 行 |
| v1.15 ✅ | **特徵多項式與一般 Cayley–Hamilton**：`χ = det(tI − A)` 在 `PS R` 上；`(tI − A)·adj(tI − A) = χ·I` 逐係數比較得 `B_{k−1} − A B_k = c_k I`，伸縮和給出 `Σ c_k Aᵏ = −A^{N+1} B_N`，再由次數上界（`adj` 的次數 `≤ n − 1`）得 `χ(A) = 0` | 新模組 `CayleyHamilton` | v1.13、v1.14 | 實測 176 行 |
| v1.16 ✅ | **線積分與梯度定理**：`∫_γ F·dr`、線性、`∫_γ ∇φ·dr = φ(γ(b)) − φ(γ(a))`、保守場環路積分為零、與路徑無關 | 新模組 `LineIntegral` | v0.94 FTC、v0.39 曲線鏈式法則 | 實測       90 行 |
| v1.17+ | **矩形上的二重積分、Fubini、Green 定理**：二重積分取累次積分，需要「含參數積分的連續性」與 Fubini（連續函數），Green 才能把 `∬ Qₓ` 與 `∬ P_y` 放在同一個積分順序 | 新模組 | v1.16 | 400–600，分 2 版 |
| 之後 | **代數基本定理**（d'Alembert 最小模論證） | 新模組 | 拓撲、三角函數、複數指數 | 600–1,000 |

#### 重新評估：有了 tactic 之後

| 項目 | v1.0 的決定 | 重新評估 |
|---|---|---|
| 測度論、Lebesgue 積分 | 不做 | **仍不做。** 測度論的難處在概念層（σ-代數、可數可加、外測度與 Carathéodory 延拓、廣義實數），不是代數或不等式雜務；`grind` 幫不上大忙，規模仍是數千行，與「精簡」定位不符 |
| 強大數法則 | 不做 | 仍不做（需要測度論） |
| 中央極限定理（de Moivre–Laplace） | 先不做 | **v1.7 實測後：仍先不做。** 不等式雜務型的長證明縮短 50–70%，估計可降到 1,000–1,500 行；但它還需要瑕積分與 Gauss 積分（Wallis）兩塊新的分析地基，排在擴充清單之後，v1.13 之後再評估 |

### 不做

| 項目 | 理由 |
|---|---|
| 測度論、Lebesgue 積分 | 與「精簡」定位不符；機率維持有限／離散模型（v1.x 重新評估後維持，見上） |
| 強大數法則（SLLN） | 「幾乎處處收斂」需要無窮乘積機率空間與可數可加性（Borel–Cantelli），即測度論；弱大數法則（v0.99）已涵蓋有限模型能說的部分 |
| 從 ℚ 構造實數 | 實數直接公理化，公理透明即可 |
| Mathlib 相容層 | 本庫刻意不依賴 Mathlib；只在 `dev-guide.md` 維護名稱對照表 |

### 歷史：階段 F（平面向量微積分，v0.36–v0.39）

| 層 | 內容 | 狀態 |
|---|---|---|
| 1 | 平面曲線導數、內積乘積法則、圓的切線垂直半徑 | ✅ v0.36 |
| 2 | 偏導數、梯度、散度、旋度、Schwarz 定理 | ✅ v0.37 |
| 3 | 全微分、C¹ 判準、曲線上的鏈式法則（前置：v0.38 `Limits` 泛型化） | ✅ v0.39 |
| 4 | 線積分、二重積分、Green／Stokes | v1.0 之後（見上文） |
