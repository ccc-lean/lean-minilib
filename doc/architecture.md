# minilib 架構與路線圖

## 目標

打造一個極小的形式化函式庫，涵蓋「邏輯、集合、代數、幾何、微積分、機率統計」六大領域的
基本公理與定理。設計原則：

1. **不依賴 Mathlib** —— 只用 Lean 4 core，讓編譯產物維持在數 MB 以內，
   可供純前端（WASM）Lean 檢查器離線驗證。
2. **公理明確** —— 每個領域的公理集中列出（見 `axioms.md`），使用者能清楚知道
   「驗證的依據是什麼」。
3. **分層依賴** —— 上層只依賴下層，方便取捨（只需要邏輯＋機率時不必載入微積分）。
4. **先簡單後難** —— 每層先放定義與可簡單證明的定理，重的證明（ε-δ、畢氏定理、Bayes）
   依需求再逐步補上。

## 分層結構與依賴關係

```
Logic  ─┬─ Set ─┬─ Calculus ─┬─ Geometry
        │       │            ├─ ProbStat
        │       │            └─ Complex
        └───────┴─ Algebra ──┘（Algebra 被 Calculus 使用）
                   └─ Polynomial（只依賴 Algebra）
```

| 模組 | 檔案 | 內容 | 現況 |
|---|---|---|---|
| Logic | `Minilib/Logic.lean` | 命題邏輯、量詞邏輯、Peano 包裝 | ✅ 已完成 |
| Set | `Minilib/Set.lean` | 謂詞式集合 `α → Prop`：併、交、補、差、映像、原像 | ✅ 基本完成 |
| Algebra | `Minilib/Algebra.lean` | 群、環、交換環、域類別與基本定理 | ✅ 基本完成 |
| Calculus | `Minilib/Calculus.lean` | 公理化 `Real`（有序域＋完備性）、序引理、平方非負 | 🚧 骨架（ε-δ 待補） |
| Geometry | `Minilib/Geometry.lean` | 座標點、距離平方、外積、共線 | 🚧 骨架（畢氏定理待補） |
| ProbStat | `Minilib/ProbStat.lean` | 機率空間公理、補集公式 | 🚧 骨架（Bayes 待補） |
| Polynomial | `Minilib/Polynomial.lean` | 係數串列多項式、求值同態、因式定理 | ✅ v0.24 |
| Complex | `Minilib/Complex.lean` | 複數域、共軛、模平方 | ✅ v0.24 |

各模組的公理清單見 [`axioms.md`](axioms.md)。

## 難度評估（由易到難）

| 領域 | 難度 | 說明 |
|---|---|---|
| 邏輯、集合 | ★ | 命題邏輯自然；集合用謂詞 `α → Prop` 表示，不需集合理論 |
| 代數 | ★★ | 群、環、域公理短；缺 `ring` 自動化時長證明較繁瑣 |
| 幾何 | ★★★ | 採座標化（以公理化實數為底），避免公理化歐氏幾何的巨大工作量 |
| 微積分 | ★★★★ | 實數直接以「有序域＋完備性」公理化，不從有理數構造；極限、導數逐步補 |
| 機率統計 | ★★★ | 先做有限／離散版本；連續版本依賴測度論，工作量接近微積分 |

## 路線圖

- [x] `Logic`：排中律公理 + 命題邏輯定理 + 量詞分配律
- [x] `Set`：基本運算與恆等式（德摩根、分配律、映像與原像）
- [x] `Algebra`：群（消去律、反元素唯一）→ 環 → 域
- [x] `Calculus`：有序域公理 + 完備性 + 序引理＋平方非負；之後補 ε-δ 極限、導數
- [x] `Geometry`：distSq 基本性質、外積、共線；之後補畢氏定理
- [x] `ProbStat`：P(∅)、P(Ω)、補集公式；之後補條件機率、Bayes
- [x] `README` 使用說明與 `#print axioms` 驗證清單
- [x] 工程基礎：`natCast` 與 `Real` 字面值、可逆引理 `@[simp]`、
  `autoImplicit false`、GitHub Actions CI
- [x] 均勻分佈模型 `uniformProbSpace`：`ProbSpace` 公理的具體模型

## 風險與對策

| 風險 | 對策 |
|---|---|
| 沒有 Mathlib 引理庫，證明比預期長 | 只挑選重要定理；自訂類別欄位加 `@[simp]` 減少手寫改寫 |
| 實數是最大瓶頸 | 直接公理化有序域＋完備性，絕不從 ℚ 構造 |
| 與 Mathlib 命名衝突 | 所有定義置於 `Minilib` 命名空間；未來可加對照表 |
| 自製 tactic 成本高 | 不自製 tactic；僅使用 core 的 `simp`、`omega`、`decide` |
