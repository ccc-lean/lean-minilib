# mini-lean-lib

[![CI](https://github.com/ccc-lean/lean-minilib/actions/workflows/ci.yml/badge.svg)](https://github.com/ccc-lean/lean-minilib/actions/workflows/ci.yml)

極小的 Lean 4 函式庫（「small mathlib」）：涵蓋邏輯、集合、代數、幾何、
微積分、機率統計六大領域的基本公理與定理。**不依賴 Mathlib**，只用 Lean core，
編譯產物小於 1 MB，適合教學、展示與離線驗證。

## 模組

| 模組 | 內容 | 公理數 |
|---|---|---|
| `Minilib.Logic` | 命題邏輯、量詞邏輯、Peano 包裝 | 1（排中律 `em`） |
| `Minilib.Set` | 謂詞式集合 `α → Prop`：併、交、補、差、映像、原像 | 0 |
| `Minilib.Algebra` | 群、環、交換環、域與基本定理 | 類別欄位 |
| `Minilib.Calculus` | 公理化實數（有序域＋Dedekind 完備性）、序引理、平方非負 | 3 |
| `Minilib.Geometry` | 座標點、距離平方、外積、共線 | 0 |
| `Minilib.ProbStat` | 機率空間公理、補集公式 | 類別欄位 |
| `Minilib.Polynomial` | 係數串列多項式、求值同態、因式定理 | 0 |
| `Minilib.Complex` | 複數 `⟨re, im⟩`：域結構、共軛、模平方 | 0 |

分層架構與路線圖見 [`doc/architecture.md`](doc/architecture.md)，
各層公理清單見 [`doc/axioms.md`](doc/axioms.md)，
已證明定理總覽見 [`doc/theorems.md`](doc/theorems.md)，
設計想法與證明方法的開發者指南見 [`doc/dev-guide.md`](doc/dev-guide.md)，
逐層設計導向的教程見 [`doc/tutorial.md`](doc/tutorial.md)。

## 使用

```lean
import Minilib

-- 檢查某定理依賴哪些公理
#print axioms Minilib.ProbSpace.p_compl
```

## 範例與測試

`Examples.lean` 逐模組示範用法（同時作為迴歸測試，編譯通過即所有範例成立）：

```sh
lake build Examples
```

內容包含：邏輯具體實例、`Nat` 上的集合運算、二元素群與包裝整數的
環實例撰寫、完備性公理套用於單元集、座標幾何、機率公理與補集公式，
以及 `#print axioms` 公理稽核。

## 建置

```sh
lake build
```

需求：Lean 4（見 `lean-toolchain`）。
