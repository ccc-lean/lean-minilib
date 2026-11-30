# mini-lean-lib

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

詳細設計見 [`doc/design.md`](doc/design.md)，各層公理清單見 [`doc/axioms.md`](doc/axioms.md)。

## 使用

```lean
import Minilib

-- 檢查某定理依賴哪些公理
#print axioms Minilib.ProbSpace.p_compl
```

## 建置

```sh
lake build
```

需求：Lean 4（見 `lean-toolchain`）。
