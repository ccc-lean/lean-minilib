
# README.md — Minilib 形式化說明文件目錄

本目錄收錄 `Minilib` 各模組的程式解說與 Lean 4／TeX 數學證明對照文件，採用標準 GitHub Markdown 格式，支援 TeX 數學公式與 Mermaid 流程圖。

## 文件清單

* **[`overview.md`](https://www.google.com/search?q=./overview.md)** — **整體架構與公理依賴總覽**：說明五個核心模組的分層依賴、公理與定理分佈、跨模組數學主線及文件索引。
* **[`Logic.md`](https://www.google.com/search?q=./Logic.md)** — **`Minilib.Logic` 命題邏輯與一階邏輯核心**：解說 `em` 公理、`by_contra`、`dne`、`not_not`、蘊含／合取／析取分配律、德摩根律、 `not_forall` 與 Peano 公理對接。
* **[`Set.md`](https://www.google.com/search?q=./Set.md)** — **`Minilib.Set` 謂詞式集合**：解說 `Set α := α → Prop`、集合外延性 `ext`、冪等／單位／吸收／交換／結合／分配律、補集與德摩根律、映像與原像性質。
* **[`Algebra.md`](https://www.google.com/search?q=./Algebra.md)** — **`Minilib.Algebra` 群、環、域最小層級**：解說 `0`／ `1` 字面值、 `npow`、 `Monoid`、 `Group` 消去與反元素性質、 `Ring`／ `CommRing` 運算恆等式與 `Field` 除法性質。
* **[`Calculus.md`](https://www.google.com/search?q=./Calculus.md)** — **`Minilib.Calculus` 公理化實數與分析基礎**：解說 `Real`、線性有序域與 `completeness` 公理、 `natCast` 嵌入、 `archimedean`、 `exists_lt_of_sup`、 `sqrt2_exists` 與絕對值／三角不等式。
* **[`Geometry.md`](https://www.google.com/search?q=./Geometry.md)** — **`Minilib.Geometry` 座標化平面幾何**：解說 `Point`、 `distSq`、內積 `dot`、外積 `cross`、共線性 `collinear`、畢氏定理、平行四邊形定律、逆畢氏定理、縮放與中點性質。
* **[`ProbStat.md`](https://www.google.com/search?q=./ProbStat.md)** — **`Minilib.ProbStat` 有限機率空間與離散統計**：解說 `ProbSpace` 公理、補集律、單調性、容斥公式、條件機率、Bayes 定理、全機率公式、均勻分佈模型 `uniformProbSpace`、獨立性與 Markov／Chebyshev 不等式。
