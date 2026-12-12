# 純數學各領域的覆蓋盤點（v1.199 改寫）

minilib 目前 **240 個模組、56,225 行**（`Minilib/*.lean`），
公理稽核涵蓋 3,654 條定理＋1,547 個定義／實例／結構（951 個用到完備性），
無 `sorry`、無白名單外公理。本表對照 `roadmap-v2.md` §2 的 16 個領域，
標出「已有地基」「部分」「沒有」；判斷依據是 `theorems.md` 與 README 模組表。

## 已有地基（v2.0 目標大致完成）

| 領域 | 已有的內容（代表模組） |
|---|---|
| 邏輯、集合論 | 命題邏輯、Cantor、Schröder–Bernstein、Knaster–Tarski、**Zorn 引理、良序定理、超限歸納**（`Zorn`） |
| 數論 | 算術基本定理、Fermat／Euler／Wilson、二平方和、**原根**、**二次互反律**、**四平方和**、**`φ` 乘法性與 Möbius 反演**、**Bertrand 假設**、**`π` 無理**、`Hₙ` 非整數、畢氏三元數分類 |
| 組合、圖論 | 二項式、Catalan、鴿籠、**握手定理、樹邊數、Euler 迴路判準**（`Graph`）、**Hall 婚配、`R(3,3) = 6`**、Burnside 引理 |
| 群論 | Lagrange、元素的階、循環群、同態、**正規子群、商群、第一同構定理**、**群作用與軌道–穩定子**、**Cauchy 定理**、**Sylow 第一定理**、**對稱群與符號** |
| 線性代數 | 行列式、Cayley–Hamilton、特徵多項式、特徵值存在、**Gauss 消去、秩–零化度**、**Cramer 法則、Vandermonde 行列式**、**Gram–Schmidt**、**實對稱矩陣譜定理** |
| 實分析 | 極限到 Riemann 積分、Taylor、Stirling、冪級數逐項微積分、Leibniz `π/4`、**Weierstrass 逼近**、**Arzelà–Ascoli**、反函數定理（`ℝ`） |
| 測度與積分 | σ-代數、Carathéodory、`[0,1]` Lebesgue 測度、可測函數、**Lebesgue 積分、單調／控制收斂、與 Riemann 一致** |
| 泛函分析 | 賦範空間、Banach 壓縮映射、絕對收斂級數、有界算子 Banach 空間、**Baire 範疇**、一致有界、開映射 |
| Hilbert 空間 | 內積、Cauchy–Schwarz、Bessel、最佳逼近、閉凸集最近點、正交投影、**Riesz 表示**、Parseval |
| Fourier 分析 | 正交性、Bessel、Riemann–Lebesgue、Dirichlet／Fejér 核、**Basel `ζ(2) = π²/6`** |
| 複變函數 | 全純、路徑積分、Goursat、**Cauchy 積分公式**、**Liouville**、最大模 |
| 拓樸 | 一般拓樸、緊緻、連通、乘積與商、道路連通、度量序列緊緻、Urysohn（度量）、**基本群是群** |
| ODE | **Picard–Lindelöf**（存在唯一、迭代一致收斂）、**Grönwall**、連續依賴、二階常係數線性方程解空間 |
| 機率、隨機過程 | SLLN、CLT（Bernoulli）、隨機漫步、**條件期望（有限）**、鞅、**選擇停止**、賭徒破產、**Doob 極大不等式**、Markov 鏈穩態（`2×2`） |

## 部分（地基有，v2.0 目標未齊）

| 領域 | 已有 | 缺少的核心 |
|---|---|---|
| 環、體、Galois | 理想、多項式、商環、CRT（環版）、`ℤ[i]` Euclid 環且為 PID、體擴張次數與塔律、尺規作圖不可能 | PID ⇒ UFD（`ℤ`、`ℤ[i]`、`F[x]` 的唯一分解）、Galois 理論 |
| 微分幾何、非歐幾何 | 平面曲線曲率、剛體不變、**平面曲線基本定理**、上半平面與 Möbius、**雙曲距離與三角不等式、三角形角和 `< π`** | 空間曲線 Frenet、曲面、流形 |
| 多變數 | 偏導數、Fubini（矩形）、Green（矩形）、平面全微分與鏈鎖律 | `ℝⁿ` 鏈鎖律、反函數／隱函數定理、變數變換 |
| 測度與積分（進階） | 上表 | Fatou、`L¹`／`L²` 完備（Riesz–Fischer）、Fubini–Tonelli（Lebesgue 版） |
| Fourier 分析（進階） | 上表 | `C¹` 逐點收斂、Fejér 定理（已移 v2.x） |
| 複變函數（進階） | 上表 | 留數（簡單極點）、一般留數、Rouché、Riemann 映射 |
| 泛函分析（進階） | 上表 | 閉圖像定理（已移 v2.x）、Hahn–Banach、緊算子譜定理 |
| 拓樸（進階） | 上表 | `π₁(S¹) = ℤ`、Van Kampen、基點變換 |
| 集合論（進階） | Zorn、良序 | 基數的序、序數理論 |

## 沒有（排入 v2.x 或不排，見 `roadmap-v2.md` §4–§5）

Galois 基本定理與五次方程不可根式解、質數定理與 Dirichlet 定理、
`e`／`π` 超越性、Brown 運動與 Itô 積分、Stokes 定理、Gauss 絕妙定理、
命題邏輯完備性；Gödel 不完備、四色、一般 Fermat 最後定理不排。

## v2.0 里程碑狀態

`roadmap-v2.md` §3 的 v1.166–v1.199 全部完成（v1.199 為本整合盤點），
但 §2 目標尚有上表「部分」的缺口，故 **v2.0 未宣告**；
補齊或正式移入 v2.x 後再宣告。後續排序見 `roadmap-v2.md` §5。
