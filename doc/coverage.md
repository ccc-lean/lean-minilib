# 純數學各領域的覆蓋盤點（v1.113 時）

minilib 目前約 23,200 行、140 多個模組。下表對照常見的純數學領域，標出「已有基礎」「部分」「沒有」。
判斷依據是 `doc/theorems.md` 與 `README.md` 的模組表（以關鍵字搜尋後人工核對）。

## 已有基礎

| 領域 | 已有的內容（代表模組） |
|---|---|
| 邏輯、集合論 | 命題邏輯、謂詞式集合、函數、Cantor、Schröder–Bernstein、Knaster–Tarski（`Logic`、`Set`、`Function`、`SetTheory`） |
| 初等數論 | 算術基本定理、Bézout、CRT、Fermat／Euler／Wilson、二平方和、二次剩餘的一部分、Fibonacci、完全數（`NumberTheory` 等十多個模組） |
| 組合 | 二項式係數、Vandermonde、曲棍球棒、中央二項式係數、Catalan、鴿籠原理 |
| 代數 | 群（Lagrange、元素的階）、環同態、理想（主理想、核）、多項式（因式定理、根的個數）、冪級數環 |
| 線性代數 | 行列式（乘法性、轉置、伴隨矩陣）、Cayley–Hamilton、特徵多項式、複方陣有特徵值 |
| 實分析 | 實數公理、極限、連續、導數、均值定理、Taylor、L'Hôpital、Riemann 積分、FTC、級數、一致收斂、凸函數、Stirling 公式 |
| 不等式 | AM–GM（加權）、Cauchy–Schwarz、Hölder、Young、Jensen、Chebyshev |
| 多變數微積分 | 偏導數、線積分、Fubini（矩形）、Green 定理（矩形） |
| 測度論 | σ-代數、有限測度、Carathéodory 定理、`[0, 1]` 上的 Lebesgue 測度、Borel–Cantelli |
| 機率 | 有限／離散機率、Chebyshev、弱大數法則、**強大數法則**（Bernoulli）、局部極限定理、**中央極限定理**（de Moivre–Laplace，v1.114） |
| 複數 | 複數域、Euler 公式、極座標、單位根、**代數基本定理** |
| 歐氏幾何 | 向量形式的餘弦定理、Apollonius、Thales、外心 |

## 部分（只有入門的一小塊）

| 領域 | 已有 | 缺少的核心 |
|---|---|---|
| 拓樸學 | `ℝ`（與距離空間）的開集、閉集、連續 ⇔ 原像開、數列緊緻、Heine–Borel | 一般拓樸空間、緊緻（開覆蓋）的一般理論、連通、商空間、乘積拓樸 |
| 泛函分析 | `n` 維內積與範數、壓縮映射定理（`ℝ` 上） | 賦範空間／Banach 空間、有界線性算子、Hahn–Banach、開映射、一致有界 |
| 微分方程 | `f' = kf` 的唯一性 | Picard–Lindelöf 存在唯一性、線性系統 |
| 測度與積分 | 測度（實數值、有限） | 可測函數、Lebesgue 積分、單調／控制收斂定理、`Lᵖ` 空間 |
| 群論 | Lagrange、循環群 | 對稱群、Sylow、正規子群與商群的一般理論 |

## 沒有

| 領域 | 說明 |
|---|---|
| **複變函數／全純函數** | 只有複數的代數與 `exp`；沒有複可微、Cauchy–Riemann、路徑積分、Cauchy 積分公式、Liouville、留數 |
| **Hilbert 空間** | 只有有限維內積；沒有完備內積空間、正交投影、Riesz 表示 |
| **Fourier 分析** | 沒有 Fourier 級數、Fourier 轉換、Parseval |
| **隨機微積分** | 沒有 Brown 運動、鞅、Itô 積分（需要條件期望與連續時間過程，建立在 Lebesgue 積分之上） |
| **非歐幾何** | 沒有雙曲／球面幾何模型 |
| **微分幾何** | 沒有曲線曲率（Frenet）、曲面、流形 |
| **代數拓樸** | 沒有同倫、基本群、同調 |
| 其他 | Galois 理論、範疇論、序數／基數、`p` 進數、圖論、Riemann ζ 函數 |

## 依賴關係與建議順序

許多「沒有」的領域卡在同幾塊地基上：

```mermaid
graph TD
  LI[Lebesgue 積分與收斂定理] --> Lp[Lᵖ 空間]
  Lp --> H[Hilbert 空間 L²]
  H --> F[Fourier 級數／轉換]
  LI --> CE[條件期望]
  CE --> M[鞅]
  M --> SC[隨機微積分]
  NS[賦範空間／Banach] --> FA[泛函分析]
  NS --> H
  CD[複可微＋路徑積分] --> CA[Cauchy 積分公式、Liouville、留數]
  GT[一般拓樸空間] --> AT[代數拓樸]
  DG[曲線的曲率] --> DG2[曲面、流形]
```

建議的地基順序（每項都要數百到上千行）：

1. **Lebesgue 積分**（D 期）：可測函數、簡單函數、單調收斂與控制收斂定理。這是 `Lᵖ`、Hilbert、Fourier、隨機微積分的共同前提。
2. **複變函數**：複可微、Cauchy–Riemann、沿分段光滑路徑的積分、Cauchy 定理（矩形／三角形，用 Goursat）、Cauchy 積分公式、Liouville（可以給 FTA 第二個證明）。
3. **賦範空間與 Banach 空間**：抽象範數、完備性、有界線性算子、壓縮映射推廣。
4. **一般拓樸空間**：開覆蓋緊緻、連通、乘積與商。
5. **曲線的微分幾何**：弧長、曲率、Frenet 公式（地基最少、最快見效）。
6. 非歐幾何（Poincaré 圓盤或上半平面模型）可以在複數與 Möbius 變換之上做。
