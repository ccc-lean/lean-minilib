# Geometry.md — `Minilib.Geometry` 座標化平面幾何解說與數學證明對照

本文件解說 `Minilib.Geometry` 模組的 Lean 4 實作，涵蓋點與向量運算、距離平方、內積與外積、三點共線、畢氏定理與逆定理、平行四邊形定律、純量縮放與中點性質，並將核心定理的 Lean 證明與標準 TeX 數學證明對照。

---

## 1. 幾何模型與依賴總覽

本模組將平面上的點與二維向量統一以 `Point := Real × Real` 表示，距離以 `distSq`（距離平方）刻畫以避免平方根運算，全部定理皆由微積分層（ `Minilib.Calculus` ）的實數與序域性質推導，本層零公理。

```mermaid
flowchart TD
    CALC["Minilib.Calculus (Real, sq_nonneg, add_eq_zero_of_nonneg, eq_zero_of_add_self, inv_natCast_pair)"] --> GEOM["Minilib.Geometry (零公理)"]

    GEOM --> DIST["distSq / distSq_self / distSq_comm / distSq_eq_zero_iff / distSq_nonneg"]
    GEOM --> DOT["dot / dot_add_* / dot_scale_* / dot_pneg_*"]
    GEOM --> CROSS["cross / collinear / cross_comm / cross_scale_*"]
    GEOM --> PYTH["pythagoras / parallelogram / pythagoras_converse"]
    GEOM --> MID["scale / collinear_scale / midpoint / subP_midpoint_left"]

```

---

## 2. 點、向量、距離平方與共線性

### 2.1 核心定義

| 名稱 | Lean 定義 | TeX 數學定義 |
| --- | --- | --- |
| `Point` | `Real × Real` | $`\mathbb{R}^2`$ ，點 $`p = (p_1, p_2)`$ |
| `distSq p q` | `sq (p.1 - q.1) + sq (p.2 - q.2)` | $`\Vert{}p - q\Vert{}^2 = (p_1 - q_1)^2 + (p_2 - q_2)^2`$ |
| `subP p q` | `(p.1 - q.1, p.2 - q.2)` | $`p - q = (p_1 - q_1, p_2 - q_2)`$ |
| `dot u v` | `u.1 * v.1 + u.2 * v.2` | $`u \cdot v = u_1 v_1 + u_2 v_2`$ |
| `cross u v` | `u.1 * v.2 - u.2 * v.1` | $`u \times v = u_1 v_2 - u_2 v_1`$ |
| `collinear p q r` | `cross (subP q p) (subP r p) = 0` | $`(q - p) \times (r - p) = 0`$ |

### 2.2 距離平方與共線性定理對照

* **Lean 實作（ `distSq_eq_zero_iff` 與 `collinear_left` ）**：
```lean
theorem distSq_eq_zero_iff (p q : Point) : distSq p q = 0 ↔ p = q := by
  constructor
  · intro h
    have h1 : sq (p.1 - q.1) = 0 :=
      (add_eq_zero_of_nonneg (sq_nonneg _) (sq_nonneg _) h).left
    have h2 : sq (p.2 - q.2) = 0 :=
      (add_eq_zero_of_nonneg (sq_nonneg _) (sq_nonneg _) h).right
    have f1 : p.1 = q.1 := sub_eq_zero (sq_eq_zero h1)
    have f2 : p.2 = q.2 := sub_eq_zero (sq_eq_zero h2)
    show (p.1, p.2) = (q.1, q.2)
    rw [f1, f2]
  · intro h
    rw [h]
    exact distSq_self q

theorem collinear_left (p q : Point) : collinear p q p := by
  have h : subP p p = zero := by
    simp only [subP, sub_self]
    rfl
  simp only [collinear, h]
  exact cross_zero_right (subP q p)

```


* **TeX 數學證明**：
* **`distSq_eq_zero_iff`**（ $`\Vert{}p - q\Vert{}^2 = 0 \iff p = q`$ ）：因 $`(p_1 - q_1)^2 \ge 0`$ 且 $`(p_2 - q_2)^2 \ge 0`$ ，和為 $`0`$ 必使兩項皆為 $`0`$ ；平方為 $`0`$ 得差為 $`0`$ ，即 $`p_1 = q_1`$ 且 $`p_2 = q_2`$ ，故 $`p = q`$ 。反之 $`p = q`$ 時 $`\Vert{}p - p\Vert{}^2 = 0 + 0 = 0`$ 。
* **`distSq_nonneg`**（ $`\Vert{}p - q\Vert{}^2 \ge 0`$ ）：兩平方項皆非負，其和亦非負。
* **`collinear_left`、`collinear_self`、`collinear_right**`：分別利用 $`p - p = 0`$ 與外積右側零性、 $`p - p = 0`$ 與外積左側零性，以及 $`v \times v = u_1 u_2 - u_2 u_1 = 0`$ ，證明退化三點組皆共線。



---

## 3. 內積、外積與垂直分解

### 3.1 雙線性與反對稱性質

| 定理名稱 | 數學恆等式 | Lean 證明要點 | TeX 數學證明 |
| --- | --- | --- | --- |
| `dot_comm` | $`u \cdot v = v \cdot u`$ | 分量乘法交換 | $`u_1 v_1 + u_2 v_2 = v_1 u_1 + v_2 u_2`$ 。 |
| `dot_add_left` | $`(u + v) \cdot w = u \cdot w + v \cdot w`$ | 展開分量並以加法交換與結合重排 | $`(u_1 + v_1)w_1 + (u_2 + v_2)w_2 = (u_1 w_1 + u_2 w_2) + (v_1 w_1 + v_2 w_2)`$ 。 |
| `dot_add_pneg_self` | $`u \cdot w = 0 \implies \Vert{}u - w\Vert{}^2 = \Vert{}u\Vert{}^2 + \Vert{}w\Vert{}^2`$ | 展開內積並代入 $`u \cdot w = 0`$ 與 $`w \cdot u = 0`$ | $`(u - w)\cdot(u - w) = u\cdot u - u\cdot w - w\cdot u + w\cdot w = \Vert{}u\Vert{}^2 + \Vert{}w\Vert{}^2`$ 。 |
| `cross_comm` | $`u \times v = -(v \times u)`$ | 分量乘法交換並套用 `neg_sub` | $`u_1 v_2 - u_2 v_1 = -(v_1 u_2 - v_2 u_1)`$ 。 |
| `cross_scale_left` | $`(c u) \times v = c (u \times v)`$ | `mul_sub` 與乘法結合律 | $`(c u_1)v_2 - (c u_2)v_1 = c(u_1 v_2 - u_2 v_1)`$ 。 |

---

## 4. 畢氏定理、平行四邊形定律與逆畢氏定理

### 4.1 向量分解與恆等式

* **Lean 實作（ `pythagoras` 與 `parallelogram` ）**：
```lean
theorem pythagoras (p q r : Point) (h : dot (subP p q) (subP r q) = 0) :
    distSq p r = distSq p q + distSq q r := by
  have hcomp : subP p r = subP p q + pneg (subP r q) := by
    show (p.1 - r.1, p.2 - r.2)
        = ((p.1 - q.1) - (r.1 - q.1), (p.2 - q.2) - (r.2 - q.2))
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  rw [distSq_eq_dot_self p r, hcomp,
    dot_add_pneg_self (subP p q) (subP r q) h,
    distSq_eq_dot_self p q, distSq_comm q r, distSq_eq_dot_self r q]

theorem parallelogram (u w : Point) :
    dot (u + w) (u + w) + dot (u + pneg w) (u + pneg w)
      = (dot u u + dot u u) + (dot w w + dot w w) := by
  rw [dot_add_self u w, dot_sub_self u w,
    CommRing.add_add_right (dot u u + (dot u w + dot u w))
      (dot u u + (-(dot u w) + -(dot u w))) (dot w w),
    CommRing.add_add_left (dot u u) (dot u w + dot u w)
      (-(dot u w) + -(dot u w)),
    CommRing.pair_neg_pair (dot u w), Ring.add_zero]

```


* **TeX 數學證明**：
* **`pythagoras`**（ $`(p - q) \cdot (r - q) = 0 \implies \Vert{}p - r\Vert{}^2 = \Vert{}p - q\Vert{}^2 + \Vert{}q - r\Vert{}^2`$ ）：因 $`p - r = (p - q) - (r - q)`$ ，當 $`(p - q) \cdot (r - q) = 0`$ 時，由 `dot_add_pneg_self` 得 $`\Vert{}p - r\Vert{}^2 = \Vert{}p - q\Vert{}^2 + \Vert{}r - q\Vert{}^2 = \Vert{}p - q\Vert{}^2 + \Vert{}q - r\Vert{}^2`$ 。
* **`parallelogram`**（ $`\Vert{}u + w\Vert{}^2 + \Vert{}u - w\Vert{}^2 = 2\Vert{}u\Vert{}^2 + 2\Vert{}w\Vert{}^2`$ ）：由 `dot_add_self` 與 `dot_sub_self` 分別展開得 $`\Vert{}u\Vert{}^2 + 2(u\cdot w) + \Vert{}w\Vert{}^2`$ 與 $`\Vert{}u\Vert{}^2 - 2(u\cdot w) + \Vert{}w\Vert{}^2`$ ，相加後 $`2(u\cdot w) + (-2(u\cdot w)) = 0`$ 消去，得 $`2\Vert{}u\Vert{}^2 + 2\Vert{}w\Vert{}^2`$ 。
* **`pythagoras_converse`**（ $`\Vert{}p - r\Vert{}^2 = \Vert{}p - q\Vert{}^2 + \Vert{}q - r\Vert{}^2 \implies (p - q) \cdot (r - q) = 0`$ ）：令 $`u = p - q`$ 、 $`v = r - q`$ 。由 $`\Vert{}u - v\Vert{}^2 = \Vert{}u\Vert{}^2 - 2(u\cdot v) + \Vert{}v\Vert{}^2`$ 與假設 $`\Vert{}u - v\Vert{}^2 = \Vert{}u\Vert{}^2 + \Vert{}v\Vert{}^2`$ 消去 $`\Vert{}u\Vert{}^2`$ 與 $`\Vert{}v\Vert{}^2`$ ，得 $`-(u\cdot v) + -(u\cdot v) = 0`$ ，進而得 $`(u\cdot v) + (u\cdot v) = 0`$ ，由 `eq_zero_of_add_self` 推得 $`u \cdot v = 0`$ 。



---

## 5. 縮放與中點性質

### 5.1 縮放不變性與中點差向量

* **Lean 實作（ `distSq_scale` 、 `collinear_scale` 與 `subP_midpoint_left` ）**：
```lean
theorem distSq_scale (c : Real) (p q : Point) :
    distSq (scale c p) (scale c q) = c * c * distSq p q := by
  cases p with
  | mk p1 p2 =>
    cases q with
    | mk q1 q2 =>
      show Ring.sq (c * p1 - c * q1) + Ring.sq (c * p2 - c * q2)
          = c * c * (Ring.sq (p1 - q1) + Ring.sq (p2 - q2))
      rw [← mul_sub c p1 q1, ← mul_sub c p2 q2, sq_mul, sq_mul, ← left_distrib]

theorem collinear_scale (c : Real) (p q r : Point) (h : collinear p q r) :
    collinear (scale c p) (scale c q) (scale c r) := by
  show cross (subP (scale c q) (scale c p)) (subP (scale c r) (scale c p)) = 0
  rw [subP_scale, subP_scale, cross_scale_left, cross_scale_right, h,
    Ring.mul_zero, Ring.mul_zero]

theorem subP_midpoint_left (p q : Point) :
    subP p (midpoint p q) = scale (inv 2) (subP p q) := by
  cases p with
  | mk p1 p2 =>
    cases q with
    | mk q1 q2 =>
      show (p1 - inv 2 * (p1 + q1), p2 - inv 2 * (p2 + q2))
          = (inv 2 * (p1 - q1), inv 2 * (p2 - q2))
      have hc : inv (2 : Real) + inv (2 : Real) = 1 := inv_natCast_pair
      have hcomp : ∀ x y : Real, x - inv 2 * (x + y) = inv 2 * (x - y) := by
        intro x y
        rw [left_distrib, CommRing.sub_add_distrib, CommRing.mul_comm (inv 2) x,
          sub_mul_self hc x, CommRing.mul_comm x (inv 2), mul_sub]
      rw [hcomp, hcomp]

```


* **TeX 數學證明**：
* **`distSq_scale`**（ $`\Vert{}cp - cq\Vert{}^2 = c^2 \Vert{}p - q\Vert{}^2`$ ）：因 $`cp - cq = c(p - q)`$ ，故 $`\Vert{}c(p - q)\Vert{}^2 = (c(p_1 - q_1))^2 + (c(p_2 - q_2))^2 = c^2(p_1 - q_1)^2 + c^2(p_2 - q_2)^2 = c^2 \Vert{}p - q\Vert{}^2`$ 。
* **`collinear_scale`**（ $`(q - p) \times (r - p) = 0 \implies (cq - cp) \times (cr - cp) = 0`$ ）：由雙線性得 $`c(q - p) \times c(r - p) = c^2 ((q - p) \times (r - p)) = c^2 \cdot 0 = 0`$ 。
* **`subP_midpoint_left`**（ $`p - \frac{1}{2}(p + q) = \frac{1}{2}(p - q)`$ ）：利用 $`\frac{1}{2} + \frac{1}{2} = 1`$ （ `inv_natCast_pair` ），對各分量展開得 $`x - \frac{1}{2}(x + y) = (x - \frac{1}{2}x) - \frac{1}{2}y = \frac{1}{2}x - \frac{1}{2}y = \frac{1}{2}(x - y)`$ 。