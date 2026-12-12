/-
# Minilib.GaussElim

**線性代數：Gauss 消去、階梯形、秩與秩–零化度（具體形式）**。**本層零新公理**
（只用白名單內的 `em` 與 `Classical.choice`），依賴 `Matrix`。

本庫的矩陣是交換環上的方陣 `Mat n R`，且沒有向量空間／維度基礎設施；
因此這裡用**矩形方程組**的最小表示：`Sys n F` 是列的串列，
每一列 `Row n F = (Fin n → F) × F` 是「係數向量 × 右端項」，
未知數 `x : Fin n → F`，方程是 `dot a x = b`（`F` 是域）。

- **列運算** `RowOp`：任意置換、某一列乘非零純量、
  「主元列不動、其餘每列加上主元列的倍數」（消去一步的打包形式）。
  **列運算與其傳遞閉包 `RowEquiv` 都保持解集合**（`RowEquiv.sol_iff`），
  齊次解集合亦然（`RowEquiv.homSol_iff`）。
- **階梯形** `Echelon n r sys`（歸納述詞，`r` 是主元個數）：
  逐欄看——該欄全為 0 則跳過（自由變數），或第一列是主元列
  （主元為 1、其餘列該欄為 0），其餘列的尾部遞迴為階梯形。
  **階梯形存在**（`echelon_exists`）：任何方程組都可經列運算化為階梯形，
  主元數 `r ≤ n`。這是對欄數的歸納，即 Gauss 消去的正確性敘述；
  不是可執行演算法（抽象域上 `a = 0` 不可判定，用古典邏輯分案）。
- **秩** `rank sys`：取定一個階梯形的主元數（`Classical.choose`）。
  **誠實的範圍**：本模組**不**證明秩與階梯形的選法無關
  （那需要維度不變性／交換引理，本庫尚無此基礎設施）。
- **秩–零化度（自由變數參數化形式）**（`rank_nullity`）：
  存在 `k` 與**單射**線性參數化 `φ : (Fin k → F) → (Fin n → F)`
  （保加法與純量倍），使 `k + rank sys = n`，且齊次解恰為 `φ` 的像。
  即「自由變數個數 + 秩 = 未知數個數」，零化度以參數個數 `k` 表達。
- **有解判準與通解**（`gauss_elimination`）：方程組有解
  ⇔ 階梯形中沒有「係數全 0 而右端非 0」的列；
  有解時通解是「一個特解 + 齊次解參數化」。
- 推論：`rank sys = n` ⇒ 齊次解只有零（`homSol_eq_zero_of_rank_eq`），
  故解若存在必唯一（`sol_unique_of_rank_eq`）。
-/

import Minilib.Matrix

set_option autoImplicit false

namespace Minilib

namespace GaussElim

open Ring CommRing Matrix

variable {F : Type} [Field F] {n : Nat}

/-! ## 向量、列、方程組 -/

/-- 逐點加法。 -/
def vadd (x y : Fin n → F) : Fin n → F := fun j => x j + y j

/-- 逐點純量倍。 -/
def vsmul (c : F) (x : Fin n → F) : Fin n → F := fun j => c * x j

/-- 零向量。 -/
def vzero : Fin n → F := fun _ => 0

/-- 內積 `Σⱼ aⱼ xⱼ`（用 `Matrix.sumFin`）。 -/
def dot (a x : Fin n → F) : F := sumFin n (fun j => a j * x j)

/-- 一列方程：係數向量與右端項。 -/
abbrev Row (n : Nat) (F : Type) := (Fin n → F) × F

/-- 矩形方程組：列的串列（列數任意，未知數 `n` 個）。 -/
abbrev Sys (n : Nat) (F : Type) := List (Row n F)

/-- `x` 是方程組的解：每列 `dot a x = b`。 -/
def Sol (sys : Sys n F) (x : Fin n → F) : Prop :=
  ∀ row ∈ sys, dot row.1 x = row.2

/-- `x` 是齊次解：每列 `dot a x = 0`。 -/
def HomSol (sys : Sys n F) (x : Fin n → F) : Prop :=
  ∀ row ∈ sys, dot row.1 x = 0

/-! ## `sumFin` 的首項分解與 `dot` 的線性 -/

/-- **首項分解**：`Σ_{i : Fin (n+1)} f i = f 0 + Σ_{i : Fin n} f (i+1)`。 -/
theorem sumFin_head (f : Fin (n + 1) → F) :
    sumFin (n + 1) f = f 0 + sumFin n (fun i => f i.succ) := by
  induction n with
  | zero => show (0 : F) + f _ = f 0 + 0; grind
  | succ n ih =>
    show sumFin (n + 1) (fun i => f i.castSucc) + f (Fin.last (n + 1))
      = f 0 + (sumFin n (fun i => f i.succ.castSucc) + f (Fin.last n).succ)
    rw [ih (fun i => f i.castSucc)]
    have h0 : f (Fin.castSucc (0 : Fin (n + 1))) = f 0 := congrArg f (Fin.ext rfl)
    have hl : f (Fin.last (n + 1)) = f (Fin.last n).succ :=
      congrArg f (Fin.ext rfl)
    rw [h0, hl]; grind

/-- 向量尾部：去掉第 0 個分量。 -/
def vtail (x : Fin (n + 1) → F) : Fin n → F := fun i => x i.succ

/-- 向量頭部接尾部（core 沒有 `Fin.cons`，自行定義）。 -/
def consVec (a : F) (v : Fin n → F) : Fin (n + 1) → F :=
  fun i => if h : i = 0 then a else v ⟨i.val - 1, by
    have h1 : i.val ≠ 0 := fun hv => h (Fin.ext hv)
    omega⟩

omit [Field F] in
theorem consVec_zero (a : F) (v : Fin n → F) : consVec a v 0 = a := by
  simp [consVec]

omit [Field F] in
theorem consVec_succ (a : F) (v : Fin n → F) (i : Fin n) :
    consVec a v i.succ = v i := by
  unfold consVec
  rw [dite_eq_right (by intro h; have := congrArg Fin.val h; simp at this)]
  congr 1

omit [Field F] in
/-- 向量由頭部與尾部決定。 -/
theorem consVec_ext {x y : Fin (n + 1) → F} (h0 : x 0 = y 0)
    (ht : vtail x = vtail y) : x = y := by
  funext i
  induction i using Fin.cases with
  | zero => exact h0
  | succ i => exact congrFun ht i

omit [Field F] in
/-- `x = consVec (x 0) (vtail x)`。 -/
theorem consVec_self (x : Fin (n + 1) → F) : consVec (x 0) (vtail x) = x :=
  consVec_ext (consVec_zero _ _) (funext fun i => consVec_succ _ _ i)

/-- **`dot` 的首項分解**：`dot a x = a₀x₀ + dot (tail a) (tail x)`。 -/
theorem dot_cons (a x : Fin (n + 1) → F) :
    dot a x = a 0 * x 0 + dot (vtail a) (vtail x) :=
  sumFin_head (fun j => a j * x j)

/-- `dot` 對右邊參數可加。 -/
theorem dot_vadd (a x y : Fin n → F) :
    dot a (vadd x y) = dot a x + dot a y := by
  unfold dot vadd
  rw [← sumFin_add]
  apply sumFin_congr; intro j; grind

/-- `dot` 對右邊參數齊次。 -/
theorem dot_vsmul (a : Fin n → F) (c : F) (x : Fin n → F) :
    dot a (vsmul c x) = c * dot a x := by
  unfold dot vsmul
  rw [mul_sumFin]
  apply sumFin_congr; intro j; grind

theorem dot_vzero (a : Fin n → F) : dot a vzero = 0 := by
  unfold dot vzero
  have : (fun j => a j * (0 : F)) = fun _ => 0 := funext fun j => mul_zero _
  rw [this, sumFin_zero]

/-! ## 列的運算 -/

/-- 列乘純量（係數與右端同乘）。 -/
def rowScale (c : F) (r : Row n F) : Row n F :=
  (fun j => c * r.1 j, c * r.2)

/-- 列 `s` 加上列 `r` 的 `c` 倍。 -/
def rowAddMul (c : F) (r s : Row n F) : Row n F :=
  (fun j => s.1 j + c * r.1 j, s.2 + c * r.2)

theorem dot_rowScale (c : F) (r : Row n F) (x : Fin n → F) :
    dot (rowScale c r).1 x = c * dot r.1 x := by
  unfold dot rowScale
  rw [mul_sumFin]
  apply sumFin_congr; intro j; grind

theorem dot_rowAddMul (c : F) (r s : Row n F) (x : Fin n → F) :
    dot (rowAddMul c r s).1 x = dot s.1 x + c * dot r.1 x := by
  show sumFin n (fun j => (s.1 j + c * r.1 j) * x j)
      = dot s.1 x + c * dot r.1 x
  unfold dot
  rw [mul_sumFin, ← sumFin_add]
  apply sumFin_congr; intro j; grind

/-! ## 列運算與解集合的保持 -/

/-- **列運算**：置換、某列乘非零純量、或消去一步
（主元列 `p` 不動，其餘每列加上 `p` 的倍數，倍數可逐列不同）。 -/
inductive RowOp : Sys n F → Sys n F → Prop
  | perm {sys sys' : Sys n F} (h : sys.Perm sys') : RowOp sys sys'
  | scale (pre post : Sys n F) (r : Row n F) (c : F) (hc : c ≠ 0) :
      RowOp (pre ++ r :: post) (pre ++ rowScale c r :: post)
  | addMul (pre : Sys n F) (p : Row n F) (rest : Sys n F)
      (coeff : Row n F → F) :
      RowOp (pre ++ p :: rest)
        (pre ++ p :: rest.map (fun s => rowAddMul (coeff s) p s))

/-- 列運算的傳遞閉包：`sys` 可經有限步列運算化為 `sys'`。 -/
inductive RowEquiv : Sys n F → Sys n F → Prop
  | refl (sys : Sys n F) : RowEquiv sys sys
  | step {sys sys' sys'' : Sys n F} (h : RowOp sys sys') :
      RowEquiv sys' sys'' → RowEquiv sys sys''

theorem RowEquiv.trans {sys sys' sys'' : Sys n F}
    (h1 : RowEquiv sys sys') (h2 : RowEquiv sys' sys'') :
    RowEquiv sys sys'' := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact RowEquiv.step h (ih h2)

theorem RowEquiv.of_op {sys sys' : Sys n F} (h : RowOp sys sys') :
    RowEquiv sys sys' :=
  RowEquiv.step h (RowEquiv.refl _)

/-- 列運算保持「每列 `dot a x = g row`」型方程的成立
（`g` 對列運算線性時；`g = Prod.snd` 給出 `Sol`，`g = 0` 給出 `HomSol`）。 -/
theorem RowOp.preserves {sys sys' : Sys n F} (h : RowOp sys sys')
    (x : Fin n → F) (g : Row n F → F)
    (hgScale : ∀ c r, g (rowScale c r) = c * g r)
    (hgAdd : ∀ c r s, g (rowAddMul c r s) = g s + c * g r) :
    (∀ row ∈ sys, dot row.1 x = g row) ↔ ∀ row ∈ sys', dot row.1 x = g row := by
  cases h with
  | perm hperm =>
    constructor <;> intro h row hrow
    · exact h row (hperm.mem_iff.mpr hrow)
    · exact h row (hperm.mem_iff.mp hrow)
  | scale pre post r c hc =>
    simp only [List.mem_append, List.mem_cons]
    constructor <;> intro h row hrow
    · rcases hrow with hrow | rfl | hrow
      · exact h row (Or.inl hrow)
      · rw [dot_rowScale, hgScale, h r (Or.inr (Or.inl rfl))]
      · exact h row (Or.inr (Or.inr hrow))
    · rcases hrow with hrow | rfl | hrow
      · exact h row (Or.inl hrow)
      · have hs := h (rowScale _ row) (Or.inr (Or.inl rfl))
        rw [dot_rowScale, hgScale] at hs
        exact Field.mul_left_cancel _ hc _ _ hs
      · exact h row (Or.inr (Or.inr hrow))
  | addMul pre p rest coeff =>
    simp only [List.mem_append, List.mem_cons]
    constructor <;> intro h row hrow
    · rcases hrow with hrow | rfl | hrow
      · exact h row (Or.inl hrow)
      · exact h row (Or.inr (Or.inl rfl))
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hrow
        rw [dot_rowAddMul, hgAdd, h s (Or.inr (Or.inr hs)),
          h p (Or.inr (Or.inl rfl))]
    · rcases hrow with hrow | rfl | hrow
      · exact h row (Or.inl hrow)
      · exact h row (Or.inr (Or.inl rfl))
      · have hp := h p (Or.inr (Or.inl rfl))
        have hs := h (rowAddMul (coeff row) p row)
          (Or.inr (Or.inr (List.mem_map.mpr ⟨row, hrow, rfl⟩)))
        rw [dot_rowAddMul, hgAdd, hp] at hs
        grind

/-- **列運算保持解集合**。 -/
theorem RowOp.sol_iff {sys sys' : Sys n F} (h : RowOp sys sys')
    (x : Fin n → F) : Sol sys x ↔ Sol sys' x :=
  h.preserves x Prod.snd (fun _c _r => rfl) (fun _c _r _s => rfl)

/-- **列運算保持齊次解集合**。 -/
theorem RowOp.homSol_iff {sys sys' : Sys n F} (h : RowOp sys sys')
    (x : Fin n → F) : HomSol sys x ↔ HomSol sys' x :=
  h.preserves x (fun _ => 0) (fun c _r => (mul_zero c).symm)
    (fun _c _r _s => by grind)

/-- **列運算序列保持解集合**。 -/
theorem RowEquiv.sol_iff {sys sys' : Sys n F} (h : RowEquiv sys sys')
    (x : Fin n → F) : Sol sys x ↔ Sol sys' x := by
  induction h with
  | refl => exact Iff.rfl
  | step hstep _ ih => exact (hstep.sol_iff x).trans ih

/-- **列運算序列保持齊次解集合**。 -/
theorem RowEquiv.homSol_iff {sys sys' : Sys n F} (h : RowEquiv sys sys')
    (x : Fin n → F) : HomSol sys x ↔ HomSol sys' x := by
  induction h with
  | refl => exact Iff.rfl
  | step hstep _ ih => exact (hstep.homSol_iff x).trans ih

/-- 列運算在前面多加一列仍是列運算序列。 -/
theorem RowOp.cons (p : Row n F) {sys sys' : Sys n F} (h : RowOp sys sys') :
    RowEquiv (p :: sys) (p :: sys') := by
  cases h with
  | perm hperm => exact RowEquiv.of_op (RowOp.perm (hperm.cons p))
  | scale pre post r c hc =>
    exact RowEquiv.of_op (RowOp.scale (p :: pre) post r c hc)
  | addMul pre pv rest coeff =>
    exact RowEquiv.of_op (RowOp.addMul (p :: pre) pv rest coeff)

/-- 列運算序列在前面多加一列仍成立。 -/
theorem RowEquiv.cons (p : Row n F) {sys sys' : Sys n F}
    (h : RowEquiv sys sys') : RowEquiv (p :: sys) (p :: sys') := by
  induction h with
  | refl => exact RowEquiv.refl _
  | step hstep _ ih => exact (hstep.cons p).trans ih

/-! ## 尾部與提升：欄的遞迴 -/

/-- 列的尾部：去掉第 0 欄係數。 -/
def tailRow (r : Row (n + 1) F) : Row n F := (vtail r.1, r.2)

/-- 列的提升：第 0 欄補 0。 -/
def liftRow (r : Row n F) : Row (n + 1) F := (consVec 0 r.1, r.2)

/-- 方程組的尾部。 -/
def tailSys (sys : Sys (n + 1) F) : Sys n F := sys.map tailRow

/-- 方程組的提升（每列第 0 欄補 0）。 -/
def liftSys (sys : Sys n F) : Sys (n + 1) F := sys.map liftRow

theorem tailRow_liftRow (r : Row n F) : tailRow (liftRow r) = r :=
  Prod.ext (funext fun i => consVec_succ 0 r.1 i) rfl

theorem liftRow_tailRow {r : Row (n + 1) F} (h : r.1 0 = 0) :
    liftRow (tailRow r) = r := by
  apply Prod.ext
  · show consVec 0 (vtail r.1) = r.1
    exact consVec_ext (by rw [consVec_zero, h])
      (funext fun i => consVec_succ 0 _ i)
  · rfl

theorem tailSys_liftSys (sys : Sys n F) : tailSys (liftSys sys) = sys := by
  unfold tailSys liftSys
  rw [List.map_map]
  have : tailRow ∘ liftRow = (id : Row n F → Row n F) :=
    funext fun r => tailRow_liftRow r
  rw [this, List.map_id]

theorem liftSys_tailSys {sys : Sys (n + 1) F}
    (h : ∀ row ∈ sys, row.1 0 = 0) : liftSys (tailSys sys) = sys := by
  induction sys with
  | nil => rfl
  | cons row rest ih =>
    have hrow : row.1 0 = 0 := h row (List.mem_cons_self)
    have hrest : ∀ r ∈ rest, r.1 0 = 0 :=
      fun r hr => h r (List.mem_cons_of_mem row hr)
    show liftRow (tailRow row) :: liftSys (tailSys rest) = row :: rest
    rw [liftRow_tailRow hrow, ih hrest]

theorem liftRow_rowScale (c : F) (r : Row n F) :
    liftRow (rowScale c r) = rowScale c (liftRow r) := by
  apply Prod.ext
  · show consVec 0 (fun j => c * r.1 j) = fun j => c * consVec 0 r.1 j
    refine consVec_ext ?_ (funext fun i => ?_)
    · show consVec 0 (fun j => c * r.1 j) 0 = c * consVec 0 r.1 0
      rw [consVec_zero, consVec_zero]; grind
    · show consVec 0 (fun j => c * r.1 j) i.succ
        = c * consVec 0 r.1 i.succ
      rw [consVec_succ, consVec_succ]
  · rfl

theorem liftRow_rowAddMul (c : F) (r s : Row n F) :
    liftRow (rowAddMul c r s) = rowAddMul c (liftRow r) (liftRow s) := by
  apply Prod.ext
  · show consVec 0 (fun j => s.1 j + c * r.1 j)
      = fun j => consVec 0 s.1 j + c * consVec 0 r.1 j
    refine consVec_ext ?_ (funext fun i => ?_)
    · show consVec 0 (fun j => s.1 j + c * r.1 j) 0
        = consVec 0 s.1 0 + c * consVec 0 r.1 0
      rw [consVec_zero, consVec_zero, consVec_zero]; grind
    · show consVec 0 (fun j => s.1 j + c * r.1 j) i.succ
        = consVec 0 s.1 i.succ + c * consVec 0 r.1 i.succ
      rw [consVec_succ, consVec_succ, consVec_succ]
  · rfl

/-- 列運算序列可提升到多一欄（第 0 欄全為 0）。 -/
theorem RowEquiv.lift {sys sys' : Sys n F} (h : RowEquiv sys sys') :
    RowEquiv (liftSys sys) (liftSys sys') := by
  induction h with
  | refl => exact RowEquiv.refl _
  | step hstep _ ih =>
    refine RowEquiv.trans ?_ ih
    cases hstep with
    | perm hperm => exact RowEquiv.of_op (RowOp.perm (hperm.map liftRow))
    | scale pre post r c hc =>
      have e1 : liftSys (pre ++ r :: post)
          = liftSys pre ++ liftRow r :: liftSys post := by
        simp [liftSys, List.map_append]
      have e2 : liftSys (pre ++ rowScale c r :: post)
          = liftSys pre ++ rowScale c (liftRow r) :: liftSys post := by
        simp [liftSys, List.map_append, liftRow_rowScale]
      rw [e1, e2]
      exact RowEquiv.of_op (RowOp.scale _ _ _ c hc)
    | addMul pre pv rest coeff =>
      have e1 : liftSys (pre ++ pv :: rest)
          = liftSys pre ++ liftRow pv :: liftSys rest := by
        simp [liftSys, List.map_append]
      have e2 : liftSys (pre ++ pv :: rest.map (fun s => rowAddMul (coeff s) pv s))
          = liftSys pre ++ liftRow pv
            :: (liftSys rest).map
              (fun s' => rowAddMul (coeff (tailRow s')) (liftRow pv) s') := by
        simp only [liftSys, List.map_append, List.map_cons, List.map_map]
        congr 2
        apply List.map_congr_left
        intro s _
        show liftRow (rowAddMul (coeff s) pv s)
          = rowAddMul (coeff (tailRow (liftRow s))) (liftRow pv) (liftRow s)
        rw [tailRow_liftRow, liftRow_rowAddMul]
      rw [e1, e2]
      exact RowEquiv.of_op (RowOp.addMul _ _ _ _)

/-! ## 階梯形與其存在 -/

/-- **階梯形**（主元數 `r`）：逐欄遞迴——
第 0 欄全為 0 則跳過（自由變數）；或第一列是主元列（主元 `1`、
其餘列第 0 欄為 0），其餘列的尾部是主元數 `r` 的階梯形。 -/
inductive Echelon : (n r : Nat) → Sys n F → Prop
  | zero (sys : Sys 0 F) : Echelon 0 0 sys
  | skip {n r : Nat} {sys : Sys (n + 1) F}
      (hhead : ∀ row ∈ sys, row.1 0 = 0)
      (h : Echelon n r (tailSys sys)) : Echelon (n + 1) r sys
  | pivot {n r : Nat} {p : Row (n + 1) F} {rest : Sys (n + 1) F}
      (hp : p.1 0 = 1) (hhead : ∀ row ∈ rest, row.1 0 = 0)
      (h : Echelon n r (tailSys rest)) : Echelon (n + 1) (r + 1) (p :: rest)

/-- **階梯形存在（Gauss 消去）**：任何方程組都可經列運算化為階梯形，
主元數不超過未知數個數。對欄數歸納：找主元、歸一化、消去其餘列的
該欄、對尾部遞迴；無主元則該欄是自由變數，直接遞迴。 -/
theorem echelon_exists : ∀ (n : Nat) (sys : Sys n F),
    ∃ r sys', RowEquiv sys sys' ∧ Echelon n r sys' ∧ r ≤ n
  | 0, sys => ⟨0, sys, RowEquiv.refl sys, Echelon.zero sys, Nat.le_refl 0⟩
  | n + 1, sys => by
    cases em (∃ p ∈ sys, p.1 0 ≠ 0) with
    | inl hex =>
      obtain ⟨p, hp, hp0⟩ := hex
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hp
      -- 主元列歸一化（主元為 1）並消去其餘列的第 0 欄
      have hp' : (rowScale (Field.inv (p.1 0)) p).1 0 = 1 :=
        Field.inv_mul_cancel _ hp0
      have hheads : ∀ row ∈ (pre ++ post).map
            (fun s => rowAddMul (-(s.1 0)) (rowScale (Field.inv (p.1 0)) p) s),
          row.1 0 = 0 := by
        intro row hrow
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hrow
        show s.1 0 + (-(s.1 0)) * (rowScale (Field.inv (p.1 0)) p).1 0 = 0
        rw [hp']; grind
      obtain ⟨r, ech, hequiv, hechelon, hr⟩ := echelon_exists n
        (tailSys ((pre ++ post).map
          (fun s => rowAddMul (-(s.1 0)) (rowScale (Field.inv (p.1 0)) p) s)))
      have hlift : RowEquiv ((pre ++ post).map
            (fun s => rowAddMul (-(s.1 0)) (rowScale (Field.inv (p.1 0)) p) s))
          (liftSys ech) := by
        have h := hequiv.lift
        rwa [liftSys_tailSys hheads] at h
      refine ⟨r + 1, rowScale (Field.inv (p.1 0)) p :: liftSys ech,
        ?_, ?_, by omega⟩
      · -- 列運算鏈：置換主元到首列 → 歸一化 → 消去 → 尾部遞迴
        refine RowEquiv.trans (RowEquiv.of_op (RowOp.perm List.perm_middle)) ?_
        refine RowEquiv.trans
          (RowEquiv.of_op (RowOp.scale [] (pre ++ post) p
            (Field.inv (p.1 0)) (Field.inv_ne_zero _ hp0))) ?_
        refine RowEquiv.trans
          (RowEquiv.of_op (RowOp.addMul [] (rowScale (Field.inv (p.1 0)) p)
            (pre ++ post) (fun s => -(s.1 0)))) ?_
        exact hlift.cons _
      · refine Echelon.pivot hp' ?_ ?_
        · intro row hrow
          obtain ⟨s, _, rfl⟩ := List.mem_map.mp hrow
          exact consVec_zero 0 s.1
        · rw [tailSys_liftSys]; exact hechelon
    | inr hnone =>
      have hheads : ∀ row ∈ sys, row.1 0 = 0 := by
        intro row hrow
        cases em (row.1 0 = 0) with
        | inl h0 => exact h0
        | inr h0 => exact absurd ⟨row, hrow, h0⟩ hnone
      obtain ⟨r, ech, hequiv, hechelon, hr⟩ := echelon_exists n (tailSys sys)
      refine ⟨r, liftSys ech, ?_, ?_, by omega⟩
      · have h := hequiv.lift
        rwa [liftSys_tailSys hheads] at h
      · refine Echelon.skip ?_ ?_
        · intro row hrow
          obtain ⟨s, _, rfl⟩ := List.mem_map.mp hrow
          exact consVec_zero 0 s.1
        · rw [tailSys_liftSys]; exact hechelon

/-! ## 自由變數參數化 -/

omit [Field F] in
theorem vtail_consVec (a : F) (v : Fin n → F) :
    vtail (consVec a v) = v :=
  funext fun i => consVec_succ a v i

theorem vadd_consVec (a b : F) (u v : Fin n → F) :
    vadd (consVec a u) (consVec b v) = consVec (a + b) (vadd u v) :=
  consVec_ext (by
      show (consVec a u) 0 + (consVec b v) 0 = a + b
      rw [consVec_zero, consVec_zero])
    (funext fun i => by
      show (consVec a u) i.succ + (consVec b v) i.succ = vadd u v i
      rw [consVec_succ, consVec_succ]; rfl)

theorem vsmul_consVec (c a : F) (u : Fin n → F) :
    vsmul c (consVec a u) = consVec (c * a) (vsmul c u) :=
  consVec_ext (by show c * (consVec a u) 0 = c * a; rw [consVec_zero])
    (funext fun i => by
      show c * (consVec a u) i.succ = c * u i; rw [consVec_succ])

/-- 逐點減法。 -/
def vsub (x y : Fin n → F) : Fin n → F := fun j => x j - y j

theorem dot_vsub (a x y : Fin n → F) :
    dot a (vsub x y) = dot a x - dot a y := by
  have h : dot a x = dot a (vsub x y) + dot a y := by
    unfold dot vsub
    rw [← sumFin_add]
    apply sumFin_congr; intro j; grind
  grind

/-- 齊次解限制到尾部（第 0 欄全為 0 時）。 -/
theorem homSol_tail {sys : Sys (n + 1) F} {x : Fin (n + 1) → F}
    (hx : HomSol sys x) (hhead : ∀ row ∈ sys, row.1 0 = 0) :
    HomSol (tailSys sys) (vtail x) := by
  intro row hrow
  obtain ⟨row₀, hrow₀, rfl⟩ := List.mem_map.mp hrow
  have h := hx row₀ hrow₀
  rw [dot_cons, hhead row₀ hrow₀] at h
  show dot (vtail row₀.1) (vtail x) = 0
  grind

/-- 尾部齊次解提升回來（第 0 欄全為 0 時，頭部任意）。 -/
theorem homSol_of_tail {sys : Sys (n + 1) F} {x : Fin (n + 1) → F}
    (hx : HomSol (tailSys sys) (vtail x))
    (hhead : ∀ row ∈ sys, row.1 0 = 0) : HomSol sys x := by
  intro row hrow
  rw [dot_cons, hhead row hrow]
  have h : dot (vtail row.1) (vtail x) = 0 :=
    hx (tailRow row) (List.mem_map.mpr ⟨row, hrow, rfl⟩)
  show (0 : F) * x 0 + dot (vtail row.1) (vtail x) = 0
  grind

/-- 解限制到尾部（第 0 欄全為 0 時）。 -/
theorem sol_tail {sys : Sys (n + 1) F} {x : Fin (n + 1) → F}
    (hx : Sol sys x) (hhead : ∀ row ∈ sys, row.1 0 = 0) :
    Sol (tailSys sys) (vtail x) := by
  intro row hrow
  obtain ⟨row₀, hrow₀, rfl⟩ := List.mem_map.mp hrow
  have h := hx row₀ hrow₀
  rw [dot_cons, hhead row₀ hrow₀] at h
  show dot (vtail row₀.1) (vtail x) = row₀.2
  grind

/-- 尾部的解提升回來（第 0 欄全為 0 時，頭部任意）。 -/
theorem sol_of_tail {sys : Sys (n + 1) F} {x : Fin (n + 1) → F}
    (hx : Sol (tailSys sys) (vtail x))
    (hhead : ∀ row ∈ sys, row.1 0 = 0) : Sol sys x := by
  intro row hrow
  rw [dot_cons, hhead row hrow]
  have h : dot (vtail row.1) (vtail x) = row.2 :=
    hx (tailRow row) (List.mem_map.mpr ⟨row, hrow, rfl⟩)
  show (0 : F) * x 0 + dot (vtail row.1) (vtail x) = row.2
  grind

/-- 有特解時，通解 = 特解 + 齊次解參數化。 -/
theorem sol_iff_of_param {sys : Sys n F} {k : Nat}
    {φ : (Fin k → F) → (Fin n → F)}
    (hhom : ∀ x, HomSol sys x ↔ ∃ t, x = φ t)
    {x0 : Fin n → F} (hx0 : Sol sys x0) :
    ∀ x, Sol sys x ↔ ∃ t, x = vadd x0 (φ t) := by
  intro x
  constructor
  · intro hx
    have hsub : HomSol sys (vsub x x0) := by
      intro row hrow
      rw [dot_vsub, hx row hrow, hx0 row hrow]; grind
    obtain ⟨t, ht⟩ := (hhom _).mp hsub
    refine ⟨t, funext fun j => ?_⟩
    have hj := congrFun ht j
    show x j = x0 j + φ t j
    unfold vsub at hj
    grind
  · rintro ⟨t, rfl⟩
    intro row hrow
    rw [dot_vadd, hx0 row hrow, (hhom (φ t)).mpr ⟨t, rfl⟩ row hrow]
    grind

/-- 自由變數參數化打包：`k` 個自由變數、`k + r = n`、
單射線性參數化 `φ` 的像恰為齊次解；無矛盾列時另有特解與通解。 -/
def Param (sys : Sys n F) (r : Nat) : Prop :=
  ∃ k, ∃ φ : (Fin k → F) → (Fin n → F), k + r = n ∧ Function.Injective φ
    ∧ (∀ t t', φ (vadd t t') = vadd (φ t) (φ t'))
    ∧ (∀ c t, φ (vsmul c t) = vsmul c (φ t))
    ∧ (∀ x, HomSol sys x ↔ ∃ t, x = φ t)
    ∧ ((∀ row ∈ sys, (∀ j, row.1 j = 0) → row.2 = 0) →
        ∃ x0, Sol sys x0 ∧ ∀ x, Sol sys x ↔ ∃ t, x = vadd x0 (φ t))

/-- 參數化基底：無未知數時自由變數個數為 0。 -/
theorem param_zero (sys : Sys 0 F) : Param sys 0 := by
  refine ⟨0, fun _ => vzero, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro t t' _
    exact funext fun i => i.elim0
  · intro t t'
    exact funext fun i => i.elim0
  · intro c t
    exact funext fun i => i.elim0
  · intro x
    constructor
    · intro _
      exact ⟨vzero, funext fun i => i.elim0⟩
    · rintro ⟨t, rfl⟩
      intro row _
      exact dot_vzero row.1
  · intro hcons
    have hx0 : Sol sys vzero := by
      intro row hrow
      rw [dot_vzero]
      exact (hcons row hrow (fun j => j.elim0)).symm
    exact ⟨vzero, hx0, sol_iff_of_param
      (fun x => ⟨fun _ => ⟨vzero, funext fun i => i.elim0⟩,
        fun ⟨t, ht⟩ => ht.symm ▸ fun row _ => dot_vzero row.1⟩) hx0⟩

/-- 參數化跳欄步：第 0 欄全為 0 時，它是自由變數。 -/
theorem param_skip {r : Nat} {sys : Sys (n + 1) F}
    (hhead : ∀ row ∈ sys, row.1 0 = 0) (ih : Param (tailSys sys) r) :
    Param sys r := by
  obtain ⟨k, φ, hk, hinj, hadd, hsmul, hhom, hpart⟩ := ih
  have hhom' : ∀ x, HomSol sys x ↔
      ∃ t, x = consVec (t 0) (φ (vtail t)) := by
    intro x
    constructor
    · intro hx
      obtain ⟨t', ht'⟩ := (hhom (vtail x)).mp (homSol_tail hx hhead)
      exact ⟨consVec (x 0) t', consVec_ext (consVec_zero _ _).symm
        (by rw [vtail_consVec]; exact ht')⟩
    · rintro ⟨t, rfl⟩
      refine homSol_of_tail ?_ hhead
      rw [vtail_consVec]
      exact (hhom _).mpr ⟨vtail t, rfl⟩
  refine ⟨k + 1, fun t => consVec (t 0) (φ (vtail t)), by omega, ?_, ?_, ?_,
    hhom', ?_⟩
  · intro t t' h
    have h0 : t 0 = t' 0 := by
      have h00 : consVec (t 0) (φ (vtail t)) 0
          = consVec (t' 0) (φ (vtail t')) 0 := congrFun h 0
      rwa [consVec_zero, consVec_zero] at h00
    have ht : vtail t = vtail t' := by
      apply hinj
      have := congrArg vtail h
      rwa [vtail_consVec, vtail_consVec] at this
    exact consVec_ext h0 ht
  · intro t t'
    show consVec ((vadd t t') 0) (φ (vtail (vadd t t')))
      = vadd (consVec (t 0) (φ (vtail t))) (consVec (t' 0) (φ (vtail t')))
    have htail : vtail (vadd t t') = vadd (vtail t) (vtail t') := rfl
    rw [htail, hadd, vadd_consVec]
    rfl
  · intro c t
    show consVec ((vsmul c t) 0) (φ (vtail (vsmul c t)))
      = vsmul c (consVec (t 0) (φ (vtail t)))
    have htail : vtail (vsmul c t) = vsmul c (vtail t) := rfl
    rw [htail, hsmul, vsmul_consVec]
    rfl
  · intro hcons
    have hcons' : ∀ row ∈ tailSys sys, (∀ j, row.1 j = 0) → row.2 = 0 := by
      intro row hrow hcoeff
      obtain ⟨row₀, hrow₀, rfl⟩ := List.mem_map.mp hrow
      refine hcons row₀ hrow₀ (fun j => ?_)
      induction j using Fin.cases with
      | zero => exact hhead row₀ hrow₀
      | succ i => exact hcoeff i
    obtain ⟨x0', hx0', -⟩ := hpart hcons'
    have hx0 : Sol sys (consVec 0 x0') :=
      sol_of_tail (by rw [vtail_consVec]; exact hx0') hhead
    exact ⟨consVec 0 x0', hx0, sol_iff_of_param hhom' hx0⟩

/-- 參數化主元步：主元欄由其餘變數決定，自由變數個數不變。 -/
theorem param_pivot {r : Nat} {p : Row (n + 1) F} {rest : Sys (n + 1) F}
    (hp : p.1 0 = 1) (hhead : ∀ row ∈ rest, row.1 0 = 0)
    (ih : Param (tailSys rest) r) : Param (p :: rest) (r + 1) := by
  obtain ⟨k, φ, hk, hinj, hadd, hsmul, hhom, hpart⟩ := ih
  have hhom' : ∀ x, HomSol (p :: rest) x ↔
      ∃ t, x = consVec (-(dot (vtail p.1) (φ t))) (φ t) := by
    intro x
    constructor
    · intro hx
      have htail : HomSol (tailSys rest) (vtail x) :=
        homSol_tail (fun row hrow => hx row (List.mem_cons_of_mem _ hrow))
          hhead
      obtain ⟨t, ht⟩ := (hhom (vtail x)).mp htail
      refine ⟨t, consVec_ext ?_ ht⟩
      have hpx := hx _ List.mem_cons_self
      rw [dot_cons, hp] at hpx
      show x 0 = -(dot (vtail _) (φ t))
      rw [← ht]
      grind
    · rintro ⟨t, rfl⟩
      intro row hrow
      rcases List.mem_cons.mp hrow with rfl | hrow
      · rw [dot_cons, hp, consVec_zero, vtail_consVec]; grind
      · rw [dot_cons, hhead row hrow]
        have h : dot (vtail row.1) (φ t) = 0 :=
          (hhom (φ t)).mpr ⟨t, rfl⟩ (tailRow row)
            (List.mem_map.mpr ⟨row, hrow, rfl⟩)
        show (0 : F) * _ + dot (vtail row.1) (vtail _) = 0
        rw [vtail_consVec]
        grind
  refine ⟨k, fun t => consVec (-(dot (vtail p.1) (φ t))) (φ t), by omega,
    ?_, ?_, ?_, hhom', ?_⟩
  · intro t t' h
    apply hinj
    have := congrArg vtail h
    rwa [vtail_consVec, vtail_consVec] at this
  · intro t t'
    show consVec (-(dot (vtail p.1) (φ (vadd t t')))) (φ (vadd t t'))
      = vadd (consVec (-(dot (vtail p.1) (φ t))) (φ t))
          (consVec (-(dot (vtail p.1) (φ t'))) (φ t'))
    rw [hadd, dot_vadd, vadd_consVec]
    congr 1
    grind
  · intro c t
    show consVec (-(dot (vtail p.1) (φ (vsmul c t)))) (φ (vsmul c t))
      = vsmul c (consVec (-(dot (vtail p.1) (φ t))) (φ t))
    rw [hsmul, dot_vsmul, vsmul_consVec]
    congr 1
    grind
  · intro hcons
    have hcons' : ∀ row ∈ tailSys rest, (∀ j, row.1 j = 0) → row.2 = 0 := by
      intro row hrow hcoeff
      obtain ⟨row₀, hrow₀, rfl⟩ := List.mem_map.mp hrow
      refine hcons row₀ (List.mem_cons_of_mem _ hrow₀) (fun j => ?_)
      induction j using Fin.cases with
      | zero => exact hhead row₀ hrow₀
      | succ i => exact hcoeff i
    obtain ⟨x0', hx0', -⟩ := hpart hcons'
    have hx0 : Sol (p :: rest) (consVec (p.2 - dot (vtail p.1) x0') x0') := by
      intro row hrow
      rcases List.mem_cons.mp hrow with rfl | hrow
      · rw [dot_cons, hp, consVec_zero, vtail_consVec]; grind
      · rw [dot_cons, hhead row hrow, vtail_consVec]
        have h : dot (vtail row.1) x0' = row.2 :=
          hx0' (tailRow row) (List.mem_map.mpr ⟨row, hrow, rfl⟩)
        show (0 : F) * _ + dot (vtail row.1) x0' = row.2
        grind
    exact ⟨_, hx0, sol_iff_of_param hhom' hx0⟩

/-- **階梯形的自由變數參數化**：主元數 `r` 的階梯形有 `k` 個自由變數，
`k + r = n`，齊次解恰為單射線性參數化 `φ` 的像；
無矛盾列時另有特解，通解 = 特解 + `φ` 的像。
對階梯形推導歸納：跳過的欄是自由變數，主元欄由其餘變數決定。 -/
theorem echelon_param {n r : Nat} {sys : Sys n F} (h : Echelon n r sys) :
    Param sys r := by
  induction h with
  | zero sys => exact param_zero sys
  | skip hhead _ ih => exact param_skip hhead ih
  | pivot hp hhead _ ih => exact param_pivot hp hhead ih

/-! ## 主定理：消去、秩、秩–零化度 -/

/-- **Gauss 消去主定理**：任何方程組都可經列運算化為階梯形 `sys'`
（主元數 `r`）；齊次解是 `k = n - r` 個自由變數的單射線性參數化；
有解 ⇔ 階梯形無矛盾列；有解時通解 = 特解 + 齊次解參數化。 -/
theorem gauss_elimination (sys : Sys n F) :
    ∃ r sys' k, ∃ φ : (Fin k → F) → (Fin n → F),
      RowEquiv sys sys' ∧ Echelon n r sys' ∧ k + r = n
      ∧ Function.Injective φ
      ∧ (∀ t t', φ (vadd t t') = vadd (φ t) (φ t'))
      ∧ (∀ c t, φ (vsmul c t) = vsmul c (φ t))
      ∧ (∀ x, HomSol sys x ↔ ∃ t, x = φ t)
      ∧ ((∃ x, Sol sys x)
          ↔ ∀ row ∈ sys', (∀ j, row.1 j = 0) → row.2 = 0)
      ∧ ((∀ row ∈ sys', (∀ j, row.1 j = 0) → row.2 = 0) →
          ∃ x0, Sol sys x0 ∧ ∀ x, Sol sys x ↔ ∃ t, x = vadd x0 (φ t)) := by
  obtain ⟨r, sys', hequiv, hechelon, -⟩ := echelon_exists n sys
  obtain ⟨k, φ, hk, hinj, hadd, hsmul, hhom, hpart⟩ :=
    echelon_param hechelon
  refine ⟨r, sys', k, φ, hequiv, hechelon, hk, hinj, hadd, hsmul,
    fun x => (hequiv.homSol_iff x).trans (hhom x), ?_, ?_⟩
  · constructor
    · rintro ⟨x, hx⟩ row hrow hcoeff
      have hx' := (hequiv.sol_iff x).mp hx row hrow
      have hdot : dot row.1 x = 0 := by
        unfold dot
        have : (fun j => row.1 j * x j) = fun _ => 0 :=
          funext fun j => by rw [hcoeff j]; grind
        rw [this, sumFin_zero]
      rw [hdot] at hx'
      exact hx'.symm
    · intro hcons
      obtain ⟨x0, hx0, -⟩ := hpart hcons
      exact ⟨x0, (hequiv.sol_iff x0).mpr hx0⟩
  · intro hcons
    obtain ⟨x0, hx0, hsol⟩ := hpart hcons
    exact ⟨x0, (hequiv.sol_iff x0).mpr hx0,
      fun x => (hequiv.sol_iff x).trans (hsol x)⟩

/-- **秩**：取定一個階梯形的主元數。
注意：本模組不證明秩與階梯形的選法無關（見檔頭說明）。 -/
noncomputable def rank (sys : Sys n F) : Nat :=
  Classical.choose (echelon_exists n sys)

/-- 秩的階梯形：存在主元數恰為 `rank sys` 的階梯形，且 `rank sys ≤ n`。 -/
theorem rank_spec (sys : Sys n F) :
    ∃ sys', RowEquiv sys sys' ∧ Echelon n (rank sys) sys' ∧ rank sys ≤ n :=
  Classical.choose_spec (echelon_exists n sys)

/-- **秩不超過未知數個數**。 -/
theorem rank_le (sys : Sys n F) : rank sys ≤ n :=
  (rank_spec sys).choose_spec.2.2

/-- **秩–零化度定理（自由變數參數化形式）**：
存在 `k` 與單射線性參數化 `φ : (Fin k → F) → (Fin n → F)`，
使 **`k + rank sys = n`**，且齊次解恰為 `φ` 的像。
即自由變數個數（零化度）加秩等於未知數個數。 -/
theorem rank_nullity (sys : Sys n F) :
    ∃ k, ∃ φ : (Fin k → F) → (Fin n → F),
      k + rank sys = n ∧ Function.Injective φ
      ∧ (∀ t t', φ (vadd t t') = vadd (φ t) (φ t'))
      ∧ (∀ c t, φ (vsmul c t) = vsmul c (φ t))
      ∧ (∀ x, HomSol sys x ↔ ∃ t, x = φ t) := by
  obtain ⟨sys', hequiv, hechelon, -⟩ := rank_spec sys
  obtain ⟨k, φ, hk, hinj, hadd, hsmul, hhom, -⟩ := echelon_param hechelon
  exact ⟨k, φ, hk, hinj, hadd, hsmul,
    fun x => (hequiv.homSol_iff x).trans (hhom x)⟩

/-- 線性參數化把零送到零。 -/
theorem phi_zero {k : Nat} {φ : (Fin k → F) → (Fin n → F)}
    (hadd : ∀ t t', φ (vadd t t') = vadd (φ t) (φ t')) :
    φ vzero = vzero := by
  have h := hadd vzero vzero
  have hv : vadd (vzero : Fin k → F) vzero = vzero :=
    funext fun j => by show (0 : F) + 0 = 0; grind
  rw [hv] at h
  exact funext fun j => by
    have hj := congrFun h j
    show φ vzero j = 0
    unfold vadd at hj
    grind

/-- **秩等於未知數個數 ⇒ 齊次解只有零**。 -/
theorem homSol_eq_zero_of_rank_eq {sys : Sys n F} (hr : rank sys = n)
    {x : Fin n → F} (hx : HomSol sys x) : x = vzero := by
  obtain ⟨k, φ, hk, -, hadd, -, hhom⟩ := rank_nullity sys
  have hk0 : k = 0 := by omega
  obtain ⟨t, rfl⟩ := (hhom x).mp hx
  subst hk0
  have ht : t = vzero := funext fun i => i.elim0
  rw [ht, phi_zero hadd]

/-- **秩等於未知數個數 ⇒ 解若存在必唯一**。 -/
theorem sol_unique_of_rank_eq {sys : Sys n F} (hr : rank sys = n)
    {x y : Fin n → F} (hx : Sol sys x) (hy : Sol sys y) : x = y := by
  have hsub : HomSol sys (vsub x y) := by
    intro row hrow
    rw [dot_vsub, hx row hrow, hy row hrow]; grind
  have h0 := homSol_eq_zero_of_rank_eq hr hsub
  exact funext fun j => by
    have hj := congrFun h0 j
    show x j = y j
    unfold vsub vzero at hj
    grind

#print axioms echelon_exists
#print axioms gauss_elimination
#print axioms rank_nullity
#print axioms sol_unique_of_rank_eq

end GaussElim

end Minilib
