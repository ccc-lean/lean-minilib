/-
# Examples.Graph

圖論基礎（`Minilib.Graph`）的範例（同時是迴歸測試：編譯通過即所有範例成立）。
-/

import Minilib
set_option autoImplicit false

namespace Examples.Graph

open Minilib

/-- 三角形圖：三個頂點、兩兩相鄰。 -/
def triangle : Graph where
  verts := [0, 1, 2]
  edges := [(0, 1), (0, 2), (1, 2)]
  verts_nodup := by decide
  edges_nodup := by decide
  edge_lt := by decide
  edge_mem := by decide

/-- 路徑圖 `0 — 1 — 2`。 -/
def path3 : Graph where
  verts := [0, 1, 2]
  edges := [(0, 1), (1, 2)]
  verts_nodup := by decide
  edges_nodup := by decide
  edge_lt := by decide
  edge_mem := by decide

/-- 單邊圖 `0 — 1`（最小的非平凡樹）。 -/
def edge1 : Graph where
  verts := [0, 1]
  edges := [(0, 1)]
  verts_nodup := by decide
  edges_nodup := by decide
  edge_lt := by decide
  edge_mem := by decide

-- 度數計算
example : triangle.deg 0 = 2 := rfl
example : triangle.deg 1 = 2 := rfl
example : path3.deg 1 = 2 := rfl
example : path3.deg 0 = 1 := rfl

-- 握手定理：度數總和 = 2|E|
example : (triangle.verts.map triangle.deg).sum = 6 := rfl
example := Graph.handshake triangle
example := Graph.handshake path3

/-- 三角形連通。 -/
theorem triangle_connected : triangle.Connected := by
  refine ⟨by decide, fun u hu v hv => ?_⟩
  simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at hu hv
  cases hu with
  | inl hu =>
    subst hu
    cases hv with
    | inl hv => subst hv; exact Graph.Reach.refl _
    | inr hv =>
      cases hv with
      | inl hv => subst hv; exact Graph.Reach.step (Graph.Reach.refl _) (Or.inl (by decide))
      | inr hv => subst hv; exact Graph.Reach.step (Graph.Reach.refl _) (Or.inl (by decide))
  | inr hu =>
    cases hu with
    | inl hu =>
      subst hu
      cases hv with
      | inl hv => subst hv; exact Graph.Reach.step (Graph.Reach.refl _) (Or.inr (by decide))
      | inr hv =>
        cases hv with
        | inl hv => subst hv; exact Graph.Reach.refl _
        | inr hv => subst hv; exact Graph.Reach.step (Graph.Reach.refl _) (Or.inl (by decide))
    | inr hu =>
      subst hu
      cases hv with
      | inl hv => subst hv; exact Graph.Reach.step (Graph.Reach.refl _) (Or.inr (by decide))
      | inr hv =>
        cases hv with
        | inl hv => subst hv; exact Graph.Reach.step (Graph.Reach.refl _) (Or.inr (by decide))
        | inr hv => subst hv; exact Graph.Reach.refl _

-- 三角形連通且度數全偶 ⇒ 存在 Euler 迴路
example : ∃ L, Graph.IsEulerCircuit triangle L :=
  Graph.euler_of_even_connected triangle_connected (by decide)

/-- 明確的 Euler 迴路 `0 → 1 → 2 → 0`。 -/
theorem triangle_euler : Graph.IsEulerCircuit triangle [(0, 1), (1, 2), (2, 0)] := by
  refine ⟨⟨rfl, rfl, trivial⟩, ?_, fun e he => by
    simp only [List.head?_cons, Option.some.injEq] at he
    subst he; rfl⟩
  show ([(0, 1), (1, 2), (0, 2)] : List (Nat × Nat)).Perm [(0, 1), (0, 2), (1, 2)]
  exact List.Perm.cons _ (List.Perm.swap _ _ _)

-- 逆方向：Euler 迴路 ⇒ 度數全偶
example (v : Nat) : triangle.deg v % 2 = 0 := Graph.euler_even triangle_euler v

/-- 單邊圖連通。 -/
theorem edge1_connected : edge1.Connected := by
  refine ⟨by decide, fun u hu v hv => ?_⟩
  simp only [edge1, List.mem_cons, List.not_mem_nil, or_false] at hu hv
  cases hu with
  | inl hu =>
    subst hu
    cases hv with
    | inl hv => subst hv; exact Graph.Reach.refl _
    | inr hv => subst hv; exact Graph.Reach.step (Graph.Reach.refl _) (Or.inl (by decide))
  | inr hu =>
    subst hu
    cases hv with
    | inl hv => subst hv; exact Graph.Reach.step (Graph.Reach.refl _) (Or.inr (by decide))
    | inr hv => subst hv; exact Graph.Reach.refl _

/-- 單邊圖無環。 -/
theorem edge1_acyclic : edge1.Acyclic := by
  intro e he hreach
  simp only [edge1, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  cases hreach with
  | step _ hadj =>
    simp only [edge1, List.erase_cons_head] at hadj
    cases hadj with
    | inl h => cases h
    | inr h => cases h

-- 單邊圖是樹：|E| + 1 = |V|
example : edge1.edges.length + 1 = edge1.verts.length :=
  Graph.tree_edges edge1 edge1_connected edge1_acyclic

end Examples.Graph
