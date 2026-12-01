/-
# 公理稽核（CI 用）

對 `Minilib` 命名空間下**每一個**常數計算公理依賴；
出現 `sorryAx` 或白名單以外的公理即報錯（CI 失敗）。

執行：`lake env lean scripts/AxiomAudit.lean`
-/
import Lean
import Minilib

open Lean Elab Command

/-- 允許的公理：Lean 標準三條＋本庫四條。 -/
def allowedAxioms : List Name :=
  [``propext, ``Quot.sound, ``Classical.choice,
   `Minilib.em, `Minilib.Real, `Minilib.instLinearOrderedFieldReal, `Minilib.completeness]

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut total := 0
  let mut bad : Array (Name × Name) := #[]
  let mut usesCompleteness : Array Name := #[]
  for (name, info) in env.constants.map₁.toList do
    unless (`Minilib).isPrefixOf name && !name.isInternal do continue
    unless info matches .thmInfo _ do continue
    total := total + 1
    let axs ← liftCoreM <| collectAxioms name
    for a in axs do
      unless allowedAxioms.contains a do bad := bad.push (name, a)
    if axs.contains `Minilib.completeness then
      usesCompleteness := usesCompleteness.push name
  logInfo m!"公理稽核：檢查 {total} 條定理；用到完備性的有 {usesCompleteness.size} 條"
  let names := (usesCompleteness.map toString).qsort (· < ·)
  logInfo m!"用到完備性：{names.toList}"
  if bad.isEmpty then
    logInfo "✔ 無 sorryAx、無白名單外公理"
  else
    for (n, a) in bad do logError m!"✘ {n} 依賴 {a}"
    throwError "公理稽核失敗：{bad.size} 處違規"
