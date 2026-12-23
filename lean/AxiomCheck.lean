import Lean
import BrTaxChecks

/-!
Verificação de axiomas (fora da biblioteca; roda com `lake env lean AxiomCheck.lean`).

Percorre todos os teoremas do namespace `BrTaxChecks` e falha se algum depender de axioma fora do
núcleo usual (`propext`, `Quot.sound`, `Classical.choice`). Isso pega `sorry` (`sorryAx`) e
`native_decide` (`Lean.ofReduceBool`), que confiaria no compilador em vez do kernel.
-/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed := [``propext, ``Quot.sound, ``Classical.choice]
  let mut total := 0
  let mut porAxioma : Std.HashMap Name Nat := {}
  let mut violacoes : Array (Name × Name) := #[]
  for (name, ci) in env.constants.toList do
    if (`BrTaxChecks).isPrefixOf name && ci matches .thmInfo _ && !name.isInternal then
      total := total + 1
      let axs ← liftCoreM <| Lean.collectAxioms name
      for a in axs do
        porAxioma := porAxioma.insert a (porAxioma.getD a 0 + 1)
        if !allowed.contains a then
          violacoes := violacoes.push (name, a)
  logInfo m!"{total} teoremas verificados (inclui lemas de equação gerados pelo Lean); uso de axiomas: {porAxioma.toList}"
  unless violacoes.isEmpty do
    throwError m!"axiomas não permitidos: {violacoes}"
