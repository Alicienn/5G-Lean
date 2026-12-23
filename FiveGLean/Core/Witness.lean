/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Lean

/-!
# Witnesses of theorem hypotheses

A theorem whose hypotheses cannot all hold at once is true and says nothing.
`witness thm := proof` rules this out: from the statement of `thm` it builds the
proposition "there are arguments that satisfy every hypothesis",

```
theorem thm (x : α) (y : β) (h₁ : P x) (h₂ : Q x y) : R x y
-- witness thm proves: ∃ x, P x ∧ ∃ y, Q x y
```

and checks `proof` against it. The statement is derived from the theorem, so it
cannot drift: a hypothesis that is added or strengthened makes the witness fail
to compile. The proof is recorded as `thm.satisfiable`.

Arguments that no hypothesis depends on are left out: the witness does not have
to provide them. Instance arguments are synthesised when possible.

`tools/vacuity/required.txt` lists the theorems that must have a witness; the CI
job of `tools/vacuity` checks it.
-/

namespace FiveGLean.Witness

open Lean Meta Elab Command Term

/-- The satisfiability statement of the telescope `xs`: an existential over the
arguments that the hypotheses mention, conjoined with the hypotheses. -/
partial def satisfiable (xs : Array Expr) : MetaM Expr := do
  -- The arguments some hypothesis depends on, directly or through a type.
  let mut used : FVarIdSet := {}
  for x in xs.reverse do
    let t ← instantiateMVars (← inferType x)
    if (← isProp t) || used.contains x.fvarId! then
      for d in (collectFVars {} t).fvarIds do used := used.insert d
  let mut body : Option Expr := none
  for x in xs.reverse do
    let t ← instantiateMVars (← inferType x)
    let prop ← isProp t
    unless prop || used.contains x.fvarId! do continue
    match body with
    | none =>
      if prop then body := some t
      else body := some (← mkAppM ``Nonempty #[t])
    | some b =>
      if prop && !b.containsFVar x.fvarId! then body := some (mkAnd t b)
      else body := some (← mkAppM ``Exists #[← mkLambdaFVars #[x] b])
  return body.getD (mkConst ``True)

/-- The satisfiability statement of the hypotheses of `type`. -/
def statementOf (type : Expr) : MetaM Expr :=
  forallTelescope type fun xs _ => do
    let e ← satisfiable xs
    instantiateMVars e

/-- `witness thm := proof` checks that the hypotheses of `thm` can all hold. -/
syntax (name := witnessCmd) "witness " ident " := " term : command

@[command_elab witnessCmd]
def elabWitness : CommandElab := fun stx => do
  match stx with
  | `(command| witness $id:ident := $proof:term) => liftTermElabM do
    let name ← realizeGlobalConstNoOverloadWithInfo id
    let info ← getConstInfo name
    let goal ← statementOf info.type
    let value ← elabTermEnsuringType proof goal
    synthesizeSyntheticMVarsNoPostponing
    let value ← instantiateMVars value
    if value.hasSorry || value.hasExprMVar then
      throwError "the witness of {name} is incomplete"
    addDecl <| .thmDecl
      { name := name ++ `satisfiable, levelParams := info.levelParams, type := goal, value }
  | _ => throwUnsupportedSyntax

end FiveGLean.Witness
