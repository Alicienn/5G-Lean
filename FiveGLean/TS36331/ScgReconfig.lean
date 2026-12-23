/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.10.10: SCG reconfiguration

SCG release or change without a handover, SCG release, and the reconfiguration
of the SCG with its random access.
-/

namespace FiveGLean.TS36331.ScgReconfig

inductive DrbKind
  | scg
  | split
  | mcg
  deriving Repr, DecidableEq

structure Drb where
  id : Nat
  kind : DrbKind
  /-- The bearer moves to `scg` in this message. -/
  toScg : Bool
  deriving Repr, DecidableEq

inductive Action
  | stopT313
  | startT307
  | synchronise
  | resetScgMac
  | reestablishScg (id : Nat)
  | recoverSplit (id : Nat)
  | reestablishMcg (id : Nat)
  | deactivateScells
  | releaseScg
  | reconfigureDrb
  | stopT307
  | updateKey
  | deriveUpKey
  | applyCiphering
  | dedicated
  | releaseScells
  | addPscell
  | addScells
  | applyMobility
  | rachSkip
  | resumeDrbs
  | releaseRachSkip
  | applyWithoutSfn
  | applyWithSfn
  deriving Repr, DecidableEq

/-- Make-before-break starts T307 and synchronises before the source PSCell is
stopped. -/
@[req "REQ-36331-5.3.10.10-002" "REQ-36331-5.3.10.10-003" "REQ-36331-5.3.10.10-004"
  "REQ-36331-5.3.10.10-005"]
def makeBeforeBreak : List Action := [.stopT313, .startT307, .synchronise]

/-- What a bearer needs on release or change without handover. -/
@[req "REQ-36331-5.3.10.10-007" "REQ-36331-5.3.10.10-008" "REQ-36331-5.3.10.10-009"]
def drbAction (d : Drb) : List Action :=
  match d.kind with
  | .scg => [.reestablishScg d.id]
  | .split => [.recoverSplit d.id]
  | .mcg => if d.toScg then [.reestablishMcg d.id] else []

@[req "REQ-36331-5.3.10.10-006" "REQ-36331-5.3.10.10-010"]
def releaseOrChange (scgConfigured neDc : Bool) (drbs : List Drb) : List Action :=
  (if scgConfigured then [.resetScgMac] else []) ++
  (if neDc then [] else drbs.flatMap drbAction) ++ [.deactivateScells]

@[req "REQ-36331-5.3.10.10-011" "REQ-36331-5.3.10.10-012" "REQ-36331-5.3.10.10-013"
  "REQ-36331-5.3.10.10-014"]
def releaseScg (hasSplitOrScg : Bool) : List Action :=
  .releaseScg :: (if hasSplitOrScg then [.reconfigureDrb] else []) ++ [.stopT313, .stopT307]

structure Part where
  counter : Bool
  dedicated : Bool
  splitOrScg : Bool
  releaseList : Bool
  pscell : Bool
  addList : Bool
  mobility : Bool
  rachSkip : Bool
  change : Bool
  mbb : Bool
  deriving Repr, DecidableEq

private def when_ (b : Bool) (a : List Action) : List Action := if b then a else []

@[req "REQ-36331-5.3.10.10-015" "REQ-36331-5.3.10.10-016" "REQ-36331-5.3.10.10-017"
  "REQ-36331-5.3.10.10-018"]
def keysPart (p : Part) : List Action :=
  when_ p.counter [.updateKey, .deriveUpKey, .applyCiphering] ++ when_ p.dedicated [.dedicated]

@[req "REQ-36331-5.3.10.10-019" "REQ-36331-5.3.10.10-020" "REQ-36331-5.3.10.10-021"
  "REQ-36331-5.3.10.10-022"]
def cellsPart (p : Part) : List Action :=
  when_ p.splitOrScg [.reconfigureDrb] ++ when_ p.releaseList [.releaseScells] ++
  when_ p.pscell [.addPscell] ++ when_ p.addList [.addScells]

@[req "REQ-36331-5.3.10.10-023" "REQ-36331-5.3.10.10-024" "REQ-36331-5.3.10.10-025"
  "REQ-36331-5.3.10.10-026"]
def mobilityPart (p : Part) : List Action :=
  when_ p.mobility [.applyMobility] ++ when_ p.rachSkip [.rachSkip] ++
  when_ p.change ([.resumeDrbs, .stopT313] ++ when_ (!p.mbb) [.startT307] ++ [.synchronise])

@[req "REQ-36331-5.3.10.10-027" "REQ-36331-5.3.10.10-028"]
def reconfigure (p : Part) : List Action := keysPart p ++ cellsPart p ++ mobilityPart p

/-- After the random access on the PSCell succeeds. -/
@[req "REQ-36331-5.3.10.10-029" "REQ-36331-5.3.10.10-030" "REQ-36331-5.3.10.10-031"
  "REQ-36331-5.3.10.10-032"]
def onRandomAccessSuccess (rachSkip : Bool) : List Action :=
  .stopT307 :: when_ rachSkip [.releaseRachSkip] ++ [.applyWithoutSfn, .applyWithSfn]

theorem success_stops_t307 (b : Bool) : (onRandomAccessSuccess b).head? = some .stopT307 := rfl

theorem no_key_without_counter (p : Part) (h : p.counter = false) : .updateKey ∉ keysPart p := by
  cases hd : p.dedicated <;> simp [keysPart, when_, h, hd]

end FiveGLean.TS36331.ScgReconfig
