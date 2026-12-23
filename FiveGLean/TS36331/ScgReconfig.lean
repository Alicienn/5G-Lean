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
  /-- Update S-KeNB from KeNB and the received `scg-Counter`. -/
  | updateKey (counter : Nat)
  /-- Derive KUPenc for `cipheringAlgorithmSCG`. -/
  | deriveUpKey (algorithm : Nat)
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

@[req "REQ-36331-5.3.10.10-011" "REQ-36331-5.3.10.10-012" "REQ-36331-5.3.10.10-014"]
def releaseScg (hasSplitOrScg drbToAddMod : Bool) : List Action :=
  .releaseScg :: (if hasSplitOrScg && drbToAddMod then [.reconfigureDrb] else []) ++
    [.stopT313, .stopT307]

structure Part where
  /-- `scg-Counter`, if received. -/
  counter : Option Nat
  /-- `cipheringAlgorithmSCG` of `mobilityControlInfoSCG`. -/
  cipheringAlgorithm : Nat := 0
  dedicated : Bool
  splitOrScg : Bool
  /-- The message has a `drb-ToAddModList`. -/
  drbToAddMod : Bool := true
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
  (match p.counter with
   | some c => [.updateKey c, .deriveUpKey p.cipheringAlgorithm, .applyCiphering]
   | none => []) ++ when_ p.dedicated [.dedicated]

@[req "REQ-36331-5.3.10.10-019" "REQ-36331-5.3.10.10-020" "REQ-36331-5.3.10.10-021"
  "REQ-36331-5.3.10.10-022"]
def cellsPart (p : Part) : List Action :=
  when_ (p.splitOrScg && p.drbToAddMod) [.reconfigureDrb] ++ when_ p.releaseList [.releaseScells] ++
  when_ p.pscell [.addPscell] ++ when_ p.addList [.addScells]

@[req "REQ-36331-5.3.10.10-023" "REQ-36331-5.3.10.10-024" "REQ-36331-5.3.10.10-025"
  "REQ-36331-5.3.10.10-026"]
def mobilityPart (p : Part) : List Action :=
  when_ p.mobility [.applyMobility] ++ when_ p.rachSkip [.rachSkip] ++
  when_ p.change ([.resumeDrbs, .stopT313] ++ when_ (!p.mbb) [.startT307] ++ [.synchronise])

/-- After the random access on the PSCell succeeds (or, with `rach-SkipSCG`,
a PDCCH to the C-RNTI arrives). -/
@[req "REQ-36331-5.3.10.10-029" "REQ-36331-5.3.10.10-030" "REQ-36331-5.3.10.10-031"]
def onRandomAccessSuccess (rachSkip : Bool) : List Action :=
  .stopT307 :: when_ rachSkip [.releaseRachSkip] ++ [.applyWithoutSfn]

/-- The configurations that need the SFN of the target PSCell are applied upon
acquiring it. -/
@[req "REQ-36331-5.3.10.10-032"]
def onSfnAcquired (randomAccessDone sfnAcquired : Bool) : List Action :=
  when_ (randomAccessDone && sfnAcquired) [.applyWithSfn]

theorem success_stops_t307 (b : Bool) : (onRandomAccessSuccess b).head? = some .stopT307 := rfl

theorem no_key_without_counter (p : Part) (h : p.counter = none) (c : Nat) :
    .updateKey c ∉ keysPart p := by
  cases hd : p.dedicated <;> simp [keysPart, when_, h, hd]

end FiveGLean.TS36331.ScgReconfig
