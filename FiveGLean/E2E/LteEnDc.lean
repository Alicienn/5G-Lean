/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.E2E.LteCommon

/-!
# Adding and releasing an EN-DC secondary node with lost messages and a silent en-gNB

The UE (TS 36.331), the MeNB and the en-gNB (TS 36.423 clause 8.7) add the en-gNB for one SN
terminated bearer (E-RAB 5, NR DRB 1), and possibly release it again, on the decision of either
node.

## What may be lost

* `SGNB ADDITION REQUEST` and its acknowledgement, and `SGNB RECONFIGURATION COMPLETE` (a node
  that does not answer: X2AP runs over SCTP);
* on the radio, the reconfiguration and the UE's answer. The loss means that the radio link
  failed: the UE finds out, re-establishes, and the MeNB then releases the SgNB
  (`releaseAfterReestablishment`), since the UE has released the NR secondary cell group.

The release messages between the nodes, the re-establishment messages and the radio messages of a
re-establishment are not lost. Timers expire once no message is in flight and the UE has done its
own recovery.
-/

namespace FiveGLean.E2E.Lte.EnDc

open FiveGLean.Core FiveGLean.TS36331 FiveGLean.E2E
open FiveGLean.TS36423.EnDc

inductive Peer where
  | ue | mn | sn
  deriving DecidableEq, Repr

inductive Body where
  | toSn (m : MnToSn)
  | toMn (m : SnToMn)
  | dl (m : DlMsg)
  | ul (m : UlMsg)

structure Msg where
  src : Peer
  dst : Peer
  body : Body

def msg (a b : Peer) (body : Body) : Msg := ⟨a, b, body⟩

def sameLink (a b : Msg) : Bool := a.src == b.src && a.dst == b.dst

/-- A release decided once the addition is over. -/
inductive Decision where
  | none | byMeNb | bySgNb
  deriving DecidableEq, Repr

structure Setup where
  releaseAfterReestablishment : Bool := true

def bearer : ErabToAdd :=
  { id := 5, config := ⟨true, true, true⟩, security := some .preferred, dlForwarding := true,
    s1UlTunnel := some 100, meNbDlAtMcg := some 200 }

def request : AdditionRequest :=
  { erabs := [bearer], capabilities := ⟨[1, 2], [1, 2]⟩, ies := { securityKey := some 42 } }

/-- The reconfiguration with the NR secondary cell group, or the one that releases it together
with the SN terminated bearer. -/
def reconfiguration (mn : MnUe) : Reconfig :=
  if mn.added then reconfigurationFor mn
  else { nrConfig := some .release,
         nrRadioBearerConfig1 := some { drbToRelease := [1] } }

structure Nodes where
  ue : UeSt
  mn : MnUe := {}
  sn : SnUe := {}
  /-- A radio message was lost: the radio link has failed and the UE has not yet noticed. -/
  linkFailed : Bool := false
  decision : Decision := .none

/-- A step of the MeNB, with what it sends. -/
def mnStep (n : Nodes) (e : MnEvent) : Nodes × List Msg :=
  let r := n.mn.step {} e
  let n := { n with mn := r.1 }
  let reconfigure := r.2.contains .reconfigureUe
  (n,
    (r.2.filterMap fun | .send m => some (msg .mn .sn (.toSn m)) | _ => Option.none) ++
    (if reconfigure then [msg .mn .ue (.dl (.reconfiguration (reconfiguration r.1)))] else []))

def snStep (n : Nodes) (e : SnEvent) : Nodes × List Msg :=
  let r := n.sn.step {} e
  ({ n with sn := r.1 },
    r.2.filterMap fun | .send m => some (msg .sn .mn (.toMn m)) | _ => Option.none)

def recv (s : Setup) (n : Nodes) (m : Msg) : Option (Nodes × List Msg) :=
  match m.dst, m.body with
  | .sn, .toSn x => some (snStep n (.rx x))
  | .mn, .toMn x => some (mnStep n (.rx x))
  | .ue, .dl d =>
    let r := ueReceive n.ue d
    some ({ n with ue := r.1 }, r.2.map fun u => msg .ue .mn (.ul u))
  | .mn, .ul (.reconfigurationComplete _) => some (mnStep n (.reconfigurationResult Option.none))
  | .mn, .ul (.reestablishmentRequest _) =>
    let answer := msg .mn .ue (.dl .reestablishment)
    if s.releaseAfterReestablishment && n.mn.added then
      let r := mnStep n (.releaseSn {})
      some (r.1, answer :: r.2)
    else some (n, [answer])
  -- The first reconfiguration after a re-establishment resumes the bearers; without an SgNB and
  -- without a release under way it carries the MeNB's view, which has no NR part.
  | .mn, .ul .reestablishmentComplete =>
    let c := if !n.mn.added && !n.mn.releasing then reconfiguration n.mn else {}
    some (n, [msg .mn .ue (.dl (.reconfiguration c))])
  | .mn, .ul _ => some (n, [])
  | _, _ => Option.none

def net (s : Setup) : Choreo Nodes Msg := { recv := recv s, sameLink := sameLink }

/-- What the UE does by itself once the links are quiet. -/
def ueRecovery (n : Nodes) : List (Nodes × List Msg) :=
  match n.ue.st.proc with
  | .reestSelecting _ =>
    let r := ueInput n.ue (.lower .eutraCellSelected)
    [({ n with ue := r.1 }, r.2.map fun u => msg .ue .mn (.ul u))]
  | _ =>
    if n.linkFailed && settled n.ue then
      let r := ueInput n.ue (.lower .rlcMaxRetx)
      [({ n with ue := r.1, linkFailed := false }, r.2.map fun u => msg .ue .mn (.ul u))]
    else []

/-- `TDCprep` at the MeNB and `TDCoverall` at the en-gNB, then the pending decision. -/
def networkStep (n : Nodes) : List (Nodes × List Msg) :=
  let timers :=
    (if n.mn.tdcPrep.isSome then [mnStep n .tdcPrepExpiry] else []) ++
    (if n.sn.tdcOverall.isSome then [snStep n .tdcOverallExpiry] else [])
  if !timers.isEmpty then timers else
    match n.decision with
    | .none => []
    | .byMeNb => [mnStep { n with decision := .none } (.releaseSn {})]
    | .bySgNb =>
      [snStep { n with decision := .none } (.startRelease { cause := .unspecified })]

def quiet (n : Nodes) : List (Nodes × List Msg) :=
  match ueRecovery n with
  | [] => networkStep n
  | l => l

structure Lossy where
  c : Nodes × List Msg
  losses : Nat

def droppable (m : Msg) : Bool :=
  match m.body with
  | .toSn (.additionRequest _) | .toSn (.reconfigurationComplete _)
  | .toMn (.additionAck ..) => true
  | .dl (.reconfiguration r) => r.nrConfig.isSome
  | .ul (.reconfigurationComplete _) => true
  | _ => false

/-- Losing a radio message fails the radio link. -/
def dropped (n : Nodes) (m : Msg) : Nodes :=
  match m.body with
  | .dl _ | .ul _ => { n with linkFailed := true }
  | _ => n

def succ (s : Setup) (x : Lossy) : List (Option Lossy) :=
  ((net s).succ x.c).map (·.map fun c => { x with c := c }) ++
  (match x.losses with
   | 0 => []
   | k + 1 => (List.range x.c.2.length).filterMap fun i =>
      (x.c.2[i]?).bind fun m =>
        if droppable m then
          some (some { c := (dropped x.c.1 m, x.c.2.eraseIdx i), losses := k })
        else Option.none) ++
  (if x.c.2.isEmpty then (quiet x.c.1).map fun c => some { x with c := c } else [])

/-- The MeNB has sent `SGNB ADDITION REQUEST`. -/
def start (d : Decision) (losses : Nat) : Lossy :=
  { c := mnStep { ue := ueStart, decision := d } (.addSn request), losses := losses }

/-! ## Properties -/

def ueNrDrbs (n : Nodes) : List Nat := n.ue.st.cfg.nr.drbs.map (·.val)

/-- At every state: the en-gNB and the MeNB never add a second bearer, and a UE with the NR
secondary cell group has its NR bearer. -/
def safe (x : Lossy) : Bool :=
  let n := x.c.1
  decide (n.mn.erabs.length ≤ 1) && decide (n.sn.erabs.length ≤ 1) &&
  (!n.ue.st.cfg.endc.scg || ueNrDrbs n == [1])

/-- The SgNB is added on all three. -/
def added (n : Nodes) : Bool :=
  settled n.ue && n.ue.st.cfg.endc.scg && ueNrDrbs n == [1] && n.mn.added &&
  n.sn.context.isSome && n.mn.erabs.map (·.1) == [5] && n.sn.erabs.map (·.1) == [5] &&
  n.mn.tdcPrep.isNone && n.sn.tdcOverall.isNone

/-- Nothing of the SgNB is left on any of the three. -/
def absent (n : Nodes) : Bool :=
  settled n.ue && !n.ue.st.cfg.endc.scg && (ueNrDrbs n).isEmpty && !n.mn.added &&
  n.sn.context.isNone && n.sn.erabs.isEmpty && n.mn.tdcPrep.isNone && n.sn.tdcOverall.isNone

def goal (x : Lossy) : Bool := added x.c.1 || absent x.c.1

/-! ## Theorems -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem add_loss_check :
    Explore.check (succ {}) safe goal 80 (start .none 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem menb_release_loss_check :
    Explore.check (succ {}) safe goal 80 (start .byMeNb 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem sgnb_release_loss_check :
    Explore.check (succ {}) safe goal 80 (start .bySgNb 2) = true := by
  decide +kernel

/-- With up to two lost messages, whichever node decides to release the SgNB, if any: every run
is safe (no second bearer, no NR secondary cell group without its bearer), no message is
unexpected, the run ends within 80 steps, and a run with nothing left to do has the SgNB added on
the UE, the MeNB and the en-gNB, or nothing of it left on any of them. -/
theorem endc_loss_sound {d : Decision} {k : Nat} {t : Lossy}
    (h : Explore.Steps (succ {}) (start d 2) k t) :
    safe t = true ∧ none ∉ succ {} t ∧ (succ {} t = [] → goal t = true) ∧ k < 80 := by
  cases d
  · exact Explore.check_sound add_loss_check h
  · exact Explore.check_sound menb_release_loss_check h
  · exact Explore.check_sound sgnb_release_loss_check h

theorem endc_adds :
    ∃ k t, Explore.Steps (succ {}) (start .none 2) k t ∧
      ((succ {} t).isEmpty && added t.c.1) = true :=
  Explore.somewhere_sound (fuel := 60) (by decide +kernel)

theorem endc_ends_without_sgnb :
    ∃ k t, Explore.Steps (succ {}) (start .none 2) k t ∧
      ((succ {} t).isEmpty && absent t.c.1) = true :=
  Explore.somewhere_sound (fuel := 60) (by decide +kernel)

/-- If the MeNB does nothing about the SgNB after a re-establishment, a run ends with the MeNB and
the en-gNB holding an SgNB whose secondary cell group the UE has released. -/
theorem endc_without_release_keeps_sgnb :
    ∃ k t, Explore.Steps (succ { releaseAfterReestablishment := false }) (start .none 2) k t ∧
      ((succ { releaseAfterReestablishment := false } t).isEmpty && settled t.c.1.ue &&
        !t.c.1.ue.st.cfg.endc.scg && t.c.1.mn.added && t.c.1.sn.context.isSome) = true :=
  Explore.somewhere_sound (fuel := 60) (by decide +kernel)

end FiveGLean.E2E.Lte.EnDc
