/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.E2E.Release
import FiveGLean.E2E.Memo

/-!
# A network-requested release crossed with an N2 handover

The source NG-RAN node starts an N2 handover and, at any later moment, the SMF decides to release
the PDU session, so every interleaving of the two procedures is explored. The collision rules (TS
38.413 clause 8.4.1.2, TS 23.502 clause 4.9.1.3.1, TS 29.502, TS 29.518 and TS 29.244) and the
limits are listed in `docs/E2E.md`.

This module is not part of the default build: its main proof needs about 13 GB of memory. Build it
with `lake build FiveGLeanHeavy`.
-/

namespace FiveGLean.E2E.Crossing

open FiveGLean.Core FiveGLean.TS38413 FiveGLean.E2E FiveGLean.E2E.Release

deriving instance DecidableEq for Nas, SmUpdate, Body, Msg
open FiveGLean.TS24501.SM in
deriving instance DecidableEq for ModRel.Ctx, ModRel.ModFacts, ModRel.ModCtx, ModRel.SessInfo,
  ModRel.UeSt, NetRel.Smf.SmfInfo, NetRel.Smf.Pending, NetRel.Smf.SmfSt, NetRel.Ue.UeInfo,
  NetRel.Ue.UeSt, FiveGLean.E2E.Release.St

/-- The network of the release, with what the SMF knows of the handover. -/
structure St where
  r : Release.St
  /-- The SMF has decided on the release. -/
  decided : Bool := false
  /-- The SMF accepted a HANDOVER REQUIRED and was not yet notified of the arrival. -/
  inHandover : Bool := false
  /-- The release decided during the handover, to start after it. -/
  deferred : Bool := false
  /-- The source NG-RAN node sent HANDOVER REQUIRED and the preparation has not ended. -/
  preparing : Bool := true
  /-- The release command the source keeps until the cancellation of the handover is
  acknowledged. -/
  held : Option Msg := none
  deriving DecidableEq

/-- A step of the release module, as a step here. -/
def lift (s : St) (x : Release.St × List Msg) : St × List Msg := ({ s with r := x.1 }, x.2)

/-- A delivery handled by the handlers of the network. -/
def base (s : St) (m : Msg) : Option (St × List Msg) :=
  (FiveGLean.E2E.recv s.r.n m).map fun q => ({ s with r := { s.r with n := q.1 } }, q.2)

/-- The AMF makes the preparation fail toward the source. -/
def failPrep (s : St) (a : AmfNode) : Option (St × List Msg) :=
  match Ngap.amfStepOk (TS38413.Mobility.aOnEnv a.mobSource
      (.handoverPrepareFailed (.radioNetwork 0) none)) with
  | some (g, some out, _) =>
    some ({ s with r := { s.r with n := { s.r.n with amf := { a with mobSource := g, wait := .idle } } } },
      [«to» .amf a.ran (.ngap out none)])
  | _ => none

/-- Delivery of a message, with the collision rules. -/
@[req "REQ-29518-5.2.2.3.1.2-030"]
def recv (s : St) (m : Msg) : Option (St × List Msg) :=
  let n := s.r.n
  match m.dst, m.body with
  | .amf, .n1n2ReleaseTransfer psi pti cause _ =>
    if n.amf.wait = .handoverPreparation then
      some (s, [«to» .amf .smf (.updateSmContext (.temporaryReject psi pti cause))])
    else (Release.recv s.r m).map (lift s)
  | .smf, .updateSmContext (.temporaryReject psi pti cause) =>
    some (s, [«to» .smf .amf (.n1n2ReleaseTransfer psi pti cause true)])
  | .smf, .updateSmContext .handoverRequired =>
    if s.r.smf.pend.isSome || n.smf.session.isNone then
      some (s, [«to» .smf .amf .handoverRefused])
    else (base s m).map fun q => ({ q.1 with inHandover := true }, q.2)
  | .amf, .handoverRefused =>
    -- The source may have cancelled the preparation in the meantime.
    if n.amf.wait = .handoverPreparation then failPrep s n.amf else some (s, [])
  | .smf, .updateSmContext .handoverNotify =>
    (base s m).map fun q =>
      let s1 := { q.1 with inHandover := false }
      if s1.deferred then
        let x := smfReleases s1.r none
        ({ s1 with r := x.1, deferred := false }, q.2 ++ x.2)
      else (s1, q.2)
  | .amf, .ngap x _ =>
    if x.ep = .pduSessionResourceRelease then (Release.recv s.r m).map (lift s)
    else if x.ep = .handoverPreparation ∧ x.kind = .initiating ∧ !n.amf.smContext then
      match Ngap.amfStepOk (TS38413.Mobility.aOnMsg Ngap.mobCfg n.amf.mobSource x) with
      | some (g, _, _) => failPrep s { n.amf with mobSource := g }
      | none => none
    else base s m
  | .sran, .ngap _ (some (.releaseCommand ..)) =>
    if s.preparing then
      -- TS 38.413 clause 8.4.1.2: cancel the preparation, then continue with the release.
      match Ngap.gnbStepOk (TS38413.Mobility.onEnv Ngap.mobCfg n.sran.mob
          (.cancelHandover (.radioNetwork 0))) with
      | some (g, some out, _) =>
        some ({ s with preparing := false, held := some m,
                       r := { s.r with n := { n with sran := { n.sran with mob := g } } } },
          [«to» .sran .amf (.ngap out none)])
      | _ => none
    else (Release.recv s.r m).map (lift s)
  | .sran, .ngap x none =>
    if x.ep = .handoverPreparation ∧ x.kind = .unsuccessful then
      if s.held.isSome then some (s, [])
      else
        match Ngap.gnbStepOk (TS38413.Mobility.onMsg Ngap.mobCfg n.sran.mob x) with
        | some (g, _, _) =>
          some ({ s with preparing := false,
                         r := { s.r with n := { n with sran := { n.sran with mob := g } } } }, [])
        | none => none
    else if x.ep = .handoverPreparation then
      (Release.recv s.r m).map fun q => ({ s with r := q.1, preparing := false }, q.2)
    else if x.ep = .handoverCancel then
      match s.held, Ngap.gnbStepOk (TS38413.Mobility.onMsg Ngap.mobCfg n.sran.mob x) with
      | some command, some (g, _, _) =>
        let r1 := { s.r with n := { n with sran := { n.sran with mob := g } } }
        (Release.recv r1 command).map fun q => ({ s with r := q.1, held := none }, q.2)
      | _, _ => none
    else (Release.recv s.r m).map (lift s)
  | .tran, .ngap x (some (.releaseCommand psi pti cause)) =>
    let g := PduSession.gnbStep Ngap.gnbCfg n.tran.ngap (.inl x)
    (g.2.findSome? fun | .inl y => some y | .inr _ => none).bind fun y =>
      some ({ s with r := { s.r with n := { n with tran := { n.tran with ngap := g.1, ul := none, dl := none } } } },
        [«to» .tran .ue (.rrcReconfiguration (some (.releaseCommand psi pti cause))),
          «to» .tran .amf (.ngap y none)])
  | .upf, .n4SessionModificationRequest _ _ =>
    if n.upf.session then base s m
    else some (s, [«to» .upf .smf .n4SessionModificationResponse])
  | _, _ => (Release.recv s.r m).map (lift s)

/-- The network with the collision rules. -/
def net : Choreo St Msg := { recv := recv, sameLink := Msg.sameLink }

/-- The source has decided on the handover; the release is not yet decided. -/
def start0 : St × List Msg :=
  let h := n2HandoverStart
  ({ r := { Release.start with n := { Release.start.n with sran := h.1.sran } } }, h.2)

/-- The SMF decides to release the session. -/
def decideRelease (s : St × List Msg) : St × List Msg :=
  let c := { s.1 with decided := true }
  if c.inHandover then ({ c with deferred := true }, s.2)
  else
    let x := smfReleases c.r none
    ({ c with r := x.1 }, s.2 ++ x.2)

/-- A delivery, the decision to release, or a timer expiry once nothing else can happen. -/
def succ (s : St × List Msg) : List (Option (St × List Msg)) :=
  let l := net.succ s ++ (if s.1.decided then [] else [some (decideRelease s)])
  if l.isEmpty then (expiries s.1.r).map fun x => some (lift s.1 x) else l

/-- Downlink data only goes to a node that serves the UE, and the UE and the AMF agree. -/
def safe (s : St × List Msg) : Bool :=
  downlinkHasContext s.1.r.n && registrationAgrees s.1.r.n && connectionAgrees s.1.r.n

/-- The session is gone everywhere, and the UE is at the node the AMF uses, whether the handover
went through or not. -/
def clean (s : St × List Msg) : Bool :=
  let n := s.1.r.n
  s.1.decided && !s.1.deferred && n.smf.session.isNone && n.upf.session == false &&
    n.upf.dl == none && n.smf.dl == none && n.sran.dl == none && n.tran.dl == none &&
    n.amf.smContext == false && n.amf.wait == .idle && n.ue.sm.state == .pduSessionInactive &&
    n.ue.cell == n.amf.ran && (n.ran n.amf.ran).context && s.1.r.t3592 == false &&
    s.1.held.isNone

/-! ## The proof -/

/-- A cheap fingerprint of a message, to spread the states over the buckets of the search. -/
def tag (m : Msg) : Nat :=
  let node : Node → Nat
    | .ue => 0 | .sran => 1 | .tran => 2 | .amf => 3 | .smf => 4 | .upf => 5
  let body : Body → Nat
    | .rrc _ => 1 | .rrcReconfiguration (some _) => 2 | .rrcReconfiguration none => 3
    | .rrcReconfigurationComplete => 4 | .ngap x _ => 5 + (if x.kind = .initiating then 0 else 1)
    | .updateSmContext _ => 7 | .updateSmContextResponse _ => 8 | .n1n2ReleaseTransfer .. => 9
    | .n4SessionReleaseRequest => 10 | .n4SessionReleaseResponse => 11
    | .n4SessionModificationRequest .. => 12 | .n4SessionModificationResponse => 13
    | .endMarker => 14 | .ueContextReleaseCommand => 15 | .ueContextReleaseComplete => 16
    | .downlinkNasTransport _ => 17 | .uplinkNasTransport _ => 18 | .smContextReleased => 19
    | .handoverRefused => 20 | _ => 0
  node m.src * 7 + node m.dst + 37 * body m.body

def key (s : St × List Msg) : Nat :=
  let n := s.1.r.n
  let bit (b : Bool) : Nat := if b then 1 else 0
  let msgs := s.2.foldl (fun h m => (h * 1031 + tag m) % 1000003) 0
  [s.1.decided, s.1.inHandover, s.1.deferred, n.smf.session.isSome, n.upf.session,
    n.sran.context, n.tran.context, n.sran.dl.isSome, n.tran.dl.isSome, n.amf.smContext,
    decide (n.ue.cell = .tran), decide (n.ue.sm.state = .pduSessionInactive), s.1.r.n2Done,
    s.1.r.t3592].foldl (fun h b => h * 2 + bit b) msgs

theorem crossing_check : Memo.check succ safe clean key 80 start0 = true := by
  decide +kernel

/-- A release decided at any moment of an N2 handover: every run is safe, no message is
unexpected, and a run with nothing left to do has released the session everywhere, with the UE at
the node the AMF uses. -/
@[req "REQ-29518-5.2.2.3.1.2-030"]
theorem crossing_sound {k : Nat} {t : St × List Msg} (h : Explore.Steps succ start0 k t) :
    safe t = true ∧ none ∉ succ t ∧ (succ t = [] → clean t = true) ∧ k < 80 :=
  Memo.check_sound crossing_check h

/-- The state reached by taking the successors with the given positions. -/
def follow : List Nat → St × List Msg → Option (St × List Msg)
  | [], s => some s
  | i :: l, s =>
    match (succ s)[i]? with
    | some (some t) => follow l t
    | _ => none

theorem follow_steps : ∀ {l : List Nat} {s t : St × List Msg},
    follow l s = some t → Explore.Steps succ s l.length t
  | [], _, _, h => by
    cases h
    exact .refl _
  | i :: l, s, t, h => by
    unfold follow at h
    split at h
    next u hu => exact .head (List.mem_of_getElem? hu) (follow_steps h)
    next => cases h

/-- A run in which the handover completes and the release follows at the target. -/
def viaTarget : List Nat := List.replicate 33 0

/-- A run in which the release is decided first: the handover fails and the UE stays. -/
def stayingAtSource : List Nat := [0, 1] ++ List.replicate 14 0

/-- A run in which the release command reaches the source during the preparation: the source
cancels the handover and then releases (the second clause below). -/
def cancelledAtSource : List Nat := [1, 1, 1, 1] ++ List.replicate 13 0

/-- The proof above is not vacuous: the handover can complete, fail, or be cancelled by the source
when the release command reaches it first. -/
theorem crossing_outcomes :
    ((follow viaTarget start0).map fun t => clean t && t.1.r.n.ue.cell == .tran) = some true ∧
    ((follow stayingAtSource start0).map fun t => clean t && t.1.r.n.ue.cell == .sran) =
      some true ∧
    ((follow (cancelledAtSource.take 7) start0).map fun t => t.1.held.isSome) = some true ∧
    ((follow cancelledAtSource start0).map clean) = some true := by
  decide +kernel

end FiveGLean.E2E.Crossing
