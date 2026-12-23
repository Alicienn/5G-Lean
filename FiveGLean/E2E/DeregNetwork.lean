import FiveGLean.E2E.Dereg
import FiveGLean.TS24501.MM.DeregNet

/-!
# Network-initiated deregistration with an established PDU session

The AMF deregisters a registered UE with a PDU session (TS 23.502 clause 4.2.2.3.3), with the
handlers of TS 24.501 clause 5.5.2.3: `Dereg.Net.amfStart`, `amfAccept` and `amfExpiry` (T3522) in
the AMF, `Dereg.Net.ueHandle` in the UE. The AMF has the SMF release the session and sends the
request; once the UE has answered (or the AMF has given up) and the session is released, it
releases the UE context in the NG-RAN node. The radio link may lose the request and the accept.
-/

namespace FiveGLean.E2E.DeregNetwork

open FiveGLean.Core FiveGLean.TS23501
open FiveGLean.TS24501 FiveGLean.TS24501.MM

def ueCfg : Dereg.Net.DConfig := {}

/-- The facts of the UE: one PDU session over 3GPP access, no re-registration asked. -/
def ueFacts : Dereg.Net.DFacts := { pduOn3gpp := true }

/-- The network with the deregistration state of the AMF. -/
structure St where
  n : Nodes
  amf : Dereg.Net.AmfDereg := ⟨none, .registered, .registered⟩
  t3522 : Bool := false
  /-- The UE has answered or the AMF has given up. -/
  answered : Bool := false

/-- Once the UE side is over and the session is released, the UE context goes. -/
def settle (s : St) (out : List Msg) : St × List Msg :=
  if s.answered && !s.n.amf.smContext && s.n.sran.context && s.n.amf.wait != .sourceRelease then
    ({ s with n := { s.n with amf := { s.n.amf with wait := .sourceRelease } } },
      out ++ [«to» .amf s.n.amf.ran .ueContextReleaseCommand])
  else (s, out)

/-- A step of the AMF handler. -/
def amfStep (s : St)
    (r : Dereg.Net.AmfDereg × List (TimerCmd AmfTimer) × List Dereg.Net.AmfOut) : St × List Msg :=
  let done := r.2.2.any fun o => o == .completed .threeGpp || o == .aborted .threeGpp
  let s1 := { s with
    amf := r.1, t3522 := running .t3522 s.t3522 r.2.1, answered := s.answered || done
    n := if done then { s.n with amf := { s.n.amf with
          rm := { s.n.amf.rm with state := .deregistered } } } else s.n }
  settle s1 <| r.2.2.foldr (fun o acc => match o with
    | .releasePduSessions _ => «to» .amf .smf (.updateSmContext .releaseLocally) :: acc
    | .sendRequest _ => «to» .amf s.n.amf.ran (.downlinkNasTransport .netDeregistrationRequest) :: acc
    | _ => acc) []

/-- The UE handles the request and answers. -/
def ueRequest (s : St) : St × List Msg :=
  let r := Dereg.Net.ueHandle ueCfg ueFacts s.n.ue.mm
  let down := match (r.1.acc .threeGpp).state with | .deregistered _ => true | _ => false
  let u := { s.n.ue with
    mm := r.1
    rm := if down then .deregistered else s.n.ue.rm
    cm := if down then .idle else s.n.ue.cm
    sm := if down then { s.n.ue.sm with state := .pduSessionInactive } else s.n.ue.sm }
  ({ s with n := { s.n with ue := u } },
    r.2.filterMap fun
      | .sendAccept => some («to» .ue u.cell (.rrc .netDeregistrationAccept))
      | _ => none)

/-- The AMF decides to deregister the UE. -/
def start : St × List Msg :=
  let s : St := { n := established }
  amfStep s (Dereg.Net.amfStart 1 s.amf { target := .threeGpp, reReg := false })

/-- Delivery of the messages of the deregistration; the others are those of `net`. -/
def recv (s : St) (m : Msg) : Option (St × List Msg) :=
  match m.dst, m.body with
  | .ue, .rrc .netDeregistrationRequest => some (ueRequest s)
  | .amf, .uplinkNasTransport .netDeregistrationAccept =>
    some (amfStep s (Dereg.Net.amfAccept s.amf))
  | .smf, .updateSmContext .releaseLocally =>
    some (s, [«to» .smf .upf .n4SessionReleaseRequest])
  | .smf, .n4SessionReleaseResponse =>
    some ({ s with n := { s.n with smf := { s.n.smf with session := none, dl := none } } },
      [«to» .smf .amf .smContextReleased])
  | .amf, .smContextReleased =>
    some (settle { s with n := { s.n with amf := { s.n.amf with smContext := false } } } [])
  | _, _ =>
    (FiveGLean.E2E.recv s.n m).map fun r => ({ s with n := r.1 }, r.2)

def deregNet : Choreo St Msg := { recv := recv, sameLink := Msg.sameLink }

/-- A configuration with the losses left. -/
structure Lossy where
  c : St × List Msg
  losses : Nat

def droppable (m : Msg) : Bool :=
  match m.body with
  | .rrc .netDeregistrationRequest | .rrc .netDeregistrationAccept => true
  | _ => false

/-- The expiry of T3522. -/
def expire (s : St) : St × List Msg := amfStep { s with t3522 := false } (Dereg.Net.amfExpiry 1 s.amf)

/-- A delivery, a loss, or the expiry of T3522 once the links are quiet. -/
def succ (s : Lossy) : List (Option Lossy) :=
  (deregNet.succ s.c).map (·.map fun c => { s with c := c }) ++
  (match s.losses with
   | 0 => []
   | n + 1 => (List.range s.c.2.length).filterMap fun i =>
      if (s.c.2[i]?).any droppable then
        some (some { c := (s.c.1, s.c.2.eraseIdx i), losses := n })
      else none) ++
  (if s.c.2.isEmpty && s.c.1.t3522 then [some { s with c := expire s.c.1 }] else [])

/-- A UE that does not answer: every message of the deregistration over the radio is lost. -/
def muteSucc (s : Lossy) : List (Option Lossy) :=
  if s.c.2.any droppable then
    [some { s with c := (s.c.1, s.c.2.filter fun m => !droppable m) }]
  else succ s

def safeL (s : Lossy) : Bool := downlinkHasContext s.c.1.n

/-- Nothing of the UE is left in the network. -/
def networkClean (s : Lossy) : Bool :=
  let n := s.c.1.n
  n.smf.session.isNone && n.upf.session == false && n.upf.dl == none && n.smf.dl == none &&
    n.sran.context == false && n.sran.dl == none && n.amf.smContext == false &&
    n.amf.rm.state == .deregistered && s.c.1.t3522 == false

/-- The UE is deregistered too. -/
def gone (s : Lossy) : Bool :=
  networkClean s && s.c.1.n.ue.sm.state == .pduSessionInactive && s.c.1.n.ue.rm == .deregistered

theorem dereg_check : Explore.check succ safeL gone 80 { c := start, losses := 2 } = true := by
  decide

/-- Network-initiated deregistration with up to two lost radio messages: every run is safe, no
message is unexpected, and a run with nothing left to do has released everything of the UE. -/
@[req "REQ-24501-5.5.2.3.1-002" "REQ-24501-5.5.2.3.3-001" "REQ-24501-5.5.2.3.5-001"]
theorem dereg_sound {k : Nat} {t : Lossy}
    (h : Explore.Steps succ { c := start, losses := 2 } k t) :
    safeL t = true ∧ none ∉ succ t ∧ (succ t = [] → gone t = true) ∧ k < 80 :=
  Explore.check_sound dereg_check h

theorem mute_check :
    Explore.check muteSucc safeL networkClean 80 { c := start, losses := 0 } = true := by
  decide

/-- With a UE that never answers, T3522 expires five times and the network releases everything. -/
@[req "REQ-24501-5.5.2.3.5-002" "REQ-24501-5.5.2.3.5-003"]
theorem mute_sound {k : Nat} {t : Lossy} (h : Explore.Steps muteSucc { c := start, losses := 0 } k t) :
    safeL t = true ∧ none ∉ muteSucc t ∧ (muteSucc t = [] → networkClean t = true) ∧ k < 80 :=
  Explore.check_sound mute_check h

end FiveGLean.E2E.DeregNetwork
