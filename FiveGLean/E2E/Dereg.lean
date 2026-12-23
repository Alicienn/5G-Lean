import FiveGLean.E2E.Release
import FiveGLean.TS24501.MM.DeregUe

/-!
# Deregistration with an established PDU session

The UE-initiated deregistration (TS 23.502 clause 4.2.2.3.2) of a registered UE with a PDU session,
with and without "switch off", run by the handlers of TS 24.501 clause 5.5.2.2: `Dereg.Ue.ueHandle`
(T3521) in the UE and `Amf.onRequest` in the AMF. The AMF first has the SMF release the session,
which releases N4, then answers and releases the UE context in the NG-RAN node. The radio link may
lose the request and the accept. The network-initiated deregistration is in
`FiveGLean.E2E.DeregNetwork`; the policy associations with the PCF are not modelled.
-/

namespace FiveGLean.E2E.Dereg

open FiveGLean.Core FiveGLean.TS23501
open FiveGLean.TS24501 FiveGLean.TS24501.MM

def ueCfg : Dereg.Ue.Config := { timers := regUeConfig.timers }

/-- The network with the deregistration state of the UE and of the AMF. -/
structure St where
  n : Nodes
  ue : Dereg.Ue.St := {}
  amf : Dereg.Ue.Amf.St := {}
  t3521 : Bool := false
  /-- The request of the UE that waits for the release of the sessions. -/
  waiting : Option Bool := none

/-- A step of the UE handler, with the message it sends. -/
def ueStep (s : St)
    (r : (UeMm × Dereg.Ue.St) × List (TimerCmd UeTimer) × List Dereg.Ue.Out) : St × List Msg :=
  let down := match (r.1.1.acc .threeGpp).state with | .deregistered _ => true | _ => false
  let u := { s.n.ue with
    mm := r.1.1
    rm := if down then .deregistered else s.n.ue.rm
    cm := if down then .idle else s.n.ue.cm
    sm := if down then { s.n.ue.sm with state := .pduSessionInactive } else s.n.ue.sm }
  ({ s with n := { s.n with ue := u }, ue := r.1.2, t3521 := running .t3521 s.t3521 r.2.1 },
    r.2.2.filterMap fun
      | .request m => some («to» .ue u.cell (.rrc (.deregistrationRequest m.switchOff)))
      | _ => none)

def input (s : St) (i : Dereg.Ue.In) : St × List Msg :=
  ueStep s (Dereg.Ue.ueHandle ueCfg tctx (s.n.ue.mm, s.ue) (.input i))

/-- The AMF answers the request once the SMF has no session left: the accept, unless the UE
switches off, and the release of the UE context in the NG-RAN node. -/
def finishAmf (s : St) (switchOff : Bool) : St × List Msg :=
  ({ s with
      waiting := none
      n := { s.n with amf := { s.n.amf with smContext := false, wait := .sourceRelease,
                                            rm := { s.n.amf.rm with state := .deregistered } } } },
    (if switchOff then []
      else [«to» .amf s.n.amf.ran (.downlinkNasTransport .deregistrationAccept)]) ++
      [«to» .amf s.n.amf.ran .ueContextReleaseCommand])

/-- DEREGISTRATION REQUEST at the AMF. -/
def amfRequest (s : St) (switchOff : Bool) : St × List Msg :=
  let r := Dereg.Ue.Amf.onRequest .normal false s.amf
    { scope := .threeGpp, switchOff, identity := .suci [], nasContainer := false,
      unavailability := none }
  let s1 := { s with amf := r.1 }
  let release := r.2.any fun o => o == .triggerSmfLocalRelease .threeGpp
  if release && s.n.amf.smContext then
    ({ s1 with waiting := some switchOff }, [«to» .amf .smf (.updateSmContext .releaseLocally)])
  else finishAmf s1 switchOff

/-- Delivery of the messages of the deregistration; the others are those of `net`. -/
def recv (s : St) (m : Msg) : Option (St × List Msg) :=
  match m.dst, m.body with
  | .ue, .rrc .deregistrationAccept => some (input s .dlAccept)
  | .amf, .uplinkNasTransport (.deregistrationRequest off)
  | .amf, .initialUeMessage (.deregistrationRequest off) => some (amfRequest s off)
  | .smf, .updateSmContext .releaseLocally =>
    some (s, [«to» .smf .upf .n4SessionReleaseRequest])
  | .smf, .n4SessionReleaseResponse =>
    some ({ s with n := { s.n with smf := { s.n.smf with session := none, dl := none } } },
      [«to» .smf .amf .smContextReleased])
  | .amf, .smContextReleased => s.waiting.map (finishAmf s)
  | _, _ =>
    (FiveGLean.E2E.recv s.n m).map fun r => ({ s with n := r.1 }, r.2)

def deregNet : Choreo St Msg := { recv := recv, sameLink := Msg.sameLink }

/-- A configuration with the losses left. -/
structure Lossy where
  c : St × List Msg
  losses : Nat

/-- The UE starts the deregistration after the session is established. -/
def start (switchOff : Bool) (losses : Nat) : Lossy :=
  let r := input { n := established } (.start { switchOff := switchOff })
  -- With "switch off" the lower layers report the request as sent and the UE is done.
  let c := if switchOff then ((input r.1 .requestSent).1, r.2) else r
  { c, losses }

def droppable (m : Msg) : Bool :=
  match m.body with
  | .rrc (.deregistrationRequest _) | .rrc .deregistrationAccept => true
  | _ => false

/-- The expiry of T3521. -/
def expire (s : St) : St × List Msg :=
  ueStep s (Dereg.Ue.ueHandle ueCfg tctx (s.n.ue.mm, s.ue) (.expiry .t3521))

/-- A delivery, a loss, or the expiry of T3521 once the links are quiet. -/
def succ (s : Lossy) : List (Option Lossy) :=
  (deregNet.succ s.c).map (·.map fun c => { s with c := c }) ++
  (match s.losses with
   | 0 => []
   | n + 1 => (List.range s.c.2.length).filterMap fun i =>
      if (s.c.2[i]?).any droppable then
        some (some { c := (s.c.1, s.c.2.eraseIdx i), losses := n })
      else none) ++
  (if s.c.2.isEmpty && s.c.1.t3521 then
    [some { s with c := expire s.c.1 }]
   else [])

def safeL (s : Lossy) : Bool := downlinkHasContext s.c.1.n

/-- Nothing of the UE is left: no session, tunnel or context, and both sides deregistered. -/
def gone (s : Lossy) : Bool :=
  let n := s.c.1.n
  n.smf.session.isNone && n.upf.session == false && n.upf.dl == none && n.smf.dl == none &&
    n.sran.context == false && n.sran.dl == none && n.amf.smContext == false &&
    n.amf.rm.state == .deregistered && n.ue.sm.state == .pduSessionInactive &&
    s.c.1.t3521 == false && s.c.1.waiting == none

theorem dereg_check : Explore.check succ safeL gone 80 (start false 2) = true := by
  decide

/-- Deregistration with up to two lost radio messages: every run is safe, no message is
unexpected, and a run with nothing left to do has released everything of the UE. -/
@[req "REQ-24501-5.5.2.2.1-005" "REQ-24501-5.5.2.2.2-002" "REQ-24501-5.5.2.2.6-012"]
theorem dereg_sound {k : Nat} {t : Lossy} (h : Explore.Steps succ (start false 2) k t) :
    safeL t = true ∧ none ∉ succ t ∧ (succ t = [] → gone t = true) ∧ k < 80 :=
  Explore.check_sound dereg_check h

theorem switch_off_check : Explore.check succ safeL gone 80 (start true 0) = true := by
  decide

/-- Deregistration with "switch off": the UE does not wait, and the network releases everything. -/
@[req "REQ-24501-5.5.2.2.1-005"]
theorem switch_off_sound {k : Nat} {t : Lossy} (h : Explore.Steps succ (start true 0) k t) :
    safeL t = true ∧ none ∉ succ t ∧ (succ t = [] → gone t = true) ∧ k < 80 :=
  Explore.check_sound switch_off_check h

end FiveGLean.E2E.Dereg
