import FiveGLean.E2E.Theorems
import FiveGLean.TS24501.SM.EstAbnUe

/-!
# Lost NAS messages on the radio link

The radio link may lose a number of the two NAS messages that close the initial registration, and
the AMF's timer T3550 then expires. It expires only when no message is in flight, that is, the timer
is longer than any exchange. The AMF runs its TS 24.501 handler on the expiry, which retransmits the
ACCEPT up to four times and then aborts the procedure.

A lost ACCEPT is repaired by a retransmission. After a lost COMPLETE the registered UE answers the
retransmitted ACCEPT with a new COMPLETE (`retransmitted_accept_acknowledged`).

A lost REGISTRATION REQUEST is retried by the UE: T3510, then T3511, and T3502 after the fifth
failure.

For the PDU session establishment, the request of the UE may be lost. When T3580 expires, the
T3580 handling of the TS 24.501 abnormal cases (`Est.Abn`) retransmits the request up to four times
and aborts on the fifth expiry.

A lost ESTABLISHMENT ACCEPT is detected by the NG-RAN node, and the SMF rejects the request. The loss
of any other message is not covered.
-/

namespace FiveGLean.E2E

open FiveGLean.Core FiveGLean.TS24501 FiveGLean.TS24501.MM

/-- A configuration with a number of messages the radio link may still lose. -/
abbrev Lossy := Config × Nat

namespace Lossy

/-- The two messages the radio link may lose. -/
def droppable (m : Msg) : Bool :=
  match m.body with
  | .rrc (.registrationAccept _ _) => m.dst == .ue
  | .rrc .registrationComplete => m.src == .ue
  | _ => false

/-- The AMF on the expiry of T3550: its handler decides whether to retransmit. -/
def t3550Expiry (s : Nodes) : Nodes × List Msg :=
  let r := Reg.Amf.handle regAmfConfig tctx s.amf.reg (.expiry .t3550)
  let a := { s.amf with reg := r.1, t3550 := running .t3550 false r.2.1 }
  ({ s with amf := a },
    r.2.2.filterMap fun
      | .dl (.accept v ies) => some (to .amf a.ran (.downlinkNasTransport (.registrationAccept v ies)))
      | _ => none)

/-- A delivery, a loss, or the expiry of T3550 once the links are quiet. -/
def succ (s : Lossy) : List (Option Lossy) :=
  (net.succ s.1).map (·.map (·, s.2)) ++
  (match s.2 with
   | 0 => []
   | n + 1 => (List.range s.1.2.length).filterMap fun i =>
      if (s.1.2[i]?).any droppable then some (some ((s.1.1, s.1.2.eraseIdx i), n)) else none) ++
  (if s.1.2.isEmpty && s.1.1.amf.t3550 then [some (t3550Expiry s.1.1, s.2)] else [])

/-- Both ends are registered and the registration procedure of the AMF is over. -/
def goal (s : Lossy) : Bool :=
  let n := s.1.1
  n.ue.rm == .registered && n.amf.rm.state == .registered && n.amf.reg.st == .registered &&
  n.amf.reg.phase == .idle && n.amf.t3550 == false && n.ue.t3510 == false

def safeL (s : Lossy) : Bool := safe s.1.1

/-- The same system without the timer. -/
def succNoTimer (s : Lossy) : List (Option Lossy) :=
  (net.succ s.1).map (·.map (·, s.2)) ++
  (match s.2 with
   | 0 => []
   | n + 1 => (List.range s.1.2.length).filterMap fun i =>
      if (s.1.2[i]?).any droppable then some (some ((s.1.1, s.1.2.eraseIdx i), n)) else none)

end Lossy

open Lossy

/-- A registered UE with no registration ongoing answers a retransmitted ACCEPT with a new
REGISTRATION COMPLETE. -/
theorem retransmitted_accept_acknowledged (u : UeNode) (v : Reg.AcceptView) (ies : Bytes)
    (h : u.reg.ongoing = none) (hr : u.rm = .registered) (hc : v.needsComplete = true) :
    ueNas u (.registrationAccept v ies) = some (u, [.registrationComplete]) := by
  simp [ueNas, h, hr, hc]

theorem registration_loss_check :
    Explore.check succ safeL goal 60 (registrationStart, 4) = true := by decide

/-- Up to four lost messages: every run is safe, no message is unexpected, a run with nothing left
to do ends with both ends registered, and runs are shorter than sixty steps. -/
@[req "REQ-24501-5.5.1.2.8-005" "REQ-24501-5.5.1.2.8-006" "REQ-24501-5.5.1.2.8-007"]
theorem registration_loss_sound {k : Nat} {t : Lossy}
    (h : Explore.Steps succ (registrationStart, 4) k t) :
    safe t.1.1 = true ∧ none ∉ succ t ∧ (succ t = [] → goal t = true) ∧ k < 60 :=
  Explore.check_sound registration_loss_check h

/-- The bound is tight: with five losses the UE can be left unregistered, because the AMF gives up
on the fifth expiry. -/
@[req "REQ-24501-5.5.1.2.8-007"]
theorem registration_loss_five :
    ∃ k t, Explore.Steps succ (registrationStart, 5) k t ∧
      ((succ t).isEmpty && t.1.1.ue.rm != .registered) = true :=
  Explore.somewhere_sound (fuel := 60) (by decide)

/-- Without the timer a single loss stops the procedure for good. -/
theorem registration_loss_needs_timer :
    ∃ k t, Explore.Steps succNoTimer (registrationStart, 1) k t ∧
      ((succNoTimer t).isEmpty && !goal t) = true :=
  Explore.somewhere_sound (fuel := 30) (by decide)

/-! ## A lost PDU SESSION ESTABLISHMENT REQUEST -/

open FiveGLean.TS24501.SM in
/-- A configuration with the losses left and the state of the T3580 handling. -/
structure LossySession where
  c : Config
  losses : Nat
  abn : EstAbn.St

namespace LossySession

open FiveGLean.TS24501.SM

/-- The T3580 handling: expiries of the pending request. -/
def abnCfg : EstAbn.Cfg := { t3580 := 16 }

/-- The message the radio link may lose. -/
def droppable (m : Msg) : Bool :=
  match m.body with
  | .rrc (.establishmentRequest _) => m.src == .ue
  | _ => false

/-- The start of the establishment, with the request pending for T3580. -/
def start (losses : Nat) : LossySession :=
  let abn : EstAbn.St :=
    match sessionStart.1.ue.sm.txn with
    | some t =>
      (EstAbn.handle abnCfg tctx {} (.input (.start { pti := t.req.pti, psi := Ngap.psId }))).1
    | none => {}
  ⟨sessionStart, losses, abn⟩

/-- T3580 expires: retransmit the request of the UE, or give up. -/
def expiry (s : LossySession) : LossySession :=
  let r := EstAbn.handle abnCfg tctx s.abn (.expiry .t3580)
  let u := s.c.1.ue
  match u.sm.txn with
  | some t =>
    if r.2.2.any (fun | .sendRequest _ _ => true | _ => false) then
      { s with abn := r.1, c := (s.c.1, [to .ue u.cell (.rrc (.establishmentRequest t.req))]) }
    else
      { s with abn := r.1, c := ({ s.c.1 with ue := { u with t3580 := false } }, []) }
  | none => { s with abn := r.1 }

/-- A delivery, a loss, or the expiry of T3580 once the links are quiet. -/
def succ (s : LossySession) : List (Option LossySession) :=
  (net.succ s.c).map (·.map fun c => { s with c := c }) ++
  (match s.losses with
   | 0 => []
   | n + 1 => (List.range s.c.2.length).filterMap fun i =>
      if (s.c.2[i]?).any droppable then
        some (some { s with c := (s.c.1, s.c.2.eraseIdx i), losses := n })
      else none) ++
  (if s.c.2.isEmpty && s.c.1.ue.t3580 then [some (expiry s)] else [])

def safeL (s : LossySession) : Bool := safe s.c.1

def goal (s : LossySession) : Bool := sessionGoal s.c.1

end LossySession

theorem session_loss_check :
    Explore.check LossySession.succ LossySession.safeL LossySession.goal 60
      (LossySession.start 4) = true := by decide

/-- Up to four lost requests: every run is safe, no message is unexpected, and a run with nothing
left to do ends with the session established on every node. -/
@[req "REQ-24501-6.4.1.2-104" "REQ-24501-6.4.1.3-063"]
theorem session_loss_sound {k : Nat} {t : LossySession}
    (h : Explore.Steps LossySession.succ (LossySession.start 4) k t) :
    safe t.c.1 = true ∧ none ∉ LossySession.succ t ∧
      (LossySession.succ t = [] → sessionGoal t.c.1 = true) ∧ k < 60 :=
  Explore.check_sound session_loss_check h

/-- The bound is tight: with five losses the UE gives up and no session is established. -/
theorem session_loss_five :
    ∃ k t, Explore.Steps LossySession.succ (LossySession.start 5) k t ∧
      ((LossySession.succ t).isEmpty && !sessionGoal t.c.1) = true :=
  Explore.somewhere_sound (fuel := 60) (by decide)

/-! ## A lost REGISTRATION REQUEST -/

/-- A configuration with the losses left and the two retry timers of the UE. -/
structure LossyRequest where
  c : Config
  losses : Nat
  t3511 : Bool := false
  t3502 : Bool := false

namespace LossyRequest

/-- The message the radio link may lose. -/
def droppable (m : Msg) : Bool :=
  match m.body with
  | .rrc (.registrationRequest _ _) => m.src == .ue
  | _ => false

/-- The expiry of the UE timer `t`, run by the TS 24.501 handler. -/
def expiry (s : LossyRequest) (t : UeTimer) : LossyRequest :=
  let u := s.c.1.ue
  let r := Reg.ueHandle regUeConfig tctx (u.mm, u.reg) (.expiry t)
  let released := r.2.2.any fun | .inr .releaseLocally => true | _ => false
  let sent := r.2.2.filterMap fun
    | .inl (.request k ies) => some (Nas.registrationRequest k ies)
    | _ => none
  let u' := { u with mm := r.1.1, reg := r.1.2, t3510 := running .t3510 u.t3510 r.2.1,
                     cm := if released then TS23501.CmState.idle
                           else if sent.isEmpty then u.cm else TS23501.ueCmStep u.cm .nasTransmit }
  { s with
    c := ({ s.c.1 with ue := u' }, sent.map fun n => to .ue u'.cell (.rrc n))
    t3511 := running .t3511 (s.t3511 && t != .t3511) r.2.1
    t3502 := running .t3502 (s.t3502 && t != .t3502) r.2.1 }

/-- A delivery, a loss, or the expiry of a UE timer once the links are quiet. -/
def succ (s : LossyRequest) : List (Option LossyRequest) :=
  (net.succ s.c).map (·.map fun c => { s with c := c }) ++
  (match s.losses with
   | 0 => []
   | n + 1 => (List.range s.c.2.length).filterMap fun i =>
      if (s.c.2[i]?).any droppable then
        some (some { s with c := (s.c.1, s.c.2.eraseIdx i), losses := n })
      else none) ++
  (if s.c.2.isEmpty then
    (if s.c.1.ue.t3510 then [some (expiry s .t3510)] else []) ++
    (if s.t3511 then [some (expiry s .t3511)] else []) ++
    (if s.t3502 then [some (expiry s .t3502)] else [])
   else [])

def safeL (s : LossyRequest) : Bool := safe s.c.1

def goal (s : LossyRequest) : Bool := mobilityConsistent s.c.1 .sran

def start (losses : Nat) : LossyRequest := { c := registrationStart, losses }

end LossyRequest

theorem request_loss_check :
    Explore.check LossyRequest.succ LossyRequest.safeL LossyRequest.goal 60
      (LossyRequest.start 7) = true := by decide

/-- Up to seven lost requests, more than the five attempts of the counter: every run is safe, no
message is unexpected, and a run with nothing left to do ends registered. The UE restarts on T3511,
and after the fifth failure on T3502. -/
@[req "REQ-24501-5.5.1.2.7-036" "REQ-24501-5.5.1.2.7-039"]
theorem request_loss_sound {k : Nat} {t : LossyRequest}
    (h : Explore.Steps LossyRequest.succ (LossyRequest.start 7) k t) :
    safe t.c.1 = true ∧ none ∉ LossyRequest.succ t ∧
      (LossyRequest.succ t = [] → mobilityConsistent t.c.1 .sran = true) ∧ k < 60 :=
  Explore.check_sound request_loss_check h

/-- The fifth failure is reached: a run where T3502 runs. -/
theorem request_loss_reaches_t3502 :
    ∃ k t, Explore.Steps LossyRequest.succ (LossyRequest.start 7) k t ∧ t.t3502 = true :=
  Explore.somewhere_sound (fuel := 40) (by decide)

/-! ## A lost PDU SESSION ESTABLISHMENT ACCEPT

The accept travels in an RRC reconfiguration. If it is lost, the NG-RAN node does not get the
reconfiguration complete; when the links are quiet it reports the failed setup to the AMF, and the
SMF rejects the request (clause 6.4.1.7, accept not forwarded). This supervision is taken to be
shorter than T3580, which is therefore not expired here. -/

/-- A configuration with the losses left. -/
structure LossyAccept where
  c : Config
  losses : Nat

namespace LossyAccept

/-- The message the radio link may lose. -/
def droppable (m : Msg) : Bool :=
  match m.body with
  | .rrcReconfiguration (some (.establishmentAccept _ _)) => m.dst == .ue
  | _ => false

/-- The source node gives up on the reconfiguration of the UE. -/
def giveUp (s : Nodes) : Option (Nodes × List Msg) :=
  s.sran.failure.map fun (g, m) =>
    ({ s with sran := { s.sran with ngap := g, response := none, failure := none, ul := none,
                                    dl := none } },
      [to .sran .amf (.ngap m none)])

/-- A delivery, a loss, or the supervision of the NG-RAN node once the links are quiet. -/
def succ (s : LossyAccept) : List (Option LossyAccept) :=
  (net.succ s.c).map (·.map fun c => { s with c := c }) ++
  (match s.losses with
   | 0 => []
   | n + 1 => (List.range s.c.2.length).filterMap fun i =>
      if (s.c.2[i]?).any droppable then
        some (some { c := (s.c.1, s.c.2.eraseIdx i), losses := n })
      else none) ++
  (if s.c.2.isEmpty then
    ((giveUp s.c.1).map fun c => some { s with c := c }).toList
   else [])

def safeL (s : LossyAccept) : Bool := safe s.c.1

/-- Either the session is established on every node, or no node holds anything of it. -/
def goal (s : LossyAccept) : Bool :=
  let n := s.c.1
  sessionGoal n ||
    (n.ue.sm.state == .pduSessionInactive && n.ue.sm.txn == none && n.ue.t3580 == false &&
      n.smf.session.isNone && n.smf.pending == none && n.upf.session == false &&
      n.upf.dl == none && n.sran.dl == none && n.amf.smContext == false && n.amf.wait == .idle &&
      mobilityConsistent n .sran)

def start : LossyAccept := { c := sessionStart, losses := 1 }

end LossyAccept

theorem accept_loss_check :
    Explore.check LossyAccept.succ LossyAccept.safeL LossyAccept.goal 40 LossyAccept.start = true := by
  decide

/-- A lost accept: every run is safe, no message is unexpected, and a run with nothing left to do
either has the session on every node or has released it on every node. -/
@[req "REQ-24501-6.4.1.7-005"]
theorem accept_loss_sound {k : Nat} {t : LossyAccept}
    (h : Explore.Steps LossyAccept.succ LossyAccept.start k t) :
    safe t.c.1 = true ∧ none ∉ LossyAccept.succ t ∧
      (LossyAccept.succ t = [] → LossyAccept.goal t = true) ∧ k < 40 :=
  Explore.check_sound accept_loss_check h

/-- The loss does happen: there is a run that ends with the session released everywhere. -/
theorem accept_loss_releases :
    ∃ k t, Explore.Steps LossyAccept.succ LossyAccept.start k t ∧
      ((LossyAccept.succ t).isEmpty && t.c.1.smf.session.isNone) = true :=
  Explore.somewhere_sound (fuel := 40) (by decide)

end FiveGLean.E2E

