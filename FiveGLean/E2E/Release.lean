import FiveGLean.E2E.Theorems
import FiveGLean.TS24501.SM.ModRelRelUe
import FiveGLean.TS24501.SM.NetRelUe
import FiveGLean.TS24501.SM.NetRelSmf

/-!
# Release of a PDU session

The release of the established PDU session, requested by the UE or decided by the SMF (TS 23.502
clause 4.3.4), with the machines of the library:

* UE: `ModRel.startRel`, `relCommand` and `relExpiry` (T3582) for its own request,
  `NetRel.Ue.rxCmd` for the PDU SESSION RELEASE COMMAND;
* SMF: `NetRel.Smf.startRel`, `rxComplete` and `expiry` (T3592);
* AMF and NG-RAN node: the NGAP PDU session resource release of TS 38.413 (`amfStep`, `gnbStep`).

The SMF releases the N4 session, sends the command to the UE with the request to release the radio
resources, and releases the SM context once the UE has answered. The radio link may lose the release
request, the command and the answer of the UE; timers expire only once the links are quiet. The
RRC messages of the reconfiguration, the registration that follows an abandoned release and the
policy association with the PCF are not modelled here (`E2E/Policy.lean` adds the
association).
-/

namespace FiveGLean.E2E.Release

open FiveGLean.Core FiveGLean.TS38413
open FiveGLean.TS24501 FiveGLean.TS24501.SM

/-- The context of the back-off timers of the UE: none runs. -/
def boCtx : ModRel.Ctx := { key := {}, net := 0 }

def ueCfg : ModRel.Config := { timers := fun _ => 1 }

def ueNetCfg : NetRel.Ue.Config := {}

def smfCfg : NetRel.Smf.SmfConfig := { pol := ModRel.Policy.first, timers := fun _ => 1 }

/-- The network with the states of the release machines. -/
structure St where
  n : Nodes
  ueRel : ModRel.UeSt
  ueNet : NetRel.Ue.UeSt
  smf : NetRel.Smf.SmfSt
  t3582 : Bool := false
  t3592 : Bool := false
  /-- The command that waits for the release of the N4 session: PDU session ID, PTI, cause. -/
  cmd : Option (Nat × Nat × Nat) := none
  /-- The NG-RAN node released the resources. -/
  n2Done : Bool := false

/-- The state after the establishment of the session. -/
def start : St :=
  { n := established
    ueRel := { info := { psi := Ngap.psId, bo := boCtx } }
    ueNet := { info := { psi := Ngap.psId, bo := boCtx } }
    smf := { info := { psi := Ngap.psId } } }

/-- Whether timer `t` runs after the commands `cmds`. -/
def running {T : Type} [DecidableEq T] (t : T) (old : Bool) (cmds : List (TimerCmd T)) : Bool :=
  cmds.foldl (fun r c => match c with
    | .start t' _ => if t' = t then true else r
    | .stop t' => if t' = t then false else r) old

/-- The UE session state follows the release machines. -/
def ueDown (s : St) : St :=
  if s.ueRel.sess == .pduSessionInactive || s.ueNet.sess == .pduSessionInactive then
    { s with n := { s.n with ue := { s.n.ue with
        sm := { s.n.ue.sm with state := .pduSessionInactive } } } }
  else s

def nasUp (s : St) (x : Nas) : Msg := «to» .ue s.n.ue.cell (.rrc x)

/-- A step of the UE side of the UE-requested release, with the request it sends. -/
def ueStep (s : St) (r : ModRel.Step) : St × List Msg :=
  let s1 := { s with ueRel := r.1, t3582 := running .t3582 s.t3582 r.2.1 }
  (ueDown s1, r.2.2.filterMap fun
    | .sendRel _ pti _ _ => some (nasUp s (.releaseRequest pti))
    | _ => none)

/-- The UE asks for the release of its session. -/
def ueRequests (s : St) : St × List Msg :=
  let r := ueStep s (ModRel.startRel ueCfg s.ueRel none false true)
  ({ r.1 with ueNet := { r.1.ueNet with uePti := r.1.ueRel.rel.map (·.pti) } }, r.2)

/-- The command carried by the message. -/
def cmdOf (psi pti cause : Nat) : NetRel.Cmd := { psi, pti, cause }

/-- PDU SESSION RELEASE COMMAND at the UE. -/
def ueCommand (s : St) (c : NetRel.Cmd) : St × List Msg :=
  let a := ueStep s (ModRel.relCommand ueCfg s.ueRel c.psi c.pti none)
  let b := NetRel.Ue.rxCmd ueNetCfg a.1.ueNet c
  let s1 := { a.1 with ueNet := b.1, t3582 := running .t3582 a.1.t3582 b.2.1 }
  (ueDown s1, a.2 ++ b.2.2.filterMap fun
    | .sendComplete _ pti => some (nasUp s (.releaseComplete pti))
    | .sendStatus _ cause => some (nasUp s (.smStatus cause c.pti))
    | _ => none)

/-- Once the UE answered and the radio resources are released, the SM context goes. -/
def settle (s : St) (out : List Msg) : St × List Msg :=
  if s.smf.state == .pduSessionInactive && s.n2Done && s.n.smf.session.isSome then
    ({ s with n := { s.n with smf := { s.n.smf with session := none, dl := none } } },
      out ++ [«to» .smf .amf .smContextReleased])
  else (s, out)

/-- A step of the SMF machine. A new release first releases the N4 session, so that the UPF stops
sending before the radio resources go; a retransmission goes to the AMF. -/
def smfStep (s : St) (r : NetRel.Smf.Step) : St × List Msg :=
  let s1 := { s with smf := r.1, t3592 := running .t3592 s.t3592 r.2.1
                     cmd := r.2.2.foldl (fun acc o => match o with
                       | .sendCmd c _ false => some (c.psi, c.pti, c.cause)
                       | _ => acc) s.cmd }
  settle s1 <| r.2.2.foldr (fun o acc => match o with
    | .sendCmd _ _ false => «to» .smf .upf .n4SessionReleaseRequest :: acc
    | .sendCmd c _ true => «to» .smf .amf (.n1n2ReleaseTransfer c.psi c.pti c.cause false) :: acc
    | _ => acc) []

/-- The SMF releases the session, on a request of the UE (`uePti`) or on its own decision. -/
def smfReleases (s : St) (uePti : Option Nat) : St × List Msg :=
  match s.smf.pend with
  | some p =>
    -- A retransmitted request: the command is sent again.
    (s, [«to» .smf .amf (.n1n2ReleaseTransfer p.cmd.psi p.cmd.pti p.cmd.cause false)])
  | none => smfStep s (NetRel.Smf.startRel smfCfg s.smf { psi := Ngap.psId, uePti := uePti })

/-- 5GSM STATUS at the SMF: with cause #43 the session is released locally. -/
@[req "REQ-24501-6.5.3-002"]
def smfStatus (s : St) (cause : Nat) : St × List Msg :=
  match s.smf.pend with
  | some p =>
    if cause = ModRel.Cause.invalidPsi then
      settle { s with smf := (NetRel.Smf.finish s.smf p.cmd true).1, t3592 := false } []
    else (s, [])
  | none => (s, [])

/-- Delivery of the messages of the release; the others are those of `net`. -/
def recv (s : St) (m : Msg) : Option (St × List Msg) :=
  match m.dst, m.body with
  | .ue, .rrc (.releaseCommand p t x) => some (ueCommand s (cmdOf p t x))
  | .ue, .rrcReconfiguration (some (.releaseCommand p t x)) => some (ueCommand s (cmdOf p t x))
  | .amf, .uplinkNasTransport (.releaseRequest pti) =>
    some (s, if s.n.amf.smContext then [«to» .amf .smf (.updateSmContext (.ueRelease pti))] else [])
  | .amf, .uplinkNasTransport (.releaseComplete _) =>
    some (s, if s.n.amf.smContext then [«to» .amf .smf (.updateSmContext .releaseComplete)] else [])
  | .amf, .uplinkNasTransport (.smStatus cause _) =>
    some (s, if s.n.amf.smContext then [«to» .amf .smf (.updateSmContext (.smStatus cause))] else [])
  | .smf, .updateSmContext (.ueRelease pti) => some (smfReleases s (some pti))
  | .smf, .updateSmContext .releaseComplete =>
    some (smfStep s (NetRel.Smf.rxComplete s.smf Ngap.psId))
  | .smf, .updateSmContext (.smStatus cause) => some (smfStatus s cause)
  | .smf, .n4SessionReleaseResponse =>
    s.cmd.map fun (psi, pti, cause) =>
      ({ s with cmd := none }, [«to» .smf .amf (.n1n2ReleaseTransfer psi pti cause true)])
  | .smf, .updateSmContext .resourcesReleased => some (settle { s with n2Done := true } [])
  | .amf, .n1n2ReleaseTransfer psi pti cause n2 =>
    let cmd : Nas := .releaseCommand psi pti cause
    if n2 then
      let r := PduSession.amfStep {} s.n.amf.ngap
        (.inr (.startRelease (some Ngap.nasPdu) none [PduSession.Item.plain Ngap.psId []]))
      (r.2.findSome? fun | .inl x => some x | .inr _ => none).map fun x =>
        ({ s with n := { s.n with amf := { s.n.amf with ngap := r.1 } } },
          [«to» .amf s.n.amf.ran (.ngap x (some cmd))])
    else some (s, [«to» .amf s.n.amf.ran (.downlinkNasTransport cmd)])
  | .sran, .ngap x (some (.releaseCommand psi pti cause)) =>
    let r := PduSession.gnbStep Ngap.gnbCfg s.n.sran.ngap (.inl x)
    let released := r.2.any fun | .inr (.releaseResources _) => true | _ => false
    (r.2.findSome? fun | .inl y => some y | .inr _ => none).bind fun y =>
      if released then
        some ({ s with n := { s.n with sran := { s.n.sran with ngap := r.1, ul := none,
                                                                dl := none } } },
          [«to» .sran .ue (.rrcReconfiguration (some (.releaseCommand psi pti cause))),
            «to» .sran .amf (.ngap y none)])
      else none
  | .amf, .ngap x _ =>
    let r := PduSession.amfStep {} s.n.amf.ngap (.inl x)
    if r.2.any fun | .inr (.toSmf .pduSessionResourceRelease _ _ _) => true | _ => false then
      some ({ s with n := { s.n with amf := { s.n.amf with ngap := r.1 } } },
        [«to» .amf .smf (.updateSmContext .resourcesReleased)])
    else none
  | .amf, .smContextReleased =>
    some ({ s with n := { s.n with amf := { s.n.amf with smContext := false } } }, [])
  | _, _ =>
    (FiveGLean.E2E.recv s.n m).map fun r => ({ s with n := r.1 }, r.2)

def relNet : Choreo St Msg := { recv := recv, sameLink := Msg.sameLink }

/-- A configuration with the losses left. -/
structure Lossy where
  c : St × List Msg
  losses : Nat

def of (r : St × List Msg) (losses : Nat) : Lossy := { c := r, losses := losses }

/-- The messages the radio link may lose. -/
def droppable (m : Msg) : Bool :=
  match m.body with
  | .rrc (.releaseRequest _) | .rrc (.releaseComplete _) | .rrc (.smStatus _ _)
  | .rrc (.releaseCommand _ _ _) | .rrcReconfiguration (some (.releaseCommand _ _ _)) => true
  | _ => false

/-- The expiry of the running timers, once the links are quiet. -/
def expiries (s : St) : List (St × List Msg) :=
  (if s.t3582 then [ueStep { s with t3582 := false } (ModRel.relExpiry ueCfg s.ueRel)] else []) ++
  (if s.t3592 then [smfStep { s with t3592 := false } (NetRel.Smf.expiry smfCfg s.smf)] else [])

/-- A delivery, a loss, or a timer expiry. -/
def succ (s : Lossy) : List (Option Lossy) :=
  (relNet.succ s.c).map (·.map fun c => { s with c := c }) ++
  (match s.losses with
   | 0 => []
   | n + 1 => (List.range s.c.2.length).filterMap fun i =>
      if (s.c.2[i]?).any droppable then
        some (some { c := (s.c.1, s.c.2.eraseIdx i), losses := n })
      else none) ++
  (if s.c.2.isEmpty then (expiries s.c.1).map fun c => some { s with c := c } else [])

/-- A UE that does not answer: every message from and to the UE over the radio is lost. -/
def muteSucc (s : Lossy) : List (Option Lossy) :=
  if s.c.2.any droppable then
    [some { s with c := (s.c.1, s.c.2.filter fun m => !droppable m) }]
  else succ s

/-- Downlink data only goes to a node that serves the UE, and the UE and the AMF agree. -/
def safeL (s : Lossy) : Bool :=
  let n := s.c.1.n
  downlinkHasContext n && registrationAgrees n && connectionAgrees n

/-- Nothing of the session is left in the network, and the UE stays registered. -/
def networkClean (s : St) : Bool :=
  let n := s.n
  n.smf.session.isNone && n.upf.session == false && n.upf.dl == none && n.smf.dl == none &&
    n.sran.dl == none && n.sran.ul == none && n.sran.ngap.sessions.isEmpty &&
    n.amf.smContext == false && n.amf.ngap.rels.isEmpty && s.t3582 == false && s.t3592 == false &&
    mobilityConsistent n .sran

/-- Nothing of the session is left anywhere. -/
def released (s : Lossy) : Bool :=
  networkClean s.c.1 && s.c.1.n.ue.sm.state == .pduSessionInactive

/-- The UE requests the release. -/
def byUe (losses : Nat) : Lossy := of (ueRequests start) losses

/-- The SMF decides on the release. -/
def byNetwork (losses : Nat) : Lossy := of (smfReleases start none) losses

theorem ue_release_check : Explore.check succ safeL released 80 (byUe 2) = true := by
  decide

/-- UE-requested release with up to two lost radio messages: every run is safe, no message is
unexpected, and a run with nothing left to do has released the session everywhere. -/
@[req "REQ-24501-6.4.3.2-001" "REQ-24501-6.4.3.5-001" "REQ-24501-6.3.3.3-157"]
theorem ue_release_sound {k : Nat} {t : Lossy} (h : Explore.Steps succ (byUe 2) k t) :
    safeL t = true ∧ none ∉ succ t ∧ (succ t = [] → released t = true) ∧ k < 80 :=
  Explore.check_sound ue_release_check h

theorem network_release_check : Explore.check succ safeL released 80 (byNetwork 2) = true := by
  decide

/-- Network-requested release with up to two lost radio messages. -/
@[req "REQ-24501-6.3.3.2-001" "REQ-24501-6.3.3.5-001" "REQ-24501-6.5.3-002"]
theorem network_release_sound {k : Nat} {t : Lossy}
    (h : Explore.Steps succ (byNetwork 2) k t) :
    safeL t = true ∧ none ∉ succ t ∧ (succ t = [] → released t = true) ∧ k < 80 :=
  Explore.check_sound network_release_check h

theorem mute_ue_check :
    Explore.check muteSucc safeL (fun s => networkClean s.c.1) 80 (byNetwork 0) = true := by
  decide

/-- The network decides on a release and the UE never answers: after `T3592` has expired five times
nothing of the session is left in the network. The UE still believes the session active: it can only
learn of the release when it is reachable again. -/
@[req "REQ-24501-6.3.3.5-001" "REQ-24501-6.3.3.5-002"]
theorem mute_ue_sound {k : Nat} {t : Lossy} (h : Explore.Steps muteSucc (byNetwork 0) k t) :
    safeL t = true ∧ none ∉ muteSucc t ∧ (muteSucc t = [] → networkClean t.c.1 = true) ∧ k < 80 :=
  Explore.check_sound mute_ue_check h

end FiveGLean.E2E.Release
