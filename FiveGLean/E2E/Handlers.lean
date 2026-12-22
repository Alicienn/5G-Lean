/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.E2E.Network

/-!
# The handlers of the end-to-end network

A handler takes the state of one node and a received message and returns `none` when the node does
not expect it. The procedures follow TS 23.502 clauses 4.2.2.2.2 (registration), 4.3.2.2.1 (PDU
session establishment), 4.9.1.2.2 (Xn handover) and 4.9.1.3 (N2 handover).
-/

namespace FiveGLean.E2E

open FiveGLean.Core FiveGLean.TS23501
open FiveGLean.TS24501 FiveGLean.TS24501.MM FiveGLean.TS24501.SM

/-! ## The configuration of the embedded 24.501 and 23.501 models -/

/-- Registration: nominal hooks (no extra IEs, the accept assigns a 5G-GUTI). -/
def regUeConfig : Reg.Config :=
  { hooks :=
      { request := fun u _ => ([1], u, [])
        accept := fun u _ _ => { u with tg := { u.tg with guti := some [7] } }
        reject := fun u _ _ => (u, .handled) }
    timers := fun _ => 15
    access := .threeGpp
    singleRegistrationNgRan := true
    samePlmnBothAccesses := false
    maxMinRetry := 5
    minRetryTimer := 10
    maxRetryTimer := 100 }

/-- Registration, AMF side. -/
def regAmfConfig : Reg.Amf.Config :=
  { timers := fun _ => 6
    nonCagCause := 7
    retainOtherAmfGuti := false
    identifyOnOldGuti := false
    emergencyWithoutAuth := false }

/-- PDU session establishment, UE side. -/
def estConfig : Est.Config :=
  { hooks := { reject := fun s _ _ => (s, [], []), expiry := fun s _ => (s, [], []) }
    timers := fun _ => 16 }

/-- The registration accept of the AMF. -/
def acceptView : Reg.AcceptView := { t3502 := none, needsComplete := true }

/-- The UE before its initial registration. -/
def ue0 : UeNode :=
  { mm :=
      { tg :=
          { state := .deregistered .normalService, updateStatus := .notUpdated, guti := none,
            taiList := [], lastVisitedTai := none, store := FiveGLean.TS24501.Security.Store.empty }
        ntg :=
          { state := .deregistered .normalService, updateStatus := .notUpdated, guti := none,
            taiList := [], lastVisitedTai := none, store := FiveGLean.TS24501.Security.Store.empty }
        net := .plmn, ePlmns := [], eSnpns := [], usimValid3gpp := true, usimValidNon3gpp := true,
        usimValidNonEps := true, entryValid3gpp := true, entryValidNon3gpp := true,
        counters := {}, counterMax := 3, registrationAttempts := 0, serviceRequestAttempts := 0,
        suci := some [5], forbiddenOnboarding := [], servingNet := [0x21] } }

/-! ## Calling the embedded handlers -/

/-- Timers are tracked by the node from the commands, so handlers see an empty context. -/
def tctx {τ : Type} : TCtx τ := { timers := Timers.empty, now := 0 }

/-- Is timer `t` running after the commands `cs`, if it was running before as `b` says? -/
def running {τ : Type} [DecidableEq τ] (t : τ) (b : Bool) (cs : List (TimerCmd τ)) : Bool :=
  cs.foldl (fun b c =>
    match c with
    | .start u _ => if u = t then true else b
    | .stop u => if u = t then false else b) b

/-- Run the 5GMM registration handler of the UE; returns the NAS messages it sends. -/
def ueMm (u : UeNode) (e : Reg.Dl ⊕ Reg.UeIn) : UeNode × List Nas :=
  let r := Reg.ueHandle regUeConfig tctx (u.mm, u.reg) (.input e)
  let registered := r.2.2.any fun | .inr .registered => true | _ => false
  let sent := r.2.2.filterMap fun
    | .inl (.request k ies) => some (Nas.registrationRequest k ies)
    | .inl .complete => some .registrationComplete
    | .inr _ => none
  ({ u with mm := r.1.1, reg := r.1.2, t3510 := running .t3510 u.t3510 r.2.1,
            rm := if registered then ueRmStep u.rm .registrationAccept else u.rm }, sent)

/-- Run the 5GMM registration handler of the AMF; returns the NAS messages it sends. -/
def amfMm (a : AmfNode) (e : Reg.Amf.In) : AmfNode × List Reg.Dl × List Reg.Amf.Common :=
  let r := Reg.Amf.handle regAmfConfig tctx a.reg (.input e)
  ({ a with reg := r.1, t3550 := running .t3550 a.t3550 r.2.1 },
    r.2.2.filterMap (fun | .dl m => some m | _ => none),
    r.2.2.filterMap fun | .common p => some p | _ => none)

/-- Run the 5GSM establishment handler of the UE. -/
def ueSm (u : UeNode) (i : Est.In) : UeNode × List Est.Out :=
  let r := Est.handleEvent estConfig u.sm (.input i)
  ({ u with sm := r.1, t3580 := running .t3580 u.t3580 r.2.1 }, r.2.2)

/-! ## The handlers -/

/-- Send `body` from `a` to `b`. -/
def to (a b : Node) (body : Body) : Msg := ⟨a, b, body⟩

/-- A NAS message received by the UE; returns the NAS answers. -/
def ueNas (u : UeNode) : Nas → Option (UeNode × List Nas)
  | .authenticationRequest => some (u, [.authenticationResponse])
  | .securityModeCommand => some (u, [.securityModeComplete])
  | .registrationAccept v ies =>
    if u.reg.ongoing.isSome then some (ueMm u (.inl (.accept v ies))) else none
  | .establishmentAccept pti m =>
    if u.sm.txn.isSome then some ((ueSm u (.accept pti m)).1, []) else none
  | _ => none

/-- The UE. -/
def ueRecv (u : UeNode) (from_ : Node) : Body → Option (UeNode × List Msg)
  | .rrc n =>
    if from_ = u.cell then
      (ueNas u n).map fun r => (r.1, r.2.map fun x => to .ue r.1.cell (.rrc x))
    else none
  | .rrcReconfiguration (some n) =>
    if from_ = u.cell then
      (ueNas u n).map fun r =>
        (r.1, to .ue r.1.cell .rrcReconfigurationComplete :: r.2.map fun x => to .ue r.1.cell (.rrc x))
    else none
  | .rrcReconfiguration none =>
    -- A handover command: move to the other cell.
    if from_ = u.cell then
      let t : Node := if u.cell = .sran then .tran else .sran
      some ({ u with cell := t }, [to .ue t .rrcReconfigurationComplete])
    else none
  | _ => none

/-- An NG-RAN node; `me` is its name. -/
def ranRecv (me : Node) (r : RanNode) (from_ : Node) : Body → Option (RanNode × List Msg)
  | .rrc n =>
    if from_ = .ue then
      if r.context then some (r, [to me .amf (.uplinkNasTransport n)])
      else some ({ r with context := true }, [to me .amf (.initialUeMessage n)])
    else none
  | .downlinkNasTransport n => if r.context then some (r, [to me .ue (.rrc n)]) else none
  | .initialContextSetupRequest n =>
    if r.context then some (r, [to me .amf .initialContextSetupResponse, to me .ue (.rrc n)])
    else none
  | .ngap m n =>
    if r.context then
      match Ngap.gnbSetup r.ngap (ranTeid me) m with
      | some (g, nas, resp) =>
        match g.sessions.head?, nas with
        | some sess, true =>
          let r1 := { r with ngap := g, response := some resp }
          some ({ r1 with ul := some sess.ulTnl, dl := some (ranTeid me) },
            [to me .ue (.rrcReconfiguration n)])
        | _, _ => none
      | none => none
    else none
  | .rrcReconfigurationComplete =>
    if from_ = .ue ∧ r.context then
      if r.handover then
        -- The UE arrived at the target of a handover.
        let n2 := r.ul.isNone
        some ({ r with handover := false },
          [to me .amf (if n2 then .handoverNotify else .pathSwitchRequest (ranTeid me))])
      else
        match r.response with
        | some m => some ({ r with response := none }, [to me .amf (.ngap m none)])
        | none => none
    else none
  | .handoverRequest _ =>
    -- N2 handover, target side: the uplink tunnel is stored with the context.
    if r.context then none
    else some ({ context := true, ul := none, dl := some (ranTeid me), handover := true },
      [to me .amf (.handoverRequestAck (ranTeid me))])
  | .handoverCommand =>
    if r.context then
      some ({ r with handover := true }, [to me .ue (.rrcReconfiguration none),
        to me .amf .uplinkRanStatusTransfer])
    else none
  | .downlinkRanStatusTransfer => if r.context then some (r, []) else none
  | .xnHandoverRequest ul =>
    if r.context then none
    else some ({ context := true, ul := some ul, dl := some (ranTeid me), handover := true },
      [to me from_ .xnHandoverRequestAck])
  | .xnHandoverRequestAck =>
    if r.context ∧ r.handover then
      some (r, [to me .ue (.rrcReconfiguration none), to me from_ .xnSnStatusTransfer])
    else none
  | .xnSnStatusTransfer => if r.context then some (r, []) else none
  | .pathSwitchRequestAck =>
    if r.context then some (r, [to me .sran .xnUeContextRelease]) else none
  | .xnUeContextRelease => if r.context then some ({}, []) else none
  | .ueContextReleaseCommand =>
    if r.context then some ({}, [to me .amf .ueContextReleaseComplete]) else none
  | .endMarker =>
    -- The source forwards the end marker to the target; a released source drops it.
    if from_ = .upf then
      some (r, if r.context ∧ r.handover then [to me .tran .endMarker] else [])
    else if r.context then some (r, []) else none
  | _ => none

/-- The AMF handles an uplink NAS message. -/
def amfNas (a : AmfNode) : Nas → Option (AmfNode × List Msg)
  | .authenticationResponse =>
    if a.wait = .authentication then
      let a1 := (amfMm (amfMm a .commonDone).1 (.startCommon .securityModeControl))
      if a1.2.2 = [.securityModeControl] then
        some ({ a1.1 with wait := .securityMode }, [to .amf a.ran (.downlinkNasTransport .securityModeCommand)])
      else none
    else none
  | .securityModeComplete =>
    if a.wait = .securityMode then
      let a1 := amfMm (amfMm a .commonDone).1 (.decideAccept acceptView [2] true false)
      match a1.2.1 with
      | [.accept v ies] =>
        some ({ a1.1 with wait := .contextSetup, rm := amfRmStep a.rm .registrationAccept },
          [to .amf a.ran (.initialContextSetupRequest (.registrationAccept v ies))])
      | _ => none
    else none
  | .registrationComplete =>
    if a.reg.st = .commonProcedureInitiated then some ((amfMm a (.ul .complete)).1, []) else none
  | .establishmentRequest r =>
    if a.reg.st = .registered ∧ !a.smContext then
      some ({ a with smContext := true }, [to .amf .smf (.createSmContext r)])
    else none
  | _ => none

/-- The AMF. -/
def amfRecv (a : AmfNode) (from_ : Node) : Body → Option (AmfNode × List Msg)
  | .initialUeMessage (.registrationRequest k ies) =>
    let a0 := { a with ran := from_, cm := amfCmStep a.cm .n2Established }
    let a1 := amfMm (amfMm a0 (.ul (.request (.initial k) ies none (.ok false)))).1
      (.startCommon .authentication)
    if a1.2.2 = [.authentication] then
      some ({ a1.1 with wait := .authentication }, [to .amf from_ (.downlinkNasTransport .authenticationRequest)])
    else none
  | .uplinkNasTransport n => amfNas a n
  | .initialContextSetupResponse =>
    if a.wait = .contextSetup then some ({ a with wait := .idle }, []) else none
  | .createSmContextResponse => if a.smContext then some (a, []) else none
  | .n1n2MessageTransfer pti m ul =>
    if a.smContext ∧ a.wait = .idle then
      match Ngap.amfRequest a.ngap ul with
      | (g, some req) =>
        some ({ a with wait := .sessionSetup, ngap := g },
          [to .amf a.ran (.ngap req (some (.establishmentAccept pti m))),
           to .amf .smf .n1n2MessageTransferResponse])
      | _ => none
    else none
  | .ngap resp _ =>
    if a.wait = .sessionSetup ∧ from_ = a.ran then
      match Ngap.amfResponse a.ngap resp with
      | (g, some dl) => some ({ a with ngap := g }, [to .amf .smf (.updateSmContext (.resourceSetup dl))])
      | _ => none
    else none
  | .pathSwitchRequest dl =>
    if a.wait = .idle ∧ a.smContext then
      some ({ a with ran := from_, wait := .pathSwitch }, [to .amf .smf (.updateSmContext (.pathSwitch dl))])
    else none
  | .handoverRequired =>
    if a.wait = .idle ∧ a.smContext ∧ from_ = a.ran then
      some ({ a with wait := .handoverPreparation }, [to .amf .smf (.updateSmContext .handoverRequired)])
    else none
  | .handoverRequestAck dl =>
    if a.wait = .targetAllocation then
      some (a, [to .amf .smf (.updateSmContext (.handoverRequestAck dl))])
    else none
  | .uplinkRanStatusTransfer =>
    some (a, [to .amf .tran .downlinkRanStatusTransfer])
  | .handoverNotify =>
    if a.wait = .handoverExecution then
      some ({ a with ran := from_, wait := .handoverCompletion }, [to .amf .smf (.updateSmContext .handoverNotify)])
    else none
  | .updateSmContextResponse ul =>
    match a.wait with
    | .sessionSetup => some ({ a with wait := .idle }, [])
    | .pathSwitch => some ({ a with wait := .idle }, [to .amf a.ran .pathSwitchRequestAck])
    | .handoverPreparation =>
      some ({ a with wait := .targetAllocation }, [to .amf .tran (.handoverRequest ul)])
    | .targetAllocation => some ({ a with wait := .handoverExecution }, [to .amf a.ran .handoverCommand])
    | .handoverCompletion =>
      some ({ a with wait := .sourceRelease }, [to .amf .sran .ueContextReleaseCommand])
    | _ => none
  | .ueContextReleaseComplete =>
    if a.wait = .sourceRelease then some ({ a with wait := .idle }, []) else none
  | _ => none

/-- The SMF. -/
def smfRecv (f : SmfNode) : Body → Option (SmfNode × List Msg)
  | .createSmContext r =>
    if f.session.isNone ∧ f.pending.isNone then
      some ({ f with pending := some r },
        [to .smf .amf .createSmContextResponse, to .smf .upf (.n4SessionEstablishmentRequest upfTeid)])
    else none
  | .n4SessionEstablishmentResponse =>
    match f.pending with
    | some r =>
      match Est.smfAccept (r.view false false) {} false false, r.pduId with
      | some m, some id =>
        some ({ f with pending := none, session := some (id, r.pti) },
          [to .smf .amf (.n1n2MessageTransfer r.pti m upfTeid)])
      | _, _ => none
    | none => none
  | .n1n2MessageTransferResponse => if f.session.isSome then some (f, []) else none
  | .updateSmContext (.resourceSetup dl) =>
    if f.session.isSome then
      some ({ f with dl := some (.sran, dl) }, [to .smf .upf (.n4SessionModificationRequest .sran dl)])
    else none
  | .updateSmContext (.pathSwitch dl) =>
    if f.session.isSome then
      some ({ f with dl := some (.tran, dl) }, [to .smf .upf (.n4SessionModificationRequest .tran dl)])
    else none
  | .updateSmContext .handoverRequired =>
    if f.session.isSome then some (f, [to .smf .amf (.updateSmContextResponse upfTeid)]) else none
  | .updateSmContext (.handoverRequestAck dl) =>
    if f.session.isSome then
      some ({ f with target := some (.tran, dl) }, [to .smf .amf (.updateSmContextResponse upfTeid)])
    else none
  | .updateSmContext .handoverNotify =>
    match f.target with
    | some (n, dl) =>
      some ({ f with dl := some (n, dl), target := none }, [to .smf .upf (.n4SessionModificationRequest n dl)])
    | none => none
  | .n4SessionModificationResponse => some (f, [to .smf .amf (.updateSmContextResponse upfTeid)])
  | _ => none

/-- The UPF. -/
def upfRecv (p : UpfNode) : Body → Option (UpfNode × List Msg)
  | .n4SessionEstablishmentRequest _ =>
    some ({ p with session := true }, [to .upf .smf .n4SessionEstablishmentResponse])
  | .n4SessionModificationRequest n dl =>
    if p.session then
      -- A path switch is followed by an end marker on the old path.
      let marker := match p.dl with
        | some (old, _) => if old = n then [] else [to .upf old .endMarker]
        | none => []
      some ({ p with dl := some (n, dl) }, marker ++ [to .upf .smf .n4SessionModificationResponse])
    else none
  | _ => none

/-- Deliver a message to its destination. -/
def recv (s : Nodes) (m : Msg) : Option (Nodes × List Msg) :=
  match m.dst with
  | .ue => (ueRecv s.ue m.src m.body).map fun r => ({ s with ue := r.1 }, r.2)
  | .sran => (ranRecv .sran s.sran m.src m.body).map fun r => ({ s with sran := r.1 }, r.2)
  | .tran => (ranRecv .tran s.tran m.src m.body).map fun r => ({ s with tran := r.1 }, r.2)
  | .amf => (amfRecv s.amf m.src m.body).map fun r => ({ s with amf := r.1 }, r.2)
  | .smf => (smfRecv s.smf m.body).map fun r => ({ s with smf := r.1 }, r.2)
  | .upf => (upfRecv s.upf m.body).map fun r => ({ s with upf := r.1 }, r.2)

/-- The end-to-end network. -/
def net : Choreo Nodes Msg := { recv := recv, sameLink := Msg.sameLink }

end FiveGLean.E2E
