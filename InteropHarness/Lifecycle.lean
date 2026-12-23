/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import InteropHarness.Sessions
import InteropHarness.Endpoints
import FiveGLean.TS24501.MM.GucuUe
import FiveGLean.TS24501.MM.DeregUe
import FiveGLean.TS24501.SM.ModRelRelUe
import FiveGLean.TS24501.SM.NetRelUe

/-!
# The life of a registration on the messages of a capture

One model UE is carried through the capture, from its REGISTRATION ACCEPT:

* CONFIGURATION UPDATE COMMAND: the model UE (`Gucu`) stores the content and sends a
  CONFIGURATION UPDATE COMPLETE exactly when the captured UE does.
* UE-requested PDU session release: after the captured PDU SESSION RELEASE REQUEST
  (`ModRel.Ue`), the model UE answers the PDU SESSION RELEASE COMMAND of the SMF (`NetRel.Ue`)
  with the PDU SESSION RELEASE COMPLETE of the captured UE, and the session is released.
* DEREGISTRATION REQUEST: the model UE (`Dereg.Ue`) builds the request of the captured UE, with
  the 5G-GUTI that it stored from the last message that assigned one.
-/

namespace InteropCheck.Lifecycle

open FiveGLean.Core FiveGLean.TS24007 FiveGLean.TS24501 FiveGLean.TS24501.Msg FiveGLean.Interop
open FiveGLean.TS24501.MM
open InteropCheck.Sessions (Opened openedOf Opened.is)

/-! ## The model UE -/

/-- The 5GMM context after a REGISTRATION ACCEPT over 3GPP access that assigned `guti`. -/
def registeredUe (guti : Option Bytes) : UeMm :=
  let access : AccessData :=
    { state := .registered .normalService, updateStatus := .updated, guti, taiList := []
      lastVisitedTai := none, store := Security.Store.empty }
  { tg := access, ntg := { access with state := .deregistered .normalService, guti := none }
    net := .plmn, ePlmns := [], eSnpns := [], usimValid3gpp := true, usimValidNon3gpp := true
    usimValidNonEps := true, entryValid3gpp := true, entryValidNon3gpp := true, counters := {}
    counterMax := 5, registrationAttempts := 0, serviceRequestAttempts := 0, suci := none
    forbiddenOnboarding := [], servingNet := [] }

/-! ## CONFIGURATION UPDATE COMMAND -/

/-- The information elements of a CONFIGURATION UPDATE COMMAND that the harness maps: the
configuration update indication, 5G-GUTI, TAI list, allowed NSSAI, configured NSSAI, the
network names and the time information. -/
def mappedIe : RawIE → Bool
  | .t1 i _ => i == 0xD
  | .t3 i _ => [0x46, 0x47].contains i
  | .t4 i _ => [0x54, 0x15, 0x31, 0x43, 0x45, 0x49].contains i
  | .t6 i _ => i == 0x77
  | _ => false

/-- The content of the command. Bits 1 and 2 of the configuration update indication are
"acknowledgement requested" and "registration requested" (clause 9.11.3.18). -/
def commandOf (b : Msg.Body) : Gucu.Cmd :=
  let indication := (getT1 0xD b.ies).map (·.val) |>.getD 0
  { ack := indication % 2 == 1
    regRequested := indication / 2 % 2 == 1
    guti := getT6 0x77 b.ies
    taiList := (getT4 0x54 b.ies).map ([·])
    allowedNssai := (getT4 0x15 b.ies).map ([·])
    configuredNssai := (getT4 0x31 b.ies).map ([·])
    fullName := getT4 0x43 b.ies
    shortName := getT4 0x45 b.ies
    localTimeZone := getT3 0x46 b.ies
    universalTime := getT3 0x47 b.ies
    daylightSaving := getT4 0x49 b.ies }

/-! ## PDU session release -/

/-- The first octet of the mandatory part, or the optional 5GSM cause (IEI `59`). -/
def smCause (m : Opened) : Option Nat :=
  let octets :=
    if m.spec.messageType == 0xD3 then (Nas.impOctets m.body 0).orElse fun _ => getT3 0x59 m.body.ies
    else getT3 0x59 m.body.ies
  octets.bind (·.head?) |>.map (·.toNat)

def sessionInfo (psi : Nat) : SM.ModRel.SessInfo :=
  { psi, bo := { key := {}, net := 1 } }

def relConfig : SM.ModRel.Config := { timers := fun _ => 16 }

/-- The model UE that asked for the release of the session with the captured request. The PTI is
the choice of the UE: the one of the capture is kept. -/
def releasing (m : Opened) : Option SM.ModRel.UeSt :=
  let st : SM.ModRel.UeSt := { info := sessionInfo m.psi.toNat }
  let r := SM.ModRel.startRel relConfig st (smCause m) false false
  match r.1.rel with
  | some rel =>
    some { r.1 with rel := some { rel with pti := m.pti.toNat }, used := [m.pti.toNat] }
  | none => none

/-- The answer of the model UE to the PDU SESSION RELEASE COMMAND `m` while it releases the
session: the PSI and PTI of its PDU SESSION RELEASE COMPLETE. -/
def releaseAnswer (st : SM.ModRel.UeSt) (m : Opened) : Option (Nat × Nat) := do
  let cause ← smCause m
  let first := SM.ModRel.relCommand relConfig st m.psi.toNat m.pti.toNat none
  if !first.2.2.contains .proceedNetRelease then none else
  let session : SM.NetRel.Ue.UeSt :=
    { info := { psi := m.psi.toNat, bo := { key := {}, net := 1 } } }
  let second := SM.NetRel.Ue.rxCmd {} session { psi := m.psi.toNat, pti := m.pti.toNat, cause }
  if !second.2.2.contains .releaseSession then none else
  second.2.2.findSome? fun
    | .sendComplete psi pti => some (psi, pti)
    | _ => none

/-! ## DEREGISTRATION REQUEST -/

/-- A DEREGISTRATION REQUEST (UE originating) read from the octets of the NAS message, plain or
behind a security header whose content is not ciphered (finding F4): the de-registration type
octet and the content of the 5GS mobile identity. -/
def deregOf (o : Endpoints.NasOctets) : Option (UInt8 × Bytes) :=
  let inner := match o.bytes with
    | 0x7E :: 0x00 :: _ => o.bytes
    | _ => o.bytes.drop 7
  match inner with
  | 0x7E :: 0x00 :: 0x45 :: type :: high :: low :: identity =>
    if o.dir == .uplink && identity.length == high.toNat * 256 + low.toNat then
      some (type, identity)
    else none
  | _ => none

def deregConfig : Dereg.Ue.Config := { timers := fun _ => 16 }

/-- The request that the model UE sends when the upper layers ask for a normal de-registration
over 3GPP access. -/
def deregistration (u : UeMm) : Option Dereg.Ue.ReqMsg :=
  let r := Dereg.Ue.ueHandle deregConfig ⟨Timers.empty, 0⟩ (u, {}) (.input (.start {}))
  r.2.2.findSome? fun
    | .request m => some m
    | _ => none

def deregChecks (u : Option UeMm) (nas : List Endpoints.NasOctets) : Array Check :=
  nas.foldl (init := #[]) fun checks o =>
    match deregOf o with
    | none => checks
    | some (type, identity) =>
      let result := u.bind deregistration
      let switchOff := type &&& 0x08 != 0
      let ok := match result with
        | some m => m.identity == .guti identity && m.switchOff == switchOff && !switchOff
            && type &&& 0x03 == 0x01 && m.scope == .threeGpp
        | none => false
      checks.push ⟨"model.dereg-request", o.packet, ok,
        if ok then "" else s!"the model sends {reprStr (result.map (·.identity))}"⟩

/-! ## The capture -/

structure State where
  ue : Option UeMm := none
  release : Option SM.ModRel.UeSt := none

def checksOf (messages : List (Nat × List UInt8 × NasPdu)) (nas : List Endpoints.NasOctets) :
    Array Check :=
  go #[] {} (openedOf messages)
where
  go (checks : Array Check) (s : State) : List Opened → Array Check
    | [] => checks ++ deregChecks s.ue nas
    | m :: rest =>
      let add (rule : String) (ok : Bool) (detail : String) :=
        checks.push ⟨rule, m.packet, ok, if ok then "" else detail⟩
      if m.is .fiveGMM 0x42 then
        go checks { s with ue := some (registeredUe (getT6 0x77 m.body.ies)) } rest
      else if m.is .fiveGMM 0x54 then
        match s.ue with
        | none => go checks s rest
        | some u =>
          let unmapped := m.body.ies.filter (!mappedIe ·)
          let r := Gucu.ueCommand {} {} { mm := u } (commandOf m.body)
          let needed := r.2.2.contains .sendComplete
          -- the captured UE answers before the next command
          let sent := (rest.takeWhile (!·.is .fiveGMM 0x54)).any (·.is .fiveGMM 0x55)
          let checks := add "model.cu-ie" unmapped.isEmpty s!"not mapped: {reprStr unmapped}"
          go (checks.push ⟨"model.cu-complete", m.packet, needed == sent,
            if needed == sent then "" else s!"the model sends a COMPLETE: {needed}, sent: {sent}"⟩)
            { s with ue := some r.1.mm } rest
      else if m.is .fiveGSM 0xD1 then
        go checks { s with release := releasing m } rest
      else if m.is .fiveGSM 0xD3 then
        let answer := s.release.bind (releaseAnswer · m)
        let captured := (rest.find? (·.is .fiveGSM 0xD4)).map fun c => (c.psi.toNat, c.pti.toNat)
        let ok := answer.isSome && answer == captured
        go (add "model.release" ok s!"the model: {reprStr answer}, captured: {reprStr captured}")
          { s with release := none } rest
      else go checks s rest

end InteropCheck.Lifecycle
