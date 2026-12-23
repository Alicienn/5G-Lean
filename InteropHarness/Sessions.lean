/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Interop.Nas
import FiveGLean.TS24501.MM.RegAccept
import FiveGLean.TS24501.SM.EstUe

/-!
# The registration and session machines of the model on the messages of a capture

The NAS messages that the replay opened are given to the model UE:

* REGISTRATION ACCEPT: the model (`Reg.Accept`) decides whether a REGISTRATION COMPLETE is
  needed; the captured UE must do the same. An information element that the harness does not
  map to the record of the model is reported.
* PDU SESSION ESTABLISHMENT ACCEPT: the model UE machine (`SM.Est`), waiting for the answer to
  the captured request, must accept the QoS rules, flow descriptions and addresses of the SMF:
  the session is active and no error handling (release or modification request) is triggered.
-/

namespace InteropCheck.Sessions

open FiveGLean.Core FiveGLean.TS24007 FiveGLean.TS24501 FiveGLean.TS24501.Msg FiveGLean.Interop
open FiveGLean.TS24501.IE FiveGLean.TS24501.IE.Sm FiveGLean.TS24501.MM.Reg

/-- A plain message that the replay opened, with the PDU session identity and the PTI of the
5GSM header. -/
structure Opened where
  packet : Nat
  spec : MsgSpec
  psi : UInt8
  pti : UInt8
  body : Msg.Body

def openedOf (l : List (Nat × List UInt8 × NasPdu)) : List Opened :=
  l.filterMap fun
    | (packet, _, .plain spec psi pti body) => some ⟨packet, spec, psi, pti, body⟩
    | _ => none

def Opened.is (m : Opened) (proto : L3Protocol) (t : UInt8) : Bool :=
  m.spec.proto == proto && m.spec.messageType == t

/-! ## REGISTRATION ACCEPT -/

/-- The information elements of a REGISTRATION ACCEPT that the harness maps: 5G-GUTI, TAI list,
allowed NSSAI, 5GS network feature support, T3512, T3502, configured NSSAI and network slicing
indication. -/
def mappedIe : RawIE → Bool
  | .t1 i _ => i == 0x9
  | .t4 i _ => [0x54, 0x15, 0x21, 0x5E, 0x16, 0x31].contains i
  | .t6 i _ => i == 0x77
  | _ => false

def acceptOf (b : Msg.Body) : Accept.RegistrationAccept :=
  { registrationResult := { access := .threeGpp }
    guti := getT6 0x77 b.ies
    taiList := (getT4 0x54 b.ies).map ([·])
    allowedNssai := (getT4 0x15 b.ies).map ([·])
    configuredNssai := (getT4 0x31 b.ies).map ([·])
    networkSlicingSubscriptionChanged := (getT1 0x9 b.ies).map fun v => v.val % 2 == 1 }

def acceptConfig : Accept.UeConfig :=
  { access := .threeGpp, kind := .initial, registeredNet := [] }

/-! ## PDU SESSION ESTABLISHMENT -/

/-- The PDU SESSION ESTABLISHMENT REQUEST as the UE machine holds it (the fields that the
handling of the ACCEPT reads). -/
def requestOf (m : Opened) : Option SM.Est.Request :=
  match Nas.impOctets m.body 0 with
  | some integrity =>
    (IntegrityProtectionMaxDataRate.decode integrity).map fun integrity =>
      { pti := m.pti.toNat, integrity
        sessionType := (getT1 0x9 m.body.ies).map fun v => PduSessionType.ofBits v.val
        sscMode := (getT1 0xA m.body.ies).bind fun v => SscMode.ofBits v.val
        capability := (getT4 0x28 m.body.ies).bind Capability5GSM.decode
        maxPf := (getT3 0x55 m.body.ies).bind MaxPacketFilters.decode
        alwaysOn := none, dnContainer := none, epco := [], ipHc := false, ehc := false
        dsTtMac := none, residence := none, portMgmt := none, suggestedIid := none, slaa := none
        mbs := none, pairId := none, rsn := none, urspReport := false, info := {} }
  | _ => none

/-- The content of the PDU SESSION ESTABLISHMENT ACCEPT that the SMF of the capture sends
(clause 8.3.2); an information element that does not decode makes the whole message fail. -/
def smAcceptOf (b : Msg.Body) : Option SM.Est.AcceptMsg :=
  match Nas.impHalf b 0, Nas.impHalf b 1, Nas.impOctets b 2, Nas.impOctets b 3 with
  | some type, some ssc, some rules, some ambr => do
    let ssc ← SscMode.ofBits ssc.val
    let rules ← QosRules.decode rules
    let ambr ← SessionAmbr.decode ambr
    let address ← match getT4 0x29 b.ies with
      | some v => (PduAddress.decode v).map some
      | none => some none
    let flows ← match getT6 0x79 b.ies with
      | some v => (QosFlowDescriptions.decode v).map fun f => some f.descriptions
      | none => some none
    pure
      { pduType := PduSessionType.ofBits type.val, ssc, qosRules := rules.rules, ambr
        pduAddress := address, flows }
  | _, _, _, _ => none

def estConfig : SM.Est.Config :=
  { hooks :=
      { reject := fun s _ _ => (s, [], [])
        expiry := fun s _ => (s, [], []) }
    timers := fun _ => 16 }

/-- Run the model UE on the ACCEPT, waiting for the answer to `req`. -/
def acceptedBy (req : SM.Est.Request) (m : SM.Est.AcceptMsg) : Bool × String :=
  let txn : SM.Est.Txn := ⟨{ kind := .new }, req, req.sessionType.getD .ipv4⟩
  let s : SM.Est.UeSt :=
    { state := .pduSessionActivePending, pt := .procedureTransactionPending, txn := some txn }
  let r := SM.Est.handleEvent estConfig s (.input (.accept req.pti m))
  let errors := r.2.2.filterMap fun
    | .action a => some a
    | _ => none
  (r.1.state == .pduSessionActive && errors.isEmpty, s!"error handling {reprStr errors}")

-- A default QoS rule is accepted once; a second copy of it is a second
-- default rule with the same identifier, which the model UE must refuse.
private def guardCase (rules : List UInt8) : Option Bool := do
  let req := requestOf ⟨0, pduSessionEstablishmentRequest, 1, 1, ⟨[.octets [0xFF, 0xFF]], []⟩⟩
  let accept ← smAcceptOf ⟨[.half 1, .half 1, .octets rules, .octets [6, 0, 1, 6, 0, 1]], []⟩
  pure (acceptedBy (← req) accept).1

private def defaultRule : List UInt8 := [0x01, 0x00, 0x06, 0x31, 0x31, 0x01, 0x01, 0xFF, 0x01]

#guard guardCase defaultRule == some true
#guard guardCase (defaultRule ++ defaultRule) == some false

/-! ## The capture -/

def checksOf (messages : List (Nat × List UInt8 × NasPdu)) : Array Check :=
  go #[] [] (openedOf messages)
where
  go (checks : Array Check) (requests : List SM.Est.Request) : List Opened → Array Check
    | [] => checks
    | m :: rest =>
      let add (rule : String) (ok : Bool) (detail : String) :=
        checks.push ⟨rule, m.packet, ok, if ok then "" else detail⟩
      if m.is .fiveGMM 0x42 then
        let unmapped := m.body.ies.filter (!mappedIe ·)
        let needed := Accept.completeNeeded acceptConfig (acceptOf m.body)
        -- the captured UE answers before it registers again
        let sent := (rest.takeWhile (!·.is .fiveGMM 0x41)).any (·.is .fiveGMM 0x43)
        let checks := add "model.reg-ie" unmapped.isEmpty s!"not mapped: {reprStr unmapped}"
        go (checks.push ⟨"model.reg-complete", m.packet, needed == sent,
          if needed == sent then "" else s!"the model needs a COMPLETE: {needed}, sent: {sent}"⟩)
          requests rest
      else if m.is .fiveGSM 0xC1 then
        match requestOf m with
        | some r => go checks (r :: requests) rest
        | none => go (add "model.sm-accept" false "unreadable request") requests rest
      else if m.is .fiveGSM 0xC2 then
        match smAcceptOf m.body, requests.find? (·.pti == m.pti.toNat) with
        | some a, some req =>
          let (ok, detail) := acceptedBy req a
          go (add "model.sm-accept" ok detail) requests rest
        | none, _ => go (add "model.sm-accept" false "unreadable accept") requests rest
        | _, none => go (add "model.sm-accept" false "no request with this PTI") requests rest
      else go checks requests rest

end InteropCheck.Sessions
