/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import InteropHarness.Lifecycle
import FiveGLean.TS24501.MM.GucuNet
import FiveGLean.TS24501.SM.EstSmf
import FiveGLean.TS24501.SM.NetRelSmf

/-!
# The network side of the model on the messages of a capture

The AMF and SMF of the model decide again what the captured core decided, from what the captured
UE sent. Only what the specification fixes is compared; the choices of the operator (QoS rules,
bit rates, addresses, names) are taken from the capture.

* CONFIGURATION UPDATE COMMAND: the model AMF (`Gucu.build`), given the content of the captured
  command, asks for an acknowledgement and for a registration exactly when the captured AMF does.
* PDU SESSION ESTABLISHMENT ACCEPT: the model SMF (`SM.Est.smfAccept`) answers the captured
  request with the PDU session type, SSC mode, 5GSM cause and always-on indication of the SMF of
  the capture.
* UE-requested release: the model SMF (`NetRel.Smf`) sends a PDU SESSION RELEASE COMMAND with the
  PTI and cause of the captured command, and releases the session on the captured COMPLETE.
-/

namespace InteropCheck.Network

open FiveGLean.Core FiveGLean.TS24007 FiveGLean.TS24501 FiveGLean.TS24501.Msg FiveGLean.Interop
open FiveGLean.TS24501.IE FiveGLean.TS24501.IE.Sm FiveGLean.TS24501.MM
open InteropCheck.Sessions (Opened openedOf Opened.is requestOf smAcceptOf)

/-! ## CONFIGURATION UPDATE COMMAND -/

/-- Whether the model AMF, given the content of the captured command, sets the indications that
the captured AMF set. -/
def sameIndication (b : Msg.Body) : Bool :=
  let captured := Lifecycle.commandOf b
  let content := { captured with ack := false, regRequested := false }
  match Gucu.build {} { content, renegotiate := captured.regRequested } with
  | some c => c.ack == captured.ack && c.regRequested == captured.regRequested
  | none => false

/-! ## PDU SESSION ESTABLISHMENT -/

/-- The model SMF answers the request with the choices of the capture. -/
def smfAnswer (req : SM.Est.Request) (captured : SM.Est.AcceptMsg) : Option SM.Est.AcceptMsg :=
  let policy : SM.Est.Policy :=
    { qosRules := captured.qosRules, flows := captured.flows, ambr := captured.ambr
      chosenType := .ipv4
      ipv4 := match captured.pduAddress with
        | some ⟨.ipv4 address, _⟩ => address
        | _ => [] }
  SM.Est.smfAccept (req.view false false) policy false false

/-- What the specification makes the SMF derive from the request. -/
def sameDerived (model captured : SM.Est.AcceptMsg) (b : Msg.Body) : Bool :=
  model.pduType == captured.pduType && model.ssc == captured.ssc &&
    model.pduAddress == captured.pduAddress &&
    model.cause.isSome == (getT3 0x59 b.ies).isSome &&
    model.alwaysOn.isSome == (getT1 0x8 b.ies).isSome

/-! The downlink messages of a capture are ciphered, so `mutations.txt` cannot corrupt the content
that these two checks read. They are exercised here on messages that must be refused. -/

-- only the time information: no acknowledgement; a new 5G-GUTI: an acknowledgement
#guard sameIndication ⟨[], [.t4 0x43 [0x90]]⟩
#guard !sameIndication ⟨[], [.t1 0xD 1, .t4 0x43 [0x90]]⟩
#guard sameIndication ⟨[], [.t1 0xD 1, .t6 0x77 [0xF2]]⟩
#guard !sameIndication ⟨[], [.t6 0x77 [0xF2]]⟩

private def guardAccept (ssc : Fin 16) : Option Bool := do
  let req ← requestOf
    ⟨0, pduSessionEstablishmentRequest, 1, 1, ⟨[.octets [0xFF, 0xFF]], [.t1 0xA 1]⟩⟩
  let body : Msg.Body :=
    ⟨[.half 1, .half ssc, .octets [0x01, 0x00, 0x06, 0x31, 0x31, 0x01, 0x01, 0xFF, 0x01],
      .octets [6, 0, 1, 6, 0, 1]], [.t4 0x29 [1, 10, 45, 0, 2]]⟩
  let captured ← smAcceptOf body
  pure ((smfAnswer req captured).any (sameDerived · captured body))

-- the SSC mode 1 that the UE asked for is given to it, not SSC mode 3
#guard guardAccept 1 == some true
#guard guardAccept 3 == some false

/-! ## UE-requested release -/

def smfConfig : SM.NetRel.Smf.SmfConfig := { pol := .first, timers := fun _ => 16 }

/-- The model SMF on the release request `req`: its state and the PSI, PTI and cause of its
command. -/
def smfRelease (req : Opened) : Option (SM.NetRel.Smf.SmfSt × (Nat × Nat × Nat)) :=
  let start : SM.NetRel.Smf.SmfSt := { info := { psi := req.psi.toNat } }
  let r := SM.NetRel.Smf.startRel smfConfig start { psi := req.psi.toNat, uePti := some req.pti.toNat }
  r.2.2.findSome? fun
    | .sendCmd c _ _ => some (r.1, (c.psi, c.pti, c.cause))
    | _ => none

def commandValues (m : Opened) : Option (Nat × Nat × Nat) :=
  (Lifecycle.smCause m).map fun cause => (m.psi.toNat, m.pti.toNat, cause)

/-! ## The capture -/

structure State where
  requests : List (Nat × SM.Est.Request) := []
  release : Option SM.NetRel.Smf.SmfSt := none
  /-- The model command that the next captured command is compared with. -/
  command : Option (Nat × Nat × Nat) := none

def checksOf (messages : List (Nat × List UInt8 × NasPdu)) : Array Check :=
  go #[] {} (openedOf messages)
where
  go (checks : Array Check) (s : State) : List Opened → Array Check
    | [] => checks
    | m :: rest =>
      let add (rule : String) (ok : Bool) (detail : String) :=
        checks.push ⟨rule, m.packet, ok, if ok then "" else detail⟩
      if m.is .fiveGMM 0x54 then
        go (add "model.cu-network" (sameIndication m.body) "other configuration update indication")
          s rest
      else if m.is .fiveGSM 0xC1 then
        match requestOf m with
        | some r => go checks { s with requests := (r.pti, r) :: s.requests } rest
        | none => go (add "model.smf-accept" false "unreadable request") s rest
      else if m.is .fiveGSM 0xC2 then
        match smAcceptOf m.body, s.requests.lookup m.pti.toNat with
        | some captured, some req =>
          let ok := (smfAnswer req captured).any (sameDerived · captured m.body)
          go (add "model.smf-accept" ok "the model SMF answers otherwise") s rest
        | _, _ => go (add "model.smf-accept" false "no readable request and accept") s rest
      else if m.is .fiveGSM 0xD1 then
        match smfRelease m with
        | some (st, cmd) => go checks { s with release := some st, command := some cmd } rest
        | none => go (add "model.smf-release" false "the model SMF sends no command") s rest
      else if m.is .fiveGSM 0xD3 then
        let ok := s.command.isSome && commandValues m == s.command
        go (add "model.smf-release" ok
          s!"the model: {reprStr s.command}, captured: {reprStr (commandValues m)}") s rest
      else if m.is .fiveGSM 0xD4 then
        let released := s.release.any fun st =>
          (SM.NetRel.Smf.rxComplete st m.psi.toNat).2.2.contains .released
        go (add "model.smf-release" released "the model SMF does not release the session")
          { s with release := none, command := none } rest
      else go checks s rest

end InteropCheck.Network
