import FiveGLean.ASN1.DecEq
import FiveGLean.TS38413.PduSession.Machine

/-!
# The NGAP machines inside the end-to-end network

The PDU Session Resource Setup procedure of the end-to-end model runs the NG-RAN node and AMF
machines of TS 38.413 (`PduSession.gnbStep`, `PduSession.amfStep`): the messages in flight are the
NGAP messages those machines build, and each side acts on what its machine outputs.

The machines treat the NAS PDU and the SMF's transfer IEs as octet strings. Here they are toy
encodings: the transfer of a setup request is the one-octet uplink tunnel identifier, the transfer
of a response lists the downlink tunnel identifiers, and the NAS PDU is a placeholder whose content
travels beside the NGAP message.
-/

namespace FiveGLean.TS38413

deriving instance DecidableEq for NgIE
deriving instance DecidableEq for NgMsg

namespace PduSession

deriving instance DecidableEq for Item
deriving instance DecidableEq for PEntry
deriving instance DecidableEq for Pend
deriving instance DecidableEq for PendInd
deriving instance DecidableEq for FlowCtx
deriving instance DecidableEq for Sess
deriving instance DecidableEq for GnbState
deriving instance DecidableEq for AmfState

end PduSession

end FiveGLean.TS38413

namespace FiveGLean.E2E.Ngap

open FiveGLean.Core FiveGLean.TS38413 FiveGLean.TS38413.PduSession

/-- The identifiers of the UE-associated logical NG connection. -/
def ids : Hdr := ⟨5, 9⟩

/-- The PDU session of the scenarios. -/
def psId : PsId := 1

/-- The placeholder NAS PDU. -/
def nasPdu : Octets := [1]

/-- The toy transfer codec: one QoS flow, one octet per tunnel identifier. -/
def codec : Codec where
  decSetup := fun o => match o with
    | [n] => some { ulTnl := n.toNat, flows := [{ qfi := 1, gbr := false }] }
    | _ => none
  decMod := fun _ => none
  decRel := fun _ => none
  decCfm := fun _ => none
  decModIndUnsucc := fun _ => none
  encSetupRes := fun r => r.bearers.map fun b => UInt8.ofNat b.tnl
  encSetupUnsucc := fun _ => []
  encModRes := fun _ => []
  encModUnsucc := fun _ => []
  encRelRes := fun _ => []
  encNotify := fun _ => []
  encNotifyRel := fun _ => []
  encModInd := fun _ => []

def gnbCfg : GnbCfg := { codec }

/-- What the AMF does with a session: the setup request carrying the SMF's uplink tunnel. -/
def amfRequest (s : AmfState) (ul : Nat) : AmfState × Option NgMsg :=
  let r := amfStep {} s (.inr (.startSetup none none [⟨psId, some nasPdu, none, [UInt8.ofNat ul]⟩]
    false))
  (r.1, r.2.findSome? fun | .inl m => some m | .inr _ => none)

/-- The AMF on a message of the NG-RAN node: the downlink tunnel identifier it forwards to the SMF
for the session. -/
def amfResponse (s : AmfState) (m : NgMsg) : AmfState × Option Nat :=
  let r := amfStep {} s (.inl m)
  (r.1, r.2.findSome? fun
    | .inr (.toSmf _ _ [t] true) => some t.toNat
    | _ => none)

/-- Did the NG-RAN node report that the session could not be set up? -/
def amfFailed (s : AmfState) (m : NgMsg) : Option AmfState :=
  let r := amfStep {} s (.inl m)
  if r.2.any (fun | .inr (.toSmf _ _ _ false) => true | _ => false) then some r.1 else none

/-- The answer of the NG-RAN node if it could not deliver the NAS PDU to the UE. -/
def gnbFailure (s : GnbState) (m : NgMsg) : Option (GnbState × NgMsg) :=
  let r := gnbStep gnbCfg s (.inl m)
  match r.2.findSome? (fun | .inr (.allocateSetup tag _) => some tag | _ => none) with
  | none => none
  | some tag =>
    let a := gnbStep gnbCfg r.1 (.inr (.setupDone tag fun _ => .fail (.radioNetwork 0)))
    (a.2.findSome? fun | .inl m => some m | .inr _ => none).map fun resp => (a.1, resp)

/-- The NG-RAN node on a setup request, with the resources allocated at once on the downlink tunnel
`dl`: whether the NAS PDU goes to the UE, and the response. `none` if the machine asks for no
allocation. -/
def gnbSetup (s : GnbState) (dl : Nat) (m : NgMsg) : Option (GnbState × Bool × NgMsg) :=
  let r := gnbStep gnbCfg s (.inl m)
  match r.2.findSome? (fun | .inr (.allocateSetup tag _) => some tag | _ => none) with
  | none => none
  | some tag =>
    let a := gnbStep gnbCfg r.1 (.inr (.setupDone tag fun _ =>
      .ok { bearers := [⟨dl, [1]⟩], drb := [(1, 1)] }))
    let nas := a.2.any fun
      | .inr (.nasToUe (some p) o) => decide (p = psId ∧ o = nasPdu)
      | _ => false
    (a.2.findSome? fun | .inl m => some m | .inr _ => none).map fun resp => (a.1, nas, resp)

end FiveGLean.E2E.Ngap
