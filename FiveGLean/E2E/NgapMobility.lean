import FiveGLean.E2E.Ngap
import FiveGLean.TS38413.Mobility.Amf

/-!
# The NGAP mobility machines inside the end-to-end network

The N2 handover and the path switch run the NG-RAN node and AMF machines of TS 38.413 clause 8.4
(`Mobility.onMsg`, `Mobility.onEnv`, `Mobility.aOnMsg`, `Mobility.aOnEnv`). A step is refused when
the machine ignores its input or reports an error, so that the network theorems also say that every
NGAP message is accepted by its receiver.

The transfer IEs and containers are toy encodings (one PDU session, one QoS flow, one DRB), no
optional feature is supported, and the timers `TNGRELOCprep` and `TNGRELOCoverall` are not run.
-/

namespace FiveGLean.TS38413.Mobility

deriving instance DecidableEq for TgtSt
deriving instance DecidableEq for GnbState
deriving instance DecidableEq for AmfState

end FiveGLean.TS38413.Mobility

namespace FiveGLean.E2E.Ngap

open FiveGLean.Core FiveGLean.ASN1 FiveGLean.TS38413 FiveGLean.TS38413.Mobility

/-- The AMF UE NGAP ID of the connection with the target of an N2 handover. -/
def targetAmfId : Nat := 6

/-- The RAN UE NGAP ID chosen by the target node. -/
def targetRanId : Nat := 10

/-- The AMF UE NGAP ID of the connection created by a path switch. -/
def pathAmfId : Nat := 70

/-- The one DRB whose PDCP status is transferred. -/
def drbStatus : DrbStatus := ⟨1, .choice 0 (.seq [some (.int 3), some (.bits [true])] []),
  .choice 0 (.int 4)⟩

/-- The toy codec of the transfer IEs and containers of the mobility procedures. -/
def mobCodec : Mobility.Codec where
  dec t os := match t, os with
    | "PDUSessionResourceSetupRequestTransfer", [_] =>
        some (.seq [some (.seqOf [.seq [some (.int 136), some (.enum 0),
          some (.seqOf [.seq [some (.int 1), none, none, none] []])] []])] [])
    | "HandoverRequestAcknowledgeTransfer", [_] =>
        some (.seq [some .null, none, none, some (.seqOf [.seq [some (.int 1), none] []]), none,
          none, none] [])
    | "PathSwitchRequestTransfer", [_] => some (.seq [some .null, none, none, some .null, none] [])
    | "PathSwitchRequestAcknowledgeTransfer", [_] => some (.seq [some .null, none] [])
    | "RANStatusTransfer-TransparentContainer", _ => some (statusVal [drbStatus])
    | _, _ => none
  enc t _ := match t with
    | "RANStatusTransfer-TransparentContainer" => [5]
    | _ => [9]

/-- The configuration of the mobility machines. -/
def mobCfg : Mobility.Cfg where
  codec := mobCodec
  supports := fun _ => false
  ueIsIabMt := false
  ueIsMobileIabMt := false
  supportsIe := fun _ => true
  tPrep := 3
  tOverall := 5
  allowedEnc := [0]
  allowedInt := [0]
  plmnDeterminable := fun _ => true
  plmnSupported := fun _ => true
  accessAllowed := fun _ => true
  cause := fun _ => .radioNetwork 0
  receiver := { epOf := fun _ => none, spec := fun _ _ => [], sufficient := fun _ => true }

/-- The state of the NG-RAN node machine before any handover. -/
def mobGnb : Mobility.GnbState := { srcAmf := ids.amf, srcRan := ids.ran }

/-- The AMF machine of the connection with the source. -/
def mobSource : Mobility.AmfState := { amf := ids.amf, ran := ids.ran, pathAmf := pathAmfId }

/-- The AMF machine of the connection with the target, also used for a path switch. -/
def mobTarget : Mobility.AmfState := { amf := targetAmfId, ran := targetRanId, pathAmf := pathAmfId }

/-- A step of the NG-RAN node: its new state, the message it sends and its other outputs; `none` if
it ignores the input or reports an error. -/
def gnbStepOk (r : Mobility.Res) : Option (Mobility.GnbState × Option NgMsg × List Mobility.GnbOut) :=
  let outs := r.2.2.filterMap fun | .inr o => some o | .inl _ => none
  if outs.any fun | .ignored _ => true | .clause10 _ => true | _ => false then none
  else some (r.1, r.2.2.findSome? (fun | .inl m => some m | .inr _ => none), outs)

/-- A step of the AMF: its new state, the message it sends and its other outputs; `none` if it
ignores the input. -/
def amfStepOk (r : Mobility.ARes) : Option (Mobility.AmfState × Option NgMsg × List Mobility.AmfOut) :=
  let outs := r.2.filterMap fun | .inr o => some o | .inl _ => none
  if outs.any fun | .ignored _ => true | _ => false then none
  else some (r.1, r.2.findSome? (fun | .inl m => some m | .inr _ => none), outs)

/-- The first octet of the first transfer IE of the PDU session list `id` of a message: the toy
tunnel identifier. -/
def tunnelOf (m : NgMsg) (id : Nat) : Option Nat :=
  match m.pduList id with
  | (_, t :: _) :: _ => some t.toNat
  | _ => none

/-- What the source node asks for in HANDOVER REQUIRED. -/
def hoStart : Mobility.HoStart :=
  { handoverType := 0, cause := .radioNetwork causeNgIntraSystemHandoverTriggered,
    targetId := .null, sessions := [(psId, [9])], container := [1] }

/-- The HANDOVER REQUEST of the AMF, with the S-NSSAI (SST 1) and uplink tunnel of the SMF. -/
def hoRequest (ul : Nat) : HoRequestContent :=
  { handoverType := 0, cause := .radioNetwork causeNgIntraSystemHandoverTriggered, ambr := .null,
    ueSecCap := .null, secContext := .null,
    sessions := [(psId, .seq [some (.octets [1]), none, none] [], [UInt8.ofNat ul])],
    allowedNssai := .null, container := [1], guami := .null }

/-- The admission of the session by the target node, with the downlink tunnel `dl`. -/
def admission (dl : Nat) : Mobility.AllocResult :=
  { ran := targetRanId, outcome := .done [(psId, .admitted [UInt8.ofNat dl])] [4] [] }

/-- The command of the AMF to the source once the target is prepared. -/
def hoCommand : Mobility.HoCmd :=
  { handoverType := 0, handoverList := some [(psId, [1])], container := [4] }

/-- The path switch request of the target node, with its downlink tunnel. -/
def pathSwitch (dl : Nat) : Mobility.PsStart :=
  { ran := targetRanId, srcAmf := ids.amf, uli := .null, ueSecCap := .null,
    switched := [(psId, [UInt8.ofNat dl])] }

/-- The answer of the core to a path switch, with the uplink tunnel. -/
def pathResult (ul : Nat) : Mobility.PsResult :=
  { amf := pathAmfId, secContext := .null, allowedNssai := .null,
    switched := [(psId, [UInt8.ofNat ul])], released := [] }

end FiveGLean.E2E.Ngap
