/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.Core
import FiveGLean.TS24501.IE.SmD
import FiveGLean.TS24501.IE.SmE
import FiveGLean.TS24501.IE.SmF

/-!
# TS 24.501 clauses 6.1.4.1, 6.1.4.2 and 6.1.5: 5GSM and EPS SM, parameter mappings

Pure functions for the mappings of the coordination between 5GSM and EPS session
management (tag `Eps`):

* N1 mode to S1 mode: PDU session type to PDN type, PDU address to PDN address, DNN to
  APN, state of the mapped EPS bearer contexts (clause 6.1.4.1);
* S1 mode to N1 mode: PDN type to PDU session type, PDN address to PDU address, APN to
  DNN, state of the PDU session, parameters of the new PDU session;
* the PDN CONNECTIVITY REQUEST built when a PDU session is transferred to EPS
  (clauses 6.1.4.1 and 6.1.4.2) and the PDU SESSION ESTABLISHMENT REQUEST built when a
  PDN connection is transferred to 5GS (clauses 6.1.4.2 and 6.1.5).

Contents of opaque information elements (S-NSSAI, DNN, APN) are `Bytes`.
-/

namespace FiveGLean.TS24501.SM.Eps

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS24501.IE.Sm

/-! ## PDN type and PDU session type -/

/-- The PDN type of a default EPS bearer context (TS 24.301). -/
inductive PdnType where
  | ipv4 | ipv6 | ipv4v6 | nonIp | ethernet
  deriving DecidableEq, Repr

/-- The information "locally available" for a PDN connection of PDN type "non-IP" that
records the PDU session type it was created from: "Ethernet" or "Unstructured". -/
inductive LocalPduInfo where
  | ethernet | unstructured
  deriving DecidableEq, Repr

/-- Mapping of the PDU session type to the PDN type of the default EPS bearer context.
`ethBoth` holds when the UE and the network both support the Ethernet PDN type in S1 mode.
The reserved PDU session type has no mapping. -/
@[req "REQ-24501-6.1.4.1-009" "REQ-24501-6.1.4.1-010" "REQ-24501-6.1.4.1-011"
  "REQ-24501-6.1.4.1-012" "REQ-24501-6.1.4.1-013" "REQ-24501-6.1.4.1-014"
  "REQ-24501-6.1.4.1-015" "REQ-24501-6.1.4.1-080" "REQ-24501-6.1.4.1-081"
  "REQ-24501-6.1.4.1-082" "REQ-24501-6.1.4.1-083" "REQ-24501-6.1.4.1-084"
  "REQ-24501-6.1.4.1-085" "REQ-24501-6.1.4.1-086" "REQ-24501-6.1.4.2-007"
  "REQ-24501-6.1.4.2-008" "REQ-24501-6.1.4.2-009" "REQ-24501-6.1.4.2-010"
  "REQ-24501-6.1.4.2-011" "REQ-24501-6.1.4.2-012" "REQ-24501-6.1.4.2-013"]
def pduToPdn (ethBoth : Bool) : PduSessionType → Option PdnType
  | .unstructured => some .nonIp
  | .ipv4 => some .ipv4
  | .ipv6 => some .ipv6
  | .ipv4v6 => some .ipv4v6
  | .ethernet => some (if ethBoth then .ethernet else .nonIp)
  | .reserved => none

/-- Mapping of the PDN type of the default EPS bearer context to the PDU session type: for
"non-IP" the locally available information if any, otherwise "Unstructured". -/
@[req "REQ-24501-6.1.4.1-110" "REQ-24501-6.1.4.1-111" "REQ-24501-6.1.4.2-033"
  "REQ-24501-6.1.4.2-034"]
def pdnToPdu (info : Option LocalPduInfo) : PdnType → PduSessionType
  | .nonIp =>
    match info with
    | some .ethernet => .ethernet
    | _ => .unstructured
  | .ipv4 => .ipv4
  | .ipv6 => .ipv6
  | .ipv4v6 => .ipv4v6
  | .ethernet => .ethernet

/-! ## PDN address and DNN / APN -/

/-- The PDN address of a default EPS bearer context: an IP address or zero. -/
inductive PdnAddress where
  | zero
  | ip (a : PduAddress)
  deriving DecidableEq, Repr

/-- PDU address to PDN address: the PDU address for the IP session types, zero for
"Ethernet" and "Unstructured". -/
@[req "REQ-24501-6.1.4.1-016" "REQ-24501-6.1.4.1-017" "REQ-24501-6.1.4.1-018"]
def pduAddrToPdn (t : PduSessionType) (a : PduAddress) : PdnAddress :=
  match t with
  | .ipv4 | .ipv6 | .ipv4v6 => .ip a
  | _ => .zero

/-- PDN address to PDU address, if the PDN type is "IPv4", "IPv6" or "IPv4v6". -/
@[req "REQ-24501-6.1.4.1-112"]
def pdnAddrToPdu (t : PdnType) (a : PdnAddress) : Option PduAddress :=
  match t, a with
  | .ipv4, .ip p | .ipv6, .ip p | .ipv4v6, .ip p => some p
  | _, _ => none

/-- DNN of the PDU session to APN of the default EPS bearer context, unless the PDU session
is an emergency PDU session (no APN). -/
@[req "REQ-24501-6.1.4.1-019" "REQ-24501-6.1.4.1-087" "REQ-24501-6.1.4.2-014"]
def dnnToApn (emergency : Bool) (dnn : Bytes) : Option Bytes :=
  if emergency then none else some dnn

/-- APN of the default EPS bearer context to DNN of the PDU session, unless the PDN
connection is an emergency PDN connection. -/
@[req "REQ-24501-6.1.4.1-113" "REQ-24501-6.1.4.2-035" "REQ-24501-6.1.5-010"]
def apnToDnn (emergency : Bool) (apn : Bytes) : Option Bytes :=
  if emergency then none else some apn

/-! ## States -/

/-- The state of an EPS bearer context. -/
inductive BearerState where
  | active | inactive
  deriving DecidableEq, Repr

/-- The kind of S1 mode of an inter-system change from N1 mode: wideband or narrowband. -/
inductive S1Mode where
  | wb | nb
  deriving DecidableEq, Repr

/-- The kind of N1 mode the UE leaves. -/
inductive N1Mode where
  | wb | nb
  deriving DecidableEq, Repr

/-- State of a mapped EPS bearer context after inter-system change from N1 mode, for a PDU
session in state PDU SESSION ACTIVE, MODIFICATION PENDING or INACTIVE PENDING:
WB-S1 mode: active; NB-S1 mode: the default bearer is active and, from WB-N1 mode, a
dedicated bearer is inactive. For a dedicated bearer in NB-S1 mode entered from NB-N1 mode
the text gives no rule (`none`, see AMB 24501-SM-Eps-1). The state of any other PDU session
makes the mapped context inactive. -/
@[req "REQ-24501-6.1.4.1-021" "REQ-24501-6.1.4.1-022" "REQ-24501-6.1.4.1-023"
  "REQ-24501-6.1.4.1-024"]
def mappedBearerState (from_ : N1Mode) (to : S1Mode) (s : UeState) (isDefault : Bool) :
    Option BearerState :=
  match s with
  | .pduSessionInactive | .pduSessionActivePending => some .inactive
  | _ =>
    match to with
    | .wb => some .active
    | .nb =>
      if isDefault then some .active
      else match from_ with
        | .wb => some .inactive
        | .nb => none

/-- State of the PDU session mapped from a default EPS bearer context at inter-system change
from S1 mode to N1 mode. -/
@[req "REQ-24501-6.1.4.1-114" "REQ-24501-6.1.4.1-115"]
def sessionStateOfBearer : BearerState → UeState
  | .active => .pduSessionActive
  | .inactive => .pduSessionInactive

/-! ## Facts of a PDU session and mappings of its parameters -/

/-- The facts of a PDU session that the mappings of clauses 6.1.4 and 6.1.5 depend on. -/
structure Session where
  psi : Nat
  ty : PduSessionType
  addr : Option PduAddress
  dnn : Bytes
  emergency : Bool
  snssai : Option Bytes
  ssc : SscMode
  ladn : Bool
  multiHomedIpv6 : Bool
  /-- established as MA PDU session, over 3GPP access and over non-3GPP access. -/
  ma : Bool
  on3gpp : Bool
  onNon3gpp : Bool
  deriving DecidableEq, Repr

/-- Request type of the PDN CONNECTIVITY REQUEST or of the PDU SESSION ESTABLISHMENT REQUEST
(only the values used by the clauses of the module). -/
inductive RequestType where
  | handover | handoverEmergency
  | existingPduSession | existingEmergencyPduSession | maPduRequest
  deriving DecidableEq, Repr

/-- The contents of the PDN CONNECTIVITY REQUEST created for a transfer to EPS. -/
structure PdnConnReq where
  requestType : RequestType
  pdnType : PdnType
  apn : Option Bytes
  pduSessionId : Nat
  /-- the ATSSS request parameter in the (extended) protocol configuration options. -/
  atsssRequest : Bool
  deriving DecidableEq, Repr

/-- Request type for a handover of a PDU session to EPS. -/
@[req "REQ-24501-6.1.4.1-078" "REQ-24501-6.1.4.1-079" "REQ-24501-6.1.4.2-005"
  "REQ-24501-6.1.4.2-006"]
def handoverRequestType (emergency : Bool) : RequestType :=
  if emergency then .handoverEmergency else .handover

/-- The PDN CONNECTIVITY REQUEST for transferring a PDU session to EPS (clause 6.1.4.1 for a
non-3GPP session, clause 6.1.4.2 at inter-system change in idle mode). `none` for the reserved
PDU session type. The ATSSS request parameter is set for an MA PDU session established over
3GPP access. -/
@[req "REQ-24501-6.1.4.1-088" "REQ-24501-6.1.4.2-004" "REQ-24501-6.1.4.2-015"
  "REQ-24501-6.1.4.2-016"]
def pdnConnReqOfSession (ethBoth : Bool) (s : Session) : Option PdnConnReq :=
  (pduToPdn ethBoth s.ty).map fun p =>
    { requestType := handoverRequestType s.emergency
      pdnType := p
      apn := dnnToApn s.emergency s.dnn
      pduSessionId := s.psi
      atsssRequest := s.ma && s.on3gpp }

/-- The facts of a PDN connection used to build the PDU SESSION ESTABLISHMENT REQUEST. -/
structure Pdn where
  pdnType : PdnType
  info : Option LocalPduInfo
  apn : Bytes
  emergency : Bool
  psi : Nat
  snssai : Option Bytes
  /-- the connection is a user-plane resource of an MA PDU session. -/
  maUserPlane : Bool
  deriving DecidableEq, Repr

/-- The contents of the PDU SESSION ESTABLISHMENT REQUEST for a transfer to 5GS. -/
structure PduEstReq where
  requestType : RequestType
  pduSessionType : PduSessionType
  dnn : Option Bytes
  psi : Nat
  snssai : Option Bytes
  ssc : SscMode
  deriving DecidableEq, Repr

/-- Request type for the transfer of a PDN connection to 5GS: "existing emergency PDU
session" for an emergency connection, "MA PDU request" for a user-plane resource of an MA PDU
session, "existing PDU session" otherwise. -/
@[req "REQ-24501-6.1.4.2-029" "REQ-24501-6.1.4.2-030" "REQ-24501-6.1.4.2-031"
  "REQ-24501-6.1.4.2-032"]
def transferRequestType (p : Pdn) : RequestType :=
  if p.emergency then .existingEmergencyPduSession
  else if p.maUserPlane then .maPduRequest
  else .existingPduSession

/-- The PDU SESSION ESTABLISHMENT REQUEST of clause 6.1.4.2 (transfer from S1 mode to N1
mode): mapped PDU session type, DNN, PDU session ID, the S-NSSAI of a non-emergency session
and SSC mode 1. -/
@[req "REQ-24501-6.1.4.2-033" "REQ-24501-6.1.4.2-035" "REQ-24501-6.1.4.2-036"
  "REQ-24501-6.1.4.2-037" "REQ-24501-6.1.4.2-038"]
def pduEstReqOfPdn (p : Pdn) : PduEstReq :=
  { requestType := transferRequestType p
    pduSessionType := pdnToPdu p.info p.pdnType
    dnn := apnToDnn p.emergency p.apn
    psi := p.psi
    snssai := if p.emergency then none else p.snssai
    ssc := .mode1 }

/-! ## Clause 6.1.5: PDN connection via ePDG to N1 mode -/

/-- Request type for the PDU SESSION ESTABLISHMENT REQUEST that transfers a PDN connection
via an ePDG. -/
@[req "REQ-24501-6.1.5-005" "REQ-24501-6.1.5-006"]
def epdgRequestType (emergency : Bool) : RequestType :=
  if emergency then .existingEmergencyPduSession else .existingPduSession

/-- PDU session type from the previously allocated home address information of a PDN
connection via an ePDG: IPv4 address only, IPv6 prefix only, or both. -/
@[req "REQ-24501-6.1.5-007" "REQ-24501-6.1.5-008" "REQ-24501-6.1.5-009"]
def homeAddrToPduType (hasV4 hasV6 : Bool) : Option PduSessionType :=
  match hasV4, hasV6 with
  | true, false => some .ipv4
  | false, true => some .ipv6
  | true, true => some .ipv4v6
  | false, false => none

/-- A PDN connection via an ePDG. -/
structure EpdgPdn where
  hasV4 : Bool
  hasV6 : Bool
  apn : Bytes
  emergency : Bool
  /-- the PDU session identity of the N1_MODE_CAPABILITY Notify payload. -/
  psi : Nat
  snssai : Option Bytes
  deriving DecidableEq, Repr

/-- The PDU SESSION ESTABLISHMENT REQUEST for a PDN connection via an ePDG. -/
@[req "REQ-24501-6.1.5-004" "REQ-24501-6.1.5-005" "REQ-24501-6.1.5-006" "REQ-24501-6.1.5-007"
  "REQ-24501-6.1.5-008" "REQ-24501-6.1.5-009" "REQ-24501-6.1.5-010" "REQ-24501-6.1.5-011"
  "REQ-24501-6.1.5-012" "REQ-24501-6.1.5-014"]
def pduEstReqOfEpdg (p : EpdgPdn) : Option PduEstReq :=
  (homeAddrToPduType p.hasV4 p.hasV6).map fun t =>
    { requestType := epdgRequestType p.emergency
      pduSessionType := t
      dnn := apnToDnn p.emergency p.apn
      psi := p.psi
      snssai := if p.emergency then none else p.snssai
      ssc := .mode1 }

/-- "The UE shall not request to perform handover of an existing PDN connection to N1 mode
over 3GPP access if the associated S-NSSAI is not included in the allowed NSSAI for 3GPP
access." A PDN connection without S-NSSAI (emergency) is not restricted. -/
@[req "REQ-24501-6.1.5-013"]
def mayRequestHandover (allowedNssai : List Bytes) (p : EpdgPdn) : Bool :=
  p.emergency || match p.snssai with
    | none => true
    | some s => allowedNssai.contains s

/-! ## Choices of the UE for the sessions it keeps outside the transfer -/

/-- What the UE may do with a PDU session associated with non-3GPP access in 5GS (clauses
6.1.4.1 and 6.1.4.2), or with a PDN connection via an ePDG at inter-system change to N1 mode
(clause 6.1.5): keep, release explicitly or attempt to transfer. -/
inductive OtherAccessChoice where
  | keep | release | transfer
  deriving DecidableEq, Repr

/-- The options the UE may choose among: "keep" only if supported. This is a choice of the UE,
not fixed by the model. -/
@[req "REQ-24501-6.1.4.1-075" "REQ-24501-6.1.4.1-076" "REQ-24501-6.1.4.1-077"
  "REQ-24501-6.1.4.2-022" "REQ-24501-6.1.4.2-023" "REQ-24501-6.1.4.2-024"
  "REQ-24501-6.1.4.2-025" "REQ-24501-6.1.5-001" "REQ-24501-6.1.5-002" "REQ-24501-6.1.5-003"]
def otherAccessOptions (keepSupported : Bool) : List OtherAccessChoice :=
  (if keepSupported then [.keep] else []) ++ [.release, .transfer]

/-- A choice of the UE is permitted when it is among the options. -/
def choiceAllowed (keepSupported : Bool) (c : OtherAccessChoice) : Bool :=
  (otherAccessOptions keepSupported).contains c

end FiveGLean.TS24501.SM.Eps
