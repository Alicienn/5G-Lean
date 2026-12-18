/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.State

/-!
# TS 24.501 clauses 5.3.21, 5.3.22 and 5.3.23

* 5.3.21 CIoT 5GS optimizations: what the UE and the network may indicate, the AMF's
  decision on the control plane only indication of a PDU session, the limits on user
  plane resources in NB-N1 mode, the single default QoS rule, and the indication to
  the lower layers when the RRC connection is requested.
* 5.3.22 MICO mode with active time and eDRX: the eDRX parameters should leave room for
  several paging occasions in the active time.
* 5.3.23 Wireline access: cause #77 and the UE-side bar that it creates.

Theorems: `Gen2CiotProofs.lean`, tests: `Gen2CiotTests.lean`.
-/

namespace FiveGLean.TS24501.MM.Gen2.Ciot

open FiveGLean.Core FiveGLean.TS24501.MM

/-! ## Clause 5.3.21: CIoT 5GS optimizations -/

/-- The UE's or the network's support for CIoT 5GS optimizations (clause 9.11.3.1). -/
structure Caps where
  controlPlane : Bool := false
  userPlane : Bool := false
  n3Data : Bool := false
  headerCompression : Bool := false
  deriving DecidableEq, Repr

/-- The preferred CIoT 5GS optimization (clause 9.11.3.9A). -/
inductive Pref where
  | controlPlane
  | userPlane
  deriving DecidableEq, Repr

/-- What the UE indicates: its support, its preference (separately from the support)
and its preference for CIoT EPS optimization. -/
@[req "REQ-24501-5.3.21-001" "REQ-24501-5.3.21-002" "REQ-24501-5.3.21-003"]
structure UeIndication where
  caps : Caps := {}
  pref : Option Pref := none
  prefEps : Option Pref := none
  deriving DecidableEq, Repr

/-- The UE's indication is consistent: user plane CIoT 5GS optimization comes with
N3 data transfer, and it is not preferred unless supported (NOTE 2). -/
@[req "REQ-24501-5.3.21-004"]
def UeIndication.valid (i : UeIndication) : Bool :=
  (!i.caps.userPlane || i.caps.n3Data) && (i.pref != some .userPlane || i.caps.userPlane)

/-- The network's support is consistent: user plane CIoT 5GS optimization comes
with N3 data transfer. -/
@[req "REQ-24501-5.3.21-007"]
def netValid (c : Caps) : Bool := !c.userPlane || c.n3Data

/-- The facts of a PDU session establishment request that decide the control plane
only indication. -/
structure PduReq where
  /-- The AMF decides on a NEF PDU session for unstructured data. -/
  nefUnstructured : Bool := false
  /-- The DNN or S-NSSAI of the N6 PDU session supports interworking with EPS. -/
  interworkEps : Bool := false
  /-- For each existing N6 PDU session of the UE supporting interworking with EPS:
  was it established with the control plane only indication. -/
  existingEps : List Bool := []
  deriving DecidableEq, Repr

/-- The AMF includes the control plane only indication for the requested PDU
session. `policy` is the decision based on local policies, the UE's preferred and the
supported CIoT network behaviour. -/
@[req "REQ-24501-5.3.21-005" "REQ-24501-5.3.21-006"]
def cpOnly (nbN1 : Bool) (ue net : Caps) (r : PduReq) (policy : Bool) : Bool :=
  if ue.controlPlane && net.controlPlane && ue.n3Data && net.n3Data then
    if r.nefUnstructured then true
    else if r.interworkEps then
      (if r.existingEps.any id then true else if r.existingEps.isEmpty then policy else false)
    else policy
  else if nbN1 && (!ue.n3Data || !net.n3Data) then true
  else false

/-- A CIoT 5GS optimization, as it appears in the broadcast system information. -/
inductive Opt where
  | controlPlane
  | userPlane
  | n3Data
  | headerCompression
  deriving DecidableEq, Repr

/-- The CIoT 5GS optimizations that the broadcast system information of the cell (per
PLMN) indicates as supported. -/
@[req "REQ-24501-5.3.21-008"]
structure Broadcast where
  supported : List Opt := []
  deriving DecidableEq, Repr

/-- The UE does not attempt to use an optimization indicated as not supported. -/
@[req "REQ-24501-5.3.21-009"]
def mayUse (b : Broadcast) (o : Opt) : Bool := decide (o ∈ b.supported)

/-- The maximum number of PDU sessions with active user plane resources in NB-N1
mode, from the Multiple user-plane resources support bit. -/
def maxUserPlane (multiple : Bool) : Nat := if multiple then 2 else 1

/-- The UE in NB-N1 mode shall not request user plane resources for more PDU
sessions than its maximum. -/
@[req "REQ-24501-5.3.21-010" "REQ-24501-5.3.21-011"]
def mayRequestResources (nbN1 : Bool) (max current requested : Nat) : Bool :=
  !nbN1 || decide (current + requested ≤ max)

/-- The UE in NB-N1 mode shall not initiate a new PDU session or transfer one from
non-3GPP access when it prefers user plane CIoT 5GS optimization, the network accepted
it and the UE already has the maximum number of PDU sessions with user plane resources. -/
@[req "REQ-24501-5.3.21-010" "REQ-24501-5.3.21-012" "REQ-24501-5.3.21-013"
  "REQ-24501-5.3.21-014"]
def mayInitiatePdu (nbN1 : Bool) (pref : Option Pref) (accepted : Bool) (max current : Nat) : Bool :=
  !(nbN1 && pref == some .userPlane && accepted && current == max)

/-- A PDU session in NB-N1 mode has exactly one QoS rule, the default one (each
element of the list says whether the rule is the default rule). -/
@[req "REQ-24501-5.3.21-015"]
def qosRulesValid (nbN1 : Bool) (rules : List Bool) : Bool := !nbN1 || rules == [true]

/-- The optimizations requested by the UE for the RRC connection. -/
structure RrcRequest where
  controlPlane : Bool := false
  userPlane : Bool := false
  n3Data : Bool := false
  deriving DecidableEq, Repr

/-- The indication of the requested CIoT 5GS optimizations that the UE passes to the
lower layers. In NB-N1 mode, a request for N3 data transfer without user plane CIoT
5GS optimization also indicates the user plane optimization. -/
@[req "REQ-24501-5.3.21-016" "REQ-24501-5.3.21-017" "REQ-24501-5.3.21-018"]
def rrcIndication (nbN1 : Bool) (r : RrcRequest) : List Opt :=
  if nbN1 then
    (if r.controlPlane then [Opt.controlPlane] else []) ++
      (if r.userPlane || r.n3Data then [Opt.userPlane] else []) ++
      (if r.n3Data then [Opt.n3Data] else [])
  else
    (if r.controlPlane then [Opt.controlPlane] else []) ++ (if r.userPlane then [Opt.userPlane] else [])

/-! ## Clause 5.3.22: MICO mode with active time and eDRX -/

/-- The extended DRX parameters leave room for multiple paging occasions before the
active timer expires: at least two paging occasions (paging cycle `cycle`, active time
`active`, both in the same unit). The network applies this when it accepts both. -/
@[req "REQ-24501-5.3.22-001"]
def edrxAllowsPaging (micoActiveAccepted edrxAccepted : Bool) (cycle active : Nat) : Bool :=
  !(micoActiveAccepted && edrxAccepted) || decide (2 * cycle ≤ active)

/-! ## Clause 5.3.23: wireline access -/

/-- The 5GMM cause "wireline access area not allowed". -/
def causeWireline : Nat := 77

/-- The AMF sends the reject or de-registration request over wireline access with
cause #77 when the forbidden area conditions of TS 23.316 hold; `wireline` says that the
message is sent over a wireline access network (the three message types are all covered). -/
@[req "REQ-24501-5.3.23-001"]
def amfCause (wireline forbiddenArea : Bool) : Option Nat :=
  if wireline && forbiddenArea then some causeWireline else none

/-- The device that receives the message. -/
inductive Dev where
  | rg5g
  | wagfFnCrg
  | wagfN5gc
  deriving DecidableEq, Repr

/-- Events that end the bar. -/
inductive Ev where
  | switchedOff
  | uiccRemoved
  | anotherWirelineAccess
  | fnCrgSwitchedOff
  deriving DecidableEq, Repr

/-- Whether the event ends the bar of the device. -/
@[req "REQ-24501-5.3.23-002" "REQ-24501-5.3.23-003" "REQ-24501-5.3.23-004"]
def lifts : Dev → Ev → Bool
  | .rg5g, .switchedOff => true
  | .rg5g, .uiccRemoved => true
  | .rg5g, .anotherWirelineAccess => true
  | .wagfFnCrg, .fnCrgSwitchedOff => true
  | .wagfN5gc, .fnCrgSwitchedOff => true
  | _, _ => false

/-- Whether the device is barred from accessing the 5GCN over the wireline access. -/
structure Bar where
  barred : Bool := false
  deriving DecidableEq, Repr

/-- Receipt of cause #77 over wireline access. -/
@[req "REQ-24501-5.3.23-002" "REQ-24501-5.3.23-003" "REQ-24501-5.3.23-004"]
def onReject77 (_ : Bar) : Bar := ⟨true⟩

/-- An event happens. -/
def Bar.step (b : Bar) (d : Dev) (e : Ev) : Bar := if lifts d e then ⟨false⟩ else b

/-- The device may access the 5GCN over the wireline access network. -/
def Bar.mayAccess (b : Bar) : Bool := !b.barred

end FiveGLean.TS24501.MM.Gen2.Ciot
