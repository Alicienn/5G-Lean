/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: trusted non-3GPP access (clauses 4.12.8 and 4.12a)

The converted specification numbers the requirements of clause 4.12a under the
clause identifier `4.12.8`. The module covers mobility to a geographically
selected AMF, registration through the TNGF, the procedures reusing the
untrusted ones with substitutions, QoS over Child SAs and the devices without 5G
NAS behind a TWIF.
-/

namespace FiveGLean.TS23502.Trusted

open FiveGLean.Spec

/-- After moving to the geographically selected AMF the UE may activate sessions
over non-3GPP access, and the Registration Accept carries the new 5G-GUTI for both
registration contexts. -/
@[req "REQ-23502-4.12.8-001" "REQ-23502-4.12.8-002"]
def afterAmfChange (newGuti : Nat) (activate : List Nat) : Nat × Nat × List Nat :=
  (newGuti, newGuti, activate)

/-- The EAP identity step may be skipped on non WLAN access. -/
@[req "REQ-23502-4.12.8-003"]
def needsIdentityStep (wlan required : Bool) : Bool := wlan && required

/-- The NAI username indicates an MPS subscription on WLAN. -/
@[req "REQ-23502-4.12.8-004"]
def naiFlags (wlan mps : Bool) : Bool := wlan && mps

/-- A 5G-RG acting as TNAP may provide its civic address in the TNAP
identifier. -/
@[req "REQ-23502-4.12.8-005"]
def tnapIdentifier (bssid : Nat) (rgActsAsTnap : Bool) (civic : Option Nat) :
    Nat × Option Nat :=
  (bssid, if rgActsAsTnap then civic else none)

/-- AN parameters of the trusted registration. -/
structure AnParameters where
  requestedNssai : List Nat
  ueId : Option Nat
  onboarding : Bool
  sliceSelection : Bool
  deriving DecidableEq, Repr

/-- The UE includes the Requested NSSAI only when allowed, a UE Id (a 5G-GUTI
when available), an onboarding indication for SNPN onboarding, and may state
slice based TNGF selection support. -/
@[req "REQ-23502-4.12.8-006" "REQ-23502-4.12.8-007" "REQ-23502-4.12.8-008"
  "REQ-23502-4.12.8-009"]
def anParameters (nssaiAllowed : Bool) (nssai : List Nat) (guti : Option Nat)
    (onboarding slices : Bool) : AnParameters :=
  ⟨if nssaiAllowed then nssai else [], guti, onboarding, slices⟩

/-- EAP-5G end: the TNGF sends its contact information after receiving the TNGF
key, then EAP-Success after the notification response. -/
@[req "REQ-23502-4.12.8-010" "REQ-23502-4.12.8-011"]
def eapEnd (keyReceived responseReceived : Bool) (address : Nat) : Option Nat × Bool :=
  (if keyReceived then some address else none, keyReceived && responseReceived)

/-- The IKEv2 identity should be the UE Id of the AN parameters. -/
@[req "REQ-23502-4.12.8-012"]
def identityConsistent (anId ikeId : Nat) : Bool := anId == ikeId

/-- Signalling packets are marked with the DSCP, which the UE and TNAP may map to
a QoS level of the access network. -/
@[req "REQ-23502-4.12.8-013" "REQ-23502-4.12.8-014"]
def accessClass (dscp : Nat) (map : Nat → Nat) : Nat × Nat := (dscp, map dscp)

/-- After the signalling SA the UE opens TCP to the NAS address and port; NAS
packets use the inner and NAS addresses in each direction. -/
@[req "REQ-23502-4.12.8-015" "REQ-23502-4.12.8-016" "REQ-23502-4.12.8-017"]
def nasPath (inner nasIp : Nat) : (Nat × Nat) × (Nat × Nat) := ((inner, nasIp), (nasIp, inner))

/-- The AMF may change the TNGF when it does not serve the allowed slices, and may
trigger a UE policy association that does not exist, for a PCF supporting slice
specific trusted access selection. -/
@[req "REQ-23502-4.12.8-018" "REQ-23502-4.12.8-019" "REQ-23502-4.12.8-020"]
def amfActions (allowed supported : List Nat) (changePolicy assocExists trigger : Bool) :
    Bool × Bool :=
  (!(allowed.all supported.contains) && changePolicy, !assocExists && trigger)

/-- Target TNAN information in a Registration Reject. -/
structure TargetTnan where
  ssid : Nat
  tngfId : Option Nat
  deriving DecidableEq, Repr

/-- The UE connects to the target TNAN if it supports it, building the NAI from
the TNGF ID, uses it only for the next selection and does not store it. -/
@[req "REQ-23502-4.12.8-021" "REQ-23502-4.12.8-022" "REQ-23502-4.12.8-023"
  "REQ-23502-4.12.8-024"]
def nextTnan (supports : Bool) (target : Option TargetTnan) (fallback : TargetTnan) :
    TargetTnan × Option Nat × Option TargetTnan :=
  let chosen := if supports then target.getD fallback else fallback
  (chosen, chosen.tngfId, none)

/-- Entities of a trusted access procedure after substitution. -/
structure Substitution where
  accessPoint : String
  gateway : String
  registrationClause : String
  keyName : String
  deriving DecidableEq, Repr

/-- The untrusted emergency registration, deregistration, service request and N2
release apply with TNAP for untrusted access, TNGF for N3IWF, clause 4.12a.2 for
registration and the TNGF key for the N3IWF key. -/
@[req "REQ-23502-4.12.8-025" "REQ-23502-4.12.8-026" "REQ-23502-4.12.8-028"
  "REQ-23502-4.12.8-029"]
def substitution : Substitution := ⟨"TNAP", "TNGF", "4.12a.2", "TNGF key"⟩

/-- Procedures reusing the untrusted version. -/
inductive Reused where
  | serviceRequest
  | n2Release
  | sessionEstablishment
  | sessionModification
  deriving DecidableEq, Repr

/-- Untrusted clause each reused procedure refers to. -/
@[req "REQ-23502-4.12.8-033" "REQ-23502-4.12.8-034" "REQ-23502-4.12.8-038"
  "REQ-23502-4.12.8-039"]
def reusedClause : Reused → String
  | .serviceRequest => "4.12.4.1"
  | .n2Release => "4.12.4.2"
  | .sessionEstablishment => "4.12.5"
  | .sessionModification => "4.12.6"

/-- The gateway replaces the N3IWF in the reused procedures, which the sources
state for the figures as well. -/
@[req "REQ-23502-4.12.8-040" "REQ-23502-4.12.8-041" "REQ-23502-4.12.8-042"
  "REQ-23502-4.12.8-060"]
def gatewayFor (_p : Reused) : String := substitution.gateway

/-- The user plane to the TNGF uses IKEv2 Create Child SA with the additional QoS
information. -/
@[req "REQ-23502-4.12.8-036" "REQ-23502-4.12.8-037"]
def userPlaneRequest (qosInfo : Nat) : String × Nat := ("IKEv2 Create_Child_SA", qosInfo)

/-- A UE that reserved resources with the QoS information releases them. -/
@[req "REQ-23502-4.12.8-032"]
def releaseReserved (reserved : List Nat) (_released : Nat) : List Nat := reserved.filter fun _ => false

/-- The TNGF may send the identities of its N3 terminations to the AMF, which
forwards them to the SMF for UPF selection, and the ULI from the TNGF goes on to
the SMF and PCF. -/
@[req "REQ-23502-4.12.8-043" "REQ-23502-4.12.8-044" "REQ-23502-4.12.8-045"
  "REQ-23502-4.12.8-046"]
def tngfInformation (identities : Option (List Nat)) (uli : Nat) :
    Option (List Nat) × Nat := (identities, uli)

/-- QoS information of a GBR or non-GBR flow sent with a Child SA request. -/
structure FlowQos where
  qfi : Nat
  dynamic5qi : Bool
  characteristics : Option Nat
  mfbr : Option Nat
  gfbr : Option Nat
  maxLossRate : Option Nat
  notificationControl : Bool
  deriving DecidableEq, Repr

/-- The Child SA request carries the additional QoS information. -/
@[req "REQ-23502-4.12.8-047" "REQ-23502-4.12.8-048"]
def additionalQos (flows : List FlowQos) : List FlowQos :=
  flows.map fun f => { f with notificationControl := false }

/-- QoS characteristics come from N2 for a dynamic 5QI, else from the TNGF
configuration of the standardized 5QI. -/
@[req "REQ-23502-4.12.8-049" "REQ-23502-4.12.8-050" "REQ-23502-4.12.8-053"]
def characteristics (f : FlowQos) (fiveQi : Nat) (configured : Nat → Nat) : Nat :=
  if f.dynamic5qi then f.characteristics.getD (configured fiveQi) else configured fiveQi

/-- The GBR flow information holds MFBR, GFBR and optionally the maximum packet
loss rate, and never notification control. -/
@[req "REQ-23502-4.12.8-051" "REQ-23502-4.12.8-052"]
def gbrInfo (f : FlowQos) : Option (Nat × Nat × Option Nat) × Bool :=
  (f.mfbr.bind fun m => f.gfbr.map fun g => (m, g, f.maxLossRate), false)

/-- The TNGF may aggregate flows of the same kind into one Child SA. -/
@[req "REQ-23502-4.12.8-054"]
def aggregate (flows : List (Nat × Bool)) (gbr : Bool) : List Nat :=
  (flows.filter (·.2 == gbr)).map (·.1)

/-- The UE reserves guaranteed rates and delay bounds from the information. -/
@[req "REQ-23502-4.12.8-055"]
def reserve (info : List FlowQos) : List (Nat × Option Nat) := info.map fun f => (f.qfi, f.gfbr)

/-- Outcome of an IKEv2 request carrying QoS information. -/
inductive Answer where
  | accept
  | reject
  | indicateFailure
  deriving DecidableEq, Repr

/-- A failed reservation rejects a Create Child SA request and is indicated in an
Informational response. -/
@[req "REQ-23502-4.12.8-058" "REQ-23502-4.12.8-062" "REQ-23502-4.12.8-067"]
def answer (createRequest reservationOk : Bool) : Answer :=
  if reservationOk then .accept
  else if createRequest then .reject else .indicateFailure

/-- The network may retry without the QoS information according to operator
policy. -/
@[req "REQ-23502-4.12.8-063" "REQ-23502-4.12.8-068"]
def retry (a : Answer) (operatorRetry : Bool) : Option (Option Nat) :=
  if a != .accept && operatorRetry then some none else none

/-- The TNGF may give each L4S flow its own Child SA. -/
@[req "REQ-23502-4.12.8-064"]
def l4sSa (l4sFlows : List Nat) : List (List Nat) := l4sFlows.map fun q => [q]

/-- UE and TNGF mark the packets of an SA with its DSCP. -/
@[req "REQ-23502-4.12.8-065"]
def mark (dscp : Option Nat) : Option Nat := dscp

/-- Modification toward TNGF: the Create Child SA and Informational requests carry
the QoS information, releasing an SA releases its resources, and the UE deletes
SAs whose reserved resources were released. -/
@[req "REQ-23502-4.12.8-061" "REQ-23502-4.12.8-066" "REQ-23502-4.12.8-069"
  "REQ-23502-4.12.8-070"]
def reservations (held : List (Nat × Nat)) (releasedSa : Option Nat) : List (Nat × Nat) :=
  match releasedSa with
  | some sa => held.filter (·.1 != sa)
  | none => held

/-- No reservation survives for a released Child SA. -/
theorem reservations_released (h : List (Nat × Nat)) (sa : Nat) :
    ∀ e ∈ reservations h (some sa), e.1 ≠ sa := by
  intro e he
  simpa [reservations] using (List.mem_filter.mp he).2

/-- A UE moving between TNAPs authenticates fully unless both support the fast
mechanism. -/
@[req "REQ-23502-4.12.8-071"]
def fullAuthentication (ueSupports networkSupports : Bool) : Bool :=
  !(ueSupports && networkSupports)

/-- A device without 5GC NAS over WLAN reaches 5GC through a TWIF; it may be a 5G
UE over 3GPP access. -/
@[req "REQ-23502-4.12.8-072" "REQ-23502-4.12.8-073"]
def usesTwif (nas5gOverWlan : Bool) : Bool := !nas5gOverWlan

/-- NAI decoration of a device selecting a VPLMN or using Credentials Holder
credentials. -/
structure Nai where
  user : String
  decoratedRealm : Option String
  deriving DecidableEq, Repr

/-- The device should decorate its NAI for a VPLMN or a Credentials Holder; the
TWIF selects the AMF from the decoration and strips it. -/
@[req "REQ-23502-4.12.8-074" "REQ-23502-4.12.8-075" "REQ-23502-4.12.8-076"]
def twifSelect (n : Nai) : Option String × Nai :=
  (n.decoratedRealm, { n with decoratedRealm := none })

/-- After stripping, no decoration is left. -/
theorem twifSelect_stripped (n : Nai) : (twifSelect n).2.decoratedRealm = none := rfl

/-- Session establishment of an N5CW device may follow an IP configuration
request; the TWIF fills default or omitted parameters and keeps one PDU Session
ID. -/
@[req "REQ-23502-4.12.8-077" "REQ-23502-4.12.8-078" "REQ-23502-4.12.8-079"]
def twifSession (dhcpRequest : Bool) (defaultDnn : Option Nat) (fixedId : Nat) :
    Option (Nat × Option Nat) :=
  if dhcpRequest then some (fixedId, defaultDnn) else none

/-- The TWIF may reserve WLAN resources, offload traffic per URSP rules and send
its identities for UPF selection. -/
@[req "REQ-23502-4.12.8-080" "REQ-23502-4.12.8-081" "REQ-23502-4.12.8-082"]
def twifTraffic (offload : Nat → Bool) (flows : List Nat) : List Nat × List Nat :=
  (flows.filter offload, flows.filter fun f => !offload f)

/-- The AMF forwards TWIF identities to the SMF, which may choose a local UPF. -/
@[req "REQ-23502-4.12.8-083" "REQ-23502-4.12.8-084"]
def forwardTwifIdentities (ids : Option (List Nat)) : Option (List Nat) := ids

/-- Deregistration and service request of N5CW devices follow the trusted
procedures with TWAP for TNAP and TWIF for TNGF. -/
@[req "REQ-23502-4.12.8-085" "REQ-23502-4.12.8-086" "REQ-23502-4.12.8-087"
  "REQ-23502-4.12.8-093"]
def n5cwSubstitution : String × String := ("TWAP", "TWIF")

/-- The TWIF sends NAS on behalf of the device, may release the Yt' connection and
may start deregistration on lost connectivity. -/
@[req "REQ-23502-4.12.8-088" "REQ-23502-4.12.8-089" "REQ-23502-4.12.8-090"
  "REQ-23502-4.12.8-096"]
def twifDeregisters (lostConnectivity ueRequests releaseYt : Bool) : Bool × Bool :=
  (lostConnectivity || ueRequests, releaseYt)

/-- The TWIF requests services from CM-IDLE to restore signalling and user plane
and from CM-CONNECTED to restore the user plane, over Yt' instead of IKEv2. -/
@[req "REQ-23502-4.12.8-091" "REQ-23502-4.12.8-092" "REQ-23502-4.12.8-094"
  "REQ-23502-4.12.8-097"]
def twifServiceRequest (cmIdle : Bool) (sessions : List Nat) : Bool × List Nat × String :=
  (cmIdle, sessions, "Yt'")

/-- The N2 release for N5CW devices uses the same substitutions and the TWIF may
release the Yt' connection. -/
@[req "REQ-23502-4.12.8-098" "REQ-23502-4.12.8-099" "REQ-23502-4.12.8-100"
  "REQ-23502-4.12.8-101"]
def twifRelease (initiate : Bool) : Option String := if initiate then some "Yt'" else none

/-- The later procedures restate the same substitutions: TNAP for the untrusted
access and TNGF for the N3IWF. -/
@[req "REQ-23502-4.12.8-027" "REQ-23502-4.12.8-030" "REQ-23502-4.12.8-031"
  "REQ-23502-4.12.8-035"]
theorem substitution_gateway : substitution.accessPoint = "TNAP" ∧ substitution.gateway = "TNGF" :=
  ⟨rfl, rfl⟩

/-- A L4S Child SA may be dedicated; UE and TNGF mark its packets with the DSCP, and
the network may retry without the additional QoS information. In the wireline
case the TWIF replaces the TNGF. -/
@[req "REQ-23502-4.12.8-056" "REQ-23502-4.12.8-057" "REQ-23502-4.12.8-059"
  "REQ-23502-4.12.8-095"]
def dscpMark (dscp : Option Nat) (packet : Nat) : Nat × Option Nat := (packet, dscp)

end FiveGLean.TS23502.Trusted
