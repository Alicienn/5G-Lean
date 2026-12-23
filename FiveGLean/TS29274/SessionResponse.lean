/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Transport

/-!
# Filling the Create Session Response (clause 7.2.2)

The table of the message is in `Msg/GenSession.lean`. The declarations here are
the conditions under which the PGW and SGW put an element in the response, what
they put in it, and what the SGW forwards. What a node knows is an input.
-/

namespace FiveGLean.TS29274.SessionResponse

open FiveGLean.Spec FiveGLean.TS29274 FiveGLean.TS29274.Transport

/-! ## Forwarding between PGWs -/

/-- Addressing of a message. -/
structure Addressing where
  destinationIp : Nat
  destinationPort : Nat
  sourceIp : Nat
  sourcePort : Nat
  deriving DecidableEq, Repr

/-- A PGW that receives the response of the PGW it redirected to sends it to the
source of the request it had received, from its own address. -/
@[req "REQ-29274-7.2.2-003" "REQ-29274-7.2.2-004"]
def forwardResponse (request : Addressing) (own ownPort : Nat) : Addressing :=
  { destinationIp := request.sourceIp, destinationPort := request.sourcePort,
    sourceIp := own, sourcePort := ownPort }

theorem forwardResponse_returns (r : Addressing) (a p : Nat) :
    (forwardResponse r a p).destinationIp = r.sourceIp := rfl

/-! ## Reporting actions -/

/-- Location, CSG and H(e)NB reporting are started or stopped by an element with
the matching Action on S5/S8 and S4/S11. -/
@[req "REQ-29274-7.2.2-007" "REQ-29274-7.2.2-008"
  "REQ-29274-7.2.2-009" "REQ-29274-7.2.15-032"]
def reportingElement (startOrStop : Bool) (i : Interface) : Bool :=
  startOrStop && (i == .s5 || i == .s8 || i == .s4 || i == .s11)

/-! ## The PDN address -/

/-- PDN types of the PAA field. -/
inductive PdnKind where
  | ipv4 | ipv6 | ipv4v6 | nonIp | ethernet
  deriving DecidableEq, Repr

/-- The address field is present only for IP types. -/
@[req "REQ-29274-7.2.2-022"]
def addressPresent : PdnKind → Bool
  | .nonIp | .ethernet => false
  | _ => true

/-- During a restoration the response repeats the UE address assigned before. -/
@[req "REQ-29274-7.2.2-024"]
def restoredAddress (restoration : Bool) (previous : Nat) : Option Nat :=
  if restoration then some previous else none

/-! ## Elements of the attach and mobility cases -/

/-- The APN-AMBR is sent for the attach cases, to S4/S11 during Gn/Gp updates,
and wherever the PCRF changed it. -/
@[req "REQ-29274-7.2.2-027"]
def sendAmbr (attach gnGpUpdate pcrfModified : Bool) : Bool := attach || gnGpUpdate || pcrfModified

/-- Protocol configuration options: without ePCO support the PGW returns PCO,
also on S2a, and the SGW forwards it. -/
@[req "REQ-29274-7.2.2-029"]
def pcoElement (epcoSupported returns : Bool) : Option Bool :=
  if returns then some (!epcoSupported) else none

/-- The PGW sends ePCO when it returns options, supports ePCO and the request
had the EPCOSI flag set. -/
@[req "REQ-29274-7.2.2-083"]
def epcoElement (returns supported epcosi : Bool) : Bool := returns && supported && epcosi

/-! ## Bearer contexts -/

/-- A list of bearers is a list of elements of one type and instance. S2a/S2b
takes one bearer context, except on S2b in an ePDG triggered restoration, which
takes one or more. -/
@[req "REQ-29274-7.2.2-032" "REQ-29274-7.2.2-033"
  "REQ-29274-7.2.1-170"]
def bearerCountOk (i : Interface) (restoration : Bool) (created : Nat) : Bool :=
  if i == .s2a || i == .s2b then created == 1 || (i == .s2b && restoration && 1 ≤ created)
  else 1 ≤ created

/-- One bearer for the attach like procedures, one or more for handovers and
updates with an SGW change or an MME triggered restoration. -/
@[req "REQ-29274-7.2.2-034" "REQ-29274-7.2.2-035"
  "REQ-29274-7.2.1-172"]
def createdBearers (sgwChange restoration : Bool) (bearers : List Nat) : Bool :=
  if sgwChange || restoration then !bearers.isEmpty else bearers.length == 1

/-- Every bearer context reports success or the reason of failure. -/
@[req "REQ-29274-7.2.2-106" "REQ-29274-7.2.4-045"
  "REQ-29274-7.2.8-047" "REQ-29274-7.2.8-065"]
def bearerCause (accepted : Bool) (reason : Nat) : Nat := if accepted then 16 else reason

/-! ## Peer contact, gateway addresses and restoration -/

/-- Recovery on first contact; the Charging Gateway on S5 when configured, by
name or address but not both. -/
@[req "REQ-29274-7.2.2-104"]
def chargingGatewayOk (name address : Option Nat) : Bool := !(name.isSome && address.isSome)

/-- FQ-CSIDs: the PGW's is sent on S5/S8 and S2a/S2b and forwarded by the SGW,
the SGW adds its own on S11. -/
@[req "REQ-29274-7.2.2-040" "REQ-29274-7.2.2-041"
  "REQ-29274-7.2.3-011" "REQ-29274-7.2.3-012"]
def csids (pgw sgw : Option Nat) (i : Interface) : List Nat :=
  if i == .s11 then pgw.toList ++ sgw.toList else pgw.toList

/-- While a back off time for a congested APN runs, the MME sends no new request
for it, except for Service Users and emergency services. -/
@[req "REQ-29274-7.2.2-043"]
def backOffBlocks (exempt : Bool) (now start duration : Nat) : Bool :=
  !exempt && decide (now < start + duration)

/-! ## Indication flags -/

/-- The indication flags of the response; the element is sent when one of them
is set. -/
structure Flags where
  pauseSupport : Bool := false
  pauseEnable : Bool := false
  ociPgw : Bool := false
  ociSgw : Bool := false
  delayTolerant : Bool := false
  sgsnInitiatedPdp : Bool := false
  notifyStartPause : Bool := false
  deriving DecidableEq, Repr

/-- The element is included exactly when some flag is set. -/
@[req "REQ-29274-7.2.2-052"]
def Flags.present (f : Flags) : Bool :=
  f.pauseSupport || f.pauseEnable || f.ociPgw || f.ociSgw || f.delayTolerant ||
    f.sgsnInitiatedPdp || f.notifyStartPause

theorem Flags.present_none : ({} : Flags).present = false := rfl

/-- Pause of charging flags: support, then enablement, and the user plane
notification only if enabled. -/
@[req "REQ-29274-7.2.2-063"]
def pauseFlags (supports enables notifyByUserPlane : Bool) : Flags :=
  { pauseSupport := supports, pauseEnable := enables,
    notifyStartPause := enables && notifyByUserPlane }

theorem pauseFlags_notify_needs_enable (s e n : Bool)
    (h : (pauseFlags s e n).notifyStartPause = true) : (pauseFlags s e n).pauseEnable = true := by
  simp [pauseFlags] at *
  exact h.1

/-- The PGW's overload information is tied to the node identity when it is
included and either meant for the node or sent with a rejection. -/
@[req "REQ-29274-7.2.2-055" "REQ-29274-7.2.2-056"
  "REQ-29274-7.2.10.1-023" "REQ-29274-7.2.3-020"]
def pgwOciFlag (ociIncluded associateWithNode rejected : Bool) : Bool :=
  ociIncluded && (associateWithNode || rejected)

/-- The same for the SGW's own information. -/
@[req "REQ-29274-7.2.2-058" "REQ-29274-7.2.2-059"
  "REQ-29274-7.2.10.1-025" "REQ-29274-7.2.3-022"]
def sgwOciFlag (ociIncluded associateWithNode rejected : Bool) : Bool :=
  ociIncluded && (associateWithNode || rejected)

/-! ## Load and overload information -/

/-- Node level load information of the PGW, forwarded by the SGW; up to ten APN
level instances. -/
@[req "REQ-29274-7.2.2-070" "REQ-29274-7.2.10.1-029"
  "REQ-29274-7.2.3-027" "REQ-29274-7.2.8-034"]
def apnLoadInstances (apns : List Nat) : List Nat := apns.take 10

theorem apnLoadInstances_le (a : List Nat) : (apnLoadInstances a).length ≤ 10 := by
  simp [apnLoadInstances, Nat.min_le_left]

/-- The SGW forwards the APN level information if it supports it, and adds one
node level instance of its own if load control is active. -/
@[req "REQ-29274-7.2.2-071" "REQ-29274-7.2.2-072"
  "REQ-29274-7.2.2-073" "REQ-29274-7.2.10.1-030"]
def sgwLoad (supported active : Bool) (own : Nat) (received : List Nat) : List Nat :=
  (if supported then received else []) ++ (if supported && active then [own] else [])

/-- Overload information: from the PGW when in overload, forwarded by the SGW,
which adds one instance of its own. -/
@[req "REQ-29274-7.2.2-074" "REQ-29274-7.2.2-077"
  "REQ-29274-7.2.10.1-033" "REQ-29274-7.2.10.1-036"]
def overloadInfo (supported active overloaded : Bool) (own : Nat) : List Nat :=
  if supported && active && overloaded then [own] else []

/-- The SGW gives one instance for its own overload. -/
@[req "REQ-29274-7.2.2-078" "REQ-29274-7.2.10.1-037"
  "REQ-29274-7.2.3-035" "REQ-29274-7.2.8-042"]
theorem overloadInfo_single (a b c : Bool) (n : Nat) : (overloadInfo a b c n).length ≤ 1 := by
  unfold overloadInfo
  split <;> simp

/-! ## Containers, restoration and slice redirection -/

/-- The PGW's redirection elements: the new PGW FQDN or IP address, sent when it
rejects for a network slice subscription mismatch, forwarded by the SGW. -/
@[req "REQ-29274-7.2.2-092" "REQ-29274-7.2.2-094"]
def redirectPgw (mismatch : Bool) (fqdn : Option String) : Option String :=
  if mismatch then fqdn else none

/-- The IP address form. -/
@[req "REQ-29274-7.2.2-096" "REQ-29274-7.2.2-098"]
def redirectPgwIp (mismatch : Bool) (ip : Option Nat) : Option Nat :=
  if mismatch then ip else none

/-- Restoration after a PGW-C/SMF change: the new PGW reports itself, the SGW
forwards to the MME transparently. -/
@[req "REQ-29274-7.2.2-085" "REQ-29274-7.2.2-086"]
def restorationElement (csrmfi accepted restoration : Bool) : Bool :=
  (csrmfi && accepted) || restoration

/-- The restoration support indication and its transparent forwarding. -/
@[req "REQ-29274-7.2.2-091"]
def forwardRestorationSupport (supports : Bool) (received : Option Nat) : Option Nat :=
  if supports then received else none

/-! ## Non-IP and user plane elements -/

/-- With SGi point to point tunnelling over UDP/IP the response carries the
address, and optionally the port, of the tunnel. -/
@[req "REQ-29274-7.2.2-088" "REQ-29274-7.2.2-089"]
def sgiTunnel (nonIp udpTunnel : Bool) (address : Nat) (port : Option Nat) :
    Option (Nat × Option Nat) :=
  if nonIp && udpTunnel then some (address, port) else none

/-- The S1-U or S11-U tunnel of the SGW follows the S11-U Tunnel flag of the
request. -/
@[req "REQ-29274-7.2.2-107" "REQ-29274-7.2.2-108"
  "REQ-29274-7.2.2-121" "REQ-29274-7.2.1-291"]
def userPlaneInterface (s11uFlag s4u : Bool) : String :=
  if s4u then "S4" else if s11uFlag then "S11-U" else "S1-U"

/-- User plane elements on S2b and S2a, and QoS elements on modification. -/
@[req "REQ-29274-7.2.2-115"]
def modifiedQos (modified attach : Bool) : Bool := modified || attach

/-- Charging identifier on S4 for CAMEL, on S5/S8 after restoration, and on
S2a/S2b in the attach cases. -/
@[req "REQ-29274-7.2.2-118"]
def chargingIdentifier (gtpS5 camel restoration : Bool) : Bool := (gtpS5 && camel) || restoration

/-- Without the Control Plane Only indication the SGW gives both the S11-U and
the S1-U F-TEID, and the MMEs of the PLMN accept both. -/
@[req "REQ-29274-7.2.2-124"]
def sgwUserPlaneTeids (controlPlaneOnly : Bool) : List String :=
  if controlPlaneOnly then ["S11-U"] else ["S11-U", "S1-U"]

theorem sgwUserPlaneTeids_s11u (c : Bool) : "S11-U" ∈ sgwUserPlaneTeids c := by
  cases c <;> simp [sgwUserPlaneTeids]

end FiveGLean.TS29274.SessionResponse
