/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.SgwRestoration

/-!
# TS 29.212 annex D: non-3GPP accesses (eHRPD, trusted and untrusted WLAN)
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- The HSGW of an eHRPD access with a Gxa interface supports all the Gxa procedures. -/
@[req "REQ-29212-D.2.1-001"]
def hsgwSupportsGxa : Bool := true

/-- The BBERF does not open a Gateway Control session when the access signalling says so. -/
@[req "REQ-29212-D.2.2.1-001"]
def establishesGatewaySession (refusedByAccessSignalling : Bool) : Bool :=
  !refusedByAccessSignalling

/-- AVPs of the eHRPD Gateway Control session establishment. -/
@[req "REQ-29212-D.2.2.1-002" "REQ-29212-D.2.2.1-003"]
def ehrpdEstablishmentAvps (supportKnown : Bool) : List String :=
  ["RAT-Type"] ++ if supportKnown then ["Network-Request-Support"] else []

/-- A new BBERF on eHRPD for a user and PDN that already has a Gateway Control session: the
IPv6 prefix tells the old BBERF. -/
@[req "REQ-29212-D.2.2.1-004"]
def ehrpdHandover (requestType ipCan rat : String) (existingSession acquiredPrefix : Bool) :
    Bool :=
  requestType == "INITIAL_REQUEST" && ipCan == "Non-3GPP-EPS" && rat == "EHRPD" &&
  existingSession && acquiredPrefix

/-- The requested QoS is mapped by clause D.2.4 (the mapping is an input). -/
@[req "REQ-29212-D.2.2.1-005" "REQ-29212-D.2.2.3.2-001"]
def accessQosMapping {α β : Type} (table : α → β) (q : α) : β := table q

/-- The PCRF may downgrade bitrates and QCI by operator policy. -/
@[req "REQ-29212-D.2.2.2.1-001"]
def downgraded (requested allowed : GprsBitrates) : GprsBitrates :=
  ⟨allowed.qci, min requested.gbr allowed.gbr, min requested.mbr allowed.mbr⟩

/-- The decision on a requested QoS: the authorised one inside the QoS rule, or the requested
one if not higher. -/
@[req "REQ-29212-D.2.2.3.1-001" "REQ-29212-D.2.2.3.1-002" "REQ-29212-D.2.2.3.1-003"
  "REQ-29212-D.2.2.3.1-004"]
def ehrpdDecision (requested authorised : GprsBitrates) (upgrade : Bool) : GprsBitrates :=
  if requested.mbr ≤ authorised.mbr then (if upgrade then authorised else requested)
  else authorised

theorem ehrpdDecision_le (r a : GprsBitrates) (u : Bool) : (ehrpdDecision r a u).mbr ≤ a.mbr := by
  unfold ehrpdDecision
  split
  · split
    · exact Nat.le_refl _
    · assumption
  · exact Nat.le_refl _

/-- Unsolicited authorisation as in 4a.5.2, possibly after waiting for the UE. -/
@[req "REQ-29212-D.2.2.3.1-005" "REQ-29212-D.2.2.3.1-006" "REQ-29212-D.2.2.3.1-007"
  "REQ-29212-D.2.2.3.1-008"]
def ehrpdPush (ueRequestArrived timerExpired : Bool) : Bool :=
  pushAfterTimer ueRequestArrived timerExpired

/-- The BBERF stores the new authorisation and adjusts a QoS that differs. -/
@[req "REQ-29212-D.2.2.3.2-002" "REQ-29212-D.2.2.3.2-003"]
def ehrpdApply (b : PcefBearer) (q : GprsBitrates) : PcefBearer × Bool := applyAuthorization b q

/-- Bearer control mode selection over Gxa with the HSGW. -/
@[req "REQ-29212-D.2.3-001" "REQ-29212-D.2.3-002"]
def hsgwNetworkSupport (hsgw ue : Bool) : Option Bool :=
  if hsgw && ue then some true else none

theorem hsgwNetworkSupport_both (u : Bool) : hsgwNetworkSupport false u = none := rfl

/-- The mode is provisioned with the QoS rules at Gateway Control session establishment and
may also follow an HSGW change. -/
@[req "REQ-29212-D.2.3-003" "REQ-29212-D.2.3-004"]
def bcmTriggered (establishment hsgwChange : Bool) : Bool := establishment || hsgwChange

@[req "REQ-29212-D.2.3-005" "REQ-29212-D.2.3-006"]
def hsgwMayRequest : GprsMode → List String
  | .ueOnly => ["UE"]
  | .ueNetwork => ["UE", "BBERF"]

/-! ## Trusted and untrusted WLAN (D.3, D.4) -/

/-- AVPs of a trusted WLAN session. -/
@[req "REQ-29212-D.3-001" "REQ-29212-D.3-003" "REQ-29212-D.4-002"]
def wlanAvps (trusted : Bool) : List (String × String) :=
  [("RAT-Type", "WLAN"), ("AN-Trusted", if trusted then "Trusted" else "Untrusted")]

/-- With access location reporting, the location is in `TWAN-Identifier`; untrusted WLAN adds a
timestamp and the UE local address, and the ePDG address when known. -/
@[req "REQ-29212-D.3-002" "REQ-29212-D.4-001" "REQ-29212-D.4-003"]
def wlanLocationAvps (trusted hasEpdg : Bool) : List String :=
  if trusted then ["TWAN-Identifier"]
  else ["TWAN-Identifier", "User-Location-Info-Time", "UE-Local-IP-Address"] ++
    if hasEpdg then ["ePDG-IP-Address"] else []

end FiveGLean.TS29212
