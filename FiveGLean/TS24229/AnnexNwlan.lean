/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.AnnexFiveGs
import FiveGLean.TS24229.AnnexWlan

/-!
# TS 24.229 annex W: 5GS access via WLAN

The N3IWF tunnel, PDU session transfer policy, media flows, emergency calls and
registration over WLAN connected to 5GCN. What annex W shares with annexes R and U is
reused.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Bearer, discovery and media (annexes W.2.2.1 and W.2.2.5) -/

/-- The UE obtains a local address and keeps an IKEv2 and IPsec ESP association with the
N3IWF while connected. -/
@[req "REQ-24229-W.2.2.1-001" "REQ-24229-W.2.2.1-002"
  "REQ-24229-W.2.2.1-003"]
def n3iwfTunnel (registered : Bool) : List String :=
  "local-address" :: (if registered then ["ikev2-sa", "ipsec-esp-sa"] else [])

@[req "REQ-24229-W.2.2.1-004" "REQ-24229-W.2.2.1-005"
  "REQ-24229-W.2.2.1-006" "REQ-24229-W.2.2.1-007"]
def n3gpp5gsHandover (roaming inSession : Bool) (p : HandoverPolicy) : Bool :=
  mayHandover roaming inSession p

theorem n3gpp_never_roaming (s : Bool) : n3gpp5gsHandover true s .never = false := rfl

@[req "REQ-24229-W.2.2.5.1A-001"]
def n3gppMayRequest (configuredNotToInitiate networkSilent : Bool) : Bool :=
  epsMayRequest configuredNotToInitiate networkSilent

@[req "REQ-24229-W.2.2.5.1B-001" "REQ-24229-W.2.2.5.1B-002"
  "REQ-24229-W.2.2.5.1B-003"]
def n3gppCorrelated (templateFlows : List Nat) (sessions : List (Nat × List Nat)) : Option Nat :=
  correlatedSession templateFlows sessions

/-! ## Emergency (annex W.2.2.6) -/

/-- The emerg-non3gpp timer applies when 5GCN supports emergency services via WLAN. -/
@[req "REQ-24229-W.2.2.6.1-001" "REQ-24229-W.2.2.6.1-002"
  "REQ-24229-W.2.2.6.1-003"]
def n3gppEmergencySearch (fiveGcnSupports : Bool) (s : EmergencySearch)
    (e : EmergencySearchEvent) : EmergencySearch :=
  if fiveGcnSupports then onSearchEvent s e else s

@[req "REQ-24229-W.2.2.6.1-004" "REQ-24229-W.2.2.6.1-005"
  "REQ-24229-W.2.2.6.1-006" "REQ-24229-W.2.2.6.1-007"]
def n3gppEmergencyTimer (usimFile isimFile mo : Option Nat) : Option Nat :=
  emergencyTimerSetting usimFile isimFile mo

/-- An emergency registration uses an emergency PDU session; home or visited follows the
MCC and MNC. -/
@[req "REQ-24229-W.2.2.6.1-008" "REQ-24229-W.2.2.6.1-009"
  "REQ-24229-W.2.2.6.1-010"]
def n3gppEmergencySession (imsiPlmn attachedPlmn : String × String) : String × Bool :=
  ("emergency-pdu-session", wlanVisitedPlmn imsiPlmn attachedPlmn)

@[req "REQ-24229-W.2.2.6.1-011"]
def n3gppLostNumberUrn : String := wlanDefaultUrn

@[req "REQ-24229-W.2.2.6.1-012" "REQ-24229-W.2.2.6.1-013"
  "REQ-24229-W.2.2.6.1-014" "REQ-24229-W.2.2.6.1-015"]
def n3gppEmergencyRule (inExtendedList inMeOrUsim : Bool) : EmergencyProcedure :=
  wlanEmergencyRule inExtendedList inMeOrUsim

@[req "REQ-24229-W.2.2.6.1-016" "REQ-24229-W.2.2.6.1-017"
  "REQ-24229-W.2.2.6.1-018" "REQ-24229-W.2.2.6.1-019"]
def n3gppAfter380 (threeGppAvailable alreadyTried3gpp : Bool) : String :=
  after380 threeGppAvailable alreadyTried3gpp

@[req "REQ-24229-W.2.2.6.1-020" "REQ-24229-W.2.2.6.1-021"]
theorem n3gpp_tried_uses_wlan (a : Bool) : n3gppAfter380 a true = "wlan" := tried_3gpp_uses_wlan a

@[req "REQ-24229-W.2.2.6.1-022"]
def onEmergencyRegistrationExpiry : Option String := some "disconnect-emergency-pdu-session"

@[req "REQ-24229-W.2.2.6.2-001"]
def n3gppMayInvite (uri : String) : Bool := wlanMayInvite uri

@[req "REQ-24229-W.2.2.6.3-001"]
def n3gppMayDiscoverLocation (supports : Bool) : Bool := wlanMayDiscoverLocation supports

/-! ## Registration and access information (annex W.3.1) -/

@[req "REQ-24229-W.3.1.0-001"]
def n3gppReregisters (toAnnexUL : Bool) : Bool := toAnnexUL

@[req "REQ-24229-W.3.1.0-002" "REQ-24229-W.3.1.0-003"
  "REQ-24229-W.3.1.0-004" "REQ-24229-W.3.1.0-005"]
def n3gppRegistrationPolicy (usimFile isimFile mo : Option Bool) : Option Bool :=
  registrationPolicy usimFile isimFile mo

@[req "REQ-24229-W.3.1.0-006" "REQ-24229-W.3.1.0-007"]
theorem n3gpp_file_precedence (v : Bool) (i m : Option Bool) :
    n3gppRegistrationPolicy (some v) i m = some v := rfl

@[req "REQ-24229-W.3.1.0-008" "REQ-24229-W.3.1.0-009"
  "REQ-24229-W.3.1.0-010"]
def n3gppOnNoVoPS (ongoingSession deregisterPolicy : Bool) : VopsReaction :=
  onNoVoPS ongoingSession deregisterPolicy

@[req "REQ-24229-W.3.1.1-001"]
def n3gppIncludesAccessInfo (requiredByClause51 : Bool) : Bool := requiredByClause51

@[req "REQ-24229-W.3.1.1A-001"]
def n3gppAddsCellularInfo (cellularSupported available paniPresent : Bool) : Bool :=
  addsCellularInfo cellularSupported available paniPresent

end FiveGLean.TS24229
