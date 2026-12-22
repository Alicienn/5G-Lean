/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.Core

/-!
# TS 29.514 clauses 4.2.4.5 to 4.2.4.11: what session deletion releases and reports
-/

namespace FiveGLean.TS29514.DeleteServices

open FiveGLean.Spec FiveGLean.TS29514

/-- The priority service a session belongs to. -/
inductive Service where
  | mps | mpsForDts | mcptt | mcVideo | mcs | other
  deriving DecidableEq, Repr

/-- Releasing actions of the PCF when a session of a priority service ends. -/
inductive Release where
  | deletePccRules
  | revokePrioritization
  | revokeDts
  deriving DecidableEq, Repr

/-- MPS sessions lose their PCC rules and prioritization; MPS for DTS is revoked. -/
@[req "REQ-29514-4.2.4.5-001" "REQ-29514-4.2.4.5-002"]
def releaseMps : Service → List Release
  | .mps => [.deletePccRules, .revokePrioritization]
  | .mpsForDts => [.revokeDts]
  | _ => []

/-- MCPTT sessions lose their PCC rules and prioritization. -/
@[req "REQ-29514-4.2.4.7-001"]
def releaseMcptt : Service → List Release
  | .mcptt => [.deletePccRules, .revokePrioritization]
  | _ => []
/-- MCVideo sessions lose their PCC rules and prioritization. -/
@[req "REQ-29514-4.2.4.8-001"]
def releaseMcVideo : Service → List Release
  | .mcVideo => [.deletePccRules, .revokePrioritization]
  | _ => []
/-- MCS sessions lose their PCC rules and prioritisation. -/
@[req "REQ-29514-4.2.4.11-001"]
def releaseMcs : Service → List Release
  | .mcs => [.deletePccRules, .revokePrioritization]
  | _ => []

/-- All releasing actions for a session. -/
def release (s : Service) : List Release :=
  releaseMps s ++ releaseMcptt s ++ releaseMcVideo s ++ releaseMcs s

theorem ordinary_session_releases_nothing : release .other = [] := rfl
theorem mcx_sessions_release (s : Service) (h : s = .mcptt ∨ s = .mcVideo ∨ s = .mcs) :
    release s = [.deletePccRules, .revokePrioritization] := by
  rcases h with rfl | rfl | rfl <;> rfl

@[req "REQ-29514-4.2.4.6-001" "REQ-29514-4.2.4.6-002"]
def aniEvent : R := holds "event" ["ANI_REPORT"] (F "requestAccessNetworkInfo")
@[req "REQ-29514-4.2.4.6-003"]
def aniMethod : R := holds "notifMethod" ["ONE_TIME"] (F "requestAccessNetworkInfo")
@[req "REQ-29514-4.2.4.6-004"]
def reqAnis : R := shall "reqAnis" (F "requestAccessNetworkInfo")
@[req "REQ-29514-4.2.4.6-005"]
def noNetLocSupp : R :=
  shall "noNetLocSupp" (All [F "requestAccessNetworkInfo", F "smfLacksNetLoc"])
  ["ANR_NOT_SUPPORTED"]
@[req "REQ-29514-4.2.4.6-006"]
def configureSmf : Duty := pShall (All [F "requestAccessNetworkInfo", N (F "smfLacksNetLoc")])
  "configure the SMF to provide access information"
@[req "REQ-29514-4.2.4.6-007" "REQ-29514-4.2.4.6-008"]
def ueLoc : R := permitted "ueLoc" (F "accessInfoReceived")
@[req "REQ-29514-4.2.4.6-009" "REQ-29514-4.2.4.6-010"]
def userLocalAddress : R := permitted "ueIpv4Addr|ueIpv6Addr|portNumber+protocol"
  (F "untrustedNon3gpp")
@[req "REQ-29514-4.2.4.6-011" "REQ-29514-4.2.4.6-012"]
def wlanLocation : R := permitted "twapId" (F "WLAN_Location")
@[req "REQ-29514-4.2.4.6-013"]
def notSupported : R := holds "noNetLocSupp" ["ANR_NOT_SUPPORTED", "TZR_NOT_SUPPORTED",
  "UE_SAT_NOT_SUPPORTED", "LOC_NOT_SUPPORTED"] (F "smfReportsUnsupported")
@[req "REQ-29514-4.2.4.6-014"]
def aniNotification : R := holds "event" ["ANI_REPORT"] (F "accessInfoReceived")

@[req "REQ-29514-4.2.4.9-001"]
def readjustArp : Duty :=
  pShould (F "removedSharedFlow") "readjust ARP of the remaining shared services"

@[req "REQ-29514-4.2.4.10-001"]
def configureCause : Duty :=
  pShall (F "ranNasCauseNeeded") "configure the SMF to provide the release cause"
@[req "REQ-29514-4.2.4.10-002" "REQ-29514-4.2.4.10-003"]
def causeAccessInfo : R := shall "evsNotif" (F "ranNasCauseReceived")
@[req "REQ-29514-4.2.4.10-004" "REQ-29514-4.2.4.10-005"]
def causeLocalAddress : R := permitted "ueIpv4Addr|ueIpv6Addr|portNumber+protocol"
  (F "untrustedNon3gpp")
@[req "REQ-29514-4.2.4.10-006" "REQ-29514-4.2.4.10-007"]
def causeWlanLocation : R := permitted "twapId" (F "WLAN_Location")
@[req "REQ-29514-4.2.4.10-008"]
def ranNasEvent : R := holds "event" ["RAN_NAS_CAUSE"] (F "ranNasCauseReceived")

/-- All duties of this block. -/
def duties : List Duty :=
  [configureSmf, readjustArp, configureCause]
/-- All rules of this block. -/
def rules : List R :=
  [aniEvent, aniMethod, reqAnis, noNetLocSupp, ueLoc, userLocalAddress, wlanLocation,
    notSupported, aniNotification, causeAccessInfo, causeLocalAddress, causeWlanLocation,
    ranNasEvent]
end FiveGLean.TS29514.DeleteServices

