/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.Types

/-!
# TS 29.512 annex B.3.3: update notify with EPC interworking
-/

namespace FiveGLean.TS29512.Epc

open FiveGLean.TS29512

/-- The SMF+PGW-C maps the QoS to EPS QoS, adding "packFiltAllPrec" as at
creation. -/
@[req "REQ-29512-B.3.3.0-001" "REQ-29512-B.3.3.0-002"]
def notifyMapping (mapped : Bool) : String := if mapped then "EPS QoS" else "5GS QoS"

/-! ## Suspended UE (B.3.3.1, B.3.4.2) -/

/-- What a policy decision changes. -/
structure DecisionContents where
  installsPcc : List String := []
  modifiesPcc : List String := []
  modifiesSessionRules : List String := []
  removalOnly : Bool := false
  deriving DecidableEq, Repr

/-- A failure report of the rules the SMF could not enforce. -/
structure EnforcementReport where
  cause : String
  inactive : List String := []
  active : List String := []
  sessionRules : List String := []
  deriving DecidableEq, Repr

/-- The report of installed rules as inactive and modified rules and session
rules as active; removals are never refused. -/
def reportFor (code : String) (d : DecisionContents) : Option EnforcementReport :=
  if d.removalOnly then none
  else some { cause := code, inactive := d.installsPcc, active := d.modifiesPcc,
              sessionRules := d.modifiesSessionRules }

/-- With "PolicyUpdateWhenUESuspends", a decision for a suspended UE is refused
with "400 Bad Request" and "UE_STATUS_SUSPEND". -/
@[req "REQ-29512-B.3.3.1-001" "REQ-29512-B.3.3.1-002" "REQ-29512-B.3.3.1-003"
  "REQ-29512-B.3.3.1-004"]
def suspendedRefusal (f : Features) (suspended : Bool) (d : DecisionContents) :
    Option (Nat × EnforcementReport) :=
  if f.has "PolicyUpdateWhenUESuspends" && suspended then
    (reportFor "UE_STATUS_SUSPEND" d).map (400, ·)
  else none

@[req "REQ-29512-B.3.3.1-005" "REQ-29512-B.3.3.1-006" "REQ-29512-B.3.3.1-007"
  "REQ-29512-B.3.3.1-008"]
theorem reportFor_rules (c d) (h : d.removalOnly = false) :
    reportFor c d = some { cause := c, inactive := d.installsPcc, active := d.modifiesPcc,
                           sessionRules := d.modifiesSessionRules } := by
  simp [reportFor, h]

/-- After such a failure the PCF only removes rules until the UE resumes, which
the SMF reports. -/
@[req "REQ-29512-B.3.3.1-009" "REQ-29512-B.3.3.1-010"]
def pcfMayModify (heldSuspended removalOnly : Bool) : Bool := !heldSuspended || removalOnly

/-! ## EPS fallback report (B.3.3.2) -/

/-- With "EPSFallbackReport", the request names the rules with 5QI 1 and adds the
trigger if missing. -/
@[req "REQ-29512-B.3.3.2-001" "REQ-29512-B.3.3.2-002" "REQ-29512-B.3.3.2-003"]
def requestFallbackReport (f : Features) (triggers : List String)
    (rules : List (String × Nat)) : Option (List String × List String) :=
  if f.has "EPSFallbackReport" then
    some ((rules.filter (·.2 == 1)).map (·.1),
      if triggers.contains "EPS_FALLBACK" then [] else ["EPS_FALLBACK"])
  else none

/-! ## Serving gateway restoration (B.3.3.3) -/

/-- With "SGWRest" the PCF subscribes to serving function changes. -/
@[req "REQ-29512-B.3.3.3-001" "REQ-29512-B.3.3.3-002"]
def restorationSubscription (f : Features) (subscribed : Bool) : List String :=
  if f.has "SGWRest" && !subscribed then ["SCNN_CH"] else []

/-- A decision during an S-GW failure is refused with "AN_GW_FAILED", naming the
PCC and session rules; SMF+PGW triggered restorations proceed as normal. -/
@[req "REQ-29512-B.3.3.3-003" "REQ-29512-B.3.3.3-004" "REQ-29512-B.3.3.3-005"
  "REQ-29512-B.3.3.3-006"]
def gatewayFailureRefusal (failed triggeredByPgw : Bool) (d : DecisionContents) :
    Option (Nat × EnforcementReport) :=
  if failed && !triggeredByPgw then (reportFor "AN_GW_FAILED" d).map (400, ·) else none

@[req "REQ-29512-B.3.3.3-007" "REQ-29512-B.3.3.3-008" "REQ-29512-B.3.3.3-009"]
theorem pgwTriggered_accepted (f d) : gatewayFailureRefusal f true d = none := by
  simp [gatewayFailureRefusal]

/-- What happens to a connection waiting for restoration. -/
inductive RestorationAction where
  | keep
  | releaseSession
  | releaseGbrBearers
  deriving DecidableEq, Repr

/-- The PCF only removes rules until recovery; unrestored connections, and their
GBR bearers, are released after their configured times. -/
@[req "REQ-29512-B.3.3.3-010" "REQ-29512-B.3.3.3-011" "REQ-29512-B.3.3.3-012"
  "REQ-29512-B.3.3.3-013"]
def restorationTimeout (now since sessionTimeout gbrTimeout : Nat) : RestorationAction :=
  if since + sessionTimeout ≤ now then .releaseSession
  else if since + gbrTimeout ≤ now then .releaseGbrBearers
  else .keep

/-- Downlink packets are discarded while unrestored, and a termination from the
PCF deletes the connection locally. -/
@[req "REQ-29512-B.3.3.3-014" "REQ-29512-B.3.3.3-015" "REQ-29512-B.3.3.3-016"]
def whileUnrestored (restored terminationReceived : Bool) : Bool × Bool :=
  (!restored, terminationReceived)

/-! ## Charging identifier and URSP over EPS (B.3.3.4, B.3.3.5) -/

/-- The PCF asks for the charging identifiers when they differ per bearer or are
unknown and an AF wants them. -/
@[req "REQ-29512-B.3.3.4-001"]
def asksChargingId (perBearer known afWants : Bool) : Bool := (perBearer || !known) && afWants

@[req "REQ-29512-B.3.3.5-001"]
def forwardPolicyContainer (container : Option String) (triggers : List String) :
    Option String × List String :=
  (container, triggers)

end FiveGLean.TS29512.Epc
