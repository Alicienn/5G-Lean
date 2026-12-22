/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.GnGpQos

/-!
# TS 29.212 annexes B.3.14 to B.3.17: S-GW restoration and presence reporting areas
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- With S-GW restoration on both sides, the PCRF subscribes to `AN_GW_CHANGE`. -/
@[req "REQ-29212-B.3.14-001"]
def restorationTriggers (pcef pcrf : Bool) : List String :=
  if pcef && pcrf then ["AN_GW_CHANGE"] else []

/-- A policy decision received for a connection kept during an S-GW failure. -/
inductive DecisionCommand where
  | rar | cca
  deriving DecidableEq, Repr

/-- What the PCEF answers: a RAA with 4143 to a RAR; after a CCA a CCR, with a rule report for a
rule decision (failure code AN_GW_FAILED in both modes) and the event trigger and AN-GW-Status
for a decision not about rules. -/
inductive FailedEnforcement where
  | raa (experimentalResult : Nat)
  | ccrReport (status : String) (failureCode : String)
  | ccrTrigger (anGwStatus : Nat)
  deriving DecidableEq, Repr

@[req "REQ-29212-B.3.14-002" "REQ-29212-B.3.14-003" "REQ-29212-B.3.14-005"
  "REQ-29212-B.3.14-006"]
def onFailedDecision (d : DecisionCommand) (ruleDecision : Bool) : FailedEnforcement :=
  match d, ruleDecision with
  | .rar, _ => .raa 4143
  | .cca, true => .ccrReport "INACTIVE" "AN_GW_FAILED"
  | .cca, false => .ccrTrigger 0

/-- When a restoration timer expires without recovery the report uses
RESOURCE_ALLOCATION_FAILURE and status INACTIVE, or the event trigger. -/
@[req "REQ-29212-B.3.14-008" "REQ-29212-B.3.14-009" "REQ-29212-B.3.14-010"]
def onTimerExpiry (ruleProcedure : Bool) : FailedEnforcement :=
  if ruleProcedure then .ccrReport "INACTIVE" "RESOURCE_ALLOCATION_FAILURE" else .ccrTrigger 0

/-- A rule that failed to be installed is rejected as in 4.5.12. -/
@[req "REQ-29212-B.3.14-004"]
def failedInstallClause : String := "4.5.12"

/-- P-GW triggered restoration proceeds normally; in MME or SGSN triggered restoration every
CCR carries AN-GW-Status. -/
@[req "REQ-29212-B.3.14-007" "REQ-29212-B.3.14-011"]
def anGwStatusAvp (mmeTriggeredInProgress : Bool) : Option Nat :=
  if mmeTriggeredInProgress then some 0 else none

/-- After such an indication the PCRF starts no IP-CAN session modification, except for the
P-GW triggered one. -/
@[req "REQ-29212-B.3.14-012"]
def pcrfMayModify (anGwFailed pgwTriggered : Bool) : Bool := !anGwFailed || pgwTriggered

theorem pcrfMayModify_ok (p : Bool) : pcrfMayModify false p = true := rfl

/-- On recovery the PCEF reports AN_GW_CHANGE with the S-GW address; the PCRF may then update
rules. -/
@[req "REQ-29212-B.3.14-013" "REQ-29212-B.3.14-014"]
def recoveryReport (address : String) : String × String := ("AN_GW_CHANGE", address)

/-- A connection waiting for restoration. -/
structure Restoring where
  eligible : Bool
  restored : Bool
  expired : Bool
  deriving DecidableEq, Repr

/-- Eligible connections (and their GBR bearers) are kept until the timer expires, then
released and reported; downlink packets are discarded while not restored. -/
@[req "REQ-29212-B.3.14-015" "REQ-29212-B.3.14-017" "REQ-29212-B.3.14-019"]
def kept (r : Restoring) : Bool := r.eligible && !r.expired

@[req "REQ-29212-B.3.14-016" "REQ-29212-B.3.14-018"]
def releases (r : Restoring) : Bool := r.eligible && r.expired && !r.restored

theorem releases_restored (e x : Bool) : releases ⟨e, true, x⟩ = false := by
  simp [releases]

@[req "REQ-29212-B.3.14-019"]
def forwardsDownlink (r : Restoring) : Bool := r.restored

/-- The PCEF deletes a connection locally on a session termination from the PCRF. -/
@[req "REQ-29212-B.3.14-020"]
def deletesLocally (terminationFromPcrf : Bool) : Bool := terminationFromPcrf

/-- On PMIP accesses a BBERF restart removes the Gateway Control sessions only; the PCRF keeps
IP-CAN sessions and may still modify them. -/
@[req "REQ-29212-B.3.14-021" "REQ-29212-B.3.14-022"]
def onBberfRestart (ipCanSessions gatewaySessions : List Nat) : List Nat × List Nat :=
  (ipCanSessions, gatewaySessions.filter (fun _ => false))

theorem onBberfRestart_keeps (i g : List Nat) : (onBberfRestart i g).1 = i := rfl

/-! ## Presence reporting areas (B.3.16, B.3.17) -/

/-- A presence reporting area: its identifier and, for a UE-dedicated one, its elements. -/
structure PresenceArea where
  identifier : Nat
  elements : List Nat
  coreNetworkSet : Bool := false
  deriving DecidableEq, Repr

/-- The subscription of the PCRF to the change of UE presence, at any time. -/
@[req "REQ-29212-B.3.16-001" "REQ-29212-B.3.16-002" "REQ-29212-B.3.16-003"]
def presenceInstall (desired : Bool) (area : PresenceArea) : Option (PresenceArea × Nat) :=
  if desired then some (area, 48) else none

/-- The TDF may ask for the notification; the PCRF then forwards the information. -/
@[req "REQ-29212-B.3.16-004" "REQ-29212-B.3.16-006"]
def presenceForwardToTdf (tdfRequested : Bool) (area : PresenceArea) : Option PresenceArea :=
  if tdfRequested then some area else none

/-- Entry and exit are reported with the status and the identifier. -/
@[req "REQ-29212-B.3.16-005"]
def presenceReport (area : Nat) (inside : Bool) : Nat × Bool × Nat := (area, inside, 48)

/-- The access network may not support the reporting. -/
@[req "REQ-29212-B.3.16-007"]
def presenceSupported (localConfiguration : Bool) : Bool := localConfiguration

/-- Unsubscribing removes trigger 48; when the PCRF and the OCS both unsubscribe the PCEF stops
the access specific procedure. -/
@[req "REQ-29212-B.3.16-008" "REQ-29212-B.3.16-009"]
def unsubscribePresence (triggers : List Nat) : List Nat := triggers.filter (· != 48)

theorem unsubscribePresence_not (t : List Nat) : 48 ∉ unsubscribePresence t := by
  simp [unsubscribePresence, List.mem_filter]

@[req "REQ-29212-B.3.17-019"]
def stopsPresenceProcedure (pcrfSubscribed ocsSubscribed : Bool) : Bool :=
  !pcrfSubscribed && !ocsSubscribed

/-- With Multiple-PRA: the PCRF installs areas, possibly a set of core network areas by its
identifier. -/
@[req "REQ-29212-B.3.17-001" "REQ-29212-B.3.17-002" "REQ-29212-B.3.17-003"]
def praInstall (areas : List PresenceArea) : List PresenceArea := areas

/-- Areas are added by PRA-Install and removed by PRA-Remove, naming their identifiers;
element changes resend all the content of the area. -/
@[req "REQ-29212-B.3.17-004" "REQ-29212-B.3.17-005"]
def praModify (current install : List PresenceArea) (remove : List Nat) : List PresenceArea :=
  current.filter (fun a => !remove.contains a.identifier &&
    !(install.map (·.identifier)).contains a.identifier) ++ install

@[req "REQ-29212-B.3.17-006" "REQ-29212-B.3.17-007" "REQ-29212-B.3.17-008"]
theorem praModify_install (c i : List PresenceArea) (r : List Nat) :
    ∀ a ∈ i, a ∈ praModify c i r := fun _ h => List.mem_append_right _ h

/-- The number of areas is limited, with separate configured maxima for core network and
UE-dedicated ones. -/
@[req "REQ-29212-B.3.17-010" "REQ-29212-B.3.17-011" "REQ-29212-B.3.17-012"]
def withinPraLimit (areas : List PresenceArea) (maxCore maxUe : Nat) : Bool :=
  decide ((areas.filter (·.coreNetworkSet)).length ≤ maxCore) &&
  decide ((areas.filter (fun a => !a.coreNetworkSet)).length ≤ maxUe)

theorem withinPraLimit_nil (a b : Nat) : withinPraLimit [] a b = true := by simp [withinPraLimit]

/-- The PCEF starts the access specific procedure and reports only the areas relevant to the
PCRF, with their additional information when received. -/
@[req "REQ-29212-B.3.17-013" "REQ-29212-B.3.17-014" "REQ-29212-B.3.17-015"
  "REQ-29212-B.3.17-016"]
def relevantReports (relevant : List Nat) (received : List (Nat × String)) : List (Nat × String) :=
  received.filter (fun r => relevant.contains r.1)

theorem relevantReports_sound (l : List Nat) (r : List (Nat × String)) :
    ∀ x ∈ relevantReports l r, x.1 ∈ l := by
  intro x hx
  simpa using (List.mem_filter.mp hx).2

@[req "REQ-29212-B.3.17-017"]
def multiplePraSupported (localConfiguration : Bool) : Bool := localConfiguration

/-- Unsubscribing provides the trigger list without value 48. -/
@[req "REQ-29212-B.3.17-009" "REQ-29212-B.3.17-018"]
def praUnsubscribe (triggers : List Nat) : List Nat := unsubscribePresence triggers

end FiveGLean.TS29212
