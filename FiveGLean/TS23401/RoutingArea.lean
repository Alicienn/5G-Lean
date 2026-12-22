/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.TrackingAreaNoSgw

/-!
# TS 23.401 clauses 5.3.3.3 and 5.3.3.6: Routing Area Update towards an S4 SGSN

E-UTRAN to UTRAN or GERAN Routing Area Update, with and without Serving GW change.
Sentences common to both clauses, or to the Tracking Area Update, share definitions.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## Initiation -/

/-- The procedure starts from ECM-IDLE and may start from ECM-CONNECTED, for GERAN through
Network Assisted Cell Change. -/
@[req "REQ-23401-5.3.3.3-001" "REQ-23401-5.3.3.3-002" "REQ-23401-5.3.3.6-001"
  "REQ-23401-5.3.3.6-002"]
def rauAllowed (idle nacc : Bool) : Bool := idle || nacc || !idle

/-- The UE says whether its P-TMSI is native or mapped from a GUTI. -/
inductive PtmsiType where
  | native | mapped
  deriving DecidableEq, Repr

/-- P-TMSI type. -/
@[req "REQ-23401-5.3.3.3-003" "REQ-23401-5.3.3.6-003"]
def ptmsiType (mappedFromGuti : Bool) : PtmsiType := if mappedFromGuti then .mapped else .native

/-- A pooled RAN configuration may also serve separate nodes. -/
@[req "REQ-23401-5.3.3.3-004" "REQ-23401-5.3.3.6-004"]
def rauPool := combinedPool

/-- A follow-on request lets the 3G SGSN keep the Iu connection. -/
@[req "REQ-23401-5.3.3.3-005" "REQ-23401-5.3.3.6-005"]
def keepIu (followOn keepOption : Bool) : Bool := followOn && keepOption

/-- Location added by RNC (RAI, CSG access mode, CSG ID) or by the BSS (CGI). -/
structure RanAdded where
  rai : Option Nat := none
  cgi : Option Nat := none
  csg : Option (Nat × Option Bool) := none
  deriving DecidableEq, Repr

/-- What the RAN adds before forwarding the RAU Request. -/
@[req "REQ-23401-5.3.3.3-006" "REQ-23401-5.3.3.3-007" "REQ-23401-5.3.3.6-006"
  "REQ-23401-5.3.3.6-007"]
def ranAdds (iu : Bool) (rai cgi : Nat) (csg : Option (Nat × Option Bool)) : RanAdded :=
  if iu then { rai := some rai, csg := csg } else { cgi := some cgi }

@[req "REQ-23401-5.3.3.3-008" "REQ-23401-5.3.3.6-008"]
def sgsnCsgCell := isCsgCell

/-! ## Context transfer and security -/

/-- A failed integrity check in the old MME makes the new SGSN run security functions. -/
@[req "REQ-23401-5.3.3.3-009" "REQ-23401-5.3.3.6-009"]
def integrityFailedFallback (integrityOk : Bool) : String :=
  if integrityOk then "context" else "run security functions"

/-- After authentication the new SGSN sends a Context Request with UE Validated. -/
@[req "REQ-23401-5.3.3.3-010" "REQ-23401-5.3.3.6-010"]
def rauContextRequest (authenticated : Bool) (imsi sgsn : Nat) : Option ContextRequest :=
  if authenticated then some ⟨imsi, sgsn, true⟩ else none

/-- Unused quintets may be returned to the SGSN they came from. -/
@[req "REQ-23401-5.3.3.3-011" "REQ-23401-5.3.3.6-011"]
def returnedQuintets (stored : Bool) (fromSgsn requester : Nat) (quintets : List Nat) :
    List Nat := if stored && fromSgsn == requester then quintets else []

@[req "REQ-23401-5.3.3.3-012" "REQ-23401-5.3.3.6-012"]
def rauMarkImsi := markImsi

@[req "REQ-23401-5.3.3.3-013" "REQ-23401-5.3.3.6-013"]
def rauCoreCapability := coreCapability

@[req "REQ-23401-5.3.3.3-014" "REQ-23401-5.3.3.6-014"]
def rauContextExtras := contextExtras

@[req "REQ-23401-5.3.3.3-015" "REQ-23401-5.3.3.6-016"]
def rauFailedPdns := failedPdns

/-- Security functions may be executed; emergency only UEs may skip or fail them. -/
@[req "REQ-23401-5.3.3.3-016" "REQ-23401-5.3.3.3-017" "REQ-23401-5.3.3.6-017"
  "REQ-23401-5.3.3.6-018"]
def rauContinues (emergencyOnly configured authenticated : Bool) : Bool :=
  authenticated || (emergencyOnly && configured)

/-- ISR Activated keeps the old MME context, stops its timer and restarts the Implicit Detach
timer slightly above the Deactivate ISR timer; not with an S-GW lacking ISR. -/
@[req "REQ-23401-5.3.3.3-018" "REQ-23401-5.3.3.3-019" "REQ-23401-5.3.3.3-020"]
def rauIsr (sgwSupports : Bool) (deactivateTimer : Nat) (implicitDetach : Option Nat) :
    Bool × Option Nat :=
  if sgwSupports then (true, implicitDetach.map fun _ => deactivateTimer + 1)
  else (false, implicitDetach)

/-- The old MME continues as if nothing happened after a rejected authentication. -/
@[req "REQ-23401-5.3.3.3-021" "REQ-23401-5.3.3.6-020"]
def oldMmeAfterReject {C : Type} (context : C) : C := context

/-- ULI in the Modify Bearer Request when coming from E-UTRAN and the SGSN reports location. -/
@[req "REQ-23401-5.3.3.3-022" "REQ-23401-5.3.3.6-022"]
def rauUli (locationReporting : Bool) (uli : Nat) : Option Nat :=
  if locationReporting then some uli else none

@[req "REQ-23401-5.3.3.3-023" "REQ-23401-5.3.3.3-024" "REQ-23401-5.3.3.6-024"]
def rauPcrfUpdate := tauPcrfUpdate

/-- Without forwarding to the PDN GW the S-GW stores the information. -/
@[req "REQ-23401-5.3.3.3-025" "REQ-23401-5.3.3.6-045"]
def sgwStore (stored : Nat → Option Nat) (key value : Nat) : Nat → Option Nat :=
  fun k => if k = key then some value else stored k

@[req "REQ-23401-5.3.3.3-026" "REQ-23401-5.3.3.6-030"]
def rauSubscriptionCsg := optionalSubscriptionFields

/-- CSG access control of the SGSN at a CSG cell, and the UE list update. -/
@[req "REQ-23401-5.3.3.3-027" "REQ-23401-5.3.3.3-028" "REQ-23401-5.3.3.6-031"
  "REQ-23401-5.3.3.6-032"]
def rauCsgCheck := tauCsgCheck

@[req "REQ-23401-5.3.3.3-029" "REQ-23401-5.3.3.6-033"]
def rauRemoveCsg := ueRemoveCsg

/-! ## RAU Accept and the UE -/

/-- UE side TIN after RAU Accept. -/
@[req "REQ-23401-5.3.3.3-030" "REQ-23401-5.3.3.3-031" "REQ-23401-5.3.3.3-032"
  "REQ-23401-5.3.3.3-033"]
def tinAfterRau (isr : Bool) (tin : Tin) : Tin :=
  if !isr then .ptmsi
  else match tin with
    | .ptmsi => .ptmsi
    | .guti | .ratRelatedTmsi => .ratRelatedTmsi

theorem tinAfterRau_without_isr (t : Tin) : tinAfterRau false t = .ptmsi := rfl

@[req "REQ-23401-5.3.3.6-036"]
def tinAfterRauNoIsr : Tin → Tin := tinAfterRau false

/-- Manual CSG selection adds the cell to the Allowed CSG list; while connected the new SGSN
may keep the PS connection on downlink data. -/
@[req "REQ-23401-5.3.3.3-034" "REQ-23401-5.3.3.6-038"]
def rauAddCsg := ueAddCsg

@[req "REQ-23401-5.3.3.3-035" "REQ-23401-5.3.3.6-037"]
def prolongPs (iu connected downlink : Bool) : Bool := iu && connected && downlink

/-- The UE deactivates bearer contexts reported inactive. -/
@[req "REQ-23401-5.3.3.3-036" "REQ-23401-5.3.3.6-039"]
def syncPdpContexts (active reportedInactive : List Nat) : List Nat :=
  active.filter (! reportedInactive.contains ·)

theorem syncPdp_removed (a r : List Nat) (x) (h : x ∈ r) : x ∉ syncPdpContexts a r := by
  simp [syncPdpContexts, h]

@[req "REQ-23401-5.3.3.3-037" "REQ-23401-5.3.3.3-038" "REQ-23401-5.3.3.6-040"
  "REQ-23401-5.3.3.6-041"]
def rauCsgMember := csgMemberIndication

/-- Service Request in Iu mode with pending data or signalling. -/
inductive ServiceType where
  | data | signalling
  deriving DecidableEq, Repr

/-- The UE sends it when uplink is pending. -/
@[req "REQ-23401-5.3.3.3-039" "REQ-23401-5.3.3.3-040" "REQ-23401-5.3.3.6-042"
  "REQ-23401-5.3.3.6-043"]
def iuServiceRequest (iu pendingData pendingSignalling : Bool) : Option ServiceType :=
  if iu && pendingData then some .data
  else if iu && pendingSignalling then some .signalling else none

/-- Direct Tunnel: Modify Bearer with the RNC user plane address and downlink TEID. -/
@[req "REQ-23401-5.3.3.3-041" "REQ-23401-5.3.3.6-044"]
def directTunnelModify (established : Bool) (rncAddress teid : Nat) : Option (Nat × Nat) :=
  if established then some (rncAddress, teid) else none

/-! ## Rejection and bearer handling -/

@[req "REQ-23401-5.3.3.3-042" "REQ-23401-5.3.3.3-043" "REQ-23401-5.3.3.6-046"]
def rauContextAfterReject := contextAfterReject

/-- Reject with cause and PS signalling release; afterwards idle behaviour; repeated failure
leads to PMM DETACHED, or IDLE. -/
@[req "REQ-23401-5.3.3.3-044" "REQ-23401-5.3.3.3-045" "REQ-23401-5.3.3.6-047"
  "REQ-23401-5.3.3.6-048"]
def rauReject (cause : Nat) : Nat × String := (cause, "release PS signalling connection")

@[req "REQ-23401-5.3.3.3-053"]
def ueAfterRauFailure (rejected : Bool) (failures maxFailures : Nat) : String :=
  if rejected || maxFailures ≤ failures then "PMM-DETACHED" else "PMM-IDLE"

@[req "REQ-23401-5.3.3.6-055"]
def msAfterRauFailure (rejected : Bool) (failures maxFailures : Nat) : String :=
  if rejected || maxFailures ≤ failures then "IDLE" else "retry"

/-- MOCN: a non sharing MS may be rerouted instead of rejected. -/
@[req "REQ-23401-5.3.3.3-046"]
def mocnReroute (mocn sharingMs : Bool) : Bool := mocn && !sharingMs

/-- Contexts that cannot be updated in a PDN GW are deactivated without rejecting the RAU. -/
@[req "REQ-23401-5.3.3.3-047" "REQ-23401-5.3.3.3-048" "REQ-23401-5.3.3.6-049"
  "REQ-23401-5.3.3.6-050"]
def rauDeactivateNotUpdated := deactivateNotUpdated

@[req "REQ-23401-5.3.3.3-049" "REQ-23401-5.3.3.6-051"]
def rauMaxRestriction := maxRestrictionOfContexts

/-- Contexts are prioritised, all updated in the PDN GWs, then those that cannot be kept are
deactivated. -/
@[req "REQ-23401-5.3.3.3-050" "REQ-23401-5.3.3.3-051" "REQ-23401-5.3.3.6-052"
  "REQ-23401-5.3.3.6-053"]
def rauCapacity := bearerCapacity

@[req "REQ-23401-5.3.3.3-052" "REQ-23401-5.3.3.6-054"]
theorem rau_not_rejected (n : Nat) (l : List PdnContext) : (rauCapacity n l).2 = false := rfl

/-! ## Without Serving GW relocation specifics of clause 5.3.3.6 -/

@[req "REQ-23401-5.3.3.6-015"]
def rauBufferedData (waiting : Bool) : List String :=
  if waiting then ["data forwarding", "user plane setup"] else []

@[req "REQ-23401-5.3.3.6-019" "REQ-23401-5.3.3.6-021"]
def rauSgwChoice (longer better colocated gtp : Bool) : Bool × Nat :=
  (relocateSgw longer better colocated, s5s8Protocol gtp)

@[req "REQ-23401-5.3.3.6-023"]
def rauPcrfUpdateTz := tauPcrfUpdate

@[req "REQ-23401-5.3.3.6-025" "REQ-23401-5.3.3.6-026" "REQ-23401-5.3.3.6-027"]
def rauEndMarker := sgwEndMarker

@[req "REQ-23401-5.3.3.6-028" "REQ-23401-5.3.3.6-029" "REQ-23401-5.3.3.6-034"
  "REQ-23401-5.3.3.6-035"]
def rauOldSgwDelete := oldSgwDelete

#guard tinAfterRau true .guti = .ratRelatedTmsi

end FiveGLean.TS23401
