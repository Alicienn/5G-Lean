/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.AnnexDUpdate

/-!
# TS 23.401 annex D (D.3.7 and D.3.8): handover with Gn/Gp SGSNs

PS handover between GERAN and E-UTRAN through Gn/Gp SGSNs.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## PS handover between SGSNs and towards the MME (clause D.3.7) -/

/-- The italic descriptions are not changed by interworking, the bold italic ones follow
updates of clauses 5.5.2.3 and 5.5.2.4; no PS handover to GERAN with emergency bearers. -/
@[req "REQ-23401-D.3.7.1-001" "REQ-23401-D.3.7.1-002" "REQ-23401-D.3.7.2-001"]
def gnGpHandoverToGeranAllowed (emergency : Bool) : Bool := emergencyHandoverAllowed emergency none

/-- The new SGSN requests TBF resources only for contexts with a PFI and the same PFI and SAPI,
rejects without any PFI, and may modify the others at RAU. -/
@[req "REQ-23401-D.3.7.2-002" "REQ-23401-D.3.7.2-004"]
def gnGpGeranResources := geranResources

@[req "REQ-23401-D.3.7.2-003"]
def gnGpGeranReject := geranReject

@[req "REQ-23401-D.3.7.2-005" "REQ-23401-D.3.7.2-013"]
def gnGpDeactivateAfterRau := deactivateAfterRau

/-- XID parameters are passed on when available; the new SGSN answers "reset to old" or
"reset". -/
@[req "REQ-23401-D.3.7.2-006"]
def gnGpXidIndication := xidIndication

@[req "REQ-23401-D.3.7.2-007" "REQ-23401-D.3.7.2-008"]
def gnGpXidContainer := xidContainer

/-- No resources for zero rate or inactive contexts. -/
@[req "REQ-23401-D.3.7.2-009"]
def gnGpPfcResources (maxUl maxDl : Nat) (active : Bool) : Bool := (maxUl != 0 || maxDl != 0) && active

/-- The target BSS builds the container with CN and radio parts, acknowledges with the set up
PFCs and is then ready for downlink LLC PDUs. -/
@[req "REQ-23401-D.3.7.2-010" "REQ-23401-D.3.7.2-011" "REQ-23401-D.3.7.2-012"]
def gnGpTargetBssAck (setUp : List Nat) (nas radio : Nat) : List Nat × (Nat × Nat) :=
  (setUp, geranContainer nas radio)

/-- Indirect forwarding may use another Serving GW; without forwarding support a cause and no
address is returned. -/
@[req "REQ-23401-D.3.7.2-014"]
def gnGpForwardingGw := indirectForwardingGw

@[req "REQ-23401-D.3.7.2-015"]
def gnGpForwardingAnswer := forwardingResponse

/-- Forwarding list, UE association with PFIs and suspension, resumption after XID Response
for NSAPIs with resources, legacy requests for the others. -/
@[req "REQ-23401-D.3.7.3-001"]
def gnGpDirectList := forwardingList

@[req "REQ-23401-D.3.7.3-002" "REQ-23401-D.3.7.3-003"]
def gnGpUeResumes := ueResumes

@[req "REQ-23401-D.3.7.3-004"]
def gnGpLegacyRequest := legacyResourceRequest

/-- Forwarding path, prohibit compression, charging ids, XID commands and negotiation, message
order, status release, operation indication and ISR cleanup, as in relocation. -/
@[req "REQ-23401-D.3.7.3-005"]
def gnGpForwardingPath := forwardingPath

@[req "REQ-23401-D.3.7.3-006" "REQ-23401-D.3.7.3-007"]
def gnGpChargingId (chargingId : Nat) : Nat := chargingId

@[req "REQ-23401-D.3.7.3-008" "REQ-23401-D.3.7.3-009"]
def gnGpSgsnXid := sgsnXidCommand

@[req "REQ-23401-D.3.7.3-010"]
def sendImmediatelyAfter (previousSent : Bool) : Bool := previousSent

@[req "REQ-23401-D.3.7.3-011"]
def gnGpHandoverStatusRelease := ueStatusRelease

@[req "REQ-23401-D.3.7.3-012" "REQ-23401-D.3.7.3-013"]
def gnGpHandoverCleanup := mmeCleanup

/-! ## PS handover from a Gn/Gp SGSN to the MME (clause D.3.8) -/

/-- PDP contexts are sent in priority order; 'Background' ones ask for EPS bearers through the
Activity Status Indicator; the Serving GW gets the S5/S8 protocol. -/
@[req "REQ-23401-D.3.8.2-001" "REQ-23401-D.3.8.2-002"]
def gnGpPriorityOrder (contexts : List (Nat × Nat)) : List (Nat × Nat) :=
  contexts.mergeSort fun a b => decide (a.2 ≤ b.2)

@[req "REQ-23401-D.3.8.2-003"]
def gnGpActivityStatus := activityStatus

@[req "REQ-23401-D.3.8.2-004"]
def gnGpProtocolType := s5s8ProtocolType

/-- The MME requests resources only for active bearers, with bearer parameters and association,
and the forwarding flag; zero rate GBR bearers are not requested but deactivated. -/
@[req "REQ-23401-D.3.8.2-005"]
def activeOnly (bearers : List (Nat × Bool)) : List Nat := (bearers.filter (·.2)).map (·.1)

@[req "REQ-23401-D.3.8.2-006"]
def gnGpBearerSetup := rabToBeSetup

@[req "REQ-23401-D.3.8.2-007"]
def gnGpDataForwardingFlag := forwardingNotPossibleFlag

@[req "REQ-23401-D.3.8.2-008"]
def gnGpSplitZeroGbr := splitZeroGbr

/-- UE-AMBR from explicit APN-AMBR values, else a local one; the target eNodeB is ready for
downlink after its acknowledgement and follows the MME bearer count; no forwarding support is
reported. -/
@[req "REQ-23401-D.3.8.2-009" "REQ-23401-D.3.8.2-010"]
def gnGpUeAmbr := ueAmbrFromGnGp

@[req "REQ-23401-D.3.8.2-011"]
def gnGpReadyForDownlink := readyForDownlink

@[req "REQ-23401-D.3.8.2-012"]
def gnGpBearerCount := allocatedBearers

@[req "REQ-23401-D.3.8.2-013"]
def gnGpForwardingRefusal := forwardingResponse

/-- After the Forward Relocation Response the old SGSN may relay and duplicate downlink data,
suspend transfer and the BSS may empty its buffers. -/
@[req "REQ-23401-D.3.8.3-001" "REQ-23401-D.3.8.3-002" "REQ-23401-D.3.8.3-003"]
def gnGpRelayTarget := sourceRelayTarget

/-- The UE releases bearers without E-RAB; an old SGSN timer supervises release; the serving
network goes on; the APN restriction comes back through the Serving GW and may start a QoS
modification. -/
@[req "REQ-23401-D.3.8.3-004"]
def gnGpEutranLocalRelease := ueLocalRelease

@[req "REQ-23401-D.3.8.3-005"]
def gnGpReleaseTimer := releaseSupervision

@[req "REQ-23401-D.3.8.3-006"]
def gnGpServingNetwork := servingNetworkIE

@[req "REQ-23401-D.3.8.3-007" "REQ-23401-D.3.8.3-008"]
def gnGpModifyResponse := apnRestrictionToMme

@[req "REQ-23401-D.3.8.3-009"]
def gnGpQosModification := needsSubscribedQosModification

end FiveGLean.TS23401
