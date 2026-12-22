/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38401.Flows.Common

/-!
# IAB inter-CU topology management and mobile IAB migration
(TS 38.401 clauses 8.17 and 8.23)

`cu` is the source (or F1-terminating) IAB-donor-CU and `tCu` the target (or
non-F1-terminating) one.
-/

namespace FiveGLean.TS38401

/-! ## Inter-donor-DU re-routing (8.17.1) -/

/-- Configuration of an IAB-donor-DU for inter-donor-DU re-routing. -/
structure Rerouting where
  /-- Source addresses anchored at the peer donor-DU for which tunnelling is
  permitted (and exempted from source address filtering). -/
  tunnelAllowed : List (List UInt8)
  deriving DecidableEq, Repr

/-- A re-routed UL packet is identified by its source address and sent through
the tunnel to the peer donor-DU only if the donor-CU listed that address. The two
donor-DUs may have the same or different CUs; the tunnel may be GTP-U. -/
@[req "REQ-38401-8.17.1-001" "REQ-38401-8.17.1-004" "REQ-38401-8.17.1-005"]
def tunnelToPeer (c : Rerouting) (source : List UInt8) : Bool := c.tunnelAllowed.contains source

theorem tunnelToPeer_only_listed (c : Rerouting) (s : List UInt8) (h : s ∉ c.tunnelAllowed) :
    tunnelToPeer c s = false := by simpa [tunnelToPeer] using h

@[req "REQ-38401-8.17.1-002" "REQ-38401-8.17.1-003"]
structure InterDonorTunnel where
  donorCu : Nat
  peerDonorCu : Nat
  gtpU : Bool

/-! ## Inter-CU topological redundancy (8.17.2) -/

/-- The non-F1-terminating donor can reject, fully or partially, additions and
modifications of offloaded traffic. -/
def admitOffload {τ : Type} (accept : τ → Bool) (requested : List τ) : List τ × List τ :=
  requested.partition accept

/-- IAB Transport Migration Management (request from the F1-terminating CU). -/
def migrationManagement : Flow :=
  [xn .cu .tCu "IABTransportMigrationManagementRequest",
   xn .tCu .cu "IABTransportMigrationManagementResponse"]

/-- IAB Transport Migration Modification (request from the other CU). -/
def migrationModification : Flow :=
  [xn .tCu .cu "IABTransportMigrationModificationRequest",
   xn .cu .tCu "IABTransportMigrationModificationResponse"]

/-- Second path set up by the non-F1-terminating CU, with optional new addresses
and backhaul configuration. -/
@[req "REQ-38401-8.17.2.1-001" "REQ-38401-8.17.2.1-002" "REQ-38401-8.17.2.1-003"
  "REQ-38401-8.17.2.1-004"]
def interCuRedundancySetup : Flow :=
  migrationManagement.take 1 ++ dlRrc .tCu .tDu "RRCReconfiguration" ++
  ulRrc .tDu .tCu "RRCReconfigurationComplete" ++
  [(act .tCu "configure BH and DL mappings on second path").o] ++ migrationManagement.drop 1

/-- UL BH and F-TEID update, F1-C on the new addresses, and report of the DL
addresses. -/
@[req "REQ-38401-8.17.2.1-005" "REQ-38401-8.17.2.1-006" "REQ-38401-8.17.2.1-007"
  "REQ-38401-8.17.2.1-008"]
def interCuRedundancySwitch : Flow :=
  [f1 .cu .iabNode "UEContextModificationRequest" |>.o,
   (e1 .cucp .cuup "BearerContextModificationRequest").o,
   (tnl .iabNode .cu "new SCTP association").o]

@[req "REQ-38401-8.17.2.1-009" "REQ-38401-8.17.2.1-010" "REQ-38401-8.17.2.1-011"]
def interCuRedundancyReport : Flow :=
  [(f1 .iabNode .cu "GNBDUConfigurationUpdate").o] ++ migrationManagement ++
  [(act .tCu "configure DL mappings on second path").o]

/-- Later changes: addition, modification, release or revocation may be repeated,
initiated by either CU with its own procedure. -/
@[req "REQ-38401-8.17.2.1-012" "REQ-38401-8.17.2.1-013" "REQ-38401-8.17.2.1-014"
  "REQ-38401-8.17.2.1-015"]
def interCuRedundancyChanges : Flow :=
  optional migrationManagement ++ optional migrationModification ++
  [(rrc .tCu .iabMt "RRCReconfiguration").o]

/-! ## Inter-CU topology adaptation (8.17.3.1) -/

/-- Handover of the IAB-MT; the RRC container may carry TNL addresses. -/
@[req "REQ-38401-8.17.3.1-001" "REQ-38401-8.17.3.1-002"]
def interCuHandover : Flow :=
  [xn .cu .tCu "HandoverRequest"] ++ ctxSetup .tCu .tDu ++
  [xn .tCu .cu "HandoverRequestAcknowledge"] ++ ctxMod .cu .du ++
  [radio .ue .tDu "random access"] ++ ulRrc .tDu .tCu "RRCReconfigurationComplete" ++
  [(ng .tCu .amf "PathSwitchRequest").o, xn .tCu .cu "UEContextRelease"]

@[req "REQ-38401-8.17.3.1-003" "REQ-38401-8.17.3.1-004" "REQ-38401-8.17.3.1-005"
  "REQ-38401-8.17.3.1-006"]
def interCuSwitchF1 : Flow :=
  [(act .cu "release source path").o, act .tCu "configure BH on target path",
   (f1 .iabNode .cu "GNBDUConfigurationUpdate").o, (tnl .iabNode .cu "MOBIKE").o,
   (tnl .iabNode .cu "new SCTP association").o]

@[req "REQ-38401-8.17.3.1-007" "REQ-38401-8.17.3.1-008" "REQ-38401-8.17.3.1-009"
  "REQ-38401-8.17.3.1-010"]
def interCuOffload : Flow :=
  [(f1 .iabNode .cu "GNBDUConfigurationUpdate").o] ++ migrationManagement.take 1 ++
  [(act .tCu "configure DL mappings on target path").o] ++ migrationManagement.drop 1

/-- Then the F1-U tunnels move; offload can later be changed, partly rejected or
revoked, possibly by handing the IAB-MT back. -/
@[req "REQ-38401-8.17.3.1-011" "REQ-38401-8.17.3.1-012" "REQ-38401-8.17.3.1-013"
  "REQ-38401-8.17.3.1-014"]
def interCuF1USwitch : Flow :=
  [(f1 .cu .iabNode "UEContextModificationRequest").o,
   (e1 .cucp .cuup "BearerContextModificationRequest").o] ++
  optional migrationManagement ++ optional migrationModification

@[req "REQ-38401-8.17.3.1-015" "REQ-38401-8.17.3.1-016" "REQ-38401-8.17.3.1-017"]
def interCuRevoke : Flow :=
  [(rrc .tCu .iabMt "RRCReconfiguration").o] ++ optional migrationManagement ++
  [(xn .tCu .cu "HandoverRequest").o]

def interCuTopologyAdaptation : Flow :=
  interCuHandover ++ interCuSwitchF1 ++ interCuOffload ++ interCuF1USwitch

/-- Traffic is offloaded to the target CU only after the IAB-MT has moved. -/
theorem interCu_offload_after_handover {t : List Msg}
    (h : accepts (interCuHandover ++ migrationManagement) t = true)
    (hr : (xn .cu .tCu "IABTransportMigrationManagementRequest").msg ∈ t) :
    [(xn .tCu .cu "UEContextRelease").msg,
      (xn .cu .tCu "IABTransportMigrationManagementRequest").msg].Sublist t :=
  before_of_precedes (f := interCuHandover ++ migrationManagement) (by decide) h hr

/-! ## With a descendant IAB-node (8.17.3.2) -/

@[req "REQ-38401-8.17.3.2-001" "REQ-38401-8.17.3.2-002" "REQ-38401-8.17.3.2-003"
  "REQ-38401-8.17.3.2-004"]
def descendantOffloadRequest : Flow :=
  migrationManagement.take 1 ++
  [(act .tCu "configure BH and DL mappings").o, (f1 .tCu .donorDu "IABTNLAddressRequest").o,
   (f1 .donorDu .tCu "IABTNLAddressResponse").o]

/-- The answer may carry the new addresses, which are then given to the
descendant by RRC, possibly with a new default UL mapping. -/
@[req "REQ-38401-8.17.3.2-005" "REQ-38401-8.17.3.2-006" "REQ-38401-8.17.3.2-007"]
def descendantReconfiguration : Flow :=
  migrationManagement.drop 1 ++ dlRrc .cu .iabNode "RRCReconfiguration" ++
  ulRrc .iabNode .cu "RRCReconfigurationComplete"

/-- The UL mappings may be configured earlier; the context of the offloaded
traffic is then modified. -/
@[req "REQ-38401-8.17.3.2-008" "REQ-38401-8.17.3.2-009" "REQ-38401-8.17.3.2-010"]
def descendantContextModification : Flow :=
  [(act .cu "configure UL BH mappings on descendant").o] ++ optional migrationManagement

@[req "REQ-38401-8.17.3.2-011" "REQ-38401-8.17.3.2-012" "REQ-38401-8.17.3.2-013"]
def descendantTransportModification : Flow := optional migrationModification

/-! ## Inter-CU backhaul RLF recovery (8.17.4) -/

/-- Recovery through reestablishment at a parent under another donor-CU. -/
@[req "REQ-38401-8.17.4-001"]
def interCuRecovery : Flow :=
  [act .iabMt "detect backhaul RLF", radio .iabMt .tDu "random access",
   rrc .iabMt .tDu "RRCReestablishmentRequest", f1 .tDu .tCu "InitialULRRCMessageTransfer",
   xn .tCu .cu "RetrieveUEContextRequest", xn .cu .tCu "RetrieveUEContextResponse"] ++
  dlRrc .tCu .tDu "RRCReestablishment" ++ ulRrc .tDu .tCu "RRCReestablishmentComplete" ++
  ctxSetup .tCu .tDu ++ [(ng .tCu .amf "PathSwitchRequest").o, xn .tCu .cu "UEContextRelease"]

@[req "REQ-38401-8.17.4-002" "REQ-38401-8.17.4-003" "REQ-38401-8.17.4-004"]
def interCuRecoveryReconfiguration : Flow :=
  [(act .cu "release initial path").o] ++ dlRrc .tCu .tDu "RRCReconfiguration" ++
  ulRrc .tDu .tCu "RRCReconfigurationComplete"

@[req "REQ-38401-8.17.4-005" "REQ-38401-8.17.4-006" "REQ-38401-8.17.4-007"]
def interCuRecoveryAfter : Flow :=
  optional migrationModification ++ [(rrc .tCu .iabMt "RRCReconfiguration").o] ++
  optional migrationManagement

/-! ## Mobile IAB (8.23) -/

/-- Which donor-CUs host the mobile IAB-DU (F1) and the mobile IAB-MT (RRC): any
combination, before and after. -/
@[req "REQ-38401-8.23.1-001" "REQ-38401-8.23.2-001" "REQ-38401-8.23.3-001"
  "REQ-38401-8.23.4-001"]
structure MobileIabAnchoring where
  f1Donor : Nat
  rrcDonor : Nat
  deriving DecidableEq, Repr

/-- UE XnAP IDs retained for the mobile IAB-MT, by the source RRC-terminating
donor while the MT stays connected. -/
@[req "REQ-38401-8.23.1-002"]
def retainMtXnApIds (mtConnected : Bool) (ids : Option (Nat × Nat)) : Option (Nat × Nat) :=
  if mtConnected then ids else none

/-- Mobile IAB-DU migration between two logical DUs: the source donor may trigger
the target F1 setup, gets the outcome and a cell mapping, hands the UEs over, and
may then remove the source F1 interface. -/
@[req "REQ-38401-8.23.3-002" "REQ-38401-8.23.3-003" "REQ-38401-8.23.3-004"
  "REQ-38401-8.23.3-005"]
def mobileIabDuMigration : Flow :=
  [(f1 .cu .iabNode "MIABF1SetupTriggering").o,
   f1 .tIabNode .tCu "F1SetupRequest", f1 .tCu .tIabNode "F1SetupResponse",
   f1 .iabNode .cu "MIABF1SetupOutcomeNotification",
   act .cu "hand over UEs",
   (f1 .cu .iabNode "F1RemovalRequest").o]

theorem mobileIab_handover_after_target_f1 {t : List Msg}
    (h : accepts mobileIabDuMigration t = true)
    (hr : (act .cu "hand over UEs").msg ∈ t) :
    [(f1 .tCu .tIabNode "F1SetupResponse").msg, (act .cu "hand over UEs").msg].Sublist t :=
  before_of_precedes (f := mobileIabDuMigration) (by decide) h hr

end FiveGLean.TS38401
