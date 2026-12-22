/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38401.Flows.Common

/-!
# Network-controlled repeater, timing status reporting, on-demand SIB1 and
wireless access backhaul (TS 38.401 clauses 8.21, 8.24, 8.25, 12)
-/

namespace FiveGLean.TS38401

/-! ## Network-controlled repeater (8.21) -/

/-- The gNB-CU may configure the repeater by RRC; once configured it may serve
UEs. -/
structure Repeater where
  authorised : Bool
  configured : Bool := false
  serving : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-38401-8.21.1-001"]
def Repeater.configure (r : Repeater) : Repeater := { r with configured := r.authorised }

@[req "REQ-38401-8.21.1-002"]
def Repeater.start (r : Repeater) : Repeater := { r with serving := r.configured }

/-- An unauthorised repeater never serves after configuration and start. -/
theorem Repeater.unauthorised_never_serves (r : Repeater) (h : r.authorised = false) :
    r.configure.start.serving = false := h

/-! ## RAN timing synchronisation status (8.24) -/

/-- The DU does not report an attribute value better than its pre-configured
threshold (here a smaller value is better): it reports the threshold instead. -/
def reportedTss (threshold value : Nat) : Nat := max threshold value

theorem reportedTss_never_better (t v : Nat) : t ≤ reportedTss t v := Nat.le_max_left _ _

/-- The CU answers the AMF with a failure when no DU answered successfully. -/
def tssReportingSetup (successfulDus : Nat) : Flow :=
  [ng .amf .cu "TimingSynchronisationStatusRequest", f1 .cu .du "TimingSynchronisationStatusRequest",
   f1 .du .cu "TimingSynchronisationStatusResponse"] ++
  (if successfulDus = 0 then [ng .cu .amf "TimingSynchronisationStatusFailure"]
   else [ng .cu .amf "TimingSynchronisationStatusResponse",
     f1 .du .cu "TimingSynchronisationStatusReport",
     ng .cu .amf "TimingSynchronisationStatusReport"])

/-! ## On-demand SIB1 (8.25.1) -/

/-- gNB1 (`cu`, `du`) asks gNB2 (`tCu`, `tDu`) to broadcast the OD-SIB1
configuration of an energy saving cell. The request may name the cell of gNB2,
and the DU may then start the operation. -/
@[req "REQ-38401-8.25.1.1-001" "REQ-38401-8.25.1.1-002"]
def odSib1Provisioning : Flow :=
  [f1 .du .cu "GNBDUConfigurationUpdate", f1 .cu .du "GNBDUConfigurationUpdateAcknowledge",
   xn .cu .tCu "ODSIB1ConfigurationProvisionRequest",
   xn .tCu .cu "ODSIB1ConfigurationProvisionResponse",
   f1 .tCu .tDu "GNBCUConfigurationUpdate", f1 .tDu .tCu "GNBCUConfigurationUpdateAcknowledge",
   radio .tDu .ue "SIB26",
   f1 .cu .du "GNBCUConfigurationUpdate", f1 .du .cu "GNBCUConfigurationUpdateAcknowledge",
   (act .du "start OD-SIB1 operation").o]

/-- The assisting gNB stops: it reports it, optionally naming the cell. -/
@[req "REQ-38401-8.25.1.3-001" "REQ-38401-8.25.1.3-002" "REQ-38401-8.25.1.3-003"]
def odSib1AssistanceStop : Flow :=
  [act .tCu "decide to stop assistance",
   xn .tCu .cu "ODSIB1ConfigurationProvisionStatusUpdate",
   f1 .cu .du "GNBCUConfigurationUpdate", f1 .du .cu "GNBCUConfigurationUpdateAcknowledge",
   act .du "stop OD-SIB1 operation",
   f1 .tCu .tDu "GNBCUConfigurationUpdate", f1 .tDu .tCu "GNBCUConfigurationUpdateAcknowledge",
   radio .tDu .ue "SIB26"]

theorem odSib1_started_only_if_assured {t : List Msg} (h : accepts odSib1Provisioning t = true)
    (hr : (act .du "start OD-SIB1 operation").msg ∈ t) :
    [(radio .tDu .ue "SIB26").msg, (act .du "start OD-SIB1 operation").msg].Sublist t :=
  before_of_precedes (f := odSib1Provisioning) (by decide) h hr

/-! ## Wireless access backhaul (12) -/

/-- Configuration of a WAB-node that may change as it moves. -/
@[req "REQ-38401-12.2.1-001" "REQ-38401-12.2.1-002" "REQ-38401-12.2.1-003"
  "REQ-38401-12.2.1-004"]
structure WabConfiguration where
  amfSelection : List Nat
  oamConnectivity : List (List UInt8)
  tacs : List Nat
  cellIds : List Nat
  ranacs : List Nat
  deriving DecidableEq, Repr

/-- OAM provisions configurations per location; a node may keep its current one
where none applies. -/
@[req "REQ-38401-12.2.1-005"]
def wabConfigurationAt {loc : Type} [BEq loc] (provisioned : List (loc × WabConfiguration))
    (current : WabConfiguration) (location : loc) : WabConfiguration :=
  (provisioned.lookup location).getD current

/-- TAC and RANAC of the WAB-gNB cell are independent of those of the cell
serving the WAB-MT. -/
@[req "REQ-38401-12.2.3-001"]
structure WabAreaCodes where
  gnbTac : Nat
  gnbRanac : Nat
  mtTac : Nat
  mtRanac : Nat

/-- The WAB-gNB may remove the NG interface when it moves to another AMF or loses
its authorization. -/
@[req "REQ-38401-12.3-001"]
def wabNgRemovalAllowed (amfChanges deauthorised : Bool) : Bool := amfChanges || deauthorised

/-- Loss of the service authorization of a WAB-gNB: UEs are moved or released,
NG and Xn removed, and the backhaul sessions may be released. -/
@[req "REQ-38401-12.4-001"]
def wabDeauthorization : Flow :=
  [act .du "hand over or release UEs", ng .du .amf "NGRemovalRequest",
   xn .du .peer "XnRemovalRequest", (act .iabMt "release backhaul PDU sessions").o]

theorem wabDeauthorization_ues_first {t : List Msg} (h : accepts wabDeauthorization t = true)
    (hr : (ng .du .amf "NGRemovalRequest").msg ∈ t) :
    [(act .du "hand over or release UEs").msg, (ng .du .amf "NGRemovalRequest").msg].Sublist t :=
  before_of_precedes (f := wabDeauthorization) (by decide) h hr

/-- When the backhaul PDU sessions are re-established, the WAB-gNB may have to
change its IP addresses. -/
@[req "REQ-38401-12.7.1-001"]
def wabAddressUpdate (current new : List UInt8) (ipsecMobike : Bool) :
    List UInt8 × List UInt8 :=
  -- (inner address, outer address)
  if ipsecMobike then (current, new) else (new, new)

/-- AMF change of the UEs of a moving WAB-gNB: a new logical WAB-gNB, configured
by OAM, activates cells with new TAC, cell identity and PCI. -/
@[req "REQ-38401-12.7.2.1-001" "REQ-38401-12.7.2.1-002" "REQ-38401-12.7.2.1-003"]
structure LogicalWabGnb where
  amfs : List Nat
  tac : Nat
  cellId : Nat
  pci : Nat
  deriving DecidableEq, Repr

/-- Connected UEs are handed over; idle and inactive UEs reselect, possibly
because the old cells were removed, and register on the new TAC. -/
@[req "REQ-38401-12.7.2.1-004"]
def wabAmfChange (connected removeOldCells : Bool) : List String :=
  if connected then ["NG handover with AMF relocation"]
  else (if removeOldCells then ["remove old cells"] else []) ++
    ["cell reselection", "Mobility Registration Update"]

/-- A gNB can be configured to accept or reject Xn setup from WAB-gNBs,
recognised by the WAB-MT identifier. -/
@[req "REQ-38401-12.8-001"]
def acceptXnSetup (acceptWab : Bool) (wabMtId : Option (Nat × Nat)) : Bool :=
  acceptWab || wabMtId.isNone

theorem acceptXnSetup_non_wab (a : Bool) : acceptXnSetup a none = true := by
  simp [acceptXnSetup]

end FiveGLean.TS38401
