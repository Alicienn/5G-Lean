/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.Mobility.Context
import FiveGLean.TS36423.Mobility.Admission

/-!
# Mobility settings, failure reports and further eNB procedures (TS 36.423 clauses 8.3.8 to
8.3.10 and 8.3.13 to 8.3.17)
-/

namespace FiveGLean.TS36423.Global

open FiveGLean.TS36423.Mobility (HoFeature HoIes storeContext)

/-! ## Mobility Settings Change -/

/-- `MOBILITY CHANGE ACKNOWLEDGE` or `FAILURE`. -/
inductive MobilityAnswer where
  | acknowledge (change : Int)
  | failure (range : Option (Int × Int))
  deriving DecidableEq, Repr

/-- eNB2's evaluation of a proposed handover trigger modification: accepted when in the permitted
range and it can be completed, otherwise refused, possibly with the permitted range. -/
@[req "REQ-36423-8.3.8.2-001" "REQ-36423-8.3.8.2-002" "REQ-36423-8.3.8.3-001"
  "REQ-36423-8.3.8.3-002"]
def evaluateMobilityChange (low high : Int) (canComplete sendRange : Bool) (proposed : Int) :
    MobilityAnswer :=
  if low ≤ proposed ∧ proposed ≤ high ∧ canComplete = true then .acknowledge proposed
  else .failure (if sendRange then some (low, high) else none)

theorem evaluateMobilityChange_accept (l h p x : Int) (c r : Bool)
    (hx : evaluateMobilityChange l h c r p = .acknowledge x) : l ≤ x ∧ x ≤ h := by
  unfold evaluateMobilityChange at hx
  split at hx
  · rename_i hc
    cases hx
    exact ⟨hc.1, hc.2.1⟩
  · cases hx

/-! ## Radio Link Failure Indication and Handover Report -/

/-- `RLF INDICATION`. -/
structure RlfIndication where
  failureCellPci : Nat
  reestablishmentCell : Nat
  cRnti : Nat
  shortMacI : Option Nat := none
  rlfReport : Option Nat := none
  nbIotRlfReport : Option Nat := none
  rrcSetupIndicator : Bool := false
  reestablishmentIndicator : Bool := false
  deriving DecidableEq, Repr

/-- When eNB2 sends the indication: after a re-establishment attempt or an RLF report, when the
UE may have failed on a cell of eNB1. -/
@[req "REQ-36423-8.3.9.2-001"]
def sendRlfIndication (reestablishmentOrReport mayHaveFailedAtPeer : Bool) : Bool :=
  reestablishmentOrReport && mayHaveFailedAtPeer

/-- The indication goes from the eNB of the re-establishment or RLF report to the eNB where
the UE may have been before the failure. -/
@[req "REQ-36423-8.3.9.1-001" "REQ-36423-8.3.9.1-002"]
def rlfIndicationPath (reportingEnb previousEnb : Nat) : Nat × Nat :=
  (reportingEnb, previousEnb)

/-- With an RLF report after a successful re-establishment, the re-establishment cell is the one
where it succeeded. -/
@[req "REQ-36423-8.3.9.2-004" "REQ-36423-8.3.9.2-009" "REQ-36423-8.3.9.2-003"
  "REQ-36423-8.3.9.2-008"]
def rlfAfterReestablishment (i : RlfIndication) (successCell : Nat) : RlfIndication :=
  if i.rlfReport.isSome || i.nbIotRlfReport.isSome then
    { i with reestablishmentCell := successCell }
  else i

theorem rlfAfterReestablishment_cell (i : RlfIndication) (s : Nat) (h : i.rlfReport.isSome) :
    (rlfAfterReestablishment i s).reestablishmentCell = s := by
  simp [rlfAfterReestablishment, h]

/-- What eNB1 reads from the indication: with the RRC Conn Setup Indicator the failure cell,
re-establishment cell, C-RNTI and ShortMAC-I are ignored. -/
@[req "REQ-36423-8.3.9.2-006" "REQ-36423-8.3.9.2-005" "REQ-36423-8.3.9.2-002"
  "REQ-36423-8.3.9.2-007"]
def usedIdentification (i : RlfIndication) : Option (Nat × Nat × Nat × Option Nat) :=
  if i.rrcSetupIndicator then none
  else some (i.failureCellPci, i.reestablishmentCell, i.cRnti, i.shortMacI)

theorem usedIdentification_setup (i : RlfIndication) (h : i.rrcSetupIndicator = true) :
    usedIdentification i = none := by
  simp [usedIdentification, h]

/-- `Handover Report Type`. -/
inductive ReportType where
  | tooLate
  | tooEarly
  | wrongCell
  | interRatPingPong
  | interSystemPingPong
  deriving DecidableEq, Repr

/-- `HANDOVER REPORT`. -/
structure HandoverReport where
  reportType : ReportType
  mobilityInformation : Option Nat := none
  sourceCRnti : Option Nat := none
  rlfReport : Option Nat := none
  reestablishmentCell : Option Nat := none
  utranTargetCell : Option Nat := none
  ngRanTargetCell : Option Nat := none
  deriving DecidableEq, Repr

/-- eNB1 includes the UE related information that it has: the mobility information when it was
sent for this handover, the source C-RNTI and a received RLF report. -/
@[req "REQ-36423-8.3.10.2-001" "REQ-36423-8.3.10.2-002" "REQ-36423-8.3.10.2-003"
  "REQ-36423-8.3.10.2-004"]
def buildReport (t : ReportType) (mobilityFromPeer cRnti rlf : Option Nat) : HandoverReport :=
  { reportType := t, mobilityInformation := mobilityFromPeer, sourceCRnti := cRnti,
    rlfReport := rlf }

/-- The IEs a report of each type must carry. -/
@[req "REQ-36423-8.3.10.2-005" "REQ-36423-8.3.10.2-006" "REQ-36423-8.3.10.2-007"]
def reportWellFormed (r : HandoverReport) : Bool :=
  match r.reportType with
  | .wrongCell => r.reestablishmentCell.isSome
  | .interRatPingPong => r.utranTargetCell.isSome
  | .interSystemPingPong => r.ngRanTargetCell.isSome
  | _ => true

/-! ## Retrieve UE Context -/

/-- The identification of `RETRIEVE UE CONTEXT REQUEST`. -/
structure RetrieveRequest where
  resumeId : Option Nat := none
  cRnti : Option Nat := none
  shortMacI : Nat
  failureCellPci : Nat
  newCell : Nat
  newPlmn : Nat
  deriving DecidableEq, Repr

/-- The UE contexts of the old eNB. -/
structure StoredUe where
  resumeId : Nat
  cRnti : Nat
  shortMacI : Nat
  pci : Nat
  servingPlmn : Nat
  equivalentPlmns : List Nat := []
  deriving DecidableEq, Repr

/-- The old eNB identifies the context by the C-RNTI, ignoring the resume ID, or else by the
resume ID, and verifies it with the ShortMAC-I and failure cell PCI. -/
@[req "REQ-36423-8.3.13.2-001" "REQ-36423-8.3.13.2-003" "REQ-36423-8.3.13.3-001"]
def identify (contexts : List StoredUe) (r : RetrieveRequest) : Option StoredUe :=
  contexts.find? (fun u =>
    (match r.cRnti with
      | some c => u.cRnti == c
      | none => r.resumeId == some u.resumeId) &&
    u.shortMacI == r.shortMacI && u.pci == r.failureCellPci)

theorem identify_ignores_resumeId (l : List StoredUe) (r : RetrieveRequest) (c : Nat)
    (h : r.cRnti = some c) (i j : Option Nat) :
    identify l { r with resumeId := i } = identify l { r with resumeId := j } := by
  simp [identify, h]

/-- A new serving PLMN replaces the stored one, which moves to the equivalent PLMN list. -/
@[req "REQ-36423-8.3.13.2-005"]
def movePlmn (u : StoredUe) (newPlmn : Nat) : StoredUe :=
  if newPlmn == u.servingPlmn then u
  else { u with servingPlmn := newPlmn, equivalentPlmns := u.servingPlmn :: u.equivalentPlmns }

theorem movePlmn_serving (u : StoredUe) (p : Nat) : (movePlmn u p).servingPlmn = p := by
  unfold movePlmn
  split
  · rename_i h
    exact (beq_iff_eq.mp h).symm
  · rfl

/-- The GUMMEI of the response is one of the source MME node. -/
@[req "REQ-36423-8.3.13.2-004" "REQ-36423-8.3.13.2-008" "REQ-36423-8.3.13.2-002"]
def responseGummei (sourceMme : List Nat) (chosen : Option Nat) : Option Nat :=
  chosen.filter sourceMme.contains

/-- What the new eNB stores from the response, as at handover, when it supports the
feature. -/
@[req "REQ-36423-8.3.13.2-006" "REQ-36423-8.3.13.2-007" "REQ-36423-8.3.13.2-011"
  "REQ-36423-8.3.13.2-012"]
theorem retrieve_stores (sup : HoFeature → Bool) (i : HoIes) (h : ∀ f, sup f = true) :
    (storeContext sup i).sidelinkAmbr = i.sidelinkAmbr ∧
    (storeContext sup i).aerialSubscription = i.aerialSubscription ∧
    (storeContext sup i).nrSidelinkAmbr = i.nrSidelinkAmbr ∧
    ((storeContext sup i).nrV2xAuthorized ↔ i.nrV2xAuthorized ≠ []) := by
  simp [storeContext, FiveGLean.TS36423.Mobility.kept, h]

/-- PC5 QoS, the radio capability ID, the IMS fallback indication and the source forwarding
address. -/
@[req "REQ-36423-8.3.13.2-013" "REQ-36423-8.3.13.2-014" "REQ-36423-8.3.13.2-015"
  "REQ-36423-8.3.13.2-016"]
theorem retrieve_stores_more (sup : HoFeature → Bool) (i : HoIes) (h : ∀ f, sup f = true) :
    (storeContext sup i).pc5Qos = i.pc5Qos ∧
    (storeContext sup i).radioCapabilityId = i.radioCapabilityId ∧
    (storeContext sup i).imsVoiceFallback = i.imsVoiceFallback ∧
    (storeContext sup i).sourceDlForwardingIp = i.sourceDlForwardingIp := by
  simp [storeContext, FiveGLean.TS36423.Mobility.kept, h]

/-- Header compression of a retrieved E-RAB: none for a non IP bearer, the Ethernet type taken
into account when supported. -/
@[req "REQ-36423-8.3.13.2-009" "REQ-36423-8.3.13.2-010"]
def retrievedCompression (supported nonIp ethernet : Bool) : Bool × Bool :=
  (!nonIp, ethernet && supported)

/-! ## Data Forwarding Address Indication -/

/-- `CPC Data Forwarding Indicator`. -/
inductive CpcForwarding where
  | triggered
  | earlyStop
  | coordinationOnly
  deriving DecidableEq, Repr

/-- `DATA FORWARDING ADDRESS INDICATION`. -/
structure ForwardingIndication where
  choDc : Bool := false
  /-- `CHO DC Early Data Forwarding Indicator` set to "stop". -/
  choStopEarly : Bool := false
  cpc : Option CpcForwarding := none
  /-- `CHO MR-DC Indicator` set to "coordination-only". -/
  choCoordinationOnly : Bool := false
  sgnbUeId : Option Nat := none
  newEnbUeId : Option Nat := none
  deriving DecidableEq, Repr

/-- The forwarding behaviour of the SeNB or en-gNB. -/
structure ForwardingState where
  conditionalHandover : Bool := false
  conditionalPscellChange : Bool := false
  earlyForwarding : Bool := false
  deriving DecidableEq, Repr

/-- The SeNB's or en-gNB's handling of the indication, if it supports the IEs. -/
@[req "REQ-36423-8.3.15.2-001" "REQ-36423-8.3.15.2-002" "REQ-36423-8.3.15.2-003"
  "REQ-36423-8.3.15.2-004"]
def onForwardingIndication (supported : Bool) (m : ForwardingIndication)
    (s : ForwardingState) : ForwardingState :=
  if !supported then s
  else
    let s := if m.choDc then { s with conditionalHandover := true } else s
    let s := if m.cpc == some .triggered then { s with conditionalPscellChange := true } else s
    if m.choStopEarly || m.cpc == some .earlyStop then { s with earlyForwarding := false } else s

theorem early_stop (m : ForwardingIndication) (s : ForwardingState) (h : m.choStopEarly = true) :
    (onForwardingIndication true m s).earlyForwarding = false := by
  simp [onForwardingIndication, h]

/-- In EN-DC the MeNB identifies the UE with the SgNB UE X2AP ID, and the New eNB UE X2AP ID is
ignored. -/
@[req "REQ-36423-8.3.15.2-005"]
def forwardingUeId (m : ForwardingIndication) : Option Nat := m.sgnbUeId

/-- With "coordination-only", an executed SCG reconfiguration leads the SeNB or en-gNB to
initiate a modification to inform the MeNB. -/
@[req "REQ-36423-8.3.15.2-006"]
def mustInformMnb (supported : Bool) (m : ForwardingIndication) (scgReconfigured : Bool) : Bool :=
  supported && (m.choCoordinationOnly || m.cpc == some .coordinationOnly) && scgReconfigured

/-! ## Access and Mobility Indication, RACH Indication -/

/-- The en-gNB that eNB2 forwards the RA report to, identified by the PSCell list
container. -/
@[req "REQ-36423-8.3.16.2-001"]
def raReportTarget (psCells : List (Nat × Nat)) (cell : Nat) : Option Nat := psCells.lookup cell

/-- The MeNB may fetch the RA report from the UE after a `RACH INDICATION`. -/
@[req "REQ-36423-8.3.17.2-001"]
def fetchRaReport (wantsReport ueConnected : Bool) : Bool := wantsReport && ueConnected

end FiveGLean.TS36423.Global
