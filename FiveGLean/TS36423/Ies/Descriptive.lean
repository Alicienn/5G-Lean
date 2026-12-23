/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.EnDc.Contents
import FiveGLean.TS36423.EnDc.Interface

/-!
# Informative sentences of the IE tables (TS 36.423 clauses 9.1 and 9.2)

What an IE is for, who may send it and how large a value may be.
-/

namespace FiveGLean.TS36423.Ies

open FiveGLean.TS36423.EnDc (ServedCell ScgFailureTransfer Integrity)

/-! ## Who may send an IE -/

/-- The direction of the *Conditional PSCell Change* IEs. -/
inductive CpcIe where
  | requestToTarget
  | updateToSource
  | requestAckFromTarget
  | requiredFromTarget
  deriving DecidableEq, Repr

/-- The role of the en-gNB the message concerns. -/
inductive Peer where
  | source
  | target
  deriving DecidableEq, Repr

/-- The IE may be sent to the target en-gNB, to the source one, or from the target one. -/
@[req "REQ-36423-9.1.4.5-001" "REQ-36423-9.1.4.5-003" "REQ-36423-9.1.4.6-002"
  "REQ-36423-9.1.4.8-001"]
def CpcIe.peer : CpcIe → Peer
  | .requestToTarget | .requestAckFromTarget | .requiredFromTarget => .target
  | .updateToSource => .source

/-! ## Maximum numbers -/

/-- The number of PSCells the target prepares stays within the maximum given. -/
@[req "REQ-36423-9.1.4.1-001" "REQ-36423-9.1.4.5-002" "REQ-36423-9.1.4.17-003"]
def preparedPsCells (maximum : Nat) (candidates : List Nat) : List Nat := candidates.take maximum

theorem preparedPsCells_le (m : Nat) (c : List Nat) : (preparedPsCells m c).length ≤ m :=
  List.length_take_le m c

/-- The NR cells aggregated with the serving cell in a resource status report. -/
@[req "REQ-36423-9.1.2.14-001"]
def aggregatedCells (maximum : Nat) (cells : List Nat) : List Nat := cells.take maximum

/-! ## What IEs contain -/

/-- A replacing cell, given by its E-UTRAN Cell Global Identifier, may take over all or part of
the coverage of the cell to be modified. -/
@[req "REQ-36423-9.1.2.8-001"]
def replacingCoverage (modified replacing : List Nat) : List Nat :=
  modified.filter replacing.contains


/-- The served cell information carries what a neighbour may need for the X2 interface. -/
@[req "REQ-36423-9.2.8-001" "REQ-36423-9.2.98-001" "REQ-36423-9.2.110-001"]
def neighbourInformation (cell : ServedCell) : Nat × List Nat := (cell.cgi, cell.neighbours)

/-- With the 5GS tracking area information present, the NR cell may be assumed to provide 5GS
service and to be an inter-system handover target candidate. -/
@[req "REQ-36423-9.2.110-002"]
def interSystemCandidate (fiveGsInformation : Option Nat) : Bool := fiveGsInformation.isSome

/-- *Location Reporting Information* says how the location is reported: the event and the area. -/
structure LocationReportingInformation where
  event : Nat
  reportArea : Nat
  deriving DecidableEq, Repr

@[req "REQ-36423-9.2.21-001"]
def howToReport (i : LocationReportingInformation) : Nat × Nat := (i.event, i.reportArea)

/-- *Last Visited Cell Information* may hold cell specific information of the radio access
technology of the cell. -/
@[req "REQ-36423-9.2.39-001"]
def lastVisitedCell (cell : Nat) (specific : Option Nat) : Nat × Option Nat := (cell, specific)

/-- *Cell Assistance Information* may be refined by the receiver. -/
@[req "REQ-36423-9.2.115-001"]
def refineAssistance (previous update : List Nat) : List Nat :=
  if update.isEmpty then previous else update

/-- A *Protected E-UTRA Resource* pattern may comprise several control signals. -/
@[req "REQ-36423-9.2.125-001"]
def patternSignals (pattern : List Nat) : Nat := pattern.length

/-- *Desired Activity Notification Level* says on what level activity is notified. -/
inductive NotificationLevel where
  | none
  | erab
  | userEquipment
  deriving DecidableEq, Repr

@[req "REQ-36423-9.2.141-001"]
def notifiesPerBearer (l : NotificationLevel) : Bool := l == .erab

/-- *Security Indication* says whether UP integrity protection shall apply, should apply or
shall not apply. -/
@[req "REQ-36423-9.2.181-001"]
def integrityMayBeSkipped : Integrity → Bool
  | .required => false
  | .preferred | .notNeeded => true

/-- The `SCG FAILURE TRANSFER` message: its sender and the reason, a root cause in another
node. -/
@[req "REQ-36423-9.1.4.34-001"]
def scgFailureRootCause (m : ScgFailureTransfer) : Option Nat × Option Nat :=
  (m.sourceCell, m.failedCell)

/-! ## IEs ignored on reception -/

/-- The PDCP SN lengths that the SgNB modification messages can carry. -/
structure SnLengths where
  uplink : Option Nat
  downlink : Option Nat
  deriving DecidableEq, Repr

/-- What the en-gNB keeps of the PDCP SN lengths it receives: nothing. -/
@[req "REQ-36423-9.1.4.5-007" "REQ-36423-9.1.4.5-008" "REQ-36423-9.1.4.9-001"
  "REQ-36423-9.1.4.9-002"]
def snLengthsKeptByEnGnb (_received : SnLengths) : SnLengths := ⟨none, none⟩

/-- What the MeNB keeps of the PDCP SN lengths it receives: nothing. -/
@[req "REQ-36423-9.1.4.6-006" "REQ-36423-9.1.4.6-007" "REQ-36423-9.1.4.8-002"
  "REQ-36423-9.1.4.8-003"]
def snLengthsKeptByMenb (_received : SnLengths) : SnLengths := ⟨none, none⟩

/-- Ignored values have no effect on either receiver. -/
theorem snLengths_ignored (a b : SnLengths) :
    snLengthsKeptByEnGnb a = snLengthsKeptByEnGnb b ∧
      snLengthsKeptByMenb a = snLengthsKeptByMenb b := ⟨rfl, rfl⟩

end FiveGLean.TS36423.Ies
