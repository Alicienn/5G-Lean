/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38305.NrMethods

/-!
# TS 38.305 clause 8.15: sidelink positioning methods (SL-RTT, SL-AoA, SL-TDOA, SL-TOA)

The single-sided and double-sided SL-RTT, the limit of four measurements per SL-PRS
transmission or reception, the assistance data and location information transfers over SLPP
between two endpoints, and their tables.

Main properties: `not_provided_assumed_unsupported`, `unsolicited_only_available`,
`sync_iff_timing_difference` and `estimates_only_computed`.
-/

namespace FiveGLean.TS38305.Sidelink

open FiveGLean.Spec
open FiveGLean.TS38305.Transactions (InfoRequest serve assumedUnsupported serve_partition)

/-- The sidelink positioning methods of clause 8.15. -/
inductive SlMethod where
  | rtt
  | aoa
  | tdoa
  | toa
  deriving DecidableEq, Repr

/-! ## SL-RTT -/

/-- Whether the pair of UEs exchanges SL-PRS once or multiple times. -/
inductive Sided where
  | single
  | double
  deriving DecidableEq, Repr

/-- SL-PRS transmitted and received once is a single-sided RTT, multiple times a double-sided
one. -/
@[req "REQ-38305-8.15.2.1-001"]
def sided (exchanges : Nat) : Sided := if exchanges ≤ 1 then .single else .double

/-- A reported SL Rx-Tx time difference refers to one SL-PRS transmission and one reception. -/
structure RxTx where
  transmission : Nat
  reception : Nat
  deriving DecidableEq, Repr

/-- A report has at most four different receptions for one transmission and at most four
different transmissions for one reception. -/
@[req "REQ-38305-8.15.2.1-002"]
def reportOk (r : List RxTx) : Bool :=
  r.all (fun m =>
    decide (((r.filter (·.transmission == m.transmission)).map (·.reception)).eraseDups.length
      ≤ 4) &&
    decide (((r.filter (·.reception == m.reception)).map (·.transmission)).eraseDups.length
      ≤ 4))

/-- Five receptions of one transmission are too many. -/
theorem five_receptions_refused :
    reportOk [⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩] = false := by
  decide

/-- Four of each, in both directions, is accepted. -/
theorem four_each_accepted :
    reportOk [⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩] = true := by
  decide

/-! ## Assistance data transfer (8.15.x.2.2) -/

/-- The information elements of the SL assistance data tables. -/
inductive Assist where
  | applicationLayerId
  | sequenceId
  | anchorLocation
  | txArpLocation
  | txInfo
  | txArpAssociation
  | expectedAoa
  | anchorSynchronization
  deriving DecidableEq, Repr

/-- The information every SL method may transfer. -/
def commonAssist : List Assist :=
  [.applicationLayerId, .sequenceId, .anchorLocation, .txArpLocation, .txInfo,
    .txArpAssociation]

/-- Table 8.15.2.2.2-1: SL-RTT assistance data. -/
@[req "REQ-38305-8.15.2.2.2-002" "REQ-38305-8.15.2.2.2-004"]
def rttAssist : List Assist := commonAssist

/-- Table 8.15.3.2.2-1: SL-AoA assistance data. -/
@[req "REQ-38305-8.15.3.2.2-002" "REQ-38305-8.15.3.2.2-004"]
def aoaAssist : List Assist := commonAssist ++ [.expectedAoa]

/-- Table 8.15.4.2.2-1: SL-TDOA assistance data. -/
@[req "REQ-38305-8.15.4.2.2-002" "REQ-38305-8.15.4.2.2-004"]
def tdoaAssist : List Assist := commonAssist ++ [.anchorSynchronization]

/-- Table 8.15.5.2.2-1: SL-TOA assistance data. -/
@[req "REQ-38305-8.15.5.2.2-002" "REQ-38305-8.15.5.2.2-004"]
def toaAssist : List Assist := commonAssist ++ [.anchorSynchronization]

/-- The table of a method. -/
def assistTable : SlMethod → List Assist
  | .rtt => rttAssist
  | .aoa => aoaAssist
  | .tdoa => tdoaAssist
  | .toa => toaAssist

/-- Anchor synchronisation is given exactly for the methods based on time differences between
anchors. -/
theorem sync_iff_timing_difference (m : SlMethod) :
    .anchorSynchronization ∈ assistTable m ↔ m = .tdoa ∨ m = .toa := by
  cases m <;> decide

/-- Endpoint A names the assistance data of the method it wants in an SLPP Request Assistance
Data; only items of the method's table are asked. -/
@[req "REQ-38305-8.15.2.2.2-001" "REQ-38305-8.15.3.2.2-001" "REQ-38305-8.15.4.2.2-001"
  "REQ-38305-8.15.5.2.2-001"]
def requestAssistance (m : SlMethod) (wanted : List Assist) : InfoRequest Assist :=
  { items := wanted.filter (fun i => (assistTable m).contains i) }

/-- Endpoint A assumes what it asked for and did not get is unsupported or not available at
Endpoint B, and nothing else. -/
@[req "REQ-38305-8.15.2.2.2-003" "REQ-38305-8.15.3.2.2-003" "REQ-38305-8.15.4.2.2-003"
  "REQ-38305-8.15.5.2.2-003"]
theorem not_provided_assumed_unsupported (m : SlMethod) (wanted atB : List Assist)
    (x : Assist) (h : x ∈ (requestAssistance m wanted).items) :
    (x ∈ serve atB (requestAssistance m wanted) ∨
      x ∈ assumedUnsupported (requestAssistance m wanted)
        (serve atB (requestAssistance m wanted))) ∧
    ¬(x ∈ serve atB (requestAssistance m wanted) ∧
      x ∈ assumedUnsupported (requestAssistance m wanted)
        (serve atB (requestAssistance m wanted))) :=
  serve_partition atB _ x h

/-! ## Location information transfer (8.15.x.2.3) -/

/-- The measurement related requests of the SL request tables. -/
inductive MeasurementRequest where
  | arpInformation
  | losNlosIndicator
  | rsrp
  | rsrpp
  | additionalPaths
  | txTimeInfo
  | multipleRxTx
  | multipleArpIds
  | txTimeStamp
  | angleOfArrival
  | angleCoordinateSystem
  deriving DecidableEq, Repr

/-- The requests common to all SL methods. -/
def commonRequests : List MeasurementRequest :=
  [.arpInformation, .losNlosIndicator, .rsrp, .rsrpp, .additionalPaths, .multipleArpIds]

/-- The requested measurement information of the request tables (8.15.x.2.3-1). -/
@[req "REQ-38305-8.15.2.2.3-005" "REQ-38305-8.15.3.2.3-005" "REQ-38305-8.15.4.2.3-005"
  "REQ-38305-8.15.5.2.3-005"]
def requestTable : SlMethod → List MeasurementRequest
  | .rtt => commonRequests ++ [.txTimeInfo, .multipleRxTx, .txTimeStamp]
  | .aoa => commonRequests ++ [.angleOfArrival, .angleCoordinateSystem]
  | .tdoa | .toa => commonRequests

/-- Every SL method may be asked for the common measurement information. -/
theorem common_requests (m : SlMethod) : ∀ r ∈ commonRequests, r ∈ requestTable m := by
  cases m <;> decide

/-- What is in an SLPP location information result. -/
inductive Result where
  | locationEstimate
  | rangeEstimate
  | directionEstimate
  | velocityEstimate
  | measurements
  deriving DecidableEq, Repr

/-- The result tables (8.15.x.2.3-2): what Endpoint B sends when the SL Target UE is assisted
(`computing = false`) or computes. -/
@[req "REQ-38305-8.15.2.2.3-006" "REQ-38305-8.15.3.2.3-006" "REQ-38305-8.15.4.2.3-006"
  "REQ-38305-8.15.5.2.3-006"]
def resultTable (m : SlMethod) (computing : Bool) : List Result :=
  if computing then
    [.locationEstimate, .velocityEstimate] ++
      (match m with
        | .rtt => [.rangeEstimate]
        | .aoa => [.directionEstimate]
        | _ => [])
  else [.measurements]

/-- Estimates are sent only by a computing UE, measurements only by an assisted one. -/
theorem estimates_only_computed (m : SlMethod) (c : Bool) :
    .measurements ∈ resultTable m c ↔ c = false := by
  cases m <;> cases c <;> decide

/-- An SLPP Request Location Information of Endpoint A: the measurements it wants among those of
the method, and whether periodic reports are wanted. -/
structure LocationRequest where
  wanted : List MeasurementRequest
  periodicReports : Nat := 0
  deriving DecidableEq, Repr

/-- Endpoint A may send a request with the measurements of the method it needs. -/
@[req "REQ-38305-8.15.2.2.3-001" "REQ-38305-8.15.3.2.3-001" "REQ-38305-8.15.4.2.3-001"
  "REQ-38305-8.15.5.2.3-001"]
def requestLocation (m : SlMethod) (wanted : List MeasurementRequest) (periodic : Nat) :
    LocationRequest :=
  { wanted := wanted.filter (fun w => (requestTable m).contains w), periodicReports := periodic }

/-- Endpoint B may send a Provide Location Information without a request. -/
@[req "REQ-38305-8.15.2.2.3-002" "REQ-38305-8.15.3.2.3-002" "REQ-38305-8.15.4.2.3-002"
  "REQ-38305-8.15.5.2.3-002"]
def provideUnsolicited {α : Type} (alreadyAvailable : List α) : Option (List α) :=
  if alreadyAvailable.isEmpty then none else some alreadyAvailable

/-- An unsolicited message carries only results Endpoint B already has, and it is not sent when
there is none. -/
@[req "REQ-38305-8.15.2.2.3-003" "REQ-38305-8.15.3.2.3-003" "REQ-38305-8.15.4.2.3-003"
  "REQ-38305-8.15.5.2.3-003"]
theorem unsolicited_only_available {α : Type} (a msg : List α)
    (h : provideUnsolicited a = some msg) : msg = a ∧ a ≠ [] := by
  cases a with
  | nil => simp [provideUnsolicited] at h
  | cons x t =>
    simp only [provideUnsolicited, List.isEmpty_cons] at h
    exact ⟨(Option.some.inj h).symm, List.cons_ne_nil x t⟩

/-- Endpoint B may send additional Provide Location Information messages, as many as the
periodic reporting criteria of the request ask for. -/
@[req "REQ-38305-8.15.2.2.3-004" "REQ-38305-8.15.3.2.3-004" "REQ-38305-8.15.4.2.3-004"
  "REQ-38305-8.15.5.2.3-004"]
def additionalProvides {α : Type} (r : LocationRequest) (measure : Nat → List α) :
    List (List α) :=
  (List.range r.periodicReports).map measure

/-- No additional message without a periodic criterion, and otherwise the number asked. -/
theorem additional_count {α : Type} (r : LocationRequest) (measure : Nat → List α) :
    (additionalProvides r measure).length = r.periodicReports := by
  simp [additionalProvides]

end FiveGLean.TS38305.Sidelink
