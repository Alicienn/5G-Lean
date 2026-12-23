/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37355.Gnss
import FiveGLean.TS37355.Otdoa

/-!
# TS 37.355 clauses 6.5.3 to 6.5.9: E-CID, TBS, sensors, WLAN, Bluetooth and NR E-CID

The information elements of each method can carry an error reason instead of data. The rules
about which fields are included, saturations, legacy field values and error details follow.
-/

namespace FiveGLean.TS37355.Methods

open FiveGLean.Spec

/-! ## Error reasons -/

/-- An element of a positioning method: its data, or the reason why there is none. -/
structure Element (α : Type) where
  data : Option α := none
  errorReason : Option String := none
  deriving Repr

/-- An element reporting a failure. -/
def Element.failed {α : Type} (reason : String) : Element α := { errorReason := some reason }

@[req "REQ-37355-6.5.1.1-001" "REQ-37355-6.5.1.4-001" "REQ-37355-6.5.2.1-001"
  "REQ-37355-6.5.2.5-001"]
abbrev OtdoaGnssElement (α : Type) := Element α

@[req "REQ-37355-6.5.3.1-001" "REQ-37355-6.5.4.1-001" "REQ-37355-6.5.4.7-001"
  "REQ-37355-6.5.5.1-001"]
abbrev EcidTbsSensorElement (α : Type) := Element α

@[req "REQ-37355-6.5.5.7-001" "REQ-37355-6.5.6.1-001" "REQ-37355-6.5.6.7-001"
  "REQ-37355-6.5.7.1-001"]
abbrev SensorWlanBtElement (α : Type) := Element α

@[req "REQ-37355-6.5.7.7-001" "REQ-37355-6.5.9.1-001" "REQ-37355-6.5.10.1-001"
  "REQ-37355-6.5.10.3-001"]
abbrev BtNrElement (α : Type) := Element α

@[req "REQ-37355-6.5.11.1-001" "REQ-37355-6.5.11.3-001" "REQ-37355-6.5.12.1-001"
  "REQ-37355-6.5.12.3-001"]
abbrev NrAodRttElement (α : Type) := Element α

@[req "REQ-37355-6.5.13.1-001" "REQ-37355-6.5.13.3-001"]
abbrev NrAimlElement (α : Type) := Element α

/-- A response to a request may carry the error information of the method. -/
@[req "REQ-37355-6.5.6.7-002" "REQ-37355-6.5.7.7-002"]
def answerWithError {α : Type} (requested : Bool) (e : Element α) : Option String :=
  if requested then e.errorReason else none

/-! ## Error details -/

/-- A cause "not all requested measurements are possible" comes with the list of those that were
not. -/
structure PartialError where
  notPossible : List String
  deriving Repr

def partialError (requested possible : List String) : Option PartialError :=
  let missing := requested.filter (!possible.contains ·)
  if missing.isEmpty then none else some ⟨missing⟩

@[req "REQ-37355-6.5.3.6-001" "REQ-37355-6.5.3.6-002" "REQ-37355-6.5.6.6-002"
  "REQ-37355-6.5.6.6-003"]
def ecidWlanError (requested possible : List String) : Option PartialError :=
  partialError requested possible

@[req "REQ-37355-6.5.7.6-001" "REQ-37355-6.5.7.6-002" "REQ-37355-6.5.9.6-001"
  "REQ-37355-6.5.9.6-002"]
def btNrError (requested possible : List String) : Option PartialError :=
  partialError requested possible

/-- A server includes the specific error indications that apply. -/
@[req "REQ-37355-6.5.6.6-001"]
def serverIndications (applicable : List String) : List String := applicable

theorem partialError_none_iff (r p : List String) :
    partialError r p = none ↔ ∀ x ∈ r, x ∈ p := by
  unfold partialError
  dsimp only
  split
  · rename_i h
    simpa [List.filter_eq_nil_iff] using h
  · rename_i h
    constructor
    · exact fun h => by cases h
    · intro hx
      exact absurd (by simpa [List.filter_eq_nil_iff] using hx) h

/-! ## E-CID (6.5.3) -/

/-- What a target measured in the cells around it. -/
structure EcidContext where
  primaryOnly : Bool
  primaryIsEutraOrNbIot : Bool
  ecgi : Option Nat := none
  sfn : Option Nat := none
  hyperSfn : Option Nat := none
  deriving Repr

/-- The primary cell results field is omitted when only the primary cell is measured (it is then
in the list of results), and when the primary cell is not E-UTRA or NB-IoT. -/
@[req "REQ-37355-6.5.3.2-001" "REQ-37355-6.5.3.2-002"]
def primaryCellResultsPresent (c : EcidContext) : Bool :=
  !c.primaryOnly && c.primaryIsEutraOrNbIot

/-- The global identity and the frame numbers are given when they could be determined at the time
of the measurement. -/
@[req "REQ-37355-6.5.3.2-003" "REQ-37355-6.5.3.2-005" "REQ-37355-6.5.3.2-008"]
def measuredCellFields (c : EcidContext) : Option Nat × Option Nat × Option Nat :=
  (c.ecgi, c.sfn, c.hyperSfn)

/-- With an extended carrier number the legacy field takes its maximum, and with extended RSRP
and RSRQ results the legacy ones take their fixed values. -/
@[req "REQ-37355-6.5.3.2-004"]
def arfcnFields (maxEarfcn arfcn : Nat) : Nat × Option Nat := Gnss.earfcnFields maxEarfcn arfcn

@[req "REQ-37355-6.5.3.2-006"]
def legacyRsrp (extended : Option Int) (value : Nat) : Nat :=
  if extended.isSome then 0 else value

@[req "REQ-37355-6.5.3.2-007"]
def legacyRsrq (extended : Option Int) (value : Nat) (atLeast : Bool) : Nat :=
  if extended.isSome then (if atLeast then 34 else 0) else value

theorem legacyRsrq_extended (e : Int) (v : Nat) (b : Bool) :
    legacyRsrq (some e) v b = 0 ∨ legacyRsrq (some e) v b = 34 := by
  cases b <;> simp [legacyRsrq]

/-- A server that has no LPP cannot expect the UE receive-transmit time difference through RRC
signalling. -/
@[req "REQ-37355-6.5.3.4-001"]
def rrcMayReportRxTx (targetSupportsLpp : Bool) : Bool := targetSupportsLpp

@[req "REQ-37355-6.5.3.4-002"]
def rxTxTddField (ueRxTxSupported tddSupport : Bool) : Option Bool :=
  if ueRxTxSupported then some tddSupport else none

/-- Without the field, neither periodic nor triggered reporting is assumed supported. -/
@[req "REQ-37355-6.5.3.4-003" "REQ-37355-6.5.3.4-004" "REQ-37355-6.5.4.4-002"
  "REQ-37355-6.5.5.4-002"]
def reportingModeSupported (field : Option Bool) : Bool := Otdoa.periodicSupported field

@[req "REQ-37355-6.5.6.4-001" "REQ-37355-6.5.7.4-001"]
def wlanBtPeriodicSupported (field : Option Bool) : Bool := Otdoa.periodicSupported field

/-! ## TBS, sensors (6.5.4, 6.5.5) -/

/-- A measurement time is a UTC time of the form YYMMDDhhmmssZ. -/
@[req "REQ-37355-6.5.4.2-001" "REQ-37355-6.5.5.2-001" "REQ-37355-6.5.6.2-001"
  "REQ-37355-6.5.7.2-001"]
def measurementTime (yy mm dd h mi s : Fin 100) : String := Common.utcTime yy mm dd h mi s

/-- The reported signal strength of an MBS beacon stays between -130 and -30 dBm. -/
@[req "REQ-37355-6.5.4.2-002" "REQ-37355-6.5.4.2-003"]
def beaconRssi (dbm : Int) : Int := max (-130) (min (-30) dbm)

theorem beaconRssi_range (d : Int) : -130 ≤ beaconRssi d ∧ beaconRssi d ≤ -30 := by
  unfold beaconRssi
  omega

theorem beaconRssi_exact (d : Int) (h : -130 ≤ d) (h' : d ≤ -30) : beaconRssi d = d := by
  unfold beaconRssi
  omega

/-- The server may let the target ask for assistance data, and list additional measurements when
signal measurements are requested. -/
@[req "REQ-37355-6.5.4.3-001" "REQ-37355-6.5.5.3-001" "REQ-37355-6.5.6.3-001"]
def mayRequestData (available : Bool) : Bool := available

@[req "REQ-37355-6.5.4.3-002"]
def additionalMbsMeasurements (mbsSgnMeasListReq : Bool) (wanted : List String) : List String :=
  if mbsSgnMeasListReq then wanted else []

@[req "REQ-37355-6.5.4.4-001" "REQ-37355-6.5.4.4-003" "REQ-37355-6.5.5.4-001"]
def assistanceSupportField {α : Type} (supports : Bool) (value : α) : Option α :=
  if supports then some value else none

/-- Motion information may come from motion sensors, together with OTDOA measurements. -/
@[req "REQ-37355-6.5.5.2-002" "REQ-37355-6.5.5.2-003"]
structure MotionInformation where
  sensors : List String
  includedWithOtdoa : Bool
  deriving Repr

/-- The pressure may be used when the GNSS time is not available; the reference position is not
given with the pressure validity area, and is ignored if it is. -/
@[req "REQ-37355-6.5.5.8-001"]
def usePressureValidity (gnssTimeAvailable : Bool) : Bool := !gnssTimeAvailable

@[req "REQ-37355-6.5.5.8-002"]
def referencePosition (validityArea : Option (List Nat)) (position : Option Int) : Option Int :=
  if validityArea.isSome then none else position

/-! ## WLAN and Bluetooth (6.5.6, 6.5.7) -/

/-- A device with several radios may name several serving access types at one time. -/
@[req "REQ-37355-6.5.6.2-002"]
def servingAccess (radios : List String) : List String := radios

/-- Access points are listed with the strongest signal first. -/
structure AccessPoint where
  bssid : Nat
  rssi : Int
  deriving DecidableEq, Repr

@[req "REQ-37355-6.5.6.9-001" "REQ-37355-6.5.6.9-002"]
def visibleAps (aps : List AccessPoint) : List AccessPoint :=
  aps.mergeSort fun a b => decide (b.rssi ≤ a.rssi)

theorem visibleAps_perm (aps : List AccessPoint) : (visibleAps aps).Perm aps :=
  List.mergeSort_perm ..

@[req "REQ-37355-6.5.6.9-002"]
theorem visibleAps_sorted (aps : List AccessPoint) :
    (visibleAps aps).Pairwise fun a b => b.rssi ≤ a.rssi := by
  have h := List.pairwise_mergeSort (le := fun a b : AccessPoint => decide (b.rssi ≤ a.rssi))
    (fun a b c => by simp only [decide_eq_true_eq]; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) aps
  exact h.imp fun h => of_decide_eq_true h

/-- A server that knows which data the target stored does not send them again. -/
@[req "REQ-37355-6.5.6.9-003"]
def notStored (stored available : List AccessPoint) : List AccessPoint :=
  available.filter (!stored.contains ·)

theorem notStored_disjoint (s a : List AccessPoint) (x : AccessPoint) (h : x ∈ notStored s a) :
    x ∉ s := by
  simp only [notStored, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at h
  exact h.2

/-- A device that changes its Bluetooth address during a session reports the new one. -/
@[req "REQ-37355-6.5.7.1-002"]
def onAddressChange (reported current : Nat) : Option Nat :=
  if reported = current then none else some current

/-! ## NR E-CID (6.5.9) -/

@[req "REQ-37355-6.5.9.2-001" "REQ-37355-6.5.9.2-002"]
def nrMeasuredCellFields (ncgi sfn : Option Nat) : Option Nat × Option Nat := (ncgi, sfn)

end FiveGLean.TS37355.Methods
