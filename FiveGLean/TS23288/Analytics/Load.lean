/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.Analytics.Common

/-!
# TS 23.288 clauses 6.3, 6.5 and 6.6: slice load, NF load and network performance
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-! ## Network slice load level (clause 6.3) -/

/-- A request for "Load level information": the S-NSSAI is given, the NSI ID may be. -/
structure SliceLoadRequest extends Request where
  nsiId : Option String := none

/-- A consumer NF asks the NWDAF directly, naming the S-NSSAI (and the NSI ID). -/
@[req "REQ-23288-6.3.1-001" "REQ-23288-6.3.1-002" "REQ-23288-6.3.1-003" "REQ-23288-6.3.1-004"]
def SliceLoadRequest.ok (r : SliceLoadRequest) : Bool :=
  r.toRequest.common [] && !r.snssais.isEmpty

/-- The spatial validity of an output may be a subset of the requested Area of
Interest: it never leaves it. -/
@[req "REQ-23288-6.3.3A-001" "REQ-23288-6.3.3A-002" "REQ-23288-6.3.3A-003"
  "REQ-23288-6.3.3A-004"]
def spatialValidity (requested computed : List String) : List String :=
  computed.filter requested.contains

theorem spatialValidity_subset (requested computed : List String) :
    ∀ a ∈ spatialValidity requested computed, a ∈ requested := by
  intro a ha
  have h := (List.mem_filter.mp ha).2
  simpa using h

/-- Slice load statistics reach an AF only through the NEF, under the NEF security
conditions of TS 33.501. -/
@[req "REQ-23288-6.3.3A-005"]
def sliceLoadAfPath (nefConditionsMet : Bool) : Option (List Nf) :=
  if nefConditionsMet then some [.nwdaf, .nef, .af] else none

/-- The inputs of the slice load analytics that the conditions make useful. -/
structure SliceLoadNeeds where
  oam : Bool := false
  sliceResources : Bool := false
  registeredUes : Bool := false
  pduSessions : Bool := false
  admissionCounts : Bool := false

/-- The data sources subscribed to: OAM and NRF for resource usage, AMF for
registered UEs, SMF for PDU sessions, NSACFs for the admission counts. -/
@[req "REQ-23288-6.3.4-001" "REQ-23288-6.3.4-002" "REQ-23288-6.3.4-005"
  "REQ-23288-6.3.4-006"]
def sliceLoadSources (n : SliceLoadNeeds) : List Nf :=
  (if n.oam then [.oam] else []) ++ (if n.sliceResources then [.nrf] else []) ++
    (if n.registeredUes then [.amf] else []) ++ (if n.pduSessions then [.smf] else []) ++
    (if n.admissionCounts then [.nsacf] else [])

theorem sliceLoadSources_nothing : sliceLoadSources {} = [] := rfl

/-- The number of UEs registered on a slice and, if requested, their identifiers;
`registrations` lists (UE, S-NSSAI) pairs. -/
@[req "REQ-23288-6.3.4-003" "REQ-23288-6.3.4-004"]
def registeredCount (registrations : List (String × String)) (snssai : String)
    (withIds : Bool) : Nat × List String :=
  let ues := (registrations.filter (·.2 == snssai)).map (·.1)
  (ues.length, if withIds then ues else [])

theorem registeredCount_ids (rs : List (String × String)) (s : String) :
    (registeredCount rs s true).2.length = (registeredCount rs s true).1 := by
  simp [registeredCount]

/-! ## NF load (clause 6.5) -/

/-- What the NRF and OAM know about an NF instance. -/
structure NfRecord where
  id : String
  setId : Option String := none
  type : Nf
  snssais : List String := []
  servedSupis : List String := []
  deriving DecidableEq

/-- A request for "NF load information". -/
structure NfLoadRequest extends Request where
  nfIds : List String := []
  nfSetIds : List String := []
  nfTypes : List Nf := []

/-- The request is well formed; the ordering criterion is the NF load. -/
@[req "REQ-23288-6.5.1-001" "REQ-23288-6.5.1-002" "REQ-23288-6.5.1-003"
  "REQ-23288-6.5.1-011"]
def NfLoadRequest.ok (r : NfLoadRequest) : Bool := r.toRequest.common ["NF load"]

/-- The optional filters on slice and NF type. -/
def NfLoadRequest.filters (r : NfLoadRequest) (n : NfRecord) : Bool :=
  (r.snssais.isEmpty || n.snssais.any r.snssais.contains) &&
    (r.nfTypes.isEmpty || r.nfTypes.contains n.type)

/-- The NF instances analysed. A list of instances or sets takes precedence and the
target is ignored; otherwise a SUPI selects the AMF and SMF serving that UE, filtered
by slice and NF type. -/
@[req "REQ-23288-6.5.1-004" "REQ-23288-6.5.1-006" "REQ-23288-6.5.1-016"
  "REQ-23288-6.5.1-017"]
def NfLoadRequest.selected (r : NfLoadRequest) (registry : List NfRecord) : List NfRecord :=
  if !(r.nfIds.isEmpty && r.nfSetIds.isEmpty) then
    registry.filter (fun n => r.nfIds.contains n.id || n.setId.any r.nfSetIds.contains)
  else match r.target with
    | .ues supis =>
      registry.filter (fun n => (n.type == .amf || n.type == .smf) &&
        supis.any n.servedSupis.contains && r.filters n)
    | _ => registry.filter r.filters

theorem NfLoadRequest.target_ignored (r : NfLoadRequest) (t : Target) (reg : List NfRecord)
    (h : (r.nfIds.isEmpty && r.nfSetIds.isEmpty) = false) :
    ({ r with target := t }).selected reg = r.selected reg := by
  simp [NfLoadRequest.selected, h]

@[req "REQ-23288-6.5.1-005" "REQ-23288-6.5.1-018"]
theorem NfLoadRequest.supi_serving_only (r : NfLoadRequest) (reg : List NfRecord)
    (supis : List String) (h : (r.nfIds.isEmpty && r.nfSetIds.isEmpty) = true)
    (ht : r.target = .ues supis) :
    ∀ n ∈ r.selected reg, (n.type = .amf ∨ n.type = .smf) ∧ r.filters n = true := by
  intro n hn
  simp only [NfLoadRequest.selected, h, ht, Bool.not_true, Bool.false_eq_true, ite_false,
    List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hn
  exact ⟨hn.2.1.1, hn.2.2⟩

/-- The area filter, the requested subsets and accuracies restrict the output. -/
@[req "REQ-23288-6.5.1-007" "REQ-23288-6.5.1-008" "REQ-23288-6.5.1-009"
  "REQ-23288-6.5.1-010"]
def nfLoadSubsets (r : NfLoadRequest) (available : List String) : List String :=
  if r.subsets.isEmpty then available else available.filter r.subsets.contains

/-- The reporting threshold is unique for all matching NFs: a report is due when at
least one of them reaches it. -/
@[req "REQ-23288-6.5.1-012"]
def nfLoadReportDue (threshold : Option Nat) (loads : List Nat) : Bool :=
  match threshold with
  | none => true
  | some t => loads.any (fun l => decide (t ≤ l))

theorem nfLoadReportDue_iff (t : Nat) (loads : List Nat) :
    nfLoadReportDue (some t) loads = true ↔ ∃ l ∈ loads, t ≤ l := by
  simp [nfLoadReportDue]

/-- The notification: the loads of the selected instances ordered by load, limited to
the maximum number of objects, for the period asked. -/
@[req "REQ-23288-6.5.1-013" "REQ-23288-6.5.1-014" "REQ-23288-6.5.1-015"]
def nfLoadNotification (r : NfLoadRequest) (loads : List (String × Nat)) :
    List (String × Nat) :=
  let ordered := match r.order with
    | none => loads
    | some (_, d) => orderBy (·.2) d loads
  limitObjects r.maxObjects ordered

theorem nfLoadNotification_length (r : NfLoadRequest) (n : Nat) (loads : List (String × Nat))
    (h : r.maxObjects = some n) : (nfLoadNotification r loads).length ≤ n := by
  simp only [nfLoadNotification, h]
  exact limitObjects_length_le _ _

/-- The input tables of NF load analytics for an NF type: UPFs have one more. -/
@[req "REQ-23288-6.5.2-001" "REQ-23288-6.5.2-002" "REQ-23288-6.5.2-003"]
def nfLoadInputs (type : Nf) : List String :=
  ["6.5.2-1"] ++ (if type == .upf then ["6.5.2-2"] else []) ++
    ["6.5.2-3 (OAM, MDT)", "6.5.2-5 (AF or NEF)"]

theorem upf_has_extra_input : "6.5.2-2" ∈ nfLoadInputs .upf ∧ "6.5.2-2" ∉ nfLoadInputs .amf := by
  decide

/-- How the NWDAF finds the AF holding collective behaviour data: from the NRF, by
the Collective Behaviour event ID or by the application ID. -/
@[req "REQ-23288-6.5.2-004"]
def afDiscovery (registry : List (String × List String × List String)) (event appId : String) :
    List String :=
  (registry.filter (fun af => af.2.1.contains event || af.2.2.contains appId)).map (·.1)

/-- The processing that the NWDAF may ask of the AF as event filter information, when
the operator configured it. -/
@[req "REQ-23288-6.5.2-005"]
def afProcessing (configured requested : List String) : List String :=
  requested.filter configured.contains

/-- The data used for NF load per area: the UE trajectory from the AF in addition to
MDT and collective behaviour. -/
@[req "REQ-23288-6.5.2-006"]
def areaLoadInputs (mdt collective : Bool) : List String :=
  ["6.7.2.2-2 (AF trajectory)"] ++ (if mdt then ["6.5.2-3"] else []) ++
    (if collective then ["6.5.2-5"] else [])

/-- The data collection of NF load analytics: skipped when the analytics is already
available, otherwise OAM for each targeted instance, MDT per UE and the AF. -/
@[req "REQ-23288-6.5.4-001" "REQ-23288-6.5.4-002" "REQ-23288-6.5.4-003"
  "REQ-23288-6.5.4-004"]
def nfLoadProcedure (authorised available : Bool) (instances : List String) (mdt collective : Bool) :
    List (Nf × String) :=
  if !authorised || available then []
  else instances.map (fun i => (Nf.oam, i)) ++ (if mdt then [(Nf.oam, "MDT")] else []) ++
    (if collective then [(Nf.af, "UE input data")] else [])

theorem nfLoadProcedure_skipped (instances : List String) (m c : Bool) :
    nfLoadProcedure true true instances m c = [] := rfl

/-- A report of new analytics to a subscriber: a validity period is added only to
predictions. -/
@[req "REQ-23288-6.5.4-005"]
def continuousReport (now : Int) (p : Period) (validity : Nat) : Option Nat :=
  if p.isPrediction now then some validity else none

theorem continuousReport_statistics (now : Int) (p : Period) (v : Nat)
    (h : p.isPrediction now = false) : continuousReport now p v = none := by
  simp [continuousReport, h]

/-! ## Network performance (clause 6.6) -/

/-- "Traffic type of interest". -/
@[req "REQ-23288-6.6.1-006"]
inductive TrafficType where
  | overall
  | gbr
  | delayCriticalGbr
  deriving DecidableEq, Repr

/-- A request for "Network Performance". -/
structure NetworkPerfRequest extends Request where
  trafficType : Option TrafficType := none

/-- The Area of Interest is mandatory when the target is "any UE". -/
@[req "REQ-23288-6.6.1-001" "REQ-23288-6.6.1-002" "REQ-23288-6.6.1-003"
  "REQ-23288-6.6.1-004"]
def NetworkPerfRequest.ok (r : NetworkPerfRequest) : Bool :=
  r.toRequest.common [] && (!r.target.isAnyUe || !r.areas.isEmpty)

@[req "REQ-23288-6.6.1-005"]
theorem NetworkPerfRequest.anyUe_needs_area (r : NetworkPerfRequest) (h : r.ok = true)
    (ht : r.target = .anyUe) : r.areas ≠ [] := by
  intro ha
  simp [NetworkPerfRequest.ok, ht, Target.isAnyUe, ha] at h

/-- The output is made of statistics or predictions according to the target period;
the mobility input is that of clause 6.7.2.2. -/
@[req "REQ-23288-6.6.2-001" "REQ-23288-6.6.3-001"]
def networkPerfKind (now : Int) (p : Period) : Option String :=
  if p.isStatistics now then some "statistics"
  else if p.isPrediction now then some "predictions"
  else none

theorem networkPerfKind_straddling (now : Int) (p : Period) (h : p.straddles now = true) :
    networkPerfKind now p = none := by
  have h' := p.straddles_neither now h
  simp [networkPerfKind, h'.1, h'.2]

end FiveGLean.TS23288
