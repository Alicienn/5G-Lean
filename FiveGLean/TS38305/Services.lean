/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38305.Transactions

/-!
# TS 38.305 clauses 7.3 and 7.3A: positioning in the location services

NI-LR, MT-LR, MO-LR and deferred MT-LR with the LPP and NRPPa procedures they instigate, and
the sidelink versions (SL-MT-LR, periodic SL-MT-LR and SL-MO-LR) where the LMF reaches the
other UEs through UE1.

Main properties: `nrppa_may_go_first` (the NRPPa procedures may precede or overlap the LPP
ones), `known_capabilities_no_transfer` and `lmf_reaches_only_ue1` (the LMF never addresses
UEs 2 to n directly).
-/

namespace FiveGLean.TS38305.Services

open FiveGLean.Spec

/-! ## The request given to the LMF (7.3.2, 7.3.3) -/

/-- What the AMF sends the LMF: QoS, scheduled location time, the UE LPP positioning
capabilities when available, and, for MO-LR, an LPP PDU of the UE. -/
structure LmfRequest where
  qosAccuracyMetres : Option Nat := none
  scheduledTime : Option Nat := none
  ueCapabilities : Option (List String) := none
  lppPdu : Option (List UInt8) := none
  deriving DecidableEq, Repr

/-- The AMF builds the request with what it has. -/
@[req "REQ-38305-7.3.2-001"]
def amfRequest (qos scheduled : Option Nat) (caps : Option (List String)) : LmfRequest :=
  { qosAccuracyMetres := qos, scheduledTime := scheduled, ueCapabilities := caps }

/-- The MO-LR request may carry an LPP PDU that instigates capability, assistance data or
location procedures, and the scheduled location time. -/
@[req "REQ-38305-7.3.3-001"]
def molrRequest (lpp : Option (List UInt8)) (scheduled : Option Nat)
    (caps : Option (List String)) : LmfRequest :=
  { lppPdu := lpp, scheduledTime := scheduled, ueCapabilities := caps }

/-! ## The UE side (LPP) and the NG-RAN side (NRPPa) -/

/-- The procedures the LMF instigates. -/
inductive Activity where
  | lppCapability
  | lppAssistance
  | lppLocation
  | nrppa
  deriving DecidableEq, Repr

/-- The LPP capability transfer is not needed when the AMF gave the capabilities. -/
@[req "REQ-38305-7.3.2-005" "REQ-38305-7.3.3-005"]
def lppActivities (r : LmfRequest) (needAssistance : Bool) : List Activity :=
  (if r.ueCapabilities.isNone then [.lppCapability] else []) ++
    (if needAssistance then [.lppAssistance] else []) ++ [.lppLocation]

/-- With the capabilities known, no capability transfer is instigated. -/
theorem known_capabilities_no_transfer (r : LmfRequest) (a : Bool) (h : r.ueCapabilities ≠ none) :
    Activity.lppCapability ∉ lppActivities r a := by
  cases hc : r.ueCapabilities with
  | none => exact absurd hc h
  | some _ => cases a <;> simp [lppActivities, hc]

/-- Two sequences interleave into a third when it keeps the order of each. -/
inductive Interleaves : List Activity → List Activity → List Activity → Prop where
  | nil : Interleaves [] [] []
  | left (a : Activity) {l r o} : Interleaves l r o → Interleaves (a :: l) r (a :: o)
  | right (a : Activity) {l r o} : Interleaves l r o → Interleaves l (a :: r) (a :: o)

/-- The LMF may obtain information from the UE and from the NG-RAN node; step 3 need not be
serialised with step 2: NRPPa may come first or overlap it. -/
@[req "REQ-38305-7.3.2-002" "REQ-38305-7.3.3-002" "REQ-38305-7.3.3-006"]
def validSchedule (ue ran schedule : List Activity) : Prop := Interleaves ue ran schedule

theorem interleaves_left (l : List Activity) : Interleaves l [] l := by
  induction l with
  | nil => exact .nil
  | cons a t ih => exact .left a ih

theorem interleaves_right (r : List Activity) : Interleaves [] r r := by
  induction r with
  | nil => exact .nil
  | cons a t ih => exact .right a ih

/-- The NG-RAN procedures may precede the UE ones. -/
theorem nrppa_may_go_first (ue ran : List Activity) : validSchedule ue ran (ran ++ ue) := by
  induction ran with
  | nil => exact interleaves_left ue
  | cons a t ih => exact .right a ih

/-- And the UE ones may precede the NG-RAN ones. -/
theorem lpp_may_go_first (ue ran : List Activity) : validSchedule ue ran (ue ++ ran) := by
  induction ue with
  | nil => exact interleaves_right ran
  | cons a t ih => exact .left a ih

/-- The UE may instigate LPP procedures of its own after the first LPP message of the LMF, for
example to ask for (further) assistance data. -/
@[req "REQ-38305-7.3.2-003" "REQ-38305-7.3.3-003" "REQ-38305-7.3.4-004"]
def ueMayInstigate (lppReceived : Bool) : Bool := lppReceived

/-- Before the first LPP message of the LMF the UE does not instigate. -/
theorem no_ue_procedure_before (b : Bool) (h : ueMayInstigate b = true) : b = true := h

/-! ## Scheduled location time -/

/-- When to measure: at or near the scheduled time when one is given. -/
def measurementTime (now : Nat) (scheduled : Option Nat) (lead : Nat) : Nat :=
  match scheduled with
  | none => now
  | some t => max now (t - lead)

/-- The UE measurements are scheduled at or near the scheduled location time. -/
@[req "REQ-38305-7.3.2-004" "REQ-38305-7.3.3-004"]
theorem scheduled_near (now t : Nat) (h : now ≤ t) :
    measurementTime now (some t) 0 = t := by
  simp [measurementTime, Nat.max_eq_right h]

/-- The NG-RAN measurements too. -/
@[req "REQ-38305-7.3.2-006" "REQ-38305-7.3.3-007"]
theorem scheduled_never_before_now (now lead : Nat) (s : Option Nat) :
    now ≤ measurementTime now s lead := by
  cases s <;> simp [measurementTime, Nat.le_max_left]

/-- The response to the AMF: the location estimate and, possibly, the LPP capabilities of the
UE. -/
@[req "REQ-38305-7.3.2-007" "REQ-38305-7.3.3-008"]
structure LmfResponse where
  estimate : Option Nat := none
  ueCapabilities : Option (List String) := none
  deriving DecidableEq, Repr

/-! ## Deferred MT-LR (7.3.4) -/

/-- The event report of the UE: the type of event and possibly an embedded positioning message
with measurements or an estimate, the protection level and the achievable target integrity
risk. -/
@[req "REQ-38305-7.3.4-001"]
structure EventReport where
  eventType : String
  location : Option Nat := none
  protectionLevel : Option Nat := none
  achievableTir : Option Nat := none
  deriving DecidableEq, Repr

/-- Positioning after an event report: none when the LMF decides it is not needed; otherwise it
may use the information of the report and obtain more from the UE or the NG-RAN node. -/
@[req "REQ-38305-7.3.4-002" "REQ-38305-7.3.4-003"]
def afterEvent (needPositioning : Bool) (report : EventReport) (obtained : Option Nat) :
    Option Nat :=
  if needPositioning then obtained.or report.location else report.location

/-- Without further positioning the estimate is the one of the report. -/
theorem no_positioning_uses_report (r : EventReport) (o : Option Nat) :
    afterEvent false r o = r.location := rfl

/-! ## Sidelink services: who talks to whom (7.3A) -/

/-- The parties: the LMF, UE1 (the one the LMF reaches), and UE number `k` of the others. -/
inductive Party where
  | lmf
  | ue1
  | other (k : Nat)
  deriving DecidableEq, Repr

/-- The messages of the sidelink flows: SLPP between two parties, and the Supplementary RSPP
procedure that relays what concerns the other UEs. -/
inductive Msg where
  | slppRequestCapabilities (src dst : Party)
  | slppProvideCapabilities (src dst : Party)
  | rsppRequestCapabilities (src dst : Party)
  | rsppProvideCapabilities (src dst : Party)
  | slppRequestAssistance (src dst : Party)
  | slppProvideAssistance (src dst : Party)
  | rsppRequestAssistance (src dst : Party)
  | rsppProvideAssistance (src dst : Party)
  | slppRequestLocation (src dst : Party)
  | slppProvideLocation (src dst : Party)
  | rsppRequestLocation (src dst : Party)
  deriving DecidableEq, Repr

/-- The sender and receiver of a message. -/
def Msg.ends : Msg → Party × Party
  | .slppRequestCapabilities a b | .slppProvideCapabilities a b
  | .rsppRequestCapabilities a b | .rsppProvideCapabilities a b
  | .slppRequestAssistance a b | .slppProvideAssistance a b
  | .rsppRequestAssistance a b | .rsppProvideAssistance a b
  | .slppRequestLocation a b | .slppProvideLocation a b
  | .rsppRequestLocation a b => (a, b)

/-- The other UEs 2 to n. -/
def others (n : Nat) : List Party := (List.range (n - 1)).map (fun i => .other (i + 2))

/-- The capability phase: the LMF asks UE1 for its own and for the others' capabilities; UE1
gets those of the others if it does not have them yet; UE1 gives all of them to the LMF. -/
@[req "REQ-38305-7.3A.2-001" "REQ-38305-7.3A.2-002" "REQ-38305-7.3A.2-003"]
def capabilityPhase (n : Nat) (ue1HasThem : Bool) : List Msg :=
  [.slppRequestCapabilities .lmf .ue1, .rsppRequestCapabilities .lmf .ue1] ++
    (if ue1HasThem then []
     else (others n).flatMap (fun u =>
      [.slppRequestCapabilities .ue1 u, .slppProvideCapabilities u .ue1])) ++
    [.slppProvideCapabilities .ue1 .lmf, .rsppProvideCapabilities .ue1 .lmf]

/-- UE1 provides its capabilities in SLPP and those of the other UEs through the Supplementary
RSPP procedure. -/
@[req "REQ-38305-7.3A.2-004" "REQ-38305-7.3A.2-005" "REQ-38305-7.3A.4-007"
  "REQ-38305-7.3A.4-008"]
theorem capability_reply (n : Nat) (b : Bool) :
    ∃ front, capabilityPhase n b =
      front ++ [.slppProvideCapabilities .ue1 .lmf, .rsppProvideCapabilities .ue1 .lmf] := by
  exact ⟨_, rfl⟩

/-- The assistance phase: UE1 may ask the LMF, for itself and for the others; the LMF gives
assistance to UE1 and, through it, for the others; UE1 forwards theirs over SLPP. -/
@[req "REQ-38305-7.3A.2-006" "REQ-38305-7.3A.2-007" "REQ-38305-7.3A.2-008"
  "REQ-38305-7.3A.2-009"]
def assistancePhase (n : Nat) (alreadyRequested forwardToOthers : Bool) : List Msg :=
  (if alreadyRequested then []
   else [.slppRequestAssistance .ue1 .lmf, .rsppRequestAssistance .ue1 .lmf]) ++
    [.slppProvideAssistance .lmf .ue1, .rsppProvideAssistance .lmf .ue1] ++
    (if forwardToOthers then (others n).map (fun u => .slppProvideAssistance .ue1 u) else [])

/-- UE1 hands the assistance received to UEs 2 to n with the SLPP transfer. -/
@[req "REQ-38305-7.3A.2-010" "REQ-38305-7.3A.4-013"]
theorem forwarded_to_others (n : Nat) (a : Bool) (u : Party) (h : u ∈ others n) :
    Msg.slppProvideAssistance .ue1 u ∈ assistancePhase n a true := by
  simp only [assistancePhase, ite_true, List.mem_append, List.mem_map]
  exact Or.inr ⟨u, h, rfl⟩

/-- The assistance data serves the other UEs for measuring and UE1 for computing results. -/
@[req "REQ-38305-7.3A.2-011" "REQ-38305-7.3A.4-014"]
structure SlAssistanceUse where
  forMeasurements : Bool := true
  forUe1Computation : Bool := false
  deriving DecidableEq, Repr

/-- The location request says whether the UE computes (SL-target UE-based) or the LMF does
(SL-target UE-assisted). -/
@[req "REQ-38305-7.3A.2-012" "REQ-38305-7.3A.4-015"]
inductive Calculation where
  | ueBased
  | ueAssisted
  deriving DecidableEq, Repr

/-- The location phase: the LMF asks UE1, and, through it, the other UEs. -/
@[req "REQ-38305-7.3A.2-013"]
def locationRequestPhase (n : Nat) : List Msg :=
  [.slppRequestLocation .lmf .ue1, .rsppRequestLocation .lmf .ue1] ++
    (others n).map (fun u => .slppRequestLocation .ue1 u)

/-- Every message that involves the LMF is exchanged with UE1: the LMF never addresses UEs 2
to n directly. -/
theorem lmf_reaches_only_ue1 (n : Nat) (b c d : Bool) (m : Msg)
    (h : m ∈ capabilityPhase n b ++ assistancePhase n c d ++ locationRequestPhase n) :
    (m.ends.1 = .lmf → m.ends.2 = .ue1) ∧ (m.ends.2 = .lmf → m.ends.1 = .ue1) := by
  have no : ∀ u ∈ others n, u ≠ Party.lmf := by
    intro u hu
    simp only [others, List.mem_map] at hu
    obtain ⟨_, _, rfl⟩ := hu
    simp
  have caps : m ∈ capabilityPhase n b → (m.ends.1 = .lmf → m.ends.2 = .ue1) ∧
      (m.ends.2 = .lmf → m.ends.1 = .ue1) := by
    intro h
    simp only [capabilityPhase, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (h | h) | h
    · rcases h with rfl | rfl <;> simp [Msg.ends]
    · cases b
      · simp only [Bool.false_eq_true, ite_false, List.mem_flatMap, List.mem_cons,
          List.not_mem_nil, or_false] at h
        obtain ⟨u, hu, rfl | rfl⟩ := h <;> simp [Msg.ends, no u hu]
      · simp at h
    · rcases h with rfl | rfl <;> simp [Msg.ends]
  have asst : m ∈ assistancePhase n c d → (m.ends.1 = .lmf → m.ends.2 = .ue1) ∧
      (m.ends.2 = .lmf → m.ends.1 = .ue1) := by
    intro h
    simp only [assistancePhase, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (h | h) | h
    · cases c
      · simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> simp [Msg.ends]
      · simp at h
    · rcases h with rfl | rfl <;> simp [Msg.ends]
    · cases d
      · simp at h
      · simp only [ite_true, List.mem_map] at h
        obtain ⟨u, hu, rfl⟩ := h
        simp [Msg.ends, no u hu]
  have loc : m ∈ locationRequestPhase n → (m.ends.1 = .lmf → m.ends.2 = .ue1) ∧
      (m.ends.2 = .lmf → m.ends.1 = .ue1) := by
    intro h
    simp only [locationRequestPhase, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map] at h
    rcases h with (rfl | rfl) | ⟨u, hu, rfl⟩
    · simp [Msg.ends]
    · simp [Msg.ends]
    · simp [Msg.ends, no u hu]
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · exact caps h
    · exact asst h
  · exact loc h

/-! ## SL-MT-LR for periodic and triggered events (7.3A.3) -/

/-- The periodic or triggered flow reuses the capability, assistance and location phases. -/
@[req "REQ-38305-7.3A.3-001" "REQ-38305-7.3A.3-002"]
def deferredSlSetup (n : Nat) (ue1HasThem : Bool) : List Msg :=
  capabilityPhase n ue1HasThem ++ assistancePhase n false true ++ locationRequestPhase n

/-- The UEs 1 to n may repeat their sidelink positioning periodically, which serves the event
reports. -/
@[req "REQ-38305-7.3A.3-003" "REQ-38305-7.3A.3-004"]
def periodicRounds (rounds n : Nat) : List (Nat × Party) :=
  (List.range rounds).flatMap (fun r => (Party.ue1 :: others n).map (fun u => (r, u)))

/-- Every UE takes part in every round. -/
theorem every_round (rounds n r : Nat) (u : Party) (hr : r < rounds)
    (hu : u ∈ Party.ue1 :: others n) : (r, u) ∈ periodicRounds rounds n := by
  simp only [periodicRounds, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨r, hr, u, hu, rfl⟩

/-- UE1 sends the event report, with the type of event and possibly sidelink results. -/
@[req "REQ-38305-7.3A.3-005"]
structure SlEventReport where
  eventType : String
  results : Option (List Nat) := none
  deriving DecidableEq, Repr

/-- If results are needed for the report and were not received, the LMF starts SLPP and
Supplementary RSPP procedures with UE1. -/
@[req "REQ-38305-7.3A.3-006"]
def fetchResults (needed : Bool) (r : SlEventReport) (n : Nat) : List Msg :=
  if needed && r.results.isNone then locationRequestPhase n else []

/-- Results already reported are not asked again. -/
theorem results_not_refetched (b : Bool) (r : SlEventReport) (n : Nat) (x : List Nat)
    (h : r.results = some x) : fetchResults b r n = [] := by
  simp [fetchResults, h]

/-! ## SL-MO-LR (7.3A.4) -/

/-- The request of UE1: the application layer identifiers of the other UEs, what assistance or
computation it needs, whether the results go to a client or AF, and, for computation by the
LMF, the type of results and the desired QoS. -/
@[req "REQ-38305-7.3A.4-002" "REQ-38305-7.3A.4-003"]
structure SlMoLrRequest where
  peers : List String
  wantAssistanceData : Bool := false
  wantCalculation : Bool := false
  transferToClient : Bool := false
  resultType : Option String := none
  accuracyMetres : Option Nat := none
  deriving DecidableEq, Repr

/-- Before the request UE1 may discover the capabilities of the other UEs; the LMF may then ask
UE1 for its capabilities and theirs. -/
@[req "REQ-38305-7.3A.4-001" "REQ-38305-7.3A.4-004" "REQ-38305-7.3A.4-005"
  "REQ-38305-7.3A.4-006"]
def molrCapabilities (n : Nat) (discoveredBefore : Bool) : List Msg :=
  capabilityPhase n discoveredBefore

/-- Assistance data is asked after the request only if the request did not ask for it. -/
@[req "REQ-38305-7.3A.4-009" "REQ-38305-7.3A.4-010"]
def molrAssistance (n : Nat) (r : SlMoLrRequest) : List Msg :=
  assistancePhase n r.wantAssistanceData true

/-- The assistance messages from the LMF to UE1, for itself and the others. -/
@[req "REQ-38305-7.3A.4-011" "REQ-38305-7.3A.4-012"]
theorem molr_assistance_from_lmf (n : Nat) (r : SlMoLrRequest) :
    Msg.slppProvideAssistance .lmf .ue1 ∈ molrAssistance n r ∧
      Msg.rsppProvideAssistance .lmf .ue1 ∈ molrAssistance n r := by
  simp [molrAssistance, assistancePhase]

/-- A request that already asked for assistance data is not repeated. -/
theorem no_second_assistance_request (n : Nat) (r : SlMoLrRequest)
    (h : r.wantAssistanceData = true) :
    Msg.slppRequestAssistance .ue1 .lmf ∉ molrAssistance n r := by
  simp [molrAssistance, assistancePhase, h]

end FiveGLean.TS38305.Services
