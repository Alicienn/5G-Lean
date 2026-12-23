/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.273 clause 6.20: Ranging and Sidelink Positioning

The location of a group of UEs relative to each other over sidelink: authorisation of the
UEs, capability exchange, down selection, the role of located UEs and the SL-MO-LR and
SL-MT-LR procedures.

Main properties: `all_permitted` (only permitted UEs take part), `downselect_subset`
(the LMF only selects UEs that have the capability), `located_need_location` (a located UE
must have or obtain its absolute location).
-/

namespace FiveGLean.TS23273.Ranging

open FiveGLean.Spec

/-! ## Results (6.20.1, 6.20.3) -/

/-- The kinds of result of a sidelink positioning. -/
inductive ResultKind where
  | absolute | relative | distance | direction | velocity | relativeVelocity
  deriving DecidableEq, Repr

/-- A position in geographical and/or local co-ordinates. -/
@[req "REQ-23273-6.20.1-002" "REQ-23273-6.20.3-002"]
structure Position where
  geographical : Option (Int × Int) := none
  localPoint : Option (Int × Int) := none
  deriving DecidableEq, Repr

/-- The results asked for by the service request. -/
@[req "REQ-23273-6.20.1-001" "REQ-23273-6.20.3-001"]
def results (asked : List ResultKind) (available : ResultKind → Bool) : List ResultKind :=
  asked.filter available

/-- Every result returned was asked for. -/
theorem results_asked (a : List ResultKind) (f : ResultKind → Bool) (r : ResultKind)
    (h : r ∈ results a f) : r ∈ a := (List.mem_filter.mp h).1

/-! ## Authorisation and discovery (6.20.1) -/

/-- A UE of the group, identified by its Application Layer ID. -/
structure Ue where
  appId : String
  permitted : Bool
  /-- Whether results may be given to an LCS client or AF. -/
  mayExpose : Bool
  inCoverage : Bool
  capable : Bool
  located : Bool := false
  absolute : Option (Int × Int) := none
  deriving DecidableEq, Repr

/-- Each UE checks that ranging is permitted, including the transfer of results to a client,
before taking part. UEs may be in or out of coverage, and communicate over PC5. -/
@[req "REQ-23273-6.20.1-003" "REQ-23273-6.20.1-004" "REQ-23273-6.20.1-005"]
def participants (toClient : Bool) (ues : List Ue) : List Ue :=
  ues.filter (fun u => u.permitted && (!toClient || u.mayExpose))

/-- Only permitted UEs take part, and when results go to a client only those that allow it. -/
@[req "REQ-23273-6.20.1-005"]
theorem all_permitted (c : Bool) (ues : List Ue) (u : Ue) (h : u ∈ participants c ues) :
    u.permitted = true ∧ (c = true → u.mayExpose = true) := by
  simp [participants] at h
  refine ⟨h.2.1, fun hc => ?_⟩
  simpa [hc] using h.2.2

/-- The information of UEs not served by the LMF may be transferred between LMFs. -/
@[req "REQ-23273-6.20.1-006"]
def unserved (served : List String) (ues : List Ue) : List Ue :=
  ues.filter (fun u => !served.contains u.appId)

/-! ## SL-MO-LR (6.20.1) -/

/-- The SL-MO-LR request of UE1: the other UEs by Application Layer ID, needed assistance,
whether the LMF computes the location, and whether results go to a client or AF, with its
identity, GMLC address and service type. -/
@[req "REQ-23273-6.20.1-007" "REQ-23273-6.20.1-008" "REQ-23273-6.20.1-009"]
structure SlMoLr where
  others : List String
  assistance : List String := []
  networkComputes : Bool := false
  toClient : Bool := false
  clientId : Option String := none
  gmlcAddress : Option String := none
  serviceType : Option Nat := none
  deriving Repr

/-- The capabilities the AMF sends to the LMF and stores for later use. -/
@[req "REQ-23273-6.20.1-010" "REQ-23273-6.20.1-021" "REQ-23273-6.20.1-022"]
structure CapabilityStore where
  stored : Option String := none
  deriving DecidableEq, Repr

/-- The AMF stores the capability the LMF reports as non variable and not sent by the AMF. -/
def CapabilityStore.learn (s : CapabilityStore) (reported : Option String) :
    CapabilityStore :=
  { stored := reported.orElse (fun _ => s.stored) }

/-- A reported capability is stored; without one the old one is kept. -/
theorem learn_reported (s : CapabilityStore) (c : String) :
    (s.learn (some c)).stored = some c := rfl

/-- The LMF asks UE1 for the capabilities of the other UEs, which it may return with the
Application Layer IDs, and may give candidate located UEs when absolute location is asked. -/
@[req "REQ-23273-6.20.1-011" "REQ-23273-6.20.1-012" "REQ-23273-6.20.1-013"]
def capabilityRequest (others : List String) (absoluteWanted : Bool) (candidates : List String) :
    List String × List String :=
  (others, if absoluteWanted then candidates else [])

/-- After checking capabilities the LMF may down-select the UEs. -/
@[req "REQ-23273-6.20.1-014"]
def downselect (ues : List Ue) : List Ue := ues.filter (·.capable)

/-- The down-selected list only holds capable UEs of the group. -/
theorem downselect_subset (l : List Ue) (u : Ue) (h : u ∈ downselect l) :
    u ∈ l ∧ u.capable = true := by
  simp [downselect] at h
  exact ⟨h.1, h.2⟩

/-- The LMF derives the QoS of the located UEs from the QoS of the target (how is left to the
LMF) and includes it in the request to the GMLC. -/
@[req "REQ-23273-6.20.1-015"]
def locatedUeRequest (derive : Nat → Nat) (targetAccuracy : Nat) (located : List String) :
    List (String × Nat) :=
  located.map (fun u => (u, derive targetAccuracy))

/-- UE1 may ask for assistance data; it helps the measurements or the computation and holds
the absolute locations of the located UEs for network assisted SL positioning. -/
@[req "REQ-23273-6.20.1-016" "REQ-23273-6.20.1-017" "REQ-23273-6.20.1-018"]
structure Assistance where
  forUes : List String
  locatedPositions : List (String × (Int × Int)) := []
  scheduledTime : Option Nat := none
  deriving Repr

/-- The located UEs: those with their location, and those that trigger an MO-LR to get it;
the target may ask them over supplementary services. -/
@[req "REQ-23273-6.20.1-019" "REQ-23273-6.20.1-020"]
def locate (moLr : String → Option (Int × Int)) (u : Ue) : Ue :=
  if u.located then { u with absolute := u.absolute.orElse (fun _ => moLr u.appId) } else u

/-- A located UE that knows or can obtain its location ends up with one. -/
theorem located_need_location (f : String → Option (Int × Int)) (u : Ue) (h : u.located = true)
    (hf : (f u.appId).isSome = true) : (locate f u).absolute.isSome = true := by
  unfold locate
  rw [ite_eq_left h]
  cases ha : u.absolute with
  | none => simpa using hf
  | some x => simp

/-! ## SL-MT-LR (6.20.2, 6.20.3, 6.20.5) -/

/-- The AMF takes the sidelink positioning capability into account when selecting an LMF, at
step 3 of 6.20.2 and step 10 of 6.1.2. -/
@[req "REQ-23273-6.20.2-001" "REQ-23273-6.20.5-001"]
def lmfSupportsRanging (lmfs : List (String × Bool)) (needsRanging : Bool) : List String :=
  (lmfs.filter (fun l => !needsRanging || l.2)).map Prod.fst

/-- The LCS client or AF asks through the GMLC for the results of `n` UEs, identified by
Application Layer ID, GPSI or SUPI, with QoS, result kinds, reference and located UEs, and a
Coordinate ID for local results; the initiating UE may be named. Each UE is given an
Application Layer ID for discovery. -/
@[req "REQ-23273-6.20.3-003" "REQ-23273-6.20.3-004" "REQ-23273-6.20.3-005"
  "REQ-23273-6.20.3-006"]
structure SlMtLrRequest where
  appIds : List String
  wanted : List ResultKind
  qosAccuracy : Option Nat := none
  referenceUes : List String := []
  locatedUes : List String := []
  coordinateId : Option Nat := none
  initiator : Option String := none
  deriving Repr

/-- In roaming the (H)GMLC gets the address of a VGMLC from the UDM, else from the NRF. -/
@[req "REQ-23273-6.20.3-007"]
def vgmlcFor (fromUdm : Option String) (fromNrf : String) : String := fromUdm.getD fromNrf

/-- The request to the AMF carries the SUPI of UE1, the Application Layer IDs, the client type
and optionally QoS and result types; the AMF may add the stored capabilities of UE1. -/
@[req "REQ-23273-6.20.3-008" "REQ-23273-6.20.3-009"]
structure SlProvidePositioning where
  supi : String
  appIds : List String
  wanted : List ResultKind := []
  storedCapability : Option String := none
  deriving Repr

/-- The NAS SL-MT-LR request to UE1: the other UEs, the result types and reference UEs for
relative results, or the located UEs and Coordinate ID for absolute ones; capabilities of the
UEs come in embedded SLPP messages. -/
@[req "REQ-23273-6.20.3-010" "REQ-23273-6.20.3-011" "REQ-23273-6.20.3-012"]
inductive SlNasRequest where
  | relative (others : List String) (wanted : List ResultKind) (referenceUes : List String)
  | absolute (others : List String) (locatedUes : List String) (coordinateId : Option Nat)
  | capabilities (slpp : List (String × String))
  deriving Repr

/-- UEs that are not discovered or cannot be measured are located by MT-LR through the GMLC,
using their Application Layer ID. -/
@[req "REQ-23273-6.20.3-013"]
def fallbackMtLr (discovered : String → Bool) (measurable : String → Bool)
    (others : List String) : List String :=
  others.filter (fun a => !discovered a || !measurable a)

/-- Every UE is either measured over sidelink or located by MT-LR. -/
theorem covered_by_sl_or_mtlr (d m : String → Bool) (o : List String) (a : String)
    (h : a ∈ o) : (d a = true ∧ m a = true) ∨ a ∈ fallbackMtLr d m o := by
  cases hd : d a <;> cases hm : m a <;> simp [fallbackMtLr, h, hd, hm]

/-- Local co-ordinates when a Coordinate ID is given; both sidelink and Uu positioning may be
used to meet the QoS; capabilities that are non variable are returned to the AMF. -/
@[req "REQ-23273-6.20.3-014" "REQ-23273-6.20.3-015" "REQ-23273-6.20.3-016"]
structure SlLmfResult where
  localResult : Bool
  methods : List String
  learnedCapability : Option String := none
  deriving Repr

/-- The methods used: sidelink, and Uu absolute positioning if needed for the QoS. -/
def methodsFor (slMeets : Bool) : List String := if slMeets then ["SL"] else ["SL", "Uu"]

/-! ## Periodic and triggered SL-MT-LR (6.20.4) -/

/-- The LCS request for triggered location: the event, duration, interval bounds, sampling,
whether results are in the reports and the number of reports. -/
@[req "REQ-23273-6.20.4-001" "REQ-23273-6.20.4-002"]
structure TriggeredRequest where
  event : String
  duration : Nat
  minInterval : Nat
  maxInterval : Nat
  maxSampling : Nat
  includeResults : Bool := false
  multiple : Bool := false
  deriving Repr

/-- The event report, with the results obtained if any. -/
@[req "REQ-23273-6.20.4-003"]
structure SlEventReport where
  kind : String
  results : Option (List ResultKind) := none
  deriving Repr

/-- The acknowledgement may give a new deferred routing identifier; without an answer UE1 may
send the report again. -/
@[req "REQ-23273-6.20.4-004" "REQ-23273-6.20.4-005"]
def afterReport (newRoutingId : Option String) (answered : Bool) (attempts maxAttempts : Nat) :
    Option String × Bool :=
  (newRoutingId, !answered && decide (attempts < maxAttempts))

/-- If results are needed and were not received, the LMF starts the sidelink positioning of
the UEs. -/
@[req "REQ-23273-6.20.4-006"]
def lmfInstigates (needed : Bool) (received : Option (List ResultKind)) : Bool :=
  needed && received.isNone

end FiveGLean.TS23273.Ranging
