/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38305.Measurements

/-!
# TS 38.305 clauses 8.10 to 8.14: the NRPPa procedures of the NR uplink and RTT methods

The TRP and positioning information exchanges, the measurement procedure of a gNB
(on demand or periodic, update, failure and abort), the activation and deactivation of the UE
SRS, and the overall sequences of Multi-RTT, UL-TDOA and UL-AoA.

Main properties: `periodic_response_empty`, `no_report_after_abort`, `update_overwrites`,
`deactivate_all_releases`, `only_configured_activated` and `rtt_needs_both_sides`.
-/

namespace FiveGLean.TS38305.NrppaProcedures

open FiveGLean.Spec
open FiveGLean.TS38305.Architecture

/-! ## Measurement procedure (8.10.3.2.2, 8.13.3.3, 8.14.3.3) -/

/-- How results are asked. -/
inductive Report where
  | onDemand
  | periodic (period : Nat)
  deriving DecidableEq, Repr

/-- The measurement configuration the LMF sent. -/
structure Config where
  quantities : List String
  report : Report
  deriving DecidableEq, Repr

/-- The state of a gNB for one measurement. -/
structure Measurement where
  config : Option Config := none
  deriving DecidableEq, Repr

/-- The messages of the LMF. -/
inductive FromLmf where
  | request (c : Config)
  | update (c : Config)
  | abort
  deriving DecidableEq, Repr

/-- The messages of the gNB. -/
inductive FromGnb where
  | response (results : List Int)
  | report (results : List Int)
  | failure (cause : String)
  | failureIndication
  deriving DecidableEq, Repr

/-- The step of the gNB on an LMF message: it answers a request it can accept with results when
on demand, without results when periodic, and with a failure otherwise; an update replaces the
previous configuration; an abort ends the measurement. -/
def Measurement.receive (accepts : Config → Bool) (measure : Config → List Int)
    (m : Measurement) : FromLmf → Measurement × List FromGnb
  | .request c =>
    if accepts c then
      match c.report with
      | .onDemand => ({ config := none }, [.response (measure c)])
      | .periodic _ => ({ config := some c }, [.response []])
    else (m, [.failure "request not accepted"])
  | .update c => (if m.config.isSome then { config := some c } else m, [])
  | .abort => ({ config := none }, [])

/-- A periodic report, or a failure indication when the measurements can no longer be made. -/
def Measurement.tick (measure : Config → List Int) (stillPossible : Config → Bool)
    (m : Measurement) : Measurement × List FromGnb :=
  match m.config with
  | none => (m, [])
  | some c =>
    if stillPossible c then (m, [.report (measure c)])
    else ({ config := none }, [.failureIndication])

/-- With periodic reporting the first response carries no measurement. -/
theorem periodic_response_empty (a : Config → Bool) (f : Config → List Int) (m : Measurement)
    (c : Config) (p : Nat) (ha : a c = true) (hp : c.report = .periodic p) :
    (m.receive a f (.request c)).2 = [.response []] := by
  simp [Measurement.receive, ha, hp]

/-- After an abort nothing is reported. -/
theorem no_report_after_abort (a : Config → Bool) (f : Config → List Int) (s : Config → Bool)
    (m : Measurement) : ((m.receive a f .abort).1.tick f s).2 = [] := rfl

/-- After an update the reports follow the new configuration. -/
theorem update_overwrites (a : Config → Bool) (f : Config → List Int) (s : Config → Bool)
    (c n : Config) (hs : s n = true) :
    (((Measurement.mk (some c)).receive a f (.update n)).1.tick f s).2 = [.report (f n)] := by
  simp [Measurement.receive, Measurement.tick, hs]

/-- At any time after the response the LMF may update the information the gNB needs. -/
@[req "REQ-38305-8.10.3.2.2-001" "REQ-38305-8.13.3.3-001" "REQ-38305-8.14.3.3-001"]
def mayUpdate (responded : Bool) : Bool := responded

/-- An update needs a previous response. -/
theorem update_needs_response (b : Bool) (h : mayUpdate b = true) : b = true := h

/-! ## UE SRS activation and deactivation (8.10.3.2.3, 8.13.3.3a, 8.14.3.3a) -/

/-- How the gNB activates a SRS over the air. -/
inductive AirActivation where
  | spMacCe
  | dci
  deriving DecidableEq, Repr

/-- The serving gNB's view of the configured and active SRS resource sets. -/
structure ServingSrs where
  configured : List (Nat × SrsType) := []
  active : List Nat := []
  deriving Repr

/-- An activation request: a semi-persistent resource set, with possibly a spatial relation,
or an aperiodic trigger list. -/
inductive ActivationRequest where
  | semiPersistent (set : Nat) (spatialRelation : Option Nat)
  | aperiodic (triggerList : List Nat)
  deriving DecidableEq, Repr

/-- The LMF request to activate a semi-persistent SRS names the resource set and may give the
spatial relation; for an aperiodic SRS it may give the trigger list. -/
@[req "REQ-38305-8.10.3.2.3-001" "REQ-38305-8.10.3.2.3-002" "REQ-38305-8.13.3.3-002"
  "REQ-38305-8.13.3.3-003"]
def ActivationRequest.sets : ActivationRequest → List Nat
  | .semiPersistent s _ => [s]
  | .aperiodic l => l

/-- The same content for UL-AoA. -/
@[req "REQ-38305-8.14.3.3-002" "REQ-38305-8.14.3.3-003"]
def ActivationRequest.kind : ActivationRequest → SrsType
  | .semiPersistent _ _ => .semiPersistent
  | .aperiodic _ => .aperiodic

/-- The answer of the serving gNB: a response, possibly with a system frame and slot number, or
a failure. -/
inductive ActivationAnswer where
  | response (sfnSlot : Option (Nat × Nat)) (how : AirActivation)
  | failure (cause : String)
  deriving DecidableEq, Repr

/-- The gNB activates configured resource sets of the requested kind: semi-persistent sets by
the MAC CE, aperiodic ones by DCI; it fails if it cannot. It may include a system frame and slot
number in the response. -/
@[req "REQ-38305-8.10.3.2.3-003" "REQ-38305-8.10.3.2.3-004" "REQ-38305-8.10.3.2.3-005"]
def ServingSrs.activate (g : ServingSrs) (r : ActivationRequest) (sfn : Option (Nat × Nat)) :
    ServingSrs × ActivationAnswer :=
  if r.sets.all (fun s => (s, r.kind) ∈ g.configured) then
    ({ g with active := r.sets ++ g.active },
      .response sfn (match r with
        | .semiPersistent .. => .spMacCe
        | .aperiodic _ => .dci))
  else (g, .failure "cannot fulfil the request")

/-- The same rules for UL-TDOA and UL-AoA: a configured semi-persistent set is activated by the
MAC CE, and the response may carry the frame and slot number. -/
@[req "REQ-38305-8.13.3.3-004" "REQ-38305-8.14.3.3-004" "REQ-38305-8.13.3.3-006"]
theorem sp_by_mac_ce (g : ServingSrs) (s : Nat) (rel : Option Nat) (sfn : Option (Nat × Nat))
    (h : (s, SrsType.semiPersistent) ∈ g.configured) :
    (g.activate (.semiPersistent s rel) sfn).2 = .response sfn .spMacCe := by
  simp [ServingSrs.activate, ActivationRequest.sets, ActivationRequest.kind, h]

/-- Aperiodic sets are triggered by DCI. -/
@[req "REQ-38305-8.13.3.3-005" "REQ-38305-8.14.3.3-005"]
theorem aperiodic_by_dci (g : ServingSrs) (l : List Nat) (sfn : Option (Nat × Nat))
    (h : ∀ s ∈ l, (s, SrsType.aperiodic) ∈ g.configured) :
    (g.activate (.aperiodic l) sfn).2 = .response sfn .dci := by
  have : l.all (fun s => (s, SrsType.aperiodic) ∈ g.configured) = true := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact h
  simp only [ServingSrs.activate, ActivationRequest.sets, ActivationRequest.kind]
  exact congrArg Prod.snd (ite_eq_left this)

/-- Only configured sets are ever activated. -/
theorem only_configured_activated (g : ServingSrs) (r : ActivationRequest)
    (sfn : Option (Nat × Nat)) (x : Nat) (h : x ∈ (g.activate r sfn).1.active)
    (hx : x ∉ g.active) : (x, r.kind) ∈ g.configured := by
  simp only [ServingSrs.activate] at h
  split at h <;> rename_i hc
  · simp only [List.mem_append] at h
    rcases h with h | h
    · simp only [List.all_eq_true, decide_eq_true_eq] at hc
      exact hc x h
    · exact absurd h hx
  · exact absurd h hx

/-- A deactivation: some resource sets, or release all. -/
inductive Deactivation where
  | sets (ids : List Nat)
  | releaseAll
  deriving DecidableEq, Repr

/-- The LMF sends the Positioning Deactivation to deactivate resource sets or to release all
the UL SRS resources. -/
@[req "REQ-38305-8.10.3.2.3-006" "REQ-38305-8.13.3.3-007" "REQ-38305-8.14.3.3-006"]
def ServingSrs.deactivate (g : ServingSrs) : Deactivation → ServingSrs
  | .sets l => { g with active := g.active.filter (fun s => !l.contains s) }
  | .releaseAll => { g with active := [], configured := [] }

/-- Release all leaves no active nor configured resource. -/
theorem deactivate_all_releases (g : ServingSrs) :
    (g.deactivate .releaseAll).active = [] ∧ (g.deactivate .releaseAll).configured = [] :=
  ⟨rfl, rfl⟩

/-! ## The TRP and positioning information exchanges (8.10.3.2.1) -/

/-- The requested UL-SRS transmission characteristics are taken into account by the gNB when
it configures the SRS; the gNB may also give no resources. -/
@[req "REQ-38305-8.10.3.2.1-001" "REQ-38305-8.13.3.2.1-001" "REQ-38305-8.14.3.2.1-001"]
def chooseSrs (available : List Nat) (requested : Option (List Nat)) : List Nat :=
  match requested with
  | none => available
  | some r => available.filter r.contains

/-- With requested characteristics, only matching resources are configured. -/
theorem chosen_match_request (a r : List Nat) (x : Nat) (h : x ∈ chooseSrs a (some r)) :
    x ∈ a ∧ x ∈ r := by
  simpa [chooseSrs] using h

/-! ## Overall sequences (8.10.4, 8.13.3.4, 8.14.3.4) -/

/-- The steps of the overall sequences. -/
inductive Step where
  | trpInformation
  | capabilities
  | positioningInformation
  | srsActivation
  | measurementRequest
  | assistanceData
  | locationRequest
  | measure
  | reports
  | deactivation
  deriving DecidableEq, Repr

/-- The LMF may first obtain the TRP information and ask the capabilities of the UE, and, for a
semi-persistent or aperiodic SRS, may request activation: the sequence of Multi-RTT, UL-TDOA
or UL-AoA. -/
@[req "REQ-38305-8.10.4-001" "REQ-38305-8.10.4-002" "REQ-38305-8.10.4-003"]
def sequence (srs : SrsType) (needTrp needCapabilities uesMeasure : Bool) : List Step :=
  (if needTrp then [.trpInformation] else []) ++
    (if needCapabilities then [.capabilities] else []) ++ [.positioningInformation] ++
    (if srs.activatable then [.srsActivation] else []) ++ [.measurementRequest] ++
    (if uesMeasure then [.assistanceData, .locationRequest] else []) ++ [.measure, .reports] ++
    (if srs.activatable then [.deactivation] else [])

/-- The uplink methods' sequences follow the same rules (the UE does not measure). -/
@[req "REQ-38305-8.13.3.4-001" "REQ-38305-8.13.3.4-002" "REQ-38305-8.13.3.4-003"]
theorem activation_only_if_needed (s : SrsType) (a b u : Bool) :
    .srsActivation ∈ sequence s a b u ↔ s ≠ .periodic := by
  cases s <;> cases a <;> cases b <;> cases u <;> decide

/-- And an activated SRS is deactivated at the end. -/
@[req "REQ-38305-8.14.3.4-001" "REQ-38305-8.14.3.4-002" "REQ-38305-8.14.3.4-003"]
theorem deactivation_after_activation (s : SrsType) (a b u : Bool) :
    .deactivation ∈ sequence s a b u ↔ .srsActivation ∈ sequence s a b u := by
  cases s <;> cases a <;> cases b <;> cases u <;> decide

/-! ## Round trip times (8.10.1, step 13 of 8.10.4) -/

/-- The LMF computes a round trip time for each TRP for which both the UE and the gNB Rx-Tx
time difference measurements are there (their sum). -/
def roundTripTimes (ue gnb : List (Nat × Nat)) : List (Nat × Nat) :=
  ue.filterMap (fun m => (gnb.lookup m.1).map (fun g => (m.1, m.2 + g)))

/-- A round trip time exists only for a TRP measured on both sides. -/
theorem rtt_needs_both_sides (ue gnb : List (Nat × Nat)) (t v : Nat)
    (h : (t, v) ∈ roundTripTimes ue gnb) : ∃ a b, (t, a) ∈ ue ∧ gnb.lookup t = some b ∧ v = a + b := by
  simp only [roundTripTimes, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨m, hm, g, hg, heq⟩ := h
  cases heq
  exact ⟨m.2, g, hm, hg, rfl⟩

end FiveGLean.TS38305.NrppaProcedures
