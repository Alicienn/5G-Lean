/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38473.Base

/-!
# Measurement sessions, positioning and IAB configuration (TS 38.473 clauses 8.10, 8.13,
8.15 and 8.17)

Positioning, E-CID and PDC measurements share one life cycle: initiation answered on demand
or periodically, reports, termination by either node. The remaining procedures of these
clauses are decisions between success and failure.
-/

namespace FiveGLean.TS38473.Sessions

/-- How results are asked for. -/
inductive Characteristics where
  | onDemand
  | periodic
  deriving DecidableEq, Repr, Inhabited

/-- A periodic measurement running in the gNB-DU. -/
structure Session where
  id : Nat
  /-- The configuration items last received for the measurement. -/
  config : List (String × Nat) := []
  deriving DecidableEq, Repr, Inhabited

abbrev State := List Session

def running (s : State) (id : Nat) : Bool := List.any s (·.id == id)

/-- What the gNB-DU answers to an initiation. -/
inductive Answer where
  /-- Response; `withResult` says whether it carries the results. -/
  | response (withResult : Bool)
  | failure (cause : String)
  deriving DecidableEq, Repr, Inhabited

/-- The answer and the new state of a measurement initiation. `feasible` says whether at
least one of the requested measurements can be initiated for one TRP. -/
def initiate (s : State) (id : Nat) (c : Characteristics) (feasible : Bool) :
    State × Answer :=
  if running s id then (s, .failure "measurement ID already in use")
  else if !feasible then (s, .failure "no requested measurement can be initiated")
  else match c with
    | .onDemand => (s, .response true)
    | .periodic => (List.cons { id := id } s, .response false)

/-- A positioning measurement request reusing an ongoing LMF Measurement ID fails. -/
@[req "REQ-38473-8.13.3.4-001"]
theorem initiate_duplicate (s : State) (id : Nat) (c : Characteristics) (f : Bool)
    (h : running s id = true) :
    initiate s id c f = (s, .failure "measurement ID already in use") := by
  simp [initiate, h]

/-- At least one successful measurement is enough for a positioning measurement response. -/
@[req "REQ-38473-8.13.3.2-002"]
def positioningResponse (s : State) (id : Nat) (c : Characteristics) (successes : List Bool) :
    State × Answer := initiate s id c (successes.any (· == true))

/-- If no requested measurement can be configured, the gNB-DU answers with a failure. -/
@[req "REQ-38473-8.13.3.3-001" "REQ-38473-8.13.12.3-001" "REQ-38473-8.15.1.3-001"]
theorem initiate_infeasible (s : State) (id : Nat) (c : Characteristics)
    (h : running s id = false) : ∃ cause, initiate s id c false = (s, .failure cause) := by
  exact ⟨"no requested measurement can be initiated", by simp [initiate, h]⟩

/-- On demand, the results come in the response and nothing keeps running. -/
@[req "REQ-38473-8.13.3.2-003" "REQ-38473-8.13.12.2-002" "REQ-38473-8.15.1.2-002"]
theorem onDemand_terminates (s : State) (id : Nat) (h : running s id = false) :
    initiate s id .onDemand true = (s, .response true) := by
  simp [initiate, h]

/-- Periodically, the response carries no result and the measurement keeps running. -/
@[req "REQ-38473-8.13.3.2-013" "REQ-38473-8.13.12.2-004" "REQ-38473-8.15.1.2-003"]
theorem periodic_runs (s : State) (id : Nat) (h : running s id = false) :
    (initiate s id .periodic true).2 = .response false ∧
      running (initiate s id .periodic true).1 id = true := by
  have e : initiate s id .periodic true = (List.cons { id := id } s, .response false) := by
    simp [initiate, h]
  rw [e]
  exact ⟨rfl, by simp [running]⟩

/-- A feasible initiation is answered with a response (8.13.12.2, 8.15.1.2). -/
@[req "REQ-38473-8.13.12.2-001" "REQ-38473-8.15.1.2-001"]
theorem feasible_responds (s : State) (id : Nat) (c : Characteristics)
    (h : running s id = false) : ∃ b, (initiate s id c true).2 = .response b := by
  cases c
  · exact ⟨true, by simp [initiate, h]⟩
  · exact ⟨false, by simp [initiate, h]⟩

/-- Reports are sent for running periodic measurements only, with the requested
periodicity. -/
@[req "REQ-38473-8.13.12.2-005" "REQ-38473-8.15.1.2-004"]
def reports (s : State) (id : Nat) : Bool := running s id

/-- Termination by the gNB-CU: the gNB-DU stops the measurement and may release its
resources; an unknown measurement is ignored. -/
@[req "REQ-38473-8.13.5.2-001" "REQ-38473-8.15.3.2-001"]
def terminate (s : State) (id : Nat) : State := List.filter (·.id != id) s

theorem terminate_stops (s : State) (id : Nat) : reports (terminate s id) id = false := by
  simp only [reports, running, terminate, List.any_eq_false, List.mem_filter]
  intro x hx
  simpa using hx.2

/-- A termination of a measurement that cannot be identified is ignored. -/
@[req "REQ-38473-8.13.5.4-001" "REQ-38473-8.15.3.4-001"]
theorem terminate_unknown (s : State) (id : Nat) (h : running s id = false) :
    terminate s id = s := by
  have h' : ∀ x ∈ s, x.id ≠ id := by
    simpa [running, List.any_eq_false] using h
  unfold terminate
  exact List.filter_eq_self.mpr fun x hx => by simpa using h' x hx

/-- A failure indication of the gNB-DU terminates the measurements at the gNB-CU. -/
@[req "REQ-38473-8.13.6.2-001" "REQ-38473-8.13.13.2-001" "REQ-38473-8.15.4.2-001"]
def failureIndication (s : State) (ids : List Nat) : State :=
  List.filter (fun x => !ids.contains x.id) s

theorem failureIndication_stops (s : State) (ids : List Nat) (i : Nat) (h : i ∈ ids) :
    reports (failureIndication s ids) i = false := by
  simp only [reports, running, failureIndication, List.any_eq_false, List.mem_filter]
  intro x hx he
  have h1 := hx.2
  have h2 : x.id = i := by simpa using he
  simp [h2, h] at h1

/-- What a node does with an update of a measurement. -/
inductive UpdateResult where
  | updated
  | localErrorHandling
  deriving DecidableEq, Repr, Inhabited

/-- A positioning measurement update of an unidentified measurement fails and starts local
error handling. -/
@[req "REQ-38473-8.13.7.4-001"]
def update (s : State) (id : Nat) : UpdateResult :=
  if running s id then .updated else .localErrorHandling

/-- A positioning measurement update replaces the configuration items it names; an
unidentified measurement changes nothing and starts local error handling. -/
def overwrite (s : State) (id : Nat) (new : List (String × Nat)) : State × UpdateResult :=
  (List.map (fun m => if m.id == id then
    { m with config := new ++ m.config.filter (fun e => !new.any (·.1 == e.1)) } else m) s,
   update s id)

/-- An item of a running measurement that the update names has the new value only. -/
theorem overwrite_replaces (s : State) (id : Nat) (new : List (String × Nat)) (m : Session)
    (hm : m ∈ (overwrite s id new).1) (hid : m.id = id) (k : String) (v : Nat)
    (hk : (k, v) ∈ m.config) (hn : ∃ e ∈ new, e.1 = k) : (k, v) ∈ new := by
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm
  split at hid
  · rename_i hx
    simp only [hx, ite_true, List.mem_append, List.mem_filter] at hk
    rcases hk with hk | ⟨_, hk⟩
    · exact hk
    · obtain ⟨e, he, hek⟩ := hn
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, beq_iff_eq] at hk
      exact absurd hek (hk e he)
  · rename_i hx
    exact absurd (beq_iff_eq.mpr hid) hx

/-- The Measured Results List is included when quantities other than "Default" were
requested. -/
@[req "REQ-38473-8.13.12.2-003" "REQ-38473-8.13.14.2-001" "REQ-38473-9.2.12.20-003"]
def includeMeasuredResults (quantities : List String) : Bool :=
  quantities.any (· != "Default")

/-- A report carries the geographical coordinates, cell portion and mobile access point
location when the gNB-DU has them. -/
@[req "REQ-38473-8.13.14.2-002" "REQ-38473-8.13.14.2-003" "REQ-38473-8.13.14.2-004"]
def reportExtras (coordinates cellPortion mobileLocation : Bool) : List String :=
  (if coordinates then ["Geographical Coordinates"] else []) ++
  (if cellPortion then ["Cell Portion ID"] else []) ++
  (if mobileLocation then ["Mobile Access Point Location Information"] else [])

/-! ## Success or failure of the other procedures -/

/-- The outcome of a request. -/
inductive Outcome where
  | ok
  | failed (cause : String)
  deriving DecidableEq, Repr, Inhabited

/-- Success when at least one requested thing can be done, a failure otherwise. -/
def anyOrFail (possible : List Bool) (cause : String) : Outcome :=
  if possible.any (· == true) then .ok else .failed cause

theorem anyOrFail_failed (cause : String) (l : List Bool) (h : ∀ b ∈ l, b = false) :
    anyOrFail l cause = .failed cause := by
  unfold anyOrFail
  split
  · rename_i hx
    obtain ⟨b, hb, he⟩ := List.any_eq_true.mp hx
    rw [h b hb] at he
    exact absurd he (by decide)
  · rfl

/-- Positioning assistance information broadcasting needs the Broadcast IE, and the
information itself when it is to be started. -/
@[req "REQ-38473-8.13.1.3-001" "REQ-38473-8.13.1.3-002"]
def broadcastControl (broadcast : Option String) (information : Bool) : Outcome :=
  match broadcast with
  | none => .failed "Broadcast IE missing"
  | some "start" => if information then .ok else .failed "assistance information missing"
  | some _ => .ok

/-- TRP information: a failure when none of it can be provided. -/
@[req "REQ-38473-8.13.8.3-001"]
def trpInformation (possible : List Bool) : Outcome := anyOrFail possible "no TRP information"

/-- Positioning information: a failure when no SRS can be configured, or no information can
be provided. -/
@[req "REQ-38473-8.13.9.3-001" "REQ-38473-8.13.9.3-002"]
def positioningInformation (srs information : List Bool) (srsRequested : Bool) : Outcome :=
  if srsRequested && !(srs.any (· == true)) then .failed "no SRS can be configured"
  else anyOrFail information "no positioning information"

/-- Activation of the UL SRS: a success once the UE transmits, a failure when it cannot be
activated or triggered. -/
@[req "REQ-38473-8.13.10.2-004" "REQ-38473-8.13.10.3-001" "REQ-38473-8.13.10.3-002"]
def activation (activated triggerable : Bool) : Outcome :=
  if !activated then .failed "UL SRS activation"
  else if !triggerable then .failed "SRS resource trigger" else .ok

/-- Positioning Deactivation makes the gNB-DU deactivate the UL SRS transmission. -/
@[req "REQ-38473-8.13.11.1-001"]
def deactivate (_srsActive : Bool) : Bool := false

/-- DL-PRS configuration: a response when at least one TRP is configured, a failure when
none can be. -/
@[req "REQ-38473-8.13.17.2-003" "REQ-38473-8.13.17.3-001"]
def prsConfiguration (trps : List Bool) : Outcome := anyOrFail trps "no TRP configured"

/-- Measurement gap or PRS processing window preconfiguration: confirmed when one of them can
be configured, refused otherwise. -/
@[req "REQ-38473-8.13.18.2-001" "REQ-38473-8.13.18.3-001"]
def preconfiguration (gap window : Bool) : Outcome :=
  anyOrFail [gap, window] "no gap or processing window"

/-- BAP Mapping Configuration, gNB-DU Resource Configuration and IAB TNL Address
Allocation fail with a cause when the gNB-DU cannot accept them. -/
@[req "REQ-38473-8.10.1.2-015" "REQ-38473-8.10.2.2-006" "REQ-38473-8.10.3.2-008"]
def iabAccept (acceptable : Bool) (cause : String) : Outcome :=
  if acceptable then .ok else .failed cause

/-- An IAB UP Configuration Update fails only when no update can be performed. -/
@[req "REQ-38473-8.10.4.3-001"]
def iabUpUpdate (updates : List Bool) : Outcome := anyOrFail updates "no update can be done"

/-- After a failure with Time To Wait, the gNB-CU waits at least that long before
reinitiating towards the same gNB-DU. -/
@[req "REQ-38473-8.10.1.2-016" "REQ-38473-8.10.2.2-007" "REQ-38473-8.10.3.2-009"
  "REQ-38473-8.10.4.3-002"]
def iabMayRetry (failedAt timeToWait now : Nat) : Bool := mayReinitiate failedAt timeToWait now

/-- Timing synchronisation status: the gNB-DU starts or stops reporting and answers, or
fails when it cannot report. -/
@[req "REQ-38473-8.17.1.2-001" "REQ-38473-8.17.1.2-002" "REQ-38473-8.17.1.3-001"]
def timingStatus (able : Bool) (start reporting : Bool) : Bool × Outcome :=
  if !able then (reporting, .failed "timing synchronisation status not available")
  else (start, .ok)

end FiveGLean.TS38473.Sessions
