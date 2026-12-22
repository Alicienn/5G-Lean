/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.Analytics.Mobility
import FiveGLean.TS29520.Behaviour

/-!
# TS 23.288 clause 6.7.5: abnormal behaviour analytics

The exception identifiers of the stage 2 Table 6.7.5.1-1 are compared with those that
TS 29.520 derives from `exptAnaType`: they differ on "unexpected wakeup", which stage 2
relates to both mobility and communication and stage 3 to mobility only (see
`ambiguities.md`).
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-! ## Exception identifiers -/

/-- Table 6.7.5.1-1, in the identifiers of TS 29.520. -/
def exceptionsOfType : TS29520.AnalyticsType → List String
  | .mobility => TS29520.mobilityExceptions
  | .commun => "UNEXPECTED_WAKEUP" :: TS29520.communicationExceptions
  | .mobilityAndCommun => TS29520.mobilityExceptions ++ TS29520.communicationExceptions

/-- Stage 2 and stage 3 agree on the mobility exceptions and on the two kinds
together. -/
theorem exceptions_agree (k : TS29520.AnalyticsType) (hk : k ≠ .commun) :
    exceptionsOfType k = TS29520.deriveExceptionIds k := by
  cases k <;> first | rfl | exact absurd rfl hk

/-- For communication, stage 2 has one exception more than stage 3. -/
theorem commun_exceptions_differ :
    "UNEXPECTED_WAKEUP" ∈ exceptionsOfType .commun ∧
      "UNEXPECTED_WAKEUP" ∉ TS29520.deriveExceptionIds .commun := by
  decide

/-- Every exception that stage 3 derives for a kind is one of stage 2 for that kind. -/
theorem stage3_subset_stage2 (k : TS29520.AnalyticsType) :
    ∀ e ∈ TS29520.deriveExceptionIds k, e ∈ exceptionsOfType k := by
  cases k
  · exact fun e h => h
  · exact fun e h => List.mem_cons_of_mem _ h
  · exact fun e h => h

/-! ## The request -/

/-- A request for "Abnormal behaviour": the expected analytics type or a list of
exception identifiers, each with a threshold, plus the usual filters. -/
structure AbnormalRequest extends Request where
  expectedType : Option TS29520.AnalyticsType := none
  exceptions : List (String × Nat) := []
  /-- Expected UE behaviour parameters (TS 23.502 clause 4.15.6.3 and others). -/
  expectedBehaviour : List String := []

/-- The exception identifiers asked for: those of the list, or else those of the
expected analytics type. -/
@[req "REQ-23288-6.7.5.1-001" "REQ-23288-6.7.5.1-002" "REQ-23288-6.7.5.1-003"
  "REQ-23288-6.7.5.1-006"]
def AbnormalRequest.requested (r : AbnormalRequest) : List String :=
  if r.exceptions.isEmpty then
    match r.expectedType with
    | some k => exceptionsOfType k
    | none => []
  else r.exceptions.map (·.1)

def AbnormalRequest.mobilityRelated (r : AbnormalRequest) : Bool :=
  r.requested.any TS29520.mobilityExceptions.contains

def AbnormalRequest.communicationRelated (r : AbnormalRequest) : Bool :=
  r.requested.any TS29520.communicationExceptions.contains

/-- When the target is any UE the filter names at least an area or a slice for mobility,
and an area, application, DNN or slice for communication, and only one of the two kinds
is asked for. -/
@[req "REQ-23288-6.7.5.1-011" "REQ-23288-6.7.5.1-012" "REQ-23288-6.7.5.1-013"
  "REQ-23288-6.7.5.1-014"]
def AbnormalRequest.ok (r : AbnormalRequest) : Bool :=
  !r.requested.isEmpty && (!r.target.isAnyUe ||
    (!(r.mobilityRelated && r.communicationRelated) &&
      (!r.mobilityRelated || !(r.areas.isEmpty && r.snssais.isEmpty)) &&
      (!r.communicationRelated ||
        !(r.areas.isEmpty && r.appIds.isEmpty && r.dnns.isEmpty && r.snssais.isEmpty))))

theorem AbnormalRequest.anyUe_not_both (r : AbnormalRequest) (h : r.ok = true)
    (ht : r.target = .anyUe) : ¬(r.mobilityRelated = true ∧ r.communicationRelated = true) := by
  intro hmc
  simp [AbnormalRequest.ok, ht, Target.isAnyUe, hmc.1, hmc.2] at h

/-- The expected behaviour parameters and the other filters are optional. -/
@[req "REQ-23288-6.7.5.1-004" "REQ-23288-6.7.5.1-005" "REQ-23288-6.7.5.1-007"
  "REQ-23288-6.7.5.1-008"]
def AbnormalRequest.filters (r : AbnormalRequest) : List String × List String × Period :=
  (r.expectedBehaviour, r.areas ++ r.appIds, r.period)

/-- The expected behaviour parameters may encompass those of TS 23.502 clause 4.15.6.3
and others; the DNN and slice restrict the scope further. -/
@[req "REQ-23288-6.7.5.1-009" "REQ-23288-6.7.5.1-010" "REQ-23288-6.7.5.1-015"]
def AbnormalRequest.scope (r : AbnormalRequest) : List String × List String := (r.dnns, r.snssais)

/-! ## Detection and notification -/

/-- An exception level crosses its threshold, upwards or downwards. -/
def crosses (threshold previous current : Nat) : Bool :=
  decide (previous < threshold ∧ threshold ≤ current) ||
    decide (current < threshold ∧ threshold ≤ previous)

/-- The consumer is notified of an exception whose level trespasses the threshold, when
its identifier is one it asked for or matches the expected analytics type. -/
@[req "REQ-23288-6.7.5.1-016" "REQ-23288-6.7.5.3-001"]
def notifyException (r : AbnormalRequest) (id : String) (previous current : Nat) : Bool :=
  r.requested.contains id &&
    crosses ((r.exceptions.lookup id).getD 1) previous current

theorem notifyException_requested (r : AbnormalRequest) (id : String) (p c : Nat)
    (h : notifyException r id p c = true) : id ∈ r.requested := by
  simp only [notifyException, Bool.and_eq_true] at h
  simpa using h.1

/-- The exception report: the level always, and the other elements that fit the
exception. -/
@[req "REQ-23288-6.7.5.3-002"]
structure ExceptionReport where
  id : String
  level : Nat
  elements : List String := []
  supis : List String := []
  deriving DecidableEq

/-- The features that all UEs affected by an exception share. -/
@[req "REQ-23288-6.7.5.3-003"]
def commonCharacteristics : List (List String) → List String
  | [] => []
  | u :: us => u.filter (fun f => us.all (fun v => v.contains f))

theorem commonCharacteristics_all (ues : List (List String)) :
    ∀ f ∈ commonCharacteristics ues, ∀ u ∈ ues, f ∈ u := by
  cases ues with
  | nil => simp [commonCharacteristics]
  | cons x xs =>
    intro f hf u hu
    simp only [commonCharacteristics, List.mem_filter, List.all_eq_true,
      List.contains_iff_mem] at hf
    rcases List.mem_cons.mp hu with rfl | h
    · exact hf.1
    · exact hf.2 u h

/-- The number of exceptions and the SUPI lists stay below the maximum number of objects
and of SUPIs. -/
@[req "REQ-23288-6.7.5.3-004"]
def boundedReports (maxObjects maxSupis : Option Nat) (reports : List ExceptionReport) :
    List ExceptionReport :=
  (limitObjects maxObjects reports).map
    (fun e => { e with supis := limitObjects maxSupis e.supis })

theorem boundedReports_bounds (mo ms : Nat) (reports : List ExceptionReport) :
    (boundedReports (some mo) (some ms) reports).length ≤ mo ∧
      ∀ e ∈ boundedReports (some mo) (some ms) reports, e.supis.length ≤ ms := by
  refine ⟨?_, ?_⟩
  · simp only [boundedReports, List.length_map]
    exact limitObjects_length_le _ _
  · intro e he
    simp only [boundedReports, List.mem_map] at he
    obtain ⟨e0, _, rfl⟩ := he
    exact limitObjects_length_le _ _

/-- The notifications of risk go to each subscriber: the PCF updates AM and SM
policies, the AMF and SMF act on their local policies (per slice, DNN) and the AF
solves the risk. -/
@[req "REQ-23288-6.7.5.3-005" "REQ-23288-6.7.5.3-006" "REQ-23288-6.7.5.3-007"]
def riskRecipients (subscribers : List Nf) : List Nf :=
  subscribers.filter (fun n => [.pcf, .amf, .smf, .af].contains n)

/-- The localised actions of the PCF, AMF and AF on the affected UE: Service Area
Restrictions, mobility restrictions and registration area, coverage enhancement. -/
@[req "REQ-23288-6.7.5.3-008" "REQ-23288-6.7.5.3-009" "REQ-23288-6.7.5.3-010"
  "REQ-23288-6.7.5.3-011"]
def mobilityMitigations : Nf → List String
  | .pcf => ["extend Service Area Restrictions with the current UE location"]
  | .amf => ["extend the mobility restriction with the current UE location",
      "adjust the registration area", "allow Coverage Enhancement"]
  | .af => ["allow Coverage Enhancement"]
  | _ => []

/-- The session related actions: the PCF asks the SMF to release the PDU session, the
SMF releases it and applies a back-off timer, the AF releases its session. -/
@[req "REQ-23288-6.7.5.3-012" "REQ-23288-6.7.5.3-013" "REQ-23288-6.7.5.3-014"]
def sessionMitigations : Nf → List String
  | .pcf => ["request the SMF to release the PDU session"]
  | .smf => ["release the PDU session", "apply an SM back-off timer"]
  | .af => ["release the AF session"]
  | _ => []

/-- The same PDU session actions apply to suspicious traffic of the same session. -/
@[req "REQ-23288-6.7.5.3-015" "REQ-23288-6.7.5.3-016"]
theorem smf_applies_backoff : "apply an SM back-off timer" ∈ sessionMitigations .smf := by
  decide

/-- Unexpected radio link failures: coverage enhancement, by location or by UE. -/
@[req "REQ-23288-6.7.5.3-017" "REQ-23288-6.7.5.3-018" "REQ-23288-6.7.5.3-019"]
def radioLinkFailureActions (perLocation : Bool) : List (Nf × String) :=
  if perLocation then
    [(.amf, "allow CE in the affected location"), (.oam, "improve the coverage")]
  else [(.amf, "allow CE for the affected UE"), (.af, "allow CE for the affected UE")]

theorem radioLinkFailureActions_operator (b : Bool) :
    ((radioLinkFailureActions b).any (fun a => a.1 == .oam)) = b := by
  cases b <;> decide

/-! ## Procedure (clause 6.7.5.4) -/

/-- A consumer NF or an AF may subscribe for a group, any UE or one UE, the AF giving
expected behaviour parameters of the application layer; some exceptions make the NWDAF
collect data from OAM too. -/
@[req "REQ-23288-6.7.5.4-001" "REQ-23288-6.7.5.4-002" "REQ-23288-6.7.5.4-003"
  "REQ-23288-6.7.5.2-001"]
def abnormalSources (consumerIsAf needsOam : Bool) (r : AbnormalRequest) : List Nf :=
  if r.requested.isEmpty then []
  else [.smf, .amf, .af, .udm] ++ (if needsOam then [.oam] else []) ++
    (if consumerIsAf then [.nef] else [])

end FiveGLean.TS23288
