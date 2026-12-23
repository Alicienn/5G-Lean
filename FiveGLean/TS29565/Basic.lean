/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29571.Identifiers
import FiveGLean.TS29571.Subscription
import FiveGLean.TS29500.Extensibility

/-!
# TS 29.565: vocabulary shared by the three services of the TSCTSF

HTTP outcomes, the features of the three APIs, the requests that the TSCTSF sends to other
network functions, and the time synchronization coverage areas.
-/

namespace FiveGLean.TS29565

open FiveGLean.TS29571 (Supi Gpsi Dnn Snssai PlmnId)

/-- Time in seconds; the `DateTime` strings of the APIs are read as instants. -/
abbrev Time := Nat

/-- `ExternalGroupId` (TS 29.571), validated by `TS29571.isValidExternalGroupId`. -/
abbrev ExternalGroupId := String

/-! ## HTTP outcomes -/

/-- What a service operation answers. `body` is the content of a successful response or the
additional information of an error response. -/
structure Response (α : Type) where
  status : Nat
  body : Option α := none
  cause : Option String := none
  location : Option String := none
  deriving DecidableEq, Repr

/-- A successful response with status 200, 201 or 204. -/
def Response.ok {α : Type} (r : Response α) : Bool := 200 ≤ r.status && r.status < 300

/-- An error response with an application error. -/
def problem {α : Type} (status : Nat) (cause : Option String := none) : Response α :=
  { status, cause }

/-- Where the TSCTSF, or a consumer of its notifications, redirects a request. -/
structure Redirection where
  location : String
  /-- Identifier of the target service instance (`3gpp-Sbi-Target-Nf-Id`). -/
  targetNfId : Option String := none
  permanent : Bool := false
  deriving DecidableEq, Repr

/-- The redirect response: 308 for a permanent redirection, 307 for a temporary one, with the
alternative URI in the `Location` header. -/
def redirectResponse {α : Type} (r : Redirection) : Response α :=
  { status := if r.permanent then 308 else 307, location := some r.location }

theorem redirectResponse_not_ok {α : Type} (r : Redirection) :
    (redirectResponse r : Response α).ok = false := by
  cases h : r.permanent <;> simp [redirectResponse, Response.ok, h]

theorem problem_not_ok {α : Type} {status : Nat} {cause : Option String} (h : 400 ≤ status) :
    (problem status cause : Response α).ok = false := by
  have : ¬status < 300 := by omega
  simp [problem, Response.ok, this]

/-! ## Features (clauses 6.1.8, 6.2.8 and 6.3.8) -/

/-- Features of the Ntsctsf_TimeSynchronization API, numbered 1 to 4. -/
inductive TsFeature where
  | coverageAreaSupport
  | netTimeSyncStatus
  | timeSyncExposureConfigCorr
  | supportReport
  deriving DecidableEq, Repr

/-- Features of the Ntsctsf_QoSandTSCAssistance API, numbered 1 to 9. -/
inductive QosFeature where
  | ethernetUlDlFlows
  | packetDelayFailureReport
  | extQoS
  | enTSCAC
  | altQoSProfilesSupportReport
  | gmec
  | qosMonCapRepo
  | acceptableQosDetails
  | smallBurstSizes
  deriving DecidableEq, Repr

/-- Features of the Ntsctsf_ASTI API, numbered 1 to 4. -/
inductive AstiFeature where
  | coverageAreaSupport
  | astiConfigReport
  | netTimeSyncStatus
  | supportReport
  deriving DecidableEq, Repr

/-! ## Requests to other network functions -/

/-- A tracking area of a serving network (`ServiceAreaCoverageInfo`, flattened). -/
structure Ta where
  network : PlmnId
  tac : String
  deriving DecidableEq, Repr

/-- A list of tracking areas. -/
abbrev Area := List Ta

/-- The requests that the TSCTSF sends while it serves its consumers. -/
inductive Action where
  /-- `Npcf_PolicyAuthorization_Create` for a PDU session. -/
  | pcfCreate (session : Nat)
  /-- `Npcf_PolicyAuthorization_Update` for an existing AF session. -/
  | pcfUpdate (session : Nat)
  /-- `Npcf_PolicyAuthorization_Delete`. -/
  | pcfDelete (session : Nat)
  /-- `Npcf_AMPolicyAuthorization_Create`: access stratum time distribution and Uu budget. -/
  | amPolicyCreate (supi : Supi) (uuBudget : Option Nat)
  /-- `Npcf_AMPolicyAuthorization_Update`. -/
  | amPolicyUpdate (supi : Supi) (uuBudget : Option Nat) (enabled : Bool)
  /-- `Npcf_AMPolicyAuthorization_Delete`. -/
  | amPolicyDelete (supi : Supi)
  /-- `Nbsf_Management_Subscribe` for newly registered PCFs of the UE. -/
  | bsfSubscribe (supi : Supi)
  /-- Retrieval of the PCF binding of a PDU session from the BSF. -/
  | bsfDiscover (session : Nat)
  /-- `Nnrf_NFDiscovery` of the AMFs serving an area. -/
  | nrfDiscoverAmf (area : Area)
  /-- `Namf_EventExposure`: presence of the UE in the area of interest. -/
  | amfSubscribeAoi (supi : Supi) (area : Area)
  /-- `Namf_EventExposure`: presence of the UEs of a group in the area of interest. -/
  | amfSubscribeGroupAoi (area : Area)
  /-- Termination of the area of interest subscription of a UE. -/
  | amfUnsubscribeAoi (supi : Supi)
  /-- Subscription to UPF/NW-TT time synchronization status (UMIC, TS 29.514). -/
  | upfStatusSubscribe (session : Nat)
  /-- NG-RAN time synchronization status reporting control and subscription through the AMF. -/
  | ngranStatusSubscribe (supi : Supi)
  /-- Retrieval of Time Synchronization Subscription data from the UDM. -/
  | udmSubscriptionData (supi : Supi)
  /-- Retrieval of group members or of SUPIs from GPSIs (`Nudm_SDM`). -/
  | udmIdentifiers
  /-- Configure and initialize the PTP instance through the PCF of the PDU session. -/
  | ptpConfigure (session : Nat)
  /-- Disable the PTP instance in the DS-TT and NW-TT through the PCF. -/
  | ptpDisable (session : Nat)
  deriving DecidableEq, Repr

/-- A store indexed by identifiers that are never reused. -/
structure Store (α : Type) where
  next : Nat := 0
  entries : List (Nat × α) := []
  deriving Repr

namespace Store

variable {α : Type}

/-- The entry with identifier `id`. -/
def find (s : Store α) (id : Nat) : Option α :=
  (s.entries.find? fun e => e.1 == id).map Prod.snd

/-- Add an entry under a fresh identifier. -/
def insert (s : Store α) (v : α) : Store α × Nat :=
  ({ next := s.next + 1, entries := (s.next, v) :: s.entries }, s.next)

/-- Replace the entry with identifier `id`, if any. -/
def set (s : Store α) (id : Nat) (v : α) : Store α :=
  { s with entries := s.entries.map fun e => if e.1 == id then (id, v) else e }

/-- Remove the entry with identifier `id`. -/
def erase (s : Store α) (id : Nat) : Store α :=
  { s with entries := s.entries.filter fun e => e.1 != id }

/-- Apply `f` to every entry. -/
def mapValues (s : Store α) (f : α → α) : Store α :=
  { s with entries := s.entries.map fun e => (e.1, f e.2) }

/-- Every identifier in use is below the next one. -/
def WellFormed (s : Store α) : Prop := ∀ e ∈ s.entries, e.1 < s.next

/-- A newly inserted entry is found under its identifier. -/
theorem find_insert (s : Store α) (v : α) : (s.insert v).1.find (s.insert v).2 = some v := by
  simp [insert, find]

/-- The identifier of an insertion was not in use. -/
theorem find_fresh {s : Store α} (h : s.WellFormed) : s.find s.next = none := by
  unfold find
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro e he hc
  have := h e he
  simp only [beq_iff_eq] at hc
  omega

theorem wellFormed_insert {s : Store α} (h : s.WellFormed) (v : α) :
    (s.insert v).1.WellFormed := by
  intro e he
  simp only [insert, List.mem_cons] at he ⊢
  rcases he with rfl | he
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (h e he)

/-- A deleted entry cannot be found again. -/
theorem find_erase (s : Store α) (id : Nat) : (s.erase id).find id = none := by
  unfold find erase
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro e he
  have h := (List.mem_filter.mp he).2
  simp only [bne_iff_ne, ne_eq] at h
  simp [h]

end Store

end FiveGLean.TS29565
