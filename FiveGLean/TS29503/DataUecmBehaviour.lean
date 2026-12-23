/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29503.Uecm
import FiveGLean.TS29503.DataTypes

/-!
# TS 29.503 clause 6.2.6: behaviour required by the data type descriptions

The sentences of the `Nudm_UECM` data types that are not presence or content
rules of an attribute: storage of the PEI, cancellation of the MME, checks of a
modification request, stale SMF registrations, deregistration reasons and the
values of the restoration notification. The presence rules are in `DataUecm`,
generated from `tools/ts29503_rules/uecm.txt`.
-/

namespace FiveGLean.TS29503.Data

open FiveGLean.Spec
open FiveGLean.TS29503.Ueau (Failure Reply)

/-! ## PEI storage -/

structure PeiStore where
  /-- PEI in the registration resource. -/
  registration : Option String := none
  /-- PEI in the `PeiInfo` resource of the UDR. -/
  info : Option String := none
  deriving DecidableEq, Repr

/-- A registration without a PEI keeps the stored one. A new PEI is also written
to the `PeiInfo` resource, when the UDR supports it and the type allows it, if it
differs or the resource does not exist. -/
@[req "REQ-29503-6.2.6.2.2-007" "REQ-29503-6.2.6.2.2-008" "REQ-29503-6.2.6.2.3-007"
  "REQ-29503-6.2.6.2.3-008"]
def storePei (peiResource typeAllowed : Bool) (received : Option String) (s : PeiStore) :
    PeiStore :=
  match received with
  | none => s
  | some p =>
    { registration := some p
      info := if peiResource && typeAllowed && s.info != some p then some p else s.info }

theorem storePei_keeps (a b : Bool) (s : PeiStore) : storePei a b none s = s := rfl

theorem storePei_info (p : String) (s : PeiStore) :
    (storePei true true (some p) s).info = some p := by
  unfold storePei
  simp only [Bool.and_self, Bool.true_and]
  by_cases h : s.info = some p
  · simp [h]
  · simp [bne_iff_ne, h]

/-- The modification of a registration updates the `PeiInfo` resource too. -/
@[req "REQ-29503-6.2.6.2.7-003" "REQ-29503-6.2.6.2.8-003"]
def modifyPei (peiResource isImei : Bool) (p : String) (s : PeiStore) : PeiStore :=
  storePei peiResource isImei (some p) s

/-! ## The MME registration on a move from EPS -/

/-- Whether the registered MME is cancelled: not when `drFlag` or the single
registration move without N26 is present and set. -/
@[req "REQ-29503-6.2.6.2.2-017" "REQ-29503-6.2.6.2.2-019" "REQ-29503-6.2.6.2.2-020"]
def cancelMme (drFlag eps5gsWithoutN26 : Bool) : Bool := !drFlag && !eps5gsWithoutN26

theorem cancelMme_default : cancelMme false false = true := rfl

/-! ## Event subscriptions and reachability -/

/-- The identifier of the AMF event subscription is stored in the UDR. -/
@[req "REQ-29503-6.2.6.2.2-021" "REQ-29503-6.2.6.2.3-013"]
def storeSubscriptionId (stored : List String) (id : String) : List String :=
  id :: stored.filter (· != id)

structure Reachability where
  urrpIndicator : Bool
  subscriptionId : Option String
  deriving DecidableEq, Repr

/-- While the UE is not reachable the indicator and the subscription are kept and no
reachability report is generated; absence of the indication means reachable. -/
@[req "REQ-29503-6.2.6.2.2-030" "REQ-29503-6.2.6.2.2-031"]
def onReachableInd (ind : Option String) (reportWhenUnknown : Bool) (s : Reachability) :
    Reachability × Bool :=
  match ind with
  | none | some "REACHABLE" => ({ urrpIndicator := false, subscriptionId := none }, s.urrpIndicator)
  | some "UNKNOWN" =>
    if reportWhenUnknown then
      ({ urrpIndicator := false, subscriptionId := none }, s.urrpIndicator)
    else (s, false)
  | some _ => (s, false)

theorem unreachable_no_report (b : Bool) (s : Reachability) :
    onReachableInd (some "NOT_REACHABLE") b s = (s, false) := rfl

/-! ## Checks of a modification request -/

/-- A modification whose MCC, MNC, AMF Region ID or AMF Set ID differs from the
stored GUAMI is rejected (`Uecm.patchAmf` and `Uecm.purge` apply this). -/
@[req "REQ-29503-6.2.6.2.7-001" "REQ-29503-6.2.6.2.8-001"]
def guamiOk (stored received : Uecm.Guami) : Reply Unit :=
  if stored.sameSet received then .ok () else .error Uecm.invalidGuami

/-- The NF Set Id, when present, or else the NF Instance Id must match the stored
registration. -/
@[req "REQ-29503-6.2.6.2.23-001" "REQ-29503-6.2.6.2.23-002" "REQ-29503-6.2.6.2.33-001"
  "REQ-29503-6.2.6.2.33-002"]
def registrantMatches (storedSet : Option String) (storedInstance : String)
    (set : Option String) (instanceId : String) : Bool :=
  match set with
  | some s => storedSet == some s
  | none => storedInstance == instanceId

theorem registrantMatches_self (set : Option String) (i : String) :
    registrantMatches set i set i = true := by
  cases set <;> simp [registrantMatches]

/-! ## SMF registrations -/

/-- On a reactivation request the SMF releases the PDU session with the 5GSM cause
"Reactivation requested". -/
@[req "REQ-29503-6.2.6.2.4-020"]
def releaseCause (reactivationRequired : Bool) : Option String :=
  if reactivationRequired then some "Reactivation requested" else none

/-- A stale check of the UDR is relayed to the SMF, and the sessions that the SMF
does not know are deleted from the UDR. -/
@[req "REQ-29503-6.2.6.2.4-025" "REQ-29503-6.2.6.2.4-026"]
def staleCheck (stored unknown : List Nat) : List Nat × List Nat :=
  (stored.filter (fun i => !unknown.contains i), stored.filter (fun i => unknown.contains i))

theorem staleCheck_split (stored unknown : List Nat) :
    ∀ i ∈ (staleCheck stored unknown).1, i ∉ unknown := by
  intro i hi
  simp only [staleCheck, List.mem_filter] at hi
  simpa using hi.2

/-! ## SMSF memory availability -/

/-- A UE that has memory again triggers an Alert for SMS. -/
@[req "REQ-29503-6.2.6.2.6-017" "REQ-29503-6.2.6.2.33-005"]
def alertForSms (memoryAvailable : Option Bool) : Bool := memoryAvailable == some true

/-! ## Deregistration reasons and restoration (clause 6.2.6.3) -/

inductive Target where
  | amf
  | smf
  | smsf
  | nef
  deriving DecidableEq, Repr

/-- The values that only the UDM sends, and the NFs that receive them. -/
@[req "REQ-29503-6.2.6.3.3-001" "REQ-29503-6.2.6.3.3-002" "REQ-29503-6.2.6.3.3-003"
  "REQ-29503-6.2.6.3.3-004"]
def reasonAllowed (reason : String) (byUdm : Bool) (to : Target) : Bool :=
  match reason with
  | "5GS_TO_EPS_MOBILITY_UE_INITIAL_REGISTRATION" => byUdm
  | "DUPLICATE_PDU_SESSION" => byUdm && to == .smf
  | _ => true

@[req "REQ-29503-6.2.6.3.3-006"]
theorem duplicate_only_smf (b : Bool) (t : Target) (h : t ≠ .smf) :
    reasonAllowed "DUPLICATE_PDU_SESSION" b t = false := by
  cases t <;> simp_all [reasonAllowed] <;> cases b <;> rfl

/-- The reason used when a disaster condition ceases. -/
@[req "REQ-29503-6.2.6.3.3-005"]
def disasterEndReason : String := "DISASTER_CONDITION_TERMINATED"

/-- The services whose data a restoration notification names. -/
@[req "REQ-29503-6.2.6.3.8-002" "REQ-29503-6.2.6.3.8-003" "REQ-29503-6.2.6.3.8-004"]
def restores : String → List String
  | "UDM_UECM_REGISTRATION" => ["Nudm_UECM_Registration", "Nudm_SDM_Subscribe"]
  | "UDM_EE_SUBSCRIBE" => ["Nudm_EE_Subscribe"]
  | _ => []

#guard restores "UDM_EE_SUBSCRIBE" == ["Nudm_EE_Subscribe"]

/-- The simple types and enumerations of the clause that the model carries as
strings. -/
@[req "REQ-29503-6.2.6.3.2-001" "REQ-29503-6.2.6.3.4-001" "REQ-29503-6.2.6.3.5-001"
  "REQ-29503-6.2.6.3.8-001"]
def stringTypes : List String :=
  ["PeiInfo", "ImsVoPs", "DeregistrationReason", "RegistrationReason", "ReachabilityType"]

end FiveGLean.TS29503.Data
