/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29549.Constraints

/-!
# TS 29.558: value constraints of the data types that the tables do not express

Statements of the attribute descriptions of clauses 8 and 9 that relate values, written as
executable checks over abstract values.
-/

namespace FiveGLean.TS29558

open FiveGLean.Spec
open FiveGLean.TS29549 (keyedBy)

/-! ## EAS profile and bundles (clause 8.1.5) -/

/-- An EAS serves an AC only when the UE is in its service area; a profile without a service
area restricts nothing. -/
@[req "REQ-29558-8.1.5.2.3-001"]
def easServes (svcArea : Option (List String)) (ueArea : String) : Bool :=
  svcArea.all (·.contains ueArea)

/-- The maximum request rate from the Application Client lies in `0..100`. -/
@[req "REQ-29558-8.1.5.2.4-001"]
def maxReqRateOk (rate : Nat) : Bool := rate ≤ 100

/-- The advertised availability is a percentage in `0..100`. -/
@[req "REQ-29558-8.1.5.2.4-002"]
def availOk (avail : Nat) : Bool := avail ≤ 100

/-- With coordinated EAS discovery, the answer to a discovery for one EAS of the bundle carries
every EAS of the bundle; otherwise only the requested one. -/
@[req "REQ-29558-8.1.5.2.9-001"]
def discoveryAnswer (coordinated : Bool) (bundle : List String) (requested : String) :
    List String :=
  if coordinated && bundle.contains requested then bundle else [requested]

theorem discoveryAnswer_contains (c : Bool) (b : List String) (r : String) :
    r ∈ discoveryAnswer c b r := by
  unfold discoveryAnswer
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    simpa using h.2
  · simp

/-- With coordinated ACR, an ACR started for one EAS of a bundle is started for all of them. -/
@[req "REQ-29558-8.1.5.2.10-001"]
def acrTargets (coordinated : Bool) (bundle : List String) (eas : String) : List String :=
  discoveryAnswer coordinated bundle eas

/-- What happens to the other EASs of a bundle when the ACR of one fails. -/
inductive FailureAction
  | cancel
  | proceed
  deriving Repr, DecidableEq

/-- `CANCEL` stops the ACR of the other EASs that did not fail, `PROCEED` lets it go on. -/
@[req "REQ-29558-8.1.5.2.10-002" "REQ-29558-8.1.5.3.8-001" "REQ-29558-8.1.5.3.8-002"]
def afterFailure (action : FailureAction) (failed ongoing : List String) : List String :=
  match action with
  | .cancel => []
  | .proceed => ongoing.filter (!failed.contains ·)

/-- After `PROCEED` no failed EAS goes on. -/
theorem afterFailure_not_failed (a : FailureAction) (f o : List String) (x : String)
    (h : x ∈ afterFailure a f o) : x ∉ f := by
  cases a
  · simp [afterFailure] at h
  · have := (List.mem_filter.mp h).2
    simpa using this

/-- A strong affinity places all the EASs of the bundle in the same EDN. -/
@[req "REQ-29558-8.1.5.3.7-001"]
def strongAffinityOk (edns : List String) : Bool := edns.all fun e => edns.head? == some e

theorem strongAffinityOk_same (edns : List String) (h : strongAffinityOk edns = true)
    (a b : String) (ha : a ∈ edns) (hb : b ∈ edns) : a = b := by
  have h' := List.all_eq_true.mp h
  have ha' := h' a ha
  have hb' := h' b hb
  have := (eq_of_beq ha').symm.trans (eq_of_beq hb')
  exact Option.some.inj this

/-! ## QoS sessions (clause 8.5.5) -/

/-- The indication to disable the signalling of QoS flow parameter changes to the UE: the value
supplied now, else the one supplied before, else `false`. -/
@[req "REQ-29558-8.5.5.2.2-006" "REQ-29558-8.5.5.2.3-003"]
def disUeNotif (supplied previous : Option Bool) : Bool :=
  (supplied.orElse fun _ => previous).getD false

theorem disUeNotif_default : disUeNotif none none = false := rfl

/-! ## ACR management events (clause 8.6.5) -/

/-- The events of an ACR management report that carry the endpoint of an EAS: the T-EAS for
`ACR_MONITORING` and `ACR_FACILITATION`, the EAS to start or stop the ACT with for
`ACT_START_STOP`. -/
inductive EasEndpointRole
  | targetEas
  | actEas
  deriving Repr, DecidableEq

/-- Which endpoint the `easEndPoint` attribute carries for an event, if any. -/
@[req "REQ-29558-8.6.5.2.6-001" "REQ-29558-8.6.5.2.6-002" "REQ-29558-8.6.5.2.6-003"]
def easEndpointRole : String → Option EasEndpointRole
  | "ACR_MONITORING" => some .targetEas
  | "ACR_FACILITATION" => some .targetEas
  | "ACT_START_STOP" => some .actEas
  | _ => none

/-- The service continuity planning indication of a subscription: the EES monitors whether the
UEs enter the predicted location only when it is set. -/
@[req "REQ-29558-8.6.5.2.3-008" "REQ-29558-8.6.5.2.6-011"]
def monitorsPredictedLocation (servContPlanInd : Option Bool) : Bool :=
  servContPlanInd.getD false

/-- `true` means that service continuity planning is performed, `false` that it is not. -/
@[req "REQ-29558-8.6.5.2.6-012" "REQ-29558-8.6.5.2.6-013"]
theorem monitorsPredictedLocation_value (v : Bool) : monitorsPredictedLocation (some v) = v := rfl

/-- The expected time is the latest time at which the UE may reach the predicted location. -/
@[req "REQ-29558-8.6.5.2.13-001"]
def reachedInTime (predictExpTime : Option Nat) (arrival : Nat) : Bool :=
  predictExpTime.all (arrival ≤ ·)

/-! ## EES profile (clause 9.1.5) -/

/-- The per-EAS maps of the EES profile are keyed by EAS identifiers listed in `easIds`. -/
@[req "REQ-29558-9.1.5.2.3-001"]
def easBundleKeysOk (easIds : List String) (easBdlInfos : List (String × List String)) : Bool :=
  keyedBy easIds easBdlInfos

@[req "REQ-29558-9.1.5.2.3-002"]
def allowedMnoKeysOk (easIds : List String) (allowedMNOsInfo : List (String × List String)) :
    Bool :=
  keyedBy easIds allowedMNOsInfo

@[req "REQ-29558-9.1.5.2.3-003"]
def instantiationKeysOk (easIds : List String) (easInstInfo : List (String × String)) : Bool :=
  keyedBy easIds easInstInfo

@[req "REQ-29558-9.1.5.2.3-006"]
def loadInfoKeysOk (easIds : List String) (easLoadInfoList : List (String × Nat)) : Bool :=
  keyedBy easIds easLoadInfoList

/-- An EES serves an EEC only when the UE is in its service area. -/
@[req "REQ-29558-9.1.5.2.3-004"]
def eesServes (svcArea : Option (List String)) (ueArea : String) : Bool :=
  easServes svcArea ueArea

/-- When the EAS is to be instantiated: at a time, during time windows or on a schedule. -/
structure InstantiationCriteria where
  instantiationTime : Option Nat := none
  instWindows : List (Nat × Nat) := []
  scheds : List Nat := []
  deriving Repr, DecidableEq

/-- Whether instant `now` is one at which the EAS is to be instantiated. -/
@[req "REQ-29558-9.1.5.2.9-001" "REQ-29558-9.1.5.2.9-002" "REQ-29558-9.1.5.2.9-003"]
def instantiateAt (c : InstantiationCriteria) (now : Nat) : Bool :=
  c.instantiationTime == some now ||
    c.instWindows.any (fun w => w.1 ≤ now && now ≤ w.2) || c.scheds.contains now

/-! ## Common EAS bindings (clause 9.3.6) -/

/-- The endpoints of an EAS bundle are keyed by identifiers of `easIdsList`. -/
@[req "REQ-29558-9.3.6.2.5-001"]
def bundleEndpointKeysOk (easIdsList : List String) (easEndpoints : List (String × String)) :
    Bool :=
  keyedBy easIdsList easEndpoints

end FiveGLean.TS29558
