/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29549.Framework

/-!
# TS 29.549: value constraints of clause 7 that the tables do not express

Statements relating the values of several attributes, written as executable
checks over abstract values.
-/

namespace FiveGLean.TS29549

open FiveGLean.Spec

/-- A map keyed by UE identifiers is well keyed when every key is one of the
identifiers the map is about. -/
def keyedBy {α} (targets : List String) (m : List (String × α)) : Bool :=
  m.all fun e => targets.contains e.1

/-- Location history report: the keys of `locData` are the identifiers of the
VAL UEs or users whose history is reported. -/
@[req "REQ-29549-7.1.4.6.2.6-001"]
def locHistoryKeysOk (reportedUes : List String) (locData : List (String × String)) : Bool :=
  keyedBy reportedUes locData

/-- `timingUEsMovedIn` is keyed by identifiers listed in `moveInUEs`. -/
@[req "REQ-29549-7.5.1.4.2.21-001"]
def movedInTimingOk (moveInUEs : List String) (timing : List (String × Nat)) : Bool :=
  keyedBy moveInUEs timing

/-- UE RAT analytics: the map is keyed by the requested UEs, or by the members
of the requested VAL group. -/
@[req "REQ-29549-7.10.12.6.2.7-001"]
def ueRatKeysOk (valUeIds groupMembers : List String) (m : List (String × String)) : Bool :=
  keyedBy (valUeIds ++ groupMembers) m

/-- An accepted map only has keys among the targets. -/
theorem keyedBy_mem {α} (targets : List String) (m : List (String × α))
    (h : keyedBy targets m = true) (e : String × α) (he : e ∈ m) : e.1 ∈ targets := by
  have := List.all_eq_true.mp h e he
  simpa using this

/-- The UE-to-UE analytics data are about a subset of the UEs of the
subscription. -/
@[req "REQ-29549-7.10.3.4.2.6-001"]
def u2uSubsetOk (subscribed reported : List String) : Bool :=
  reported.all subscribed.contains

/-- The last path segment of a resource URI. -/
def lastSegment (uri : String) : String := (uri.splitOn "/").getLastD ""

/-- `bdtConfigId` of a BDT notification equals the `bdtPolConfigId` variable of
the resource URI given in `notifId`. -/
@[req "REQ-29549-7.4.1.4.2.20-001"]
def bdtConfigIdOk (notifId bdtConfigId : String) : Bool :=
  lastSegment notifId == bdtConfigId

/-- Target identifiers of a QoS monitoring subscription. -/
structure MonitoringTargets where
  valUeIds : List String := []
  valGroupId : Option String := none
  valStreamIds : List String := []
  deriving DecidableEq, Repr

/-- The attributes of a `MonitoringSubscription` whose presence depends on immediate reporting
and feature negotiation. -/
structure MonitoringReporting where
  notifUri : Option String := none
  monRep : Option String := none
  suppFeat : Option String := none
  deriving DecidableEq, Repr

/-- `notifUri` is present exactly for subscriptions without immediate reporting; the NRM server
gives `monRep` when immediate reporting is requested and data is available; `suppFeat` only when
features are negotiated. -/
@[req "REQ-29549-7.4.2.4.2.7-001" "REQ-29549-7.4.2.4.2.7-002"
  "REQ-29549-7.4.2.4.2.7-003" "REQ-29549-7.4.2.4.2.7-004"]
def MonitoringReporting.ok (immediate negotiation : Bool) (report : Option String)
    (r : MonitoringReporting) : Bool :=
  r.notifUri.isNone == immediate && r.monRep == (if immediate then report else none) &&
    r.suppFeat.isSome == negotiation

theorem MonitoringReporting.ok_immediate (n : Bool) (d : Option String) (r : MonitoringReporting)
    (h : r.ok true n d = true) : r.notifUri = none ∧ r.monRep = d := by
  simp only [MonitoringReporting.ok, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨Option.isNone_iff_eq_none.mp h.1.1, h.1.2⟩

/-- A modification of a monitoring subscription keeps its targets. -/
@[req "REQ-29549-7.4.2.2.3.3.3-003" "REQ-29549-5.5.3.2.6.2-005"]
def targetsUnchanged (old new : MonitoringTargets) : Bool := decide (old = new)

/-- An accepted modification leaves the targets identical. -/
theorem targetsUnchanged_eq (a b : MonitoringTargets) (h : targetsUnchanged a b = true) :
    a = b := of_decide_eq_true h

/-- The aggregation granularity window fits in the measurement period (both in
seconds; an absent value imposes nothing). -/
@[req "REQ-29549-7.4.2.4.2.6-002"]
def aggregationWindowOk (window period : Option Nat) : Bool :=
  match window, period with
  | some w, some p => decide (w ≤ p)
  | _, _ => true

/-- A SEAL event notification goes only to a VAL server holding an Individual
SEAL Events Subscription for the event. -/
@[req "REQ-29549-7.5.1.3.2.1-001"]
def mayNotify (subscriptions : List (String × String)) (server event : String) : Bool :=
  subscriptions.contains (server, event)

/-- Without any subscription no notification is allowed. -/
theorem mayNotify_nil (server event : String) : mayNotify [] server event = false := rfl

end FiveGLean.TS29549
