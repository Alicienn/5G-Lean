/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.591: value constraints stated in the attribute descriptions

Constraints that the generated attribute tables cannot express: deprecated attributes, the value
of `anyUeId`, the keys of maps, the notification URI and the identity of the target AF.
-/

namespace FiveGLean.TS29591

open FiveGLean.Spec

/-- The deprecated attributes of a `NefEventNotification` and the ones that replace them. -/
def deprecatedAttributes : List (String × String) :=
  [("msQoeMetrInfos", "msQoeMetrics"), ("msConsumpInfos", "msConsumpReports"),
   ("msNetAssInvInfos", "msNetAssistInvocation"), ("msDynPlyInvInfos", "msDynPlyInvocation"),
   ("msAccActInfos", "msAccess")]

/-- The attribute that a sender should use instead of `a`. -/
@[req "REQ-29591-5.1.6.2.4-001" "REQ-29591-5.1.6.2.4-002" "REQ-29591-5.1.6.2.4-003"
  "REQ-29591-5.1.6.2.4-004"]
def preferredAttr (a : String) : String := (deprecatedAttributes.lookup a).getD a

/-- `msAccActInfos` is replaced by `msAccess`. -/
@[req "REQ-29591-5.1.6.2.4-005"]
theorem preferredAttr_msAccAct : preferredAttr "msAccActInfos" = "msAccess" := by decide

/-- The same replacements in the clause 4 description of the notification. -/
@[req "REQ-29591-4.2.2.4.2-007" "REQ-29591-4.2.2.4.2-008" "REQ-29591-4.2.2.4.2-009"
  "REQ-29591-4.2.2.4.2-010"]
def preferredNotificationAttr (a : String) : String := preferredAttr a

/-- The media streaming access activity replacement in clause 4. -/
@[req "REQ-29591-4.2.2.4.2-011"]
theorem preferredNotificationAttr_msAccAct :
    preferredNotificationAttr "msAccActInfos" = "msAccess" := by decide

/-- No preferred attribute is itself deprecated. -/
theorem preferredAttr_idem (a : String) : preferredAttr (preferredAttr a) = preferredAttr a := by
  by_cases h1 : a = "msQoeMetrInfos"
  · subst h1; decide
  by_cases h2 : a = "msConsumpInfos"
  · subst h2; decide
  by_cases h3 : a = "msNetAssInvInfos"
  · subst h3; decide
  by_cases h4 : a = "msDynPlyInvInfos"
  · subst h4; decide
  by_cases h5 : a = "msAccActInfos"
  · subst h5; decide
  have : deprecatedAttributes.lookup a = none := by
    simp only [deprecatedAttributes, List.lookup, beq_eq_false_iff_ne.mpr h1,
      beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3, beq_eq_false_iff_ne.mpr h4,
      beq_eq_false_iff_ne.mpr h5]
  simp [preferredAttr, this]

/-- `anyUeId` is `true` when the subscription applies to any UE and `false` otherwise. -/
@[req "REQ-29591-5.1.6.2.8-001"]
def anyUeId (appliesToAnyUe : Bool) : Bool := appliesToAnyUe

/-- A map whose keys are the value of one attribute of its entries: the key of each entry is
the attribute. -/
def keyedBy {β : Type} (key : β → String) (m : List (String × β)) : Bool :=
  m.all fun e => e.1 == key e.2

theorem keyedBy_mem {β : Type} (key : β → String) (m : List (String × β))
    (h : keyedBy key m = true) (e : String × β) (he : e ∈ m) : e.1 = key e.2 := by
  have := List.all_eq_true.mp h e he
  simpa using this

/-- One entry of the `inferAnaSubs` map: its analytics event. -/
structure InferAnaSub where
  anaEvent : String
  deriving Repr

/-- The key of an `inferAnaSubs` entry is its `anaEvent`. -/
@[req "REQ-29591-5.8.6.2.2-002" "REQ-29591-5.8.6.2.3-001"]
def inferAnaSubsOk (m : List (String × InferAnaSub)) : Bool := keyedBy (·.anaEvent) m

/-- One entry of the `inferResults` map: the event it reports. -/
structure EventNotification where
  event : String
  deriving Repr

/-- The key of an `inferResults` entry is its `event`. -/
@[req "REQ-29591-5.8.6.2.2-003"]
def inferResultsOk (m : List (String × EventNotification)) : Bool := keyedBy (·.event) m

/-- Notifications are delivered to the URI of the subscription. -/
@[req "REQ-29591-5.9.6.2.2-001" "REQ-29591-5.9.6.2.3-001"]
def deliveryUri (notifUri : String) : String := notifUri

/-- The `targetServerId` of an `InferEventSubsc` identifies the target AF VFL server. -/
@[req "REQ-29591-5.8.3.2.3.1-003"]
def targetsServer (servers : List String) (targetServerId : String) : Bool :=
  servers.contains targetServerId

end FiveGLean.TS29591
