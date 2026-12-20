/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.SessionMisc

/-!
# Tests for TS 23.501 session presence, routing and AF influence
-/

namespace FiveGLean.TS23501

/-! ## Presence reporting -/

/-- Deactivation preserves the request stored in the UE context. -/
example (s : PresenceReportingState) (id : String) :
    (s.deactivate id).requested = s.requested := by
  simp [PresenceReportingState.deactivate]

/-- A set report includes its configured set identifier when a member is reported. -/
example : presenceReportIds ["area-1"] (some ⟨"set-1", ["area-1", "area-2"]⟩) =
    ["set-1", "area-1"] := by
  decide

/-! ## Network instance and analytics -/

/-- N6 inputs are the DNN and slice pair. -/
example : networkInstanceInputs .n6 ⟨"internet", "slice-a", none, none, none⟩ =
    ["internet", "slice-a"] := by
  decide

/-- A policy that needs analytics selects the configured delivery action. -/
example (t : AnalyticsTrigger) (p : AnalyticsTrigger → Bool) (d : AnalyticsDelivery)
    (h : p t = true) : analyticsDecision p d t = d := by
  simp [analyticsDecision, h]

/-! ## Forwarding and payload-header handling -/

/-- When both uplink controls apply, the service functions precede the local network. -/
example : uplinkServiceFunctionOrder true true =
    ["service-functions", "local-data-network"] := by
  decide

/-- A replacement request needs a header value. -/
example : PayloadHeaderRequest.wellFormed
    ⟨.replace, none, .everyMatch⟩ = false := by
  decide

/-- A non-replacement action can omit the header value. -/
example : PayloadHeaderRequest.wellFormed
    ⟨.detect, none, .firstMatchOnly⟩ = true := by
  decide

end FiveGLean.TS23501
