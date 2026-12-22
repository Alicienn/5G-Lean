/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29520.Api
import FiveGLean.TS29520.Behaviour
import FiveGLean.TS29520.DataEvents
import FiveGLean.TS29520.DataTypes

/-!
# TS 29.520: example exchanges

Executable checks of the statements of clause 4 on concrete messages.
-/

namespace FiveGLean.TS29520.Tests

open FiveGLean.TS29520 FiveGLean.TS29518.Data

/-- A network performance subscription for any UE. -/
private def anyUeNwPerf (withArea : Bool) : Instance :=
  { values := [("notificationURI", ""), ("eventSubscriptions", ""), ("event", ""), ("tgtUe", ""),
      ("anyUe", "true"), ("nwPerfRequs", "")] ++
      (if withArea then [("networkArea", "")] else []),
    atoms := ["feat=NetworkPerformance", "ev=NETWORK_PERFORMANCE", "anyUe=true"] }

/-- A network area is mandatory when the target is any UE. -/
example : respects Events.rules_4_2_2_2_2 (anyUeNwPerf true) = true := by decide
example : respects Events.rules_4_2_2_2_2 (anyUeNwPerf false) = false := by decide

/-- A period that starts in the past and ends in the future is rejected, even
when the request is otherwise acceptable. -/
example : (serve Events.replies_4_2_2_2_2
    { atoms := ["postOk", "periodStartsInPast", "periodEndsInFuture"] }).map
      (fun r => (r.status, r.cause)) = some (400, "BOTH_STAT_PRED_NOT_ALLOWED") := by decide

example : (serve Events.replies_4_2_2_2_2 { atoms := ["postOk"] }).map (·.status) = some 201 := by
  decide

/-- Analytics that do not exist give an empty answer. -/
example : (serve Analytics.replies_4_3_2_2_2 { atoms := ["requestOk"] }).map (·.status) =
    some 204 := by decide

/-- Events muted, then retrieved, then unmuted, arrive once and in order. -/
example : (((((({} : Muting Nat).event 1).flag .deactivate).event 2 |>.flag .retrieval).event 3
    |>.flag .activate).event 4).sent = [1, 2, 3, 4] := by decide

/-- The request URI of the subscriptions collection. -/
example : FiveGLean.TS29518.Api.resourceUri "https://nwdaf.example" Api.eventsSubscription
    "/subscriptions" = "https://nwdaf.example/nnwdaf-eventssubscription/v1/subscriptions" := by
  decide

/-- A roaming request that cannot be served is answered with `403 Forbidden`. -/
example : Api.errorStatus Api.eventsSubscription "NO_ROAMING_SUPPORT" = some 403 := by decide

/-- A retry delay is only given with the matching failure code. -/
example : respects DataEvents.rules_5_1_6_2_5
    { values := [("rvWaitTime", "30")], atoms := [] } = false := by decide

end FiveGLean.TS29520.Tests
