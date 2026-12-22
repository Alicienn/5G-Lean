/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29571.Generic
import FiveGLean.TS29571.Subscription

/-!
# TS 29.571 annex A.2: statements of the OpenAPI file

Most normative sentences of annex A.2 repeat the descriptions of clause 5; they
are mapped to the clause 5 requirements in `FiveGLean/TS29571/WaiversOpenApi.md`.
This module states, as theorems about the clause 5 models, the sentences that do
not appear in clause 5.
-/

namespace FiveGLean.TS29571

open FiveGLean.Spec

/-- The mixed IPv4/IPv6 notation is rejected; an individual `/128` prefix is allowed. -/
@[req "REQ-29571-A.2-001" "REQ-29571-A.2-002" "REQ-29571-A.2-003" "REQ-29571-A.2-004"]
theorem ipv6_openapi_statements :
    isValidIpv6Addr "::ffff:192.0.2.1" = false ∧ isValidIpv6Prefix "2001:db8::1/128" = true := by
  decide +kernel

/-- The presence conditions of the `ServiceAreaRestriction` schema. -/
@[req "REQ-29571-A.2-135" "REQ-29571-A.2-136" "REQ-29571-A.2-137"]
theorem ServiceAreaRestriction.valid_conditions (s : ServiceAreaRestriction) (h : s.valid = true) :
    s.restrictionType.isSome = s.areas.isSome ∧
    (s.restrictionType = some .notAllowedAreas → s.maxNumOfTAs = none) ∧
    (s.restrictionType = some .allowedAreas → s.maxNumOfTAsForNotAllowedAreas = none) := by
  unfold ServiceAreaRestriction.valid at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, h5⟩, h6⟩ := h
  refine ⟨h1, fun e => ?_, fun e => ?_⟩
  · simpa [e] using h5
  · simpa [e] using h6

/-- `RETRIEVAL` sends the stored events and mutes the subscription again. -/
@[req "REQ-29571-A.2-111"]
theorem NotificationFlag.retrieval_sends_buffered {α : Type} (st : SubscriptionMuteState α) :
    (NotificationFlag.retrieval.apply st).2 = st.buffered ∧
    (NotificationFlag.retrieval.apply st).1.muted = true := by
  simp [NotificationFlag.apply]

end FiveGLean.TS29571
