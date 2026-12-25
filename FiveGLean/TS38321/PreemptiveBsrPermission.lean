/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.UlReports

/-!
# TS 38.321 clause 5.4.7: the permission to trigger a Pre-emptive BSR

The clause says a Pre-emptive BSR "may" be triggered on the listed events, so the events give a
permission and the IAB-MT decides whether to use it.
-/

namespace FiveGLean.TS38321

/-- When Pre-emptive BSR is configured, it may be triggered for an IAB-MT if an UL grant is
provided to a child IAB node or UE, or a BSR is received from one. `choose`: the IAB-MT uses the
permission. -/
@[req "REQ-38321-5.4.7-001" "REQ-38321-5.4.7-002" "REQ-38321-5.4.7-003"]
def preemptiveBsrMayTrigger (configured grantToChild bsrFromChild choose : Bool) :
    Option ReportTriggering :=
  if configured && (grantToChild || bsrFromChild) && choose then some .triggerPreemptiveBsr
  else none

end FiveGLean.TS38321
