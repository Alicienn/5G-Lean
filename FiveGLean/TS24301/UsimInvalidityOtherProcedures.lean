/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.AttachReject

/-!
# TS 24.301: how long a USIM stays invalid after a rejection or a network initiated detach

The sentences of the detach, tracking area updating and service request procedures that consider
the USIM invalid until switch off, USIM removal or T3245 expiry (the `endsOn` events of
`UsimInvalidity`).
-/

namespace FiveGLean.TS24301.AttachReject

open FiveGLean.Spec

/-! ## Network initiated detach, "re-attach not required" -/

/-- EPS services invalid (causes #3, #6, #7 and #8). -/
@[req "REQ-24301-5.5.2.3.2-027", req "REQ-24301-5.5.2.3.2-036"]
def detachEpsUsimInvalidity : UsimInvalidity := { eps := true, nonEps := false }

/-- Non-EPS services invalid (cause #2). -/
@[req "REQ-24301-5.5.2.3.2-024"]
def detachNonEpsUsimInvalidity : UsimInvalidity := { eps := false, nonEps := true }

/-- Non-EPS services also invalid (causes #3, #6 and #8). -/
@[req "REQ-24301-5.5.2.3.2-032"]
def detachBothUsimInvalidity : UsimInvalidity := { eps := true, nonEps := true }

/-! ## Tracking area updating reject -/

/-- EPS services invalid (causes #3, #6, #7 and #8, EPS only and combined). -/
@[req "REQ-24301-5.5.3.2.5-033", req "REQ-24301-5.5.3.2.5-042", req "REQ-24301-5.5.3.3.5-022"]
def tauEpsUsimInvalidity : UsimInvalidity := { eps := true, nonEps := false }

/-- Non-EPS services invalid (cause #2, combined updating). -/
@[req "REQ-24301-5.5.3.3.4.3-006"]
def tauNonEpsUsimInvalidity : UsimInvalidity := { eps := false, nonEps := true }

/-- EPS and non-EPS services invalid (causes #3, #6 and #8). -/
@[req "REQ-24301-5.5.3.2.5-037", req "REQ-24301-5.5.3.3.5-014"]
def tauBothUsimInvalidity : UsimInvalidity := { eps := true, nonEps := true }

/-! ## Service request reject -/

/-- EPS services invalid (causes #3, #6, #7 and #8). -/
@[req "REQ-24301-5.6.1.5-038", req "REQ-24301-5.6.1.5-047"]
def serviceEpsUsimInvalidity : UsimInvalidity := { eps := true, nonEps := false }

/-- Non-EPS services also invalid (causes #3, #6 and #8). -/
@[req "REQ-24301-5.6.1.5-042"]
def serviceBothUsimInvalidity : UsimInvalidity := { eps := true, nonEps := true }

end FiveGLean.TS24301.AttachReject
