/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.6.5: UE information

The network asks for stored reports (radio link failure, connection
establishment failure, logged measurements, mobility history). The model keeps
which reports the UE holds and whether the registered PLMN may receive them;
report contents are abstract. NB-IoT, idle mode measurements, flight path and
the RACH reports are not modelled.
-/

namespace FiveGLean.TS36331.UeInfo

inductive Report where
  | rlf
  | connEstFail
  | logMeas
  | mobilityHistory
  deriving Repr, DecidableEq

/-- A stored report and whether the RPLMN is allowed to fetch it (the PLMN
identity list or PLMN identity stored with it). -/
structure Stored where
  report : Report
  plmnOk : Bool
  deriving Repr, DecidableEq

/-- The signalling radio bearer of the response. -/
inductive Srb where
  | srb1
  | srb2
  deriving Repr, DecidableEq

structure Response where
  reports : List Report
  srb : Srb
  deriving Repr, DecidableEq

/-- A report that may be sent. The mobility history has no PLMN condition. -/
def eligible (s : Stored) : Bool := s.report == .mobilityHistory || s.plmnOk

/-- `UEInformationResponse` to a request for `requested` (clause 5.6.5.3), only
after successful security activation. Logged measurements go on SRB2. -/
@[req "REQ-36331-5.6.5.3-001" "REQ-36331-5.6.5.3-040" "REQ-36331-5.6.5.3-042"]
def respond (secured : Bool) (stored : List Stored) (requested : List Report) :
    Option Response :=
  if !secured then none
  else
    let rs := (stored.filter fun s => requested.contains s.report && eligible s).map (·.report)
    some { reports := rs, srb := if rs.contains .logMeas then .srb2 else .srb1 }

/-- Upon confirmed delivery the sent RLF and connection establishment failure
reports are discarded. The mobility history is kept, and so is the logged
measurement report, whose sent entries alone are discarded
(`UeInfoContents.logAfterDelivery`). -/
@[req "REQ-36331-5.6.5.3-012" "REQ-36331-5.6.5.3-015"]
def onDelivered (stored : List Stored) (sent : List Report) : List Stored :=
  stored.filter fun s =>
    s.report == .mobilityHistory || s.report == .logMeas || !sent.contains s.report

/-- Nothing is reported without AS security. -/
theorem unsecured_silent (st : List Stored) (rq : List Report) : respond false st rq = none := rfl

/-- Only requested reports that the RPLMN may fetch are sent. -/
theorem respond_sound (st : List Stored) (rq : List Report) (r : Response)
    (h : respond true st rq = some r) (x : Report) (hx : x ∈ r.reports) :
    x ∈ rq ∧ ∃ s ∈ st, s.report = x ∧ eligible s = true := by
  simp only [respond, Bool.not_true, Bool.false_eq_true, ite_false, Option.some.injEq] at h
  subst h
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hm, hc⟩ := List.mem_filter.mp hs
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
  exact ⟨hc.1, s, hm, rfl, hc.2⟩

example : respond true [⟨.rlf, true⟩, ⟨.logMeas, false⟩] [.rlf, .logMeas] =
    some ⟨[.rlf], .srb1⟩ := by decide

end FiveGLean.TS36331.UeInfo
