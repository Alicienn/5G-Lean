/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.244 clauses 5.27 to 5.30 and 5.32

IPUPS, downlink data delivery status, Reliable Data Service, Notify Start Pause
of Charging, quota exhaustion buffering and buffering at EAS relocation.
-/

namespace FiveGLean.TS29244.Buffering

/-! ## IPUPS (5.27) -/

/-- IPUPS applies to user plane traffic received over N9 across PLMNs when the
operator's policy says so. -/
@[req "REQ-29244-5.27-001"]
def ipupsActive (policy n9 interPlmn : Bool) : Bool := policy && n9 && interPlmn

/-- Rules: packets at the local F-TEID are forwarded to the remote F-TEID; the
rest are dropped. -/
@[req "REQ-29244-5.27-002" "REQ-29244-5.27-003"]
def ipupsForward (rules : List (Nat × Nat)) (teid : Nat) : Option Nat :=
  (rules.find? (·.1 == teid)).map (·.2)

theorem ipups_drops_unmatched (rules : List (Nat × Nat)) (t : Nat)
    (h : ∀ r ∈ rules, r.1 ≠ t) : ipupsForward rules t = none := by
  have : rules.find? (·.1 == t) = none := List.find?_eq_none.2 (by simpa using h)
  simp [ipupsForward, this]

/-- A UPF configured for IPUPS says so at association setup (UUPSI). -/
@[req "REQ-29244-5.27-004"]
def uupsi (configured : Bool) : Bool := configured

/-! ## Downlink data delivery status (5.28) -/

/-- Flags of the Apply Action of the FAR. -/
structure ApplyAction where
  buff : Bool := false
  drop : Bool := false
  forw : Bool := false
  bdpn : Bool := false
  ddpn : Bool := false
  deriving DecidableEq, Repr

/-- The BAR parameters for UPF buffering. -/
structure Bar where
  duration : Option Nat
  suggestedCount : Option Nat
  deriving DecidableEq, Repr

/-- The CP function may set these only for a UP function with the DDDS feature. -/
@[req "REQ-29244-5.28.1-001" "REQ-29244-5.28.1-002" "REQ-29244-5.28.1-003"
  "REQ-29244-5.28.1-004"]
def ddsAction (ddds buffered discarded : Bool) : Option ApplyAction :=
  if ddds then some { buff := true, bdpn := buffered, ddpn := discarded } else none

/-- Drop directly and notify. -/
@[req "REQ-29244-5.28.1-008"]
def dropAndNotify : ApplyAction := { drop := true, ddpn := true }

/-- Status of a downlink packet. -/
inductive Status where
  | buffered
  | discarded
  | dropped
  deriving DecidableEq, Repr

/-- The Downlink Data Report of one PDR, with the status. -/
@[req "REQ-29244-5.28.1-007"]
structure Report where
  pdr : Nat
  status : Status
  deriving DecidableEq, Repr

/-- The report for a packet of a service data flow, if the first of its kind. -/
@[req "REQ-29244-5.28.1-005" "REQ-29244-5.28.1-006" "REQ-29244-5.28.1-009"]
def onPacket (a : ApplyAction) (exceeded : Bool) (reported : List (Nat × Status)) (pdr : Nat) :
    Option Report :=
  let st : Option Status :=
    if a.drop && a.ddpn then some .dropped
    else if a.buff && a.ddpn && exceeded then some .discarded
    else if a.buff && a.bdpn then some .buffered
    else none
  match st with
  | some s => if reported.contains (pdr, s) then none else some ⟨pdr, s⟩
  | none => none

theorem onPacket_once (a : ApplyAction) (e : Bool) (r : List (Nat × Status)) (p : Nat)
    (x : Report) (h : onPacket a e r p = some x) : (x.pdr, x.status) ∉ r := by
  simp only [onPacket] at h
  split at h
  · split at h
    · cases h
    · rename_i hc
      cases h
      simpa using hc
  · cases h

/-! ## Reliable Data Service (5.29) -/

/-- RDS is used between the UE and the UP function for unstructured or non IP
sessions; the UE and UP function must support it. -/
@[req "REQ-29244-5.29-001" "REQ-29244-5.29-002"]
def rdsRequest (nonIp ueRds upRds : Bool) : Bool := nonIp && ueRds && upRds

/-- The response flag, and then the PCO indication to the UE when enabled in the
configuration. -/
@[req "REQ-29244-5.29-003" "REQ-29244-5.29-004"]
def rdsIndication (upAccepts configured : Bool) : Bool × Bool :=
  (upAccepts, upAccepts && configured)

/-! ## Notify Start Pause of Charging (5.30) -/

/-- Measurement state of one URR for pause of charging. -/
structure Urr where
  aspoc : Bool
  sspoc : Bool := false
  measuring : Bool := true
  deriving DecidableEq, Repr

/-- Which side sets which flag, when both CP and UP support NSPOC and, for SSPOC,
the peers do. -/
@[req "REQ-29244-5.30-001" "REQ-29244-5.30-002" "REQ-29244-5.30-003" "REQ-29244-5.30-005"]
def pauseFlags (cpNspoc upNspoc peersNspoc charging servingSide : Bool) : Bool × Bool :=
  (cpNspoc && upNspoc && peersNspoc && servingSide, cpNspoc && upNspoc && charging && !servingSide)

/-- The normal pause of charging procedures still apply. -/
@[req "REQ-29244-5.30-004"]
def normalProceduresApply (_nspoc : Bool) : Bool := true

/-- Session level request flags. -/
structure SessionFlags where
  sumpc : Bool := false
  rumuc : Bool := false
  deriving DecidableEq, Repr

/-- Stop or resume all URRs with ASPOC, whatever their Inactive Measurement
flag. -/
@[req "REQ-29244-5.30-006" "REQ-29244-5.30-007" "REQ-29244-5.30-008"]
def applySessionFlags (f : SessionFlags) (u : Urr) : Urr :=
  if !u.aspoc then u
  else if f.sumpc then { u with measuring := false }
  else if f.rumuc then { u with measuring := true }
  else u

/-- A created ASPOC URR measures unless both CIAM and INAM are set, or SUMPC is
set in the same message. -/
@[req "REQ-29244-5.30-009"]
def startsMeasuring (ciam inam sumpc : Bool) : Bool := !(ciam && inam) && !sumpc

/-- An update stops or resumes with INAM only when CIAM is set. -/
@[req "REQ-29244-5.30-010" "REQ-29244-5.30-011"]
def updateMeasurement (ciam inam : Bool) (u : Urr) : Urr :=
  if u.aspoc && ciam then { u with measuring := !inam } else u

theorem updateMeasurement_no_ciam (i : Bool) (u : Urr) : updateMeasurement false i u = u := by
  simp [updateMeasurement]

/-! ## Quota exhaustion and EAS relocation buffering (5.32.2, 5.32.3) -/

/-- At zero or exhausted quota with the quota action FAR set to buffer, packets
are buffered. -/
@[req "REQ-29244-5.32.2-001"]
def bufferAtQuota (quoac farBuffers : Bool) (quota : Nat) : Bool :=
  quoac && farBuffers && quota == 0

/-- With UDBC the number of packets, both directions, is bounded by the suggested
count. -/
@[req "REQ-29244-5.32.2-002"]
def bufferBounded {α : Type} (udbc : Bool) (count : Nat) (buffer : List α) (p : α) : List α :=
  if udbc && decide (count ≤ buffer.length) then buffer else buffer ++ [p]

/-- Uplink buffering at EAS relocation: UPBER, BUFF set, then FORW when done. -/
@[req "REQ-29244-5.32.3-001" "REQ-29244-5.32.3-002" "REQ-29244-5.32.3-003"]
def relocationAction (upber relocated : Bool) : Option ApplyAction :=
  if upber then some (if relocated then { forw := true } else { buff := true }) else none

end FiveGLean.TS29244.Buffering
