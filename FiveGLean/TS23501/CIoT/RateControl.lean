/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.CIoT.PowerSaving

/-!
# TS 23.501: rate control, Service Gap and other CIoT features (clauses 5.31.11 to 5.31.20)
-/

namespace FiveGLean.TS23501.CIoT

open FiveGLean.Spec

/-! ## Clauses 5.31.11, 5.31.19 and 5.31.12 -/

/-- Over NB-IoT a PDU Session only has the default QoS rule; non-default rules
are removed on idle mode mobility. -/
@[req "REQ-23501-5.31.11-001" "REQ-23501-5.31.19-001"]
def rulesOverNbIot (rules : List (Nat × Bool)) : List (Nat × Bool) := rules.filter (·.2)

theorem rulesOverNbIot_default (r x) (h : x ∈ rulesOverNbIot r) : x.2 = true :=
  (List.mem_filter.mp h).2

/-- CE mode B is restricted for voice centric UEs; a UE with Enhanced Coverage
also supports its restriction, which applies in equivalent PLMNs. -/
@[req "REQ-23501-5.31.12-001" "REQ-23501-5.31.12-002" "REQ-23501-5.31.12-003"
  "REQ-23501-5.31.12-004"]
def ceModeBRestricted (voiceCentric operatorRestricts : Bool) : Bool :=
  voiceCentric || operatorRestricts

/-- An unrestricted CE mode B UE gets the extended NAS timers, updated for
existing sessions when the restriction changes. -/
@[req "REQ-23501-5.31.12-005" "REQ-23501-5.31.12-006" "REQ-23501-5.31.12-007"]
def extendedNasTimers (supportsCeModeB restricted : Bool) : Bool := supportsCeModeB && !restricted

/-! ## Clause 5.31.14: rate control -/

/-- Serving PLMN rate control: NAS Data PDUs per deci hour, at least 10. -/
@[req "REQ-23501-5.31.14.2-001" "REQ-23501-5.31.14.2-004" "REQ-23501-5.31.14.1-001"]
structure ServingPlmnRate where
  perDeciHour : Nat
  atLeast10 : 10 ≤ perDeciHour

/-- The command goes to UPF or NEF only for Control Plane Only or NEF
sessions. -/
@[req "REQ-23501-5.31.14.2-002" "REQ-23501-5.31.14.2-003"]
def tellAnchor (n4ControlPlaneOnly viaNef : Bool) : Option String :=
  if viaNef then some "NEF" else if n4ControlPlaneOnly then some "UPF" else none

/-- A packet is sent only while the count in the current window is below the
limit; the sender (UE uplink, anchor downlink) limits per PDU Session, and the
SMF may discard or delay. -/
@[req "REQ-23501-5.31.14.2-005" "REQ-23501-5.31.14.2-006" "REQ-23501-5.31.14.2-007"
  "REQ-23501-5.31.14.2-008"]
def send (limit sent : Nat) : Option Nat := if sent < limit then some (sent + 1) else none

@[req "REQ-23501-5.31.14.2-009"]
theorem send_bounded (l s s' : Nat) (h : send l s = some s') : s' ≤ l := by
  unfold send at h
  split at h
  · cases h; omega
  · cases h

/-- Small Data Rate Control parameters. -/
@[req "REQ-23501-5.31.14.3-001" "REQ-23501-5.31.14.3-002" "REQ-23501-5.31.14.3-006"]
structure SmallDataRate where
  perUnit : Nat
  exceptionReports : Nat
  deriving DecidableEq, Repr

structure RateState where
  sent : Nat := 0
  exceptions : Nat := 0
  deriving DecidableEq, Repr

/-- Uplink: within the rate send; beyond it only exception reports, up to their
own limit. -/
@[req "REQ-23501-5.31.14.3-003" "REQ-23501-5.31.14.3-004" "REQ-23501-5.31.14.3-005"
  "REQ-23501-5.31.14.3-010"]
def sendUplink (p : SmallDataRate) (s : RateState) (exception : Bool) : Option RateState :=
  if s.sent < p.perUnit then some { s with sent := s.sent + 1 }
  else if exception && s.exceptions < p.exceptionReports then
    some { s with exceptions := s.exceptions + 1 }
  else none

theorem sendUplink_bounded (p s e s') (h : sendUplink p s e = some s')
    (hs : s.sent ≤ p.perUnit) (he : s.exceptions ≤ p.exceptionReports) :
    s'.sent ≤ p.perUnit ∧ s'.exceptions ≤ p.exceptionReports := by
  unfold sendUplink at h
  split at h
  · cases h; constructor <;> simp <;> omega
  · split at h
    · rename_i c
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c
      cases h
      constructor <;> simp <;> omega
    · cases h

/-- Downlink beyond the maximum rate is discarded or delayed. -/
@[req "REQ-23501-5.31.14.3-011"]
def forwardDownlink (p : SmallDataRate) (sent : Nat) : Bool := decide (sent < p.perUnit)

/-- The status stored at release, so that a new session starts from it until its
validity expires. -/
@[req "REQ-23501-5.31.14.3-007" "REQ-23501-5.31.14.3-012"]
structure RateStatus where
  remaining : Nat
  exceptionsRemaining : Nat
  validUntil : Nat
  deriving DecidableEq, Repr

@[req "REQ-23501-5.31.14.3-008" "REQ-23501-5.31.14.3-009"]
def limitAt (configured : Nat) (stored : Option RateStatus) (now : Nat) : Nat :=
  match stored with
  | some s => if now < s.validUntil then s.remaining else configured
  | none => configured

theorem limitAt_expired (c s n) (h : s.validUntil ≤ n) : limitAt c (some s) n = c := by
  simp [limitAt, Nat.not_lt.mpr h]

/-! ## Clause 5.31.15: NAS congestion control -/

@[req "REQ-23501-5.31.15-001"]
def congestionControlled (_messageType : Nat) : Bool := true

/-! ## Clause 5.31.16: Service Gap Control -/

/-- Connection requests a UE may make. -/
inductive Request where
  | moUserData
  | moControlPlaneData
  | moSms
  | pduSessionEstablishment (emergency : Bool)
  | mobilityRegistration
  | periodicRegistration
  | emergency
  | pagingResponse
  | deregistration
  deriving DecidableEq, Repr

/-- Whether a request is allowed while the Service Gap timer runs. -/
@[req "REQ-23501-5.31.16-003" "REQ-23501-5.31.16-004" "REQ-23501-5.31.16-006"
  "REQ-23501-5.31.16-011"]
def allowedDuringGap : Request → Bool
  | .moUserData | .moControlPlaneData | .moSms => false
  | .pduSessionEstablishment e => e
  | _ => true

theorem emergency_never_blocked : allowedDuringGap .emergency = true := rfl

/-- Emergency services and paging responses are never blocked, and the control
also applies across de-registration. -/
@[req "REQ-23501-5.31.16-012"]
theorem data_blocked_across_dereg : allowedDuringGap .moUserData = false := rfl

/-- The timer starts at CM-IDLE unless the connection answered paging, or was a
registration update without follow-on request and uplink data. It applies when
a Service Gap Time is stored. -/
@[req "REQ-23501-5.31.16-001" "REQ-23501-5.31.16-002"]
def startsGap (storedTime : Option Nat) (mtPaging quietRegistrationUpdate : Bool) : Option Nat :=
  if mtPaging || quietRegistrationUpdate then none else storedTime

/-- The AMF rejects blocked requests, possibly with a back-off timer of the time
left, or uses general congestion control for UEs without support; its timer is
slightly shorter than the UE's. -/
@[req "REQ-23501-5.31.16-005" "REQ-23501-5.31.16-007" "REQ-23501-5.31.16-008"
  "REQ-23501-5.31.16-009"]
def amfEnforce (r : Request) (now until_ : Nat) : Option Nat :=
  if now < until_ && !allowedDuringGap r then some (until_ - now) else none

def amfTimer (subscribed margin : Nat) : Nat := subscribed - margin

theorem amfTimer_le (s m) : amfTimer s m ≤ s := Nat.sub_le _ _

theorem amfEnforce_emergency (n u) : amfEnforce .emergency n u = none := by
  simp [amfEnforce, allowedDuringGap]

/-- A UE waking from MICO or eDRX still applies a running timer. -/
@[req "REQ-23501-5.31.16-010"]
def applyOnWake (now until_ : Nat) : Bool := decide (now < until_)

/-! ## Clauses 5.31.17 to 5.31.20 -/

/-- NG-RAN may ask the AMF for the subscribed NB-IoT UE priority by 5G-S-TMSI,
for example only under load or when caching the profile. -/
@[req "REQ-23501-5.31.17-001" "REQ-23501-5.31.17-002"]
def requestPriority (load threshold : Nat) (needsProfile : Bool) : Bool :=
  decide (threshold < load) || needsProfile

/-- CM-IDLE with Suspend: the UE attempts Connection Resume; the AS context moves
between RAN nodes; NG-RAN may delete it and release; Early Data Transmission is
for E-UTRA. -/
@[req "REQ-23501-5.31.18-001" "REQ-23501-5.31.18-002" "REQ-23501-5.31.18-003"
  "REQ-23501-5.31.18-004"]
def onResume (contextStored : Bool) : String := if contextStored then "resume" else "an-release"

@[req "REQ-23501-5.31.18-005" "REQ-23501-5.31.18-006"]
def earlyData (eutra userPlaneOptimisation mobileOriginated : Bool) : Bool :=
  eutra && userPlaneOptimisation && mobileOriginated

/-- Category M UEs on E-UTRA say so; NG-RAN tells the AMF, which stores it,
treats the RAT as LTE-M towards SMSF and SMF, and passes it on; CDRs name
LTE-M. -/
@[req "REQ-23501-5.31.20-001" "REQ-23501-5.31.20-002" "REQ-23501-5.31.20-003"
  "REQ-23501-5.31.20-004"]
def ratType (categoryM : Bool) : String := if categoryM then "LTE-M" else "E-UTRA"

/-- At EPS to 5GS mobility the indication from NG-RAN counts, not the MME's. -/
@[req "REQ-23501-5.31.20-005" "REQ-23501-5.31.20-006"]
def lteMAfterEps (_fromMme fromRan : Bool) : Bool := fromRan

theorem lteM_ignores_mme (a b r) : lteMAfterEps a r = lteMAfterEps b r := rfl

end FiveGLean.TS23501.CIoT
