/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.Types

/-!
# TS 29.512 clauses 4.2.6.7 to 4.2.6.9: data rate control per UE and slice,
per network slice and per 5G VN group
-/

namespace FiveGLean.TS29512

/-! ## Rate of a UE in a slice (4.2.6.7) -/

/-- The rates a PDU session contributes: the authorized Session-AMBR and the
maximum rates of its GBR rules. -/
structure SessionRate where
  sessionId : String
  ambr : Nat := 0
  gbrMbr : List Nat := []
  deriving DecidableEq, Repr

def SessionRate.total (s : SessionRate) : Nat := s.ambr + s.gbrMbr.sum

/-- The utilized rate of a UE in a slice, over all its PDU sessions there. -/
@[req "REQ-29512-4.2.6.7-001" "REQ-29512-4.2.6.7-002" "REQ-29512-4.2.6.7-003"
  "REQ-29512-4.2.6.7-005"]
def utilizedRate (sessions : List SessionRate) : Nat := (sessions.map (·.total)).sum

/-- Termination releases the rates of the session. -/
@[req "REQ-29512-4.2.6.7-004"]
def releaseSession (id : String) (sessions : List SessionRate) : List SessionRate :=
  sessions.filter (·.sessionId != id)

theorem utilizedRate_release_le (id l) : utilizedRate (releaseSession id l) ≤ utilizedRate l := by
  induction l with
  | nil => simp [releaseSession]
  | cons a l ih =>
    simp only [releaseSession, List.filter_cons, utilizedRate] at ih ⊢
    split <;> simp only [List.map_cons, List.sum_cons] <;> omega

/-- The restrictions applied to the sessions. -/
inductive RateAction where
  | strengthen
  | relax
  | unchanged
  deriving DecidableEq, Repr

/-- Restrictions are strengthened at or above a share of the subscribed rate and
relaxed below it. -/
@[req "REQ-29512-4.2.6.7-006" "REQ-29512-4.2.6.7-007"]
def rateAction (percent subscribed utilized : Nat) : RateAction :=
  if subscribed * percent ≤ utilized * 100 then .strengthen else .relax

/-- A request over the subscribed rate may be refused. -/
@[req "REQ-29512-4.2.6.7-008"]
def ueSliceAdmission (subscribed utilized requested : Nat) : Option (Nat × String) :=
  if subscribed < utilized + requested then some (403, "EXCEEDED_UE_SLICE_DATA_RATE") else none

/-! ## Network slice and 5G VN group data rate (4.2.6.8, 4.2.6.9) -/

/-- What the remaining rate is counted for. -/
inductive RateScope where
  | slice
  | vnGroup
  deriving DecidableEq, Repr

/-- The application error of the scope. -/
@[req "REQ-29512-4.2.6.9.1-012" "REQ-29512-4.2.6.9.1-014"]
def RateScope.error : RateScope → String
  | .slice => "EXCEEDED_SLICE_DATA_RATE"
  | .vnGroup => "EXCEEDED_GROUP_DATA_RATE"

/-- How the rate is controlled. -/
inductive RateMethod where
  | pcfQos
  | nwdaf
  deriving DecidableEq, Repr

/-- The method chosen by configuration; groups only use the PCF based one. -/
@[req "REQ-29512-4.2.6.8.1-003" "REQ-29512-4.2.6.9.1-002" "REQ-29512-4.2.6.9.1-003"
  "REQ-29512-4.2.6.9.1-004"]
def rateMethod (scope : RateScope) (configured : RateMethod) : RateMethod :=
  match scope with
  | .slice => configured
  | .vnGroup => .pcfQos

/-- The operator maximum of a slice bounds what the PCF lets through. -/
@[req "REQ-29512-4.2.6.8.1-001" "REQ-29512-4.2.6.8.1-002" "REQ-29512-4.2.6.8.1-004"
  "REQ-29512-4.2.6.9.1-001"]
def withinMaximum (maximum utilized : Nat) : Bool := decide (utilized ≤ maximum)

/-- The difference a change of authorized rates makes. -/
@[req "REQ-29512-4.2.6.8.2-004" "REQ-29512-4.2.6.8.2-005" "REQ-29512-4.2.6.8.2-006"
  "REQ-29512-4.2.6.8.2-007"]
def rateDelta (oldRate newRate : SessionRate) : Int := (newRate.total : Int) - oldRate.total

/-- The remaining rate in the UDR, after taking a request. -/
@[req "REQ-29512-4.2.6.8.2-001" "REQ-29512-4.2.6.8.2-002" "REQ-29512-4.2.6.8.2-003"
  "REQ-29512-4.2.6.8.2-008"]
def takeRate (scope : RateScope) (remaining wanted : Nat) : (Nat × String) ⊕ Nat :=
  if wanted ≤ remaining then .inr (remaining - wanted) else .inl (403, scope.error)

/-- Establishment and modification deduct what is taken, or are refused. -/
@[req "REQ-29512-4.2.6.8.2-009" "REQ-29512-4.2.6.8.2-010" "REQ-29512-4.2.6.8.2-011"
  "REQ-29512-4.2.6.8.2-012"]
theorem takeRate_ok {s r w n} (h : takeRate s r w = .inr n) : n + w = r := by
  unfold takeRate at h
  split at h
  · injection h
    omega
  · simp at h

@[req "REQ-29512-4.2.6.8.2-013"]
theorem takeRate_refused (s r w) (h : r < w) : takeRate s r w = .inl (403, s.error) := by
  have c : ¬ w ≤ r := by omega
  simp [takeRate, c]

/-- A new authorized rate replaces the old one in the remaining rate, giving back
on a decrease; the SMF may confirm the allocation, and a failure recalculates. -/
@[req "REQ-29512-4.2.6.8.2-014" "REQ-29512-4.2.6.8.2-015" "REQ-29512-4.2.6.8.2-016"
  "REQ-29512-4.2.6.8.2-017"]
def updateRemaining (remaining old new : Nat) : Nat := remaining + old - new

theorem updateRemaining_restore (r o n : Nat) (h : n ≤ r + o) :
    updateRemaining (updateRemaining r o n) n o = r := by
  simp only [updateRemaining]
  omega

/-- Termination gives the utilized rate back. -/
@[req "REQ-29512-4.2.6.8.2-018"]
def releaseRate (remaining : Nat) (s : SessionRate) : Nat := remaining + s.total

/-- At or below the threshold of the remaining rate, restrictions are
strengthened, above it recovered. -/
@[req "REQ-29512-4.2.6.8.2-019" "REQ-29512-4.2.6.8.2-020"]
def remainingAction (threshold remaining : Nat) : RateAction :=
  if remaining ≤ threshold then .strengthen else .relax

/-- With the NWDAF, the rate is compared with "mbrUl" and "mbrDl" of the slice
policy data. -/
@[req "REQ-29512-4.2.6.8.3-001" "REQ-29512-4.2.6.8.3-004"]
def nwdafAction (mbr utilized : Ambr) : RateAction :=
  if mbr.uplink ≤ utilized.uplink || mbr.downlink ≤ utilized.downlink then .strengthen
  else .relax

/-- Requests increasing the rate over the limit may be refused or not served with
new rules. -/
@[req "REQ-29512-4.2.6.8.3-002" "REQ-29512-4.2.6.8.3-003"]
def nwdafRefuses (a : RateAction) (increases : Bool) : Option (Nat × String) :=
  if a == .strengthen && increases then some (403, "EXCEEDED_SLICE_DATA_RATE") else none

/-! ### Maximum group data rate from the UDR -/

/-- The maximum group data rate from subscription and policy data. -/
structure GroupRates where
  subscription : Option Nat := none
  policy : Option Nat := none
  deriving DecidableEq, Repr

/-- Where the maximum comes from: the AF provisioned subscription data, the
operator policy data, or both. -/
@[req "REQ-29512-4.2.6.9.1-005" "REQ-29512-4.2.6.9.1-006" "REQ-29512-4.2.6.9.1-007"
  "REQ-29512-4.2.6.9.1-008"]
def GroupRates.maximum (g : GroupRates) : Option Nat := g.subscription.or g.policy

/-- A value retrieved or notified from the subscription data that differs from
the policy data is written there, and the remaining rate is adjusted. -/
@[req "REQ-29512-4.2.6.9.1-009" "REQ-29512-4.2.6.9.1-010" "REQ-29512-4.2.6.9.1-011"
  "REQ-29512-4.2.6.9.1-013"]
def syncGroup (g : GroupRates) (utilized : Nat) : GroupRates × Option Nat :=
  match g.subscription with
  | some m => ({ g with policy := some m }, some (m - utilized))
  | none => (g, g.policy.map (· - utilized))

theorem syncGroup_policy (g u m) (h : g.subscription = some m) :
    (syncGroup g u).1.policy = some m := by
  simp [syncGroup, h]

end FiveGLean.TS29512
