/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: network slice admission control procedures (clause 4.2.11)

Executable model of the NSACF side of the number-of-UEs and number-of-PDU-Sessions
availability check, of the Early Admission Control (EAC) notification and of the
quota distribution between NSACFs in roaming and hierarchical architectures.
-/

namespace FiveGLean.TS23502.Nsac

open FiveGLean.Spec

/-- An abstract S-NSSAI key. -/
abbrev Snssai := Nat

/-- Why the AMF contacts the NSACF around a UE Configuration Update. -/
inductive UpdateFlag where
  | increase
  | decrease
  deriving DecidableEq, Repr

/-- Position of the NSAC request relative to the UE Configuration Update message. -/
inductive Timing where
  | beforeUcu
  | afterUcu
  deriving DecidableEq, Repr

/-- When the AMF performs the number-of-UEs update around a UE Configuration Update. -/
@[req "REQ-23502-4.2.11.2-001" "REQ-23502-4.2.11.2-002"
  "REQ-23502-4.2.11.2-003" "REQ-23502-4.2.11.2-004"]
def ucuTiming (eacActive : Bool) (flag : UpdateFlag) : Timing :=
  match eacActive, flag with
  | true, .increase => .beforeUcu
  | true, .decrease => .afterUcu
  | false, _ => .afterUcu

/-- A request for an increase is made before the message only in EAC mode. -/
theorem ucuTiming_before_iff (e : Bool) (f : UpdateFlag) :
    ucuTiming e f = .beforeUcu ↔ e = true ∧ f = .increase := by
  cases e <;> cases f <;> simp [ucuTiming]

/-- One registration or update record kept by the NSACF for a UE and a slice. -/
structure Entry where
  ue : Nat
  snssai : Snssai
  amf : Nat
  deriving DecidableEq, Repr

/-- An update creates a new entry and keeps the entry of the previous update. -/
@[req "REQ-23502-4.2.11.2-005"]
def addEntry (table : List Entry) (e : Entry) : List Entry := e :: table

/-- No previously stored entry is lost by an update. -/
theorem addEntry_keeps (t : List Entry) (e old : Entry) (h : old ∈ t) :
    old ∈ addEntry t e := List.mem_cons_of_mem _ h

/-- Admission type used by the NSACF for the slice. -/
inductive AdmissionType where
  | quota
  | local
  deriving DecidableEq, Repr

/-- Content of the NSAC number-of-UEs request toward the next NSACF. -/
structure NumUesRequest where
  snssai : Snssai
  alreadyRegistered : Bool
  deriving DecidableEq, Repr

/-- The AMF may add the "UE already registered" indication when the UE is
registered with the slice in another NSAC service area. -/
@[req "REQ-23502-4.2.11.2-006"]
def amfRequest (s : Snssai) (registeredElsewhere provide : Bool) : NumUesRequest :=
  ⟨s, registeredElsewhere && provide⟩

/-- Forwarded request: the indication is copied only if the AMF sent it and the
admission type is quota based. -/
@[req "REQ-23502-4.2.11.2-007"]
def forwardRequest (fromAmf : NumUesRequest) (t : AdmissionType) : NumUesRequest :=
  { fromAmf with alreadyRegistered := fromAmf.alreadyRegistered && (t == .quota) }

/-- The forwarded indication can only come from the AMF. -/
theorem forwardRequest_origin (r : NumUesRequest) (t : AdmissionType)
    (h : (forwardRequest r t).alreadyRegistered = true) :
    r.alreadyRegistered = true ∧ t = .quota := by
  cases t <;> simp [forwardRequest] at h ⊢ <;> exact h

/-- Result indication of an availability check. -/
inductive Result where
  | notReached
  | maximumReached
  deriving DecidableEq, Repr

/-- The number-of-UEs response may carry a result indication (`include` is the
NSACF's choice). -/
@[req "REQ-23502-4.2.11.2-008"]
def response (count maximum : Nat) (incl : Bool) : Option Result :=
  if incl then some (if count < maximum then .notReached else .maximumReached) else none

/-- EAC mode state per slice. -/
structure EacState where
  active : Bool
  deriving DecidableEq, Repr

/-- EAC notification sent by the NSACF. -/
structure EacNotify where
  snssai : Snssai
  eacActivated : Bool
  deriving DecidableEq, Repr

/-- The NSACF activates EAC above the activation threshold and deactivates it
below the deactivation threshold, which may equal the former, and notifies the
change. -/
@[req "REQ-23502-4.2.11.3-001"]
def eacStep (s : Snssai) (activateAbove deactivateBelow count : Nat) (st : EacState) :
    EacState × Option EacNotify :=
  if !st.active && activateAbove < count then (⟨true⟩, some ⟨s, true⟩)
  else if st.active && count < deactivateBelow then (⟨false⟩, some ⟨s, false⟩)
  else (st, none)

/-- With consistent thresholds, a notification is followed by no immediate
reverse notification for the same count. -/
theorem eacStep_stable (s : Snssai) (hi lo n : Nat) (st : EacState) (h : lo ≤ hi) :
    (eacStep s hi lo n (eacStep s hi lo n st).1).2 = none := by
  obtain ⟨a⟩ := st
  unfold eacStep
  cases a
  · by_cases h1 : hi < n
    · have : ¬ n < lo := by omega
      simp [h1, this]
    · simp [h1]
  · by_cases h2 : n < lo
    · have : ¬ hi < n := by omega
      simp [h2, this]
    · simp [h2]

/-- Update flag of the number-of-PDU-Sessions check. -/
inductive SessionFlag where
  | increase
  | decrease
  | update
  deriving DecidableEq, Repr

/-- Event at the SMF that triggers the number-of-PDU-Sessions procedure. -/
inductive SessionTrigger where
  | establishmentStart
  | maLegAdded
  | releaseEnd
  | maLegReleased
  | establishmentFailed
  | interAccessMobility
  deriving DecidableEq, Repr

/-- Update flag chosen by the anchor SMF for each trigger. -/
@[req "REQ-23502-4.2.11.4-001" "REQ-23502-4.2.11.4-002"
  "REQ-23502-4.2.11.4-003" "REQ-23502-4.2.11.4-005"]
def sessionFlag : SessionTrigger → SessionFlag
  | .establishmentStart | .maLegAdded => .increase
  | .releaseEnd | .maLegReleased | .establishmentFailed => .decrease
  | .interAccessMobility => .update

/-- Effect of one flag on the NSACF PDU Session counter. -/
def applyFlag (count : Nat) : SessionFlag → Nat
  | .increase => count + 1
  | .decrease => count - 1
  | .update => count

/-- A failed establishment re-adjusts the counter back. -/
@[req "REQ-23502-4.2.11.4-004"]
def afterFailedEstablishment (count : Nat) : Nat :=
  applyFlag (applyFlag count (sessionFlag .establishmentStart))
    (sessionFlag .establishmentFailed)

/-- The failure compensation restores the counter. -/
theorem afterFailedEstablishment_eq (n : Nat) : afterFailedEstablishment n = n := by
  simp [afterFailedEstablishment, sessionFlag, applyFlag]

/-- Access type of a MA PDU Session leg. -/
inductive AccessType where
  | threeGpp
  | nonThreeGpp
  deriving DecidableEq, Repr

/-- For a MA PDU Session the NSACF may accept the session and report the maximum
state per access type. -/
@[req "REQ-23502-4.2.11.4-006"]
def maResult (acceptAnyway : Bool) (access : AccessType) (count maximum : Nat) :
    Bool × (AccessType × Result) :=
  let r := if count < maximum then Result.notReached else .maximumReached
  (acceptAnyway || r == .notReached, (access, r))

/-- Charging capability of the NSACF: when enabled it acts as a charging
function towards the CHF for event based charging. -/
@[req "REQ-23502-4.2.11.1-001"]
def nsacfActsAsCtf (chargingEnabled : Bool) : Bool := chargingEnabled

/-- Maximum values held by one NSACF for a slice. -/
structure Quota where
  maxUes : Nat
  maxLboSessions : Nat
  deriving DecidableEq, Repr

/-- The VPLMN primary NSACF fetches the quota from the HPLMN NSACF and may pass
it to another VPLMN NSACF. -/
@[req "REQ-23502-4.2.11.5.1-001"]
def quotaUpdate (hplmn : Quota) (distribute : Bool) : Quota × Option Quota :=
  (hplmn, if distribute then some hplmn else none)

/-- Local number update pushed by the HPLMN NSACF: maximum number of UEs. -/
@[req "REQ-23502-4.2.11.5.2.2-001"]
def updateMaxUes (q : Quota) (n : Nat) : Quota := { q with maxUes := n }

/-- Local number update pushed by the HPLMN NSACF: maximum LBO PDU Sessions. -/
@[req "REQ-23502-4.2.11.5.2.2-003"]
def updateMaxLbo (q : Quota) (n : Nat) : Quota := { q with maxLboSessions := n }

/-- Split a maximum over `n` NSACFs; the remainder goes to the first ones. -/
def shares (total : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 =>
    let q := (total + n) / (n + 1)
    q :: shares (total - q) n

/-- The distributed local maxima add up to the maximum being distributed. -/
theorem shares_sum (n total : Nat) : (shares total (n + 1)).sum = total := by
  induction n generalizing total with
  | zero => simp [shares]
  | succ k ih =>
    have hle : (total + (k + 1)) / (k + 1 + 1) ≤ total := by
      apply Nat.le_of_lt_succ
      apply Nat.div_lt_of_lt_mul
      rw [Nat.mul_succ (k + 1 + 1) total, Nat.succ_mul (k + 1) total]
      omega
    rw [shares, List.sum_cons, ih]
    omega

/-- The VPLMN primary NSACF may redistribute a received UE maximum. -/
@[req "REQ-23502-4.2.11.5.2.2-002"]
def distributeUes (q : Quota) (nsacfs : Nat) : List Nat := shares q.maxUes nsacfs

/-- The VPLMN primary NSACF may redistribute a received PDU Session maximum. -/
@[req "REQ-23502-4.2.11.5.2.2-004"]
def distributeLbo (q : Quota) (nsacfs : Nat) : List Nat := shares q.maxLboSessions nsacfs

/-- One NSACF in a hierarchical deployment. -/
structure LocalNsacf where
  current : Nat
  maximum : Nat
  deriving DecidableEq, Repr

/-- Operator policy computing the new local maximum from the current count. -/
abbrev LocalPolicy := LocalNsacf → Nat

/-- The Primary NSACF recomputes the local maxima from the current counts and
operator policy and pushes them with a local number update request. -/
@[req "REQ-23502-4.2.11.6-001" "REQ-23502-4.2.11.6-002"
  "REQ-23502-4.2.11.6-003" "REQ-23502-4.2.11.6-004"]
def updateLocalMaxima (policy : LocalPolicy) (nodes : List LocalNsacf) : List LocalNsacf :=
  nodes.map fun n => { n with maximum := policy n }

/-- A local number update never changes the current counts. -/
theorem updateLocalMaxima_counts (p : LocalPolicy) (ns : List LocalNsacf) :
    (updateLocalMaxima p ns).map (·.current) = ns.map (·.current) := by
  simp [updateLocalMaxima]

end FiveGLean.TS23502.Nsac
