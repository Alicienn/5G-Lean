/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Nbifom

/-!
# TS 29.212 clauses 4.5.26 to 4.5.33

Late arriving requests, priority sharing and pre-emption control, rule versioning, 3GPP PS Data
Off, extended bandwidth, UE status changes, RLOS and session restoration.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-! ## Late arriving requests (clause 4.5.26) -/

/-- The features: the maximum wait time check is only used with the origination time stamp
check. -/
@[req "REQ-29212-4.5.26.1-001" "REQ-29212-4.5.26.1-002"]
def lateFeaturesValid (timeStamp maxWait : Bool) : Bool := !maxWait || timeStamp

/-- A session context and the request which collides with it (same subscriber and APN). -/
structure Context where
  originHost : String
  timeStamp : Option Nat := none
  deriving DecidableEq, Repr

/-- The decision on a colliding request from another PCEF. -/
inductive Collision where
  | accept | lateOverlapping
  deriving DecidableEq, Repr

/-- Accept when either stamp is missing or the new one is more recent; otherwise reject with
`DIAMETER_ERROR_LATE_OVERLAPPING_REQUEST`. -/
@[req "REQ-29212-4.5.26.2-002" "REQ-29212-4.5.26.2-003" "REQ-29212-4.5.26.2-004"]
def resolveCollision (old new : Context) : Collision :=
  match old.timeStamp, new.timeStamp with
  | some o, some n => if o < n then .accept else .lateOverlapping
  | _, _ => .accept

theorem older_request_rejected (o n : Context) (a b : Nat) (ha : o.timeStamp = some a)
    (hb : n.timeStamp = some b) (h : b ≤ a) : resolveCollision o n = .lateOverlapping := by
  have : ¬ a < b := by omega
  simp [resolveCollision, ha, hb, this]

/-- The request carries the time stamp of the originating entity, and the maximum wait time. -/
@[req "REQ-29212-4.5.26.2-001" "REQ-29212-4.5.26.3-001"]
def lateAvps (timeStamp maxWait : Option Nat) : List String :=
  incl timeStamp "Origination-Time-Stamp" ++ incl maxWait "Maximum-Wait-Time"

/-- The request has timed out at its originating node. -/
def timedOut (now stamp maxWait : Nat) : Bool := stamp + maxWait < now

/-- A PCRF checks the time out on reception, may check again before answering, and rejects with
`DIAMETER_ERROR_TIMED_OUT_REQUEST`. -/
@[req "REQ-29212-4.5.26.3-002" "REQ-29212-4.5.26.3-003" "REQ-29212-4.5.26.3-004"]
def timeoutCheck (received answered : Nat) (stamp maxWait : Option Nat) : Bool :=
  match stamp, maxWait with
  | some s, some w => timedOut received s w || timedOut answered s w
  | _, _ => false

/-! ## Priority sharing and pre-emption (clause 4.5.27) -/

/-- The pre-emption values suggested by the AF may be taken into account. -/
@[req "REQ-29212-4.5.27-001"]
def withSuggestion (policy : Arp) (capability vulnerability : Option Bool) : Arp :=
  { policy with capability := capability.getD policy.capability,
                vulnerability := vulnerability.getD policy.vulnerability }

/-- The shared ARP of rules with the same QCI and the priority sharing indicator: the best
priority level, capability if any has it, vulnerability only if all have it. -/
@[req "REQ-29212-4.5.27-002" "REQ-29212-4.5.27-003" "REQ-29212-4.5.27-004" "REQ-29212-4.5.27-005"]
def sharedArp : List Arp → Option Arp
  | [] => none
  | a :: rest => some
    { level := rest.foldl (fun m x => min m x.level) a.level
      capability := (a :: rest).any (·.capability)
      vulnerability := (a :: rest).all (·.vulnerability) }

theorem sharedArp_capability (a : Arp) (l : List Arp) (s : Arp) (h : sharedArp (a :: l) = some s)
    (x : Arp) (hx : x ∈ a :: l) (hc : x.capability = true) : s.capability = true := by
  simp only [sharedArp, Option.some.injEq] at h
  subst h
  exact List.any_eq_true.mpr ⟨x, hx, hc⟩

/-- A change of QCI or ARP of a sharing rule rederives the shared ARP, which is provisioned as
in clause 4.5.2.0. -/
@[req "REQ-29212-4.5.27-006" "REQ-29212-4.5.27-007"]
def rederive (changed : List Arp) : Option (Delivery × Arp) := (sharedArp changed).map (.raRequest, ·)

/-- A rule active with priority sharing: its derived ARP before sharing, and whether it matches
the AF pre-emption condition. -/
structure SharingRule where
  name : String
  arp : Arp
  condition : Bool := false
  deriving DecidableEq, Repr

/-- The decision after a resource reservation failure with `MCPTT-Preemption`. -/
inductive Preemption where
  | notifyFailure
  | removeAndRetry (name : String)
  deriving DecidableEq, Repr

/-- Among rules with a worse (numerically higher) level than the new one, the single one, or the
worst level, is removed; ties are decided by the AF condition. -/
def lowerPriorityVictim (newLevel : Nat) (candidates : List SharingRule) : Option String :=
  match candidates.filter (fun r => newLevel < r.arp.level) with
  | [] => none
  | c :: cs =>
    let worst := cs.foldl (fun m r => max m r.arp.level) c.arp.level
    let atWorst := (c :: cs).filter (·.arp.level == worst)
    let victim : Option SharingRule := match atWorst with | [x] => some x | _ => atWorst.find? (·.condition)
    victim.map (·.name)

/-- Pre-emption control: without capability, or without a vulnerable rule to remove, the AF is
told that the allocation failed; otherwise the victim is removed and the failed provisioning
retried. A rule at the same level may be removed if it matches the AF condition. -/
@[req "REQ-29212-4.5.27-008" "REQ-29212-4.5.27-009" "REQ-29212-4.5.27-010" "REQ-29212-4.5.27-011"]
def preempt (applies : Bool) (failed : Arp) (active : List SharingRule) : Option Preemption :=
  if !applies then none
  else if !failed.capability then some .notifyFailure
  else
    let vulnerable := active.filter (·.arp.vulnerability)
    if vulnerable.isEmpty then some .notifyFailure
    else match lowerPriorityVictim failed.level vulnerable with
      | some n => some (.removeAndRetry n)
      | none =>
        match (vulnerable.filter (·.arp.level == failed.level)).find? (·.condition) with
        | some r => some (.removeAndRetry r.name)
        | none => some .notifyFailure

/-- A rule without pre-emption capability never removes another one. -/
@[req "REQ-29212-4.5.27-012" "REQ-29212-4.5.27-013" "REQ-29212-4.5.27-019" "REQ-29212-4.5.27-020"]
theorem preempt_no_capability (f : Arp) (a : List SharingRule) (h : f.capability = false) :
    preempt true f a = some .notifyFailure := by
  simp [preempt, h]

/-- Only rules of worse priority than the new one are candidates of the first choice. -/
@[req "REQ-29212-4.5.27-014" "REQ-29212-4.5.27-015" "REQ-29212-4.5.27-016" "REQ-29212-4.5.27-017"]
theorem victim_none_without_lower (n : Nat) (c : List SharingRule)
    (h : ∀ r ∈ c, r.arp.level ≤ n) : lowerPriorityVictim n c = none := by
  unfold lowerPriorityVictim
  have : c.filter (fun r => n < r.arp.level) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr
    have := h r hr
    simp; omega
  rw [this]

/-- At equal priority the AF condition chooses. -/
@[req "REQ-29212-4.5.27-018"]
def equalPriorityVictim (level : Nat) (vulnerable : List SharingRule) : Option SharingRule :=
  (vulnerable.filter (·.arp.level == level)).find? (·.condition)

/-! ## PCC rule versioning (clause 4.5.28) -/

/-- A rule definition with its content version. -/
structure Versioned where
  rule : Rule
  version : Option Nat := none
  deriving DecidableEq, Repr

/-- With `RuleVersioning`, a policy that asks for it gives each rule a version; a modification
of a versioned rule carries the complete content and a new version. -/
@[req "REQ-29212-4.5.28-001" "REQ-29212-4.5.28-002" "REQ-29212-4.5.28-003" "REQ-29212-4.5.28-004"]
def modifyVersioned (installed : Versioned) (change : Rule) : Versioned :=
  { rule := installed.rule.merge change, version := installed.version.map (· + 1) }

theorem version_increases (v : Versioned) (c : Rule) (n : Nat) (h : v.version = some n) :
    (modifyVersioned v c).version = some (n + 1) := by
  simp [modifyVersioned, h]

/-- A report of a versioned rule carries the versions; several may be listed when they were
enforced together, and the status is the final one. -/
@[req "REQ-29212-4.5.28-005" "REQ-29212-4.5.28-006" "REQ-29212-4.5.28-007"]
def versionedReport (name : String) (versions : List Nat) (finalActive : Bool) :
    String × List Nat × Bool := (name, versions, finalActive)

/-! ## 3GPP PS Data Off (clause 4.5.29) -/

/-- The configured list of exempt services. -/
abbrev Exempt := List String

/-- A dynamic or predefined rule of a service. -/
structure ServiceRule where
  service : String
  dir : Dir
  wildcard : Bool := false
  deriving DecidableEq, Repr

/-- The status of the feature. -/
structure DataOff where
  supported : Bool
  multiAccess : Bool
  exempt : Exempt
  deriving Repr

/-- With several access types the PCRF subscribes `IP-CAN_CHANGE`; the UE status `ACTIVE` (0)
is sent in the initial CCR. -/
@[req "REQ-29212-4.5.29-001" "REQ-29212-4.5.29-003" "REQ-29212-4.5.29-004" "REQ-29212-4.5.29-005"]
def dataOffSetup (d : DataOff) (ueActive : Bool) : List String × Option Nat :=
  (if d.supported && d.multiAccess then ["IP-CAN_CHANGE"] else [],
   if d.supported && ueActive then some 0 else none)

/-- Data Off is in force on a 3GPP access when the user activated it. -/
@[req "REQ-29212-4.5.29-009"]
def dataOffActive (ueActive : Bool) (onThreeGpp : Bool) : Bool := ueActive && onThreeGpp

/-- With Data Off in force, only rules of exempt services stay: the others, including wildcard
rules, are not installed, are removed or deactivated; uplink rules may be kept. -/
@[req "REQ-29212-4.5.29-002" "REQ-29212-4.5.29-006" "REQ-29212-4.5.29-010" "REQ-29212-4.5.29-012"]
def filterRules (active : Bool) (exempt : Exempt) (keepUplink : Bool) (rules : List ServiceRule) :
    List ServiceRule :=
  if !active then rules
  else rules.filter (fun r => exempt.contains r.service || (keepUplink && r.dir == .ul))

/-- Only exempt services send downlink traffic. -/
@[req "REQ-29212-4.5.29-011"]
theorem dataOff_downlink_exempt (e : Exempt) (k : Bool) (rules : List ServiceRule) :
    ∀ r ∈ filterRules true e k rules, r.dir = .dl → e.contains r.service = true := by
  intro r hr hd
  simp [filterRules, hd] at hr
  simpa using hr.2

/-- When the status changes, the PCEF reports `3GPP_PS_DATA_OFF_CHANGE` and the new value. -/
@[req "REQ-29212-4.5.29-008"]
def dataOffChange (old new : Bool) : Option (String × Nat) :=
  if old = new then none else some ("3GPP_PS_DATA_OFF_CHANGE", if new then 0 else 1)

/-- With Data Off in force, AF service information is accepted only for an exempt service that
the subscription and the PCRF policy permit; with several accesses, rules may also be provided
for the non-3GPP access. Without it, any service follows the normal policy. -/
@[req "REQ-29212-4.5.29-013" "REQ-29212-4.5.29-014" "REQ-29212-4.5.29-015" "REQ-29212-4.5.29-018"]
def acceptService (active : Bool) (exempt : Exempt) (permitted : Bool) (service : String) : Bool :=
  permitted && (!active || exempt.contains service)

/-- On a session with a non-3GPP access too, a non exempt service can still be served there,
and otherwise is rejected. -/
@[req "REQ-29212-4.5.29-007" "REQ-29212-4.5.29-016" "REQ-29212-4.5.29-017"]
def acceptMultiAccess (nonThreeGppAvailable active : Bool) (exempt : Exempt) (permitted : Bool)
    (service : String) : Bool :=
  acceptService (active && !nonThreeGppAvailable) exempt permitted service

/-! ## Extended bandwidth (clause 4.5.30) -/

/-- The largest value of a 32 bit bitrate AVP, in bit/s. -/
def maxBps : Nat := 4294967295

/-- A bitrate as sent: the AVP in bit/s and, above its range, the extended AVP in kbit/s. -/
structure Bitrate where
  bps : Nat
  extendedKbps : Option Nat := none
  deriving DecidableEq, Repr

/-- With `Extended-BW-NR`, bitrates above `2^32-1` bit/s use the extended AVPs (of bandwidth,
GBR and APN-AMBR), others the bit/s ones. -/
@[req "REQ-29212-4.5.30-001" "REQ-29212-4.5.30-002" "REQ-29212-4.5.30-003" "REQ-29212-4.5.30-005"]
def encodeBitrate (feature : Bool) (bps : Nat) : Bitrate :=
  if bps ≤ maxBps then { bps }
  else if feature then { bps := maxBps, extendedKbps := some (bps / 1000) }
  else { bps := maxBps }

/-- At establishment an APN-AMBR above the range is sent both as `2^32-1` bit/s and in the
extended AVPs; extended APN-AMBR AVPs replace the plain ones. -/
@[req "REQ-29212-4.5.30-004" "REQ-29212-4.5.30-006"]
theorem encodeBitrate_large (bps : Nat) (h : maxBps < bps) :
    encodeBitrate true bps = { bps := maxBps, extendedKbps := some (bps / 1000) } := by
  have : ¬ bps ≤ maxBps := by omega
  simp [encodeBitrate, this]

theorem encodeBitrate_small (f : Bool) (bps : Nat) (h : bps ≤ maxBps) :
    encodeBitrate f bps = { bps } := by
  simp [encodeBitrate, h]

theorem encodeBitrate_bps_bounded (f : Bool) (bps : Nat) : (encodeBitrate f bps).bps ≤ maxBps := by
  unfold encodeBitrate
  split
  · assumption
  · split <;> exact Nat.le_refl _

/-! ## UE status changes (clause 4.5.31) -/

/-- The Gx view of a suspended UE. -/
structure UeStatus where
  suspended : Bool := false
  deriving DecidableEq, Repr

/-- The PCRF subscribes `UE_STATUS_RESUME` at establishment or modification if not yet done. -/
@[req "REQ-29212-4.5.31-001" "REQ-29212-4.5.31-002"]
def subscribeResume (feature armed : Bool) : Bool := feature && !armed

/-- The PCEF cannot enforce a decision while suspended: an RAA carries
`DIAMETER_UE_STATUS_SUSPEND` except for removals only, and for a CC-Answer a new CCR reports
the failure. -/
@[req "REQ-29212-4.5.31-003" "REQ-29212-4.5.31-004" "REQ-29212-4.5.31-005" "REQ-29212-4.5.31-006"]
def suspendedReply (command : Delivery) (removalOnly : Bool) : Option String :=
  if removalOnly then none
  else match command with
    | .raRequest => some "RA-Answer: DIAMETER_UE_STATUS_SUSPEND"
    | .ccAnswer => some "CC-Request: UE_STATUS_SUSPEND"

/-- While the status is suspended, the PCRF starts no modification except a pure removal. -/
@[req "REQ-29212-4.5.31-007"]
def mayModify (s : UeStatus) (removalOnly : Bool) : Bool := !s.suspended || removalOnly

/-- On resumption the PCEF reports `UE_STATUS_RESUME` and the PCRF updates the rules if
needed. -/
@[req "REQ-29212-4.5.31-008" "REQ-29212-4.5.31-009"]
def resume (s : UeStatus) (pending : List RuleOp) : UeStatus × List String × List RuleOp :=
  if s.suspended then ({ suspended := false }, ["Event-Trigger"], pending) else (s, [], [])

/-! ## RLOS and session restoration (clauses 4.5.32 and 4.5.33) -/

/-- The emergency clause read for RLOS: the APN, service and session are the RLOS ones, the
BBERF is not involved, and the RLOS ARP level is below that of ordinary sessions. -/
@[req "REQ-29212-4.5.32-001" "REQ-29212-4.5.32-002" "REQ-29212-4.5.32-003" "REQ-29212-4.5.32-004"]
def rlosSession (rlosApns : List String) (r : EmergencyRequest) : Bool :=
  isEmergencySession rlosApns r

@[req "REQ-29212-4.5.32-005" "REQ-29212-4.5.32-006"]
def rlosArpBelow (rlos regular : Arp) (bberfPresent : Bool) : Bool :=
  decide (regular.level < rlos.level) && !bberfPresent

/-- `PC-Session-Recovery-Status`. -/
inductive Recovery where
  | requested | triggered | notTriggered
  deriving DecidableEq, Repr

/-- The values 0, 1 and 2. -/
def Recovery.code : Recovery → Nat
  | .requested => 0
  | .triggered => 1
  | .notTriggered => 2

/-- On an AF request with `CnHealthMonitor`, the PCRF asks in an RAR whether the session still
exists or is being recovered. -/
@[req "REQ-29212-4.5.33-001" "REQ-29212-4.5.33-002"]
def healthQuery (feature sessionExists : Bool) : Option (Delivery × Nat) :=
  if feature && sessionExists then some (.raRequest, Recovery.requested.code) else none

/-- The PCEF answers: restoration triggered (and prioritized), not triggered, or unknown
session. -/
@[req "REQ-29212-4.5.33-003" "REQ-29212-4.5.33-004" "REQ-29212-4.5.33-005"]
def healthAnswer (found restoring : Bool) : Option Recovery × Option String :=
  if !found then (none, some "DIAMETER_UNKNOWN_SESSION_ID")
  else if restoring then (some .triggered, none) else (some .notTriggered, none)

end FiveGLean.TS29212
