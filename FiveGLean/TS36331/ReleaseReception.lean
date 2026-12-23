/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.8.3: reception of the release

The delay, the answer to a release after early data or PUR, the content that is
ignored without AS security, the PUR and NB-IoT ANR configurations and the
waiting time indications. The leaving actions are in `Leaving.lean`.
-/

namespace FiveGLean.TS36331.ReleaseReception

inductive UeKind
  | plain
  | blOrCe
  | nbIot
  deriving Repr, DecidableEq

/-- The delay before the actions, in milliseconds, unless lower layers
acknowledged the reception first. -/
@[req "REQ-36331-5.3.8.3-001" "REQ-36331-5.3.8.3-002"]
def delayMs : UeKind → Nat
  | .plain => 60
  | .blOrCe => 1250
  | .nbIot => 10000

theorem delay_positive (k : UeKind) : 0 < delayMs k := by cases k <;> decide

/-- The timers and variables cleared first. -/
structure Cleared where
  t316Stopped : Bool
  rlfCleared : Bool
  anrCleared : Bool
  nbRlfCleared : Bool
  deriving Repr, DecidableEq

/-- T316 also clears the failure report; NB-IoT clears what it has reported. -/
@[req "REQ-36331-5.3.8.3-005"]
def clearFirst (t316Running nbIot anrReported rlfReported : Bool) : Cleared :=
  ⟨t316Running, t316Running, nbIot && anrReported, nbIot && rlfReported⟩

theorem report_with_t316 (t a b c : Bool) :
    (clearFirst t a b c).rlfCleared = (clearFirst t a b c).t316Stopped := rfl

/-- The actions for a release answering a resume request for early data or
PUR. -/
inductive EarlyAction
  | indicateResumed
  | discardContext
  | stopT300
  | informBarringAlleviation
  deriving Repr, DecidableEq

/-- The resumed connection is indicated before the stored context is dropped. -/
@[req "REQ-36331-5.3.8.3-006" "REQ-36331-5.3.8.3-007" "REQ-36331-5.3.8.3-014"]
def earlyRelease (edtOrPur : Bool) : List EarlyAction :=
  if edtOrPur then [.indicateResumed, .discardContext, .stopT300, .informBarringAlleviation] else []

/-- What a release asks for that needs security. -/
structure Content where
  redirectNr : Bool
  priorityListNr : Bool
  altFreqPriorities : Bool
  redirectGeranUtra : Bool
  priorityGeranUtra : Bool
  deriving Repr, DecidableEq

inductive Verdict
  /-- Everything is applied. -/
  | accept
  /-- The listed fields are dropped, then the UE leaves. -/
  | leaveOther
  /-- The whole message is ignored, then the UE leaves. -/
  | ignoreAll
  deriving Repr, DecidableEq

/-- The verdict: 5GC without security keeps only `waitTime`, a redirection to
GERAN or UTRAN that upper layers forbid drops the message, and NR redirection
or priorities without security drop and leave. -/
@[req "REQ-36331-5.3.8.3-018" "REQ-36331-5.3.8.3-019" "REQ-36331-5.3.8.3-020"
  "REQ-36331-5.3.8.3-021"]
def verdict (fiveGcNoCp security upperForbids : Bool) (c : Content) : Verdict :=
  if fiveGcNoCp && !security then .leaveOther
  else if (c.redirectGeranUtra || c.priorityGeranUtra) && !security && upperForbids then
    .ignoreAll
  else if !security && (c.redirectNr || c.priorityListNr || c.altFreqPriorities) then
    .leaveOther
  else .accept

/-- With AS security nothing is dropped. -/
theorem secured_accepts (f u : Bool) (c : Content) : verdict f true u c = .accept := by
  simp [verdict]

/-- The fields dropped without security. -/
@[req "REQ-36331-5.3.8.3-022" "REQ-36331-5.3.8.3-023" "REQ-36331-5.3.8.3-024"
  "REQ-36331-5.3.8.3-025"]
def withoutSecurity (c : Content) : Content :=
  { c with redirectNr := false, priorityListNr := false, altFreqPriorities := false }

theorem dropped_then_accept (f u : Bool) (c : Content) (hf : f = false) (hu : u = false) :
    verdict f false u (withoutSecurity c) = .accept := by
  simp [verdict, withoutSecurity, hf, hu]

/-- The reselection priorities to store and the timer to start. -/
inductive Priorities
  | dedicated (t320 : Option Nat)
  | alternative (t323 : Option Nat)
  | broadcast
  deriving Repr, DecidableEq

/-- The dedicated information takes precedence over the alternative one. -/
@[req "REQ-36331-5.3.8.3-027" "REQ-36331-5.3.8.3-028" "REQ-36331-5.3.8.3-029"
  "REQ-36331-5.3.8.3-030"]
def priorities (idle : Option (Option Nat)) (alt : Option (Option Nat)) : Priorities :=
  match idle, alt with
  | some t, _ => .dedicated t
  | none, some t => .alternative t
  | none, none => .broadcast

/-- Without either IE the broadcast priorities apply. -/
@[req "REQ-36331-5.3.8.3-031"]
theorem broadcast_iff (i a : Option (Option Nat)) :
    priorities i a = .broadcast ↔ i = none ∧ a = none := by
  cases i <;> cases a <;> simp [priorities]

/-- 5GC redirection to E-UTRA also reports the core network type. -/
@[req "REQ-36331-5.3.8.3-026"]
def cnIndication (redirectEutra fiveGc : Bool) (cnType : Option Nat) : Option Nat :=
  if redirectEutra && fiveGc then cnType else none

/-- Idle measurement configuration after the release. -/
structure Idle where
  t331Running : Bool
  duration : Option Nat
  eutra : Option (List Nat)
  nr : Option (List Nat)
  areas : Option (List Nat)
  deriving Repr, DecidableEq

structure IdleConfig where
  duration : Nat
  eutra : Option (List Nat)
  nr : Option (List Nat)
  areas : Option (List Nat)
  deriving Repr, DecidableEq

/-- A release of the configuration stops T331; a new one replaces the stored
variables and restarts it. -/
@[req "REQ-36331-5.3.8.3-032" "REQ-36331-5.3.8.3-033" "REQ-36331-5.3.8.3-038"
  "REQ-36331-5.3.8.3-039"]
def idleMeas (s : Idle) (release : Bool) (cfg : Option IdleConfig) : Idle :=
  let s := if release then { s with t331Running := false } else s
  match cfg with
  | some c => ⟨true, some c.duration, c.eutra, c.nr, c.areas⟩
  | none => s

theorem new_config_runs (s : Idle) (r : Bool) (c : IdleConfig) :
    (idleMeas s r (some c)).t331Running = true := rfl

/-- The NB-IoT ANR variables. -/
structure Anr where
  threshold : Nat
  carriers : List Nat
  plmns : List Nat
  servingCell : Nat
  measuring : Bool
  deriving Repr, DecidableEq

/-- A new ANR configuration replaces the old one and starts measuring. -/
@[req "REQ-36331-5.3.8.3-040" "REQ-36331-5.3.8.3-041" "REQ-36331-5.3.8.3-042"
  "REQ-36331-5.3.8.3-043"]
def anr (threshold : Nat) (carriers : Option (List Nat)) (eplmns : List Nat) (cell : Nat) :
    Anr :=
  ⟨threshold, carriers.getD [], eplmns, cell, true⟩

@[req "REQ-36331-5.3.8.3-044" "REQ-36331-5.3.8.3-045"]
theorem anr_identifies (t : Nat) (c : Option (List Nat)) (p : List Nat) (n : Nat) :
    (anr t c p n).servingCell = n ∧ (anr t c p n).measuring = true := ⟨rfl, rfl⟩

/-- The PUR configuration in the UE. -/
structure Pur where
  stored : Bool
  timeAlignment : Option Nat
  maintenance : Bool
  referenceRsrp : Option Int
  deriving Repr, DecidableEq

structure PurSetup where
  timeAlignment : Option Nat
  thresholdSetup : Bool
  deriving Repr, DecidableEq

/-- `setup` stores the configuration, updates the timer and the reference RSRP
and starts maintenance; `release` drops it all. -/
@[req "REQ-36331-5.3.8.3-046" "REQ-36331-5.3.8.3-047" "REQ-36331-5.3.8.3-048"
  "REQ-36331-5.3.8.3-049"]
def pur (s : Pur) (thresholdConfigured : Bool) (servingRsrp : Int) : Option PurSetup → Pur
  | some c =>
    { stored := true, timeAlignment := c.timeAlignment, maintenance := true,
      referenceRsrp :=
        if c.thresholdSetup || (thresholdConfigured && c.timeAlignment.isSome) then
          some servingRsrp else s.referenceRsrp }
  | none => ⟨false, none, false, none⟩

@[req "REQ-36331-5.3.8.3-050" "REQ-36331-5.3.8.3-051"]
theorem pur_release (s : Pur) (t : Bool) (r : Int) :
    (pur s t r none).stored = false ∧ (pur s t r none).timeAlignment = none := ⟨rfl, rfl⟩

/-- The NB-IoT dedicated redirection offset and T322. -/
@[req "REQ-36331-5.3.8.3-052" "REQ-36331-5.3.8.3-053"]
def redirectOffset (nbIot : Bool) (offset : Option Int) (t322 : Nat) : Option (Int × Nat) :=
  if nbIot then offset.map (·, t322) else none

/-- The waiting times forwarded to upper layers. -/
@[req "REQ-36331-5.3.8.3-056" "REQ-36331-5.3.8.3-057"]
def waits (delayTolerantOrNbIot cpOnly : Bool) (extended cpData : Option Nat) :
    Option Nat × Option Nat :=
  (if delayTolerantOrNbIot then extended else none, if cpOnly then cpData else none)

/-- How the release ends. -/
inductive Ending
  | suspend
  | inactive
  | idle
  deriving Repr, DecidableEq

/-- `rrc-Suspend` suspends, `rrc-InactiveConfig` enters RRC_INACTIVE. -/
@[req "REQ-36331-5.3.8.3-059"]
def ending (suspendCause inactiveConfig : Bool) : Ending :=
  if suspendCause then .suspend else if inactiveConfig then .inactive else .idle

theorem inactive_iff (s i : Bool) : ending s i = .inactive ↔ s = false ∧ i = true := by
  cases s <;> cases i <;> simp [ending]

end FiveGLean.TS36331.ReleaseReception
