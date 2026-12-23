/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.3.2: which access check an initiation runs

The Access Category selection for 5GC, the ACDC entry, the timers started by a
barred mobile originating call, the multimedia telephony skips and the NB-IoT
check. The barring check of EPC is in `EpcBarring.lean` and the clean up of
configurations in `EstablishmentStart.lean`.
-/

namespace FiveGLean.TS36331.InitiationAccess

/-- Why a UE connected to 5GC starts the procedure. -/
inductive Trigger
  /-- Upper layers ask, with their category and identities. -/
  | upperLayers (category : Option Nat)
  | paging
  /-- RAN based notification area update. -/
  | rnau
  deriving Repr, DecidableEq

/-- What the access control of 5.3.16 is run with. -/
structure Selection where
  category : Option Nat
  /-- The Access Identities that upper layers provide. -/
  identities : List Nat
  emergencyResume : Bool := false
  deriving Repr, DecidableEq

/-- A notification area update uses category 2 and the cause emergency with an
ongoing emergency service, else category 8. -/
@[req "REQ-36331-5.3.3.2-026" "REQ-36331-5.3.3.2-027" "REQ-36331-5.3.3.2-028"
  "REQ-36331-5.3.3.2-029"]
def rnauSelection (emergencyOngoing : Bool) (identities : List Nat) : Selection :=
  if emergencyOngoing then ⟨some 2, identities, true⟩ else ⟨some 8, identities, false⟩

/-- What access control is run with: category 0 for paging, the category of
upper layers when they ask, the notification area update rule otherwise, always
with the Access Identities of upper layers. -/
@[req "REQ-36331-5.3.3.2-021" "REQ-36331-5.3.3.2-022" "REQ-36331-5.3.3.2-023"
  "REQ-36331-5.3.3.2-024"]
def select (t : Trigger) (emergencyOngoing : Bool) (identities : List Nat) : Selection :=
  match t with
  | .upperLayers c => ⟨c, identities, false⟩
  | .paging => ⟨some 0, identities, false⟩
  | .rnau => rnauSelection emergencyOngoing identities

/-- A notification area update with an ongoing emergency service uses category 2
and the resume cause emergency. -/
theorem rnau_emergency (ids : List Nat) : select .rnau true ids = ⟨some 2, ids, true⟩ := rfl

/-- The upper layers' category is used when they give one. -/
theorem upper_category (c : Nat) (e : Bool) (ids : List Nat) :
    (select (.upperLayers (some c)) e ids).category = some c := rfl

/-- A barred notification area update is remembered. -/
@[req "REQ-36331-5.3.3.2-030"]
def pendingRnaUpdate (t : Trigger) (barred previous : Bool) : Bool :=
  if t = .rnau && barred then true else previous

/-- The ACDC barring categories in broadcast order. -/
structure AcdcEntry where
  category : Nat
  config : Nat
  deriving Repr, DecidableEq

/-- The entry of the upper layers' category, else the last one. -/
@[req "REQ-36331-5.3.3.2-014" "REQ-36331-5.3.3.2-015"]
def acdcEntry (list : List AcdcEntry) (category : Nat) : Option AcdcEntry :=
  match list.find? (·.category == category) with
  | some e => some e
  | none => list.getLast?

/-- A broadcast list with entries always yields one. -/
theorem acdc_entry_exists (l : List AcdcEntry) (c : Nat) (h : l ≠ []) :
    (acdcEntry l c).isSome := by
  unfold acdcEntry
  split
  · rfl
  · cases hl : l.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hl) h
    | some _ => rfl

/-- The parameters of a PLMN: its own entry if the list has one, otherwise the
common ones, with absent parameters meaning absent. -/
@[req "REQ-36331-5.3.3.2-005" "REQ-36331-5.3.3.2-006" "REQ-36331-5.3.3.2-007"]
def acdcForPlmn {α : Type} (perPlmn : List (Nat × α)) (common : α) (plmn : Nat) : α :=
  (perPlmn.lookup plmn).getD common

/-- The same selection applies to disaster roaming in EPS with its own list. -/
@[req "REQ-36331-5.3.3.2-009" "REQ-36331-5.3.3.2-010" "REQ-36331-5.3.3.2-011"]
def disasterForPlmn {α : Type} (perPlmn : List (Nat × α)) (common : α) (plmn : Nat) : α :=
  acdcForPlmn perPlmn common plmn

/-- What a multimedia telephony or SMS originating call asks. -/
inductive MmtelKind
  | voice
  | video
  | sms
  deriving Repr, DecidableEq

/-- The skips the system information carries. -/
structure Skips where
  voice : Bool := false
  video : Bool := false
  sms : Bool := false
  deriving Repr, DecidableEq

/-- Whether the call is not barred without a check. -/
@[req "REQ-36331-5.3.3.2-091"]
def skipped (s : Skips) : MmtelKind → Bool
  | .voice => s.voice
  | .video => s.video
  | .sms => s.sms

/-- The barring timer a barring check uses: the multimedia calls follow the
establishment cause. -/
inductive Check
  | signalling305
  | data303
  deriving Repr, DecidableEq

/-- `mo-Signalling` is checked with T305, `mo-Data` with T303. -/
@[req "REQ-36331-5.3.3.2-092" "REQ-36331-5.3.3.2-094"]
def checkFor (moSignallingCause : Bool) : Check :=
  if moSignallingCause then .signalling305 else .data303

/-- The barred call and fallback report. -/
structure BarredCall where
  /-- T306 is started with the T303 value. -/
  startT306 : Bool
  /-- The report also names mobile originating CS fallback. -/
  csFallback : Bool
  deriving Repr, DecidableEq

/-- A barred mobile originating data call starts T306 only when the UE supports
CS fallback and no CSFB parameters are broadcast. -/
@[req "REQ-36331-5.3.3.2-081" "REQ-36331-5.3.3.2-082"]
def barredData (csfbBroadcast supportsCsfb t306Running : Bool) : BarredCall :=
  if csfbBroadcast || !supportsCsfb then ⟨false, false⟩ else ⟨!t306Running, true⟩

/-- A running T306 is never restarted. -/
theorem keeps_t306 (a b : Bool) : (barredData a b true).startT306 = false := by
  cases a <;> cases b <;> rfl

/-- The check of mobile originating CS fallback: its own parameters if present,
else those of mobile originating data, in which case T303 is also started. -/
structure Csfb where
  ownParameters : Bool
  startT303 : Bool
  deriving Repr, DecidableEq

/-- The "AC barring parameter" of the CS fallback check. -/
inductive CsfbParameter
  | forCsfb
  | forMoData
  deriving Repr, DecidableEq

/-- An access barring check: the timer used as "Tbarring" and the parameter. -/
structure CsfbBarringCheck where
  tBarring : Nat
  parameter : CsfbParameter
  deriving Repr, DecidableEq

/-- CS fallback is checked with T306 and `ac-BarringForCSFB` when broadcast,
else with `ac-BarringForMO-Data`. -/
@[req "REQ-36331-5.3.3.2-085" "REQ-36331-5.3.3.2-087"]
def csfbCheck (csfbBroadcast : Bool) : CsfbBarringCheck :=
  ⟨306, if csfbBroadcast then .forCsfb else .forMoData⟩

/-- A barred CS fallback call. -/
def barredCsfb (csfbBroadcast t303Running : Bool) : Csfb :=
  if csfbBroadcast then ⟨true, false⟩ else ⟨false, !t303Running⟩

/-- NB-IoT on EPC checks mobile originating access classes. -/
@[req "REQ-36331-5.3.3.2-060"]
def nbEpcChecks (moExceptionData moData delayTolerant moSignalling : Bool) : Bool :=
  moExceptionData || moData || delayTolerant || moSignalling

/-- Which check NB-IoT on 5GC runs. -/
inductive NbCheck
  /-- The per NRSRP barring. -/
  | nrsrp
  /-- The unified access control with the category and identities of upper
  layers. -/
  | uac (category : Nat) (identities : List Nat)
  deriving Repr, DecidableEq

/-- For an Access Category other than 0 the per NRSRP barring is checked, and
the unified access control follows unless it bars. Category 0 runs neither. -/
@[req "REQ-36331-5.3.3.2-062" "REQ-36331-5.3.3.2-064"]
def nb5gcChecks (category : Nat) (identities : List Nat) (nrsrpBarred : Bool) : List NbCheck :=
  if category = 0 then []
  else if nrsrpBarred then [.nrsrp] else [.nrsrp, .uac category identities]

end FiveGLean.TS36331.InitiationAccess
