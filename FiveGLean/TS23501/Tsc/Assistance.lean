/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Tsc.TimeSync

/-!
# TS 23.501: TSC Assistance Information and bridge delay (clauses 5.27.2 to 5.27.5)

TSCAI (burst arrival time, periodicity, survival time), its correction with the
clock drift, RAN feedback for adaptation, and QoS values for TSC flows.
-/

namespace FiveGLean.TS23501.Tsc

open FiveGLean.Spec

/-! ## Clause 5.27.2.1 to 5.27.2.3: TSCAI and its inputs -/

/-- Survival Time, in messages (bursts) or time units. -/
@[req "REQ-23501-5.27.2.1-002"]
inductive Survival where
  | messages (n : Nat)
  | duration (t : Nat)
  deriving DecidableEq, Repr

/-- TSC Assistance Information, optionally used by the 5G-AN and updated by the
SMF. -/
@[req "REQ-23501-5.27.2.1-001" "REQ-23501-5.27.2.1-003"]
structure Tscai where
  burstArrivalTime : Option Nat
  periodicity : Nat
  survival : Option Survival := none
  batWindow : Option (Nat × Nat) := none
  periodicityRange : Option (Nat × Nat) := none
  periodicityList : List Nat := []
  batAdaptation : Bool := false
  timeDomain : Option Nat := none
  deriving DecidableEq, Repr

/-- Survival time: from the TSN AF (possibly preconfigured), AF or TSCTSF. -/
@[req "REQ-23501-5.27.2.2-001" "REQ-23501-5.27.2.2-002" "REQ-23501-5.27.2.2-003"]
def survivalTime (fromAf preconfigured : Option Survival) : Option Survival := fromAf <|> preconfigured

/-- A TSN stream. -/
structure Stream where
  trafficClass : Nat
  egressPort : Nat
  periodicity : Nat
  arrivalPhase : Nat
  survival : Option Survival := none
  deriving DecidableEq, Repr

/-- Streams may be aggregated: same class, egress port, periodicity and
compatible arrival time; streams with a survival time should not be. -/
@[req "REQ-23501-5.27.2.2-004" "REQ-23501-5.27.2.2-005"]
def mayAggregate (a b : Stream) : Bool :=
  a.trafficClass == b.trafficClass && a.egressPort == b.egressPort &&
  a.periodicity == b.periodicity && a.arrivalPhase == b.arrivalPhase &&
  a.survival.isNone && b.survival.isNone

/-- An aggregate has no survival time. -/
def aggregate (a b : Stream) : Option Stream :=
  if mayAggregate a b then some { a with survival := none } else none

theorem aggregate_no_survival (a b s) (h : aggregate a b = some s) : s.survival = none := by
  unfold aggregate at h
  split at h
  · cases h; rfl
  · cases h

/-- What an AF request carries. -/
@[req "REQ-23501-5.27.2.3-001" "REQ-23501-5.27.2.3-002" "REQ-23501-5.27.2.3-003"
  "REQ-23501-5.27.2.3-004"]
structure AfRequest where
  downlink : Bool
  maxBurstSize : Nat
  tscai : Tscai
  deriving DecidableEq, Repr

/-! ## Clause 5.27.2.4: correction by the SMF and NG-RAN -/

/-- The SMF converts a time of the external clock to 5G time using the reported
offset (rate ratio kept by the UPF report). -/
@[req "REQ-23501-5.27.2.4-001" "REQ-23501-5.27.2.4-003" "REQ-23501-5.27.2.4-004"
  "REQ-23501-5.27.2.4-005"]
def to5gTime (offset : Nat) (externalTime : Nat) : Nat := externalTime + offset

/-- Adjustment applies when the drift information is for the time domain of the
container, or no domain is given. -/
@[req "REQ-23501-5.27.2.4-006" "REQ-23501-5.27.2.4-007"]
def adjust (t : Tscai) (drift : Option (Nat × Nat)) : Tscai :=
  match drift with
  | some (domain, offset) =>
    if t.timeDomain.all (· == domain) then
      { t with burstArrivalTime := t.burstArrivalTime.map (to5gTime offset) } else t
  | none => t

theorem adjust_other_domain (t : Tscai) (d o e : Nat) (h : t.timeDomain = some e) (hne : e ≠ d) :
    adjust t (some (d, o)) = t := by
  simp [adjust, h, hne]

/-- With a dynamic CN PDB, the downlink burst arrival time is moved by the
dynamic minus the static value. -/
@[req "REQ-23501-5.27.2.4-002"]
def adjustForCnPdb (bat dynamic static : Nat) : Nat := bat + dynamic - static

theorem adjustForCnPdb_static (b s : Nat) : adjustForCnPdb b s s = b := by
  unfold adjustForCnPdb; omega

/-! ## Clause 5.27.2.5: RAN feedback -/

/-- An adjusted periodicity is inside the range, or one of the listed values. -/
@[req "REQ-23501-5.27.2.5.1-001" "REQ-23501-5.27.2.5.1-002" "REQ-23501-5.27.2.5.2-004"]
def validPeriodicity (t : Tscai) (p : Nat) : Bool :=
  match t.periodicityRange with
  | some (lo, hi) => lo ≤ p && p ≤ hi
  | none => t.periodicityList.isEmpty || t.periodicityList.contains p

/-- Feedback from NG-RAN: a BAT offset (and adjusted periodicity), proactive at
flow setup or reactive afterwards. -/
@[req "REQ-23501-5.27.2.5.1-003" "REQ-23501-5.27.2.5.1-004" "REQ-23501-5.27.2.5.1-005"]
structure Feedback where
  batOffset : Nat
  periodicity : Option Nat
  deriving DecidableEq, Repr

/-- A proactive feedback is acceptable when its offset lies within the BAT
window and its periodicity is allowed. -/
@[req "REQ-23501-5.27.2.5.2-001" "REQ-23501-5.27.2.5.2-003"]
def validFeedback (t : Tscai) (f : Feedback) : Bool :=
  t.batWindow.any (fun (lo, hi) => lo ≤ f.batOffset && f.batOffset ≤ hi) &&
    f.periodicity.all (validPeriodicity t)

theorem validFeedback_in_window (t f) (h : validFeedback t f = true) :
    ∃ lo hi, t.batWindow = some (lo, hi) ∧ lo ≤ f.batOffset ∧ f.batOffset ≤ hi := by
  unfold validFeedback at h
  cases hw : t.batWindow with
  | none => simp [hw] at h
  | some w =>
    simp only [hw, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨w.1, w.2, rfl, h.1.1, h.1.2⟩

/-- The SMF may shift a received BAT offset by the clock drift. -/
@[req "REQ-23501-5.27.2.5.2-002"]
def smfAdjustOffset (offset drift : Nat) : Nat := offset + drift

/-- Reactive adaptation: NG-RAN chooses the offset that reduces the waiting time
when the PDB cannot be met, and repeats the same value only after it could be
met again. -/
@[req "REQ-23501-5.27.2.5.3-001" "REQ-23501-5.27.2.5.3-002"]
def reactiveOffset (pdbMet : Bool) (last : Option Nat) (best : Nat) : Option Nat × Option Nat :=
  if pdbMet then (none, none)
  else if last = some best then (none, last) else (some best, some best)

theorem reactiveOffset_no_repeat (best : Nat) : (reactiveOffset false (some best) best).1 = none := by
  simp [reactiveOffset]

/-! ## Clause 5.27.3: QoS for TSC flows -/

/-- A 5QI with its MDBV and PDB. -/
structure FiveQi where
  value : Nat
  mdbv : Nat
  pdb : Nat
  deriving DecidableEq, Repr

/-- The maximum TSC burst size maps to a 5QI with MDBV at least that large, or
exactly that large for a TSN transport network; with TSN integration the PDB
must also satisfy the bridge delay. -/
@[req "REQ-23501-5.27.3-001" "REQ-23501-5.27.3-003" "REQ-23501-5.27.3-004"
  "REQ-23501-5.27.3-005"]
def selectFiveQi (table : List FiveQi) (burst : Nat) (maxPdb : Option Nat) (exact : Bool) :
    Option FiveQi :=
  table.find? fun q =>
    (if exact then q.mdbv == burst else burst ≤ q.mdbv) && maxPdb.all (q.pdb ≤ ·)

@[req "REQ-23501-5.27.3-006"]
theorem selectFiveQi_exact (t b p q) (h : selectFiveQi t b p true = some q) : q.mdbv = b := by
  have := List.find?_some h
  simp only [ite_true, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1

theorem selectFiveQi_fits (t b p q) (h : selectFiveQi t b p false = some q) : b ≤ q.mdbv := by
  have := List.find?_some h
  simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

/-- The TSCAI helps scheduling; the CN PDB may be static or dynamic, and the
maximum flow bitrate of the TSN AF may set the GFBR. -/
@[req "REQ-23501-5.27.3-002" "REQ-23501-5.27.3-007" "REQ-23501-5.27.3-008"]
def gbr (mfbrFromTsnAf : Option Nat) (configured : Nat) : Nat := mfbrFromTsnAf.getD configured

/-! ## Clause 5.27.5: 5GS bridge delay -/

/-- The bridge delay is determined after PDU Session establishment, per UE and
UPF, from the UE-DS-TT residence time and the UE to UPF delay per traffic
class. -/
@[req "REQ-23501-5.27.5-001"]
def bridgeDelay (residence ueUpfDelay : Nat) : Nat := residence + ueUpfDelay

end FiveGLean.TS23501.Tsc
