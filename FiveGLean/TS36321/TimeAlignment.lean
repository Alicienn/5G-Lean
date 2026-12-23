/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Timer
import FiveGLean.Core.Spec

/-!
# TS 36.321 clause 5.2: maintenance of uplink time alignment

In plain words: a phone far from the cell must send its signal a bit early so
that it arrives in step with the others. The network gives it this **timing
advance** and a timer (`timeAlignmentTimer`, one per group of cells called a
TAG) says how long it stays valid. Once the timer has expired the phone may no
longer transmit uplink, except to ask for a new timing advance.

`timeAlignment` is a timed machine with one timer per TAG (TAG 0 is the primary
TAG); `mayTransmitUl` is the rule of what may still be sent.
-/

namespace FiveGLean.TS36321

open FiveGLean.Core FiveGLean.Spec

/-- A Timing Advance Group. Group 0 is the pTAG. -/
structure Tag where
  id : Fin 4
  deriving DecidableEq, Repr

instance : Enum Tag where
  all := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩]
  complete t := by
    obtain ⟨⟨i, hi⟩⟩ := t
    match i, hi with
    | 0, _ => simp
    | 1, _ => simp
    | 2, _ => simp
    | 3, _ => simp
  nodup := by decide

def Tag.primary : Tag := ⟨0⟩

structure TaConfig where
  /-- `timeAlignmentTimer` of each TAG, in subframes. -/
  timer : Tag → Nat

structure TaSt where
  /-- The stored `N_TA` of each TAG. -/
  nta : Tag → Option Int
  /-- Temporary `N_TA` of the preconfigured uplink resource (5.4.7.2). -/
  tmpNta : Option Int
  /-- TAGs whose timer was started by a Random Access Response for a preamble
  selected by MAC, so that a failed contention resolution stops it. -/
  startedByRar : Tag → Bool
  /-- Upper layers reported a loss of uplink synchronization. -/
  syncLost : Bool

def TaSt.init : TaSt :=
  { nta := fun _ => none, tmpNta := none, startedByRar := fun _ => false, syncLost := false }

def TaSt.setNta (s : TaSt) (g : Tag) (v : Int) : TaSt :=
  { s with nta := fun g' => if g' = g then some v else s.nta g' }

def TaSt.setRar (s : TaSt) (g : Tag) (b : Bool) : TaSt :=
  { s with startedByRar := fun g' => if g' = g then b else s.startedByRar g' }

inductive TaInput where
  /-- A Timing Advance Command MAC control element; `nta` is the `N_TA` it
  gives. -/
  | macCe (tag : Tag) (nta : Int) (purRnti : Bool)
  /-- A Timing Advance Command in a Random Access Response. -/
  | rar (tag : Tag) (nta : Int) (preambleByMac : Bool) (purConfigured : Bool)
  | contentionFailed (tag : Tag)
  /-- A Timing Advance Command in a successful CB-Msg4 MAC CMR. -/
  | cmr (tag : Tag) (nta : Int)
  /-- `rach-Skip` or `rach-SkipSCG` with `targetTA`. -/
  | rachSkip (tag : Tag) (targetTa : Int)
  | upperStart (tag : Tag)
  | syncLost
  | syncRestored

inductive TaOut where
  | flushAllHarq
  | flushHarq (tag : Tag)
  | releasePucch (tag : Option Tag)
  | releaseSrs (tag : Option Tag)
  /-- Release all dedicated resources for SR (NB-IoT). -/
  | releaseSr
  | clearGrants (tag : Option Tag)
  /-- A positive or negative acknowledgement of the received command. -/
  | ignored
  deriving DecidableEq, Repr

/-- The commands that apply an `N_TA` to a TAG and (re)start its timer. -/
def applyAndStart (c : TaConfig) (s : TaSt) (g : Tag) (v : Int) :
    TaSt × List (TimerCmd Tag) × List TaOut :=
  (s.setNta g v, [.start g (c.timer g)], [])

/-- The reaction to an input. -/
@[req "REQ-36321-5.2-001" "REQ-36321-5.2-002" "REQ-36321-5.2-003" "REQ-36321-5.2-022"]
def taInput (c : TaConfig) (ctx : TCtx Tag) (s : TaSt) :
    TaInput → TaSt × List (TimerCmd Tag) × List TaOut
  | .macCe g v pur =>
    if (s.nta g).isSome && !pur then applyAndStart c s g v else (s, [], [.ignored])
  | .rar g v byMac purConf =>
    let s := if purConf && (s.nta g).isSome && s.tmpNta.isNone then { s with tmpNta := s.nta g }
      else s
    if !byMac then
      let r := applyAndStart c s g v
      (r.1.setRar g false, r.2)
    else if !ctx.timers.isRunning g then
      let r := applyAndStart c s g v
      (r.1.setRar g true, r.2)
    else (s, [], [.ignored])
  | .contentionFailed g =>
    if s.startedByRar g then (s.setRar g false, [.stop g], []) else (s, [], [])
  | .cmr g v => (s.setNta g v, [], [])
  | .rachSkip _ v => (s.setNta Tag.primary v, [.start Tag.primary (c.timer Tag.primary)], [])
  | .upperStart g =>
    if (s.nta g).isSome then (s, [.start g (c.timer g)], []) else (s, [], [])
  | .syncLost => ({ s with syncLost := true }, [], [.flushAllHarq])
  | .syncRestored => ({ s with syncLost := false }, [], [])

/-- Expiry of `timeAlignmentTimer`: on the pTAG everything is released and all
the timers are considered expired; on an sTAG only its serving cells. -/
@[req "REQ-36321-5.2-013" "REQ-36321-5.2-016" "REQ-36321-5.2-017" "REQ-36321-5.2-018"]
def taExpiry (nbIot : Bool) (s : TaSt) (g : Tag) :
    TaSt × List (TimerCmd Tag) × List TaOut :=
  if g = Tag.primary then
    (s, (Enum.all (τ := Tag)).map .stop,
      [.flushAllHarq, .releasePucch none, .releaseSrs none] ++
        (if nbIot then [.releaseSr] else []) ++ [.clearGrants none])
  else
    (s, [], [.flushHarq g, .releaseSrs (some g), .releasePucch (some g), .clearGrants (some g)])

def timeAlignment (c : TaConfig) (nbIot : Bool) : TimedMachine TaSt TaInput TaOut Tag where
  init := TaSt.init
  handle ctx s
    | .input i => taInput c ctx s i
    | .expiry g => taExpiry nbIot s g

/-! ## Uplink permission -/

inductive UlKind where
  | preamble
  /-- Transmission for the PUR-RNTI. -/
  | pur
  | cbMsg3
  | other
  deriving DecidableEq, Repr

/-- Transmissions allowed even without a running `timeAlignmentTimer`. -/
def UlKind.exempt : UlKind → Bool
  | .other => false
  | _ => true

/-- May the MAC entity transmit on a serving cell of TAG `g` (`spCell`: the
SpCell)? The exceptions of the first sentence are read as applying to the pTAG
rule too (AMB-3632101). -/
@[req "REQ-36321-5.2-023" "REQ-36321-5.2-024" "REQ-36321-5.2-026" "REQ-36321-5.2-028"]
def mayTransmitUl (ts : Timers Tag) (syncLost : Bool) (g : Tag) (spCell : Bool) (k : UlKind) : Bool :=
  !syncLost &&
    (ts.isRunning g || k.exempt) &&
    (ts.isRunning Tag.primary || (k.exempt && spCell))

/-- A sidelink transmission based on the UL timing of the cell needs its timer. -/
@[req "REQ-36321-5.2-025"]
def mayTransmitSidelink (ts : Timers Tag) (g : Tag) : Bool := ts.isRunning g

/-- Without a running timer only the preamble, PUR and CB-Msg3 go out. -/
theorem mayTransmitUl_needs_timer (ts : Timers Tag) (l : Bool) (g : Tag) (sp : Bool)
    (h : ts.isRunning g = false) (k : UlKind) (hk : mayTransmitUl ts l g sp k = true) :
    k.exempt = true := by
  unfold mayTransmitUl at hk
  rw [h] at hk
  cases k <;> simp_all [UlKind.exempt]

/-- Without the pTAG timer nothing but exempt transmissions on the SpCell goes
out on any cell. -/
theorem mayTransmitUl_pTag (ts : Timers Tag) (l : Bool) (g : Tag) (sp : Bool) (k : UlKind)
    (h : ts.isRunning Tag.primary = false) (hk : mayTransmitUl ts l g sp k = true) :
    k.exempt = true ∧ sp = true := by
  unfold mayTransmitUl at hk
  rw [h] at hk
  cases k <;> cases sp <;> simp_all [UlKind.exempt]

theorem mayTransmitUl_syncLost (ts : Timers Tag) (g : Tag) (sp : Bool) (k : UlKind) :
    mayTransmitUl ts true g sp k = false := by
  simp [mayTransmitUl]

/-! ## Properties of the machine -/

/-- A MAC control element for a TAG with no stored `N_TA` is ignored. -/
theorem macCe_without_nta (c : TaConfig) (ctx : TCtx Tag) (s : TaSt) (g : Tag) (v : Int)
    (p : Bool) (h : s.nta g = none) :
    taInput c ctx s (.macCe g v p) = (s, [], [.ignored]) := by
  simp [taInput, h]

/-- With a running timer, a Random Access Response for a preamble chosen by
MAC does not change the timing advance. -/
@[req "REQ-36321-5.2-007" "REQ-36321-5.2-009"]
theorem rar_byMac_running (c : TaConfig) (ctx : TCtx Tag) (s : TaSt) (g : Tag) (v : Int)
    (p : Bool) (h : ctx.timers.isRunning g = true) :
    (taInput c ctx s (.rar g v true p)).2 = ([], [.ignored]) := by
  simp [taInput, h]

/-- A Timing Advance Command in a Random Access Response for a signalled
preamble is applied and restarts the timer. -/
@[req "REQ-36321-5.2-005" "REQ-36321-5.2-006"]
theorem rar_signalled (c : TaConfig) (ctx : TCtx Tag) (s : TaSt) (g : Tag) (v : Int)
    (p : Bool) :
    (taInput c ctx s (.rar g v false p)).1.nta g = some v ∧
      (taInput c ctx s (.rar g v false p)).2.1 = [.start g (c.timer g)] := by
  simp only [taInput, applyAndStart, TaSt.setNta, TaSt.setRar, Bool.not_false, ite_true]
  exact ⟨by simp, trivial⟩

/-- The stored `N_TA` survives the expiry of the timer. -/
theorem nta_kept_on_expiry (nb : Bool) (s : TaSt) (g : Tag) : (taExpiry nb s g).1 = s := by
  unfold taExpiry
  split <;> rfl

/-- After the pTAG expiry is handled, no timer is running. -/
@[req "REQ-36321-5.2-014" "REQ-36321-5.2-015" "REQ-36321-5.2-017"]
theorem pTag_expiry_stops_all (c : TaConfig) (nb : Bool) (s : TState TaSt Tag) (g : Tag) :
    ((timeAlignment c nb).handleEvent s (.expiry Tag.primary)).1.timers.isRunning g = false := by
  have hc : g ∈ (Enum.all (τ := Tag)) := Enum.complete g
  have keep : ∀ (l : List Tag) (ts : Timers Tag), ts.remaining g = none →
      (ts.applyAll (l.map .stop)).remaining g = none := by
    intro l
    induction l with
    | nil => intro ts h; exact h
    | cons x l ih =>
      intro ts h
      refine ih _ ?_
      simp only [Timers.apply_stop, Timers.stop_remaining, h, ite_self]
  have key : ∀ (l : List Tag) (ts : Timers Tag), g ∈ l →
      (ts.applyAll (l.map .stop)).remaining g = none := by
    intro l
    induction l with
    | nil => intro ts h; simp at h
    | cons x l ih =>
      intro ts h
      rcases List.mem_cons.1 h with h | h
      · refine keep l _ ?_
        simp only [Timers.apply_stop, Timers.stop_remaining, h, ite_true]
      · exact ih _ h
  have e : ((timeAlignment c nb).handleEvent s (.expiry Tag.primary)).1.timers
      = s.timers.applyAll ((Enum.all (τ := Tag)).map .stop) := rfl
  rw [e]
  simp [Timers.isRunning, key _ _ hc]

/-! ## Commands and expiry, case by case -/

/-- A PUR UE stores the current `N_TA` as temporary before applying the command
of a Random Access Response. -/
@[req "REQ-36321-5.2-004"]
theorem taInput_rar_tmp (c : TaConfig) (ctx : TCtx Tag) (s : TaSt) (g : Tag) (v : Int) (m : Bool)
    (h : (s.nta g).isSome = true) (ht : s.tmpNta.isNone = true) :
    (taInput c ctx s (.rar g v m true)).1.tmpNta = s.nta g := by
  have hr : ∀ a b, (s.setRar a b).tmpNta = s.tmpNta := fun _ _ => rfl
  cases m <;> simp only [taInput, h, ht, Bool.and_self, ite_true, applyAndStart, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ite_false] <;> (repeat' split) <;> rfl

/-- A command in a successful CB-Msg4 is applied to its TAG. -/
@[req "REQ-36321-5.2-010"]
theorem taInput_cmr (c : TaConfig) (ctx : TCtx Tag) (s : TaSt) (g : Tag) (v : Int) :
    (taInput c ctx s (.cmr g v)).1 = s.setNta g v := rfl

/-- `rach-Skip` applies its target `N_TA` to the pTAG and starts its timer. -/
@[req "REQ-36321-5.2-011" "REQ-36321-5.2-012"]
theorem taInput_rachSkip (c : TaConfig) (ctx : TCtx Tag) (s : TaSt) (g : Tag) (v : Int) :
    taInput c ctx s (.rachSkip g v)
      = (s.setNta Tag.primary v, [.start Tag.primary (c.timer Tag.primary)], []) := rfl

/-- Expiry on an sTAG flushes, releases and clears for its serving cells only. -/
@[req "REQ-36321-5.2-018" "REQ-36321-5.2-019" "REQ-36321-5.2-020" "REQ-36321-5.2-021"]
theorem taExpiry_sTag (nb : Bool) (s : TaSt) (g : Tag) (h : g ≠ Tag.primary) :
    (taExpiry nb s g).2.2
      = [.flushHarq g, .releaseSrs (some g), .releasePucch (some g), .clearGrants (some g)] := by
  simp [taExpiry, h]

/-- Lost UL synchronisation flushes all HARQ buffers. -/
@[req "REQ-36321-5.2-027"]
theorem taInput_syncLost (c : TaConfig) (ctx : TCtx Tag) (s : TaSt) :
    (taInput c ctx s .syncLost).2.2 = [.flushAllHarq] ∧ (taInput c ctx s .syncLost).1.syncLost
      = true := ⟨rfl, rfl⟩

/-- A command in a Random Access Response for a preamble chosen by the MAC
entity starts the timer when it is not running. -/
@[req "REQ-36321-5.2-008"]
theorem taInput_rar_notRunning (c : TaConfig) (ctx : TCtx Tag) (s : TaSt) (g : Tag) (v : Int)
    (p : Bool) (h : ctx.timers.isRunning g = false) :
    (taInput c ctx s (.rar g v true p)).2.1 = [.start g (c.timer g)] := by
  simp only [taInput, h, Bool.not_true, Bool.false_eq_true, ite_false, Bool.not_false, ite_true,
    applyAndStart]

end FiveGLean.TS36321
