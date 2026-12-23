/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.5.2: content of measurement objects

The lists inside a `measObject` (cells, CSI-RS resources, WLAN identifiers,
sidelink pools) are keyed lists with removal and add-or-modify. The procedures
on the identity, object and report lists themselves are in `MeasConfig.lean`.

Not modelled: the values of the entries (a number stands for each) and the
measurement timing configurations.
-/

namespace FiveGLean.TS36331.MeasObjects

/-- A keyed list: the key is `cellIndex`, `measCSI-RS-Id` or `physCellId`. -/
abbrev Keyed := List (Nat × Nat)

/-- Remove the entries with the listed keys. -/
def remove (l : Keyed) (keys : List Nat) : Keyed := l.filter fun e => !keys.contains e.1

/-- Replace the entry with the same key, else add a new one. -/
def put (l : Keyed) (e : Nat × Nat) : Keyed :=
  if l.any (·.1 == e.1) then l.map (fun x => if x.1 == e.1 then e else x) else l ++ [e]

/-- Removal then add-or-modify, the order of the procedure. -/
def update (l : Keyed) (rem : List Nat) (add : Keyed) : Keyed := add.foldl put (remove l rem)

theorem remove_not_mem (l : Keyed) (keys : List Nat) (e : Nat × Nat) (h : e ∈ remove l keys) :
    e.1 ∉ keys := by
  simp only [remove, List.mem_filter, Bool.not_eq_true'] at h
  intro hk
  have := h.2
  simp [hk] at this

theorem put_mem (l : Keyed) (e : Nat × Nat) : e ∈ put l e := by
  unfold put
  split
  · next h =>
    obtain ⟨x, hx, hk⟩ := List.any_eq_true.mp h
    exact List.mem_map.mpr ⟨x, hx, by simp [hk]⟩
  · simp

/-- The lists of one E-UTRA or NR measurement object. -/
structure Object where
  cells : Keyed := []
  excluded : Keyed := []
  allowed : Keyed := []
  altTtt : Keyed := []
  csiRs : Keyed := []
  qcl : Keyed := []
  wlan : List Nat := []
  pools : List Nat := []
  deriving Repr, DecidableEq

/-- `cellsToRemoveList` and `cellsToAddModList`. -/
@[req "REQ-36331-5.5.2.5-003" "REQ-36331-5.5.2.5-004" "REQ-36331-5.5.2.5-005"]
def Object.cellsUpdate (o : Object) (rem : List Nat) (add : Keyed) : Object :=
  { o with cells := update o.cells rem add }

/-- The excluded cells. -/
@[req "REQ-36331-5.5.2.5-006" "REQ-36331-5.5.2.5-007" "REQ-36331-5.5.2.5-008"]
def Object.excludedUpdate (o : Object) (rem : List Nat) (add : Keyed) : Object :=
  { o with excluded := update o.excluded rem add }

/-- The allowed cells. -/
@[req "REQ-36331-5.5.2.5-009" "REQ-36331-5.5.2.5-010" "REQ-36331-5.5.2.5-011"]
def Object.allowedUpdate (o : Object) (rem : List Nat) (add : Keyed) : Object :=
  { o with allowed := update o.allowed rem add }

/-- The cells with an alternative time to trigger. -/
@[req "REQ-36331-5.5.2.5-012" "REQ-36331-5.5.2.5-013" "REQ-36331-5.5.2.5-014"]
def Object.altTttUpdate (o : Object) (rem : List Nat) (add : Keyed) : Object :=
  { o with altTtt := update o.altTtt rem add }

/-- The CSI-RS resources of `measDS-Config`. -/
@[req "REQ-36331-5.5.2.5-016" "REQ-36331-5.5.2.5-017" "REQ-36331-5.5.2.5-018"]
def Object.csiRsUpdate (o : Object) (rem : List Nat) (add : Keyed) : Object :=
  { o with csiRs := update o.csiRs rem add }

/-- The SSB quasi co-location cells of an NR object. -/
@[req "REQ-36331-5.5.2.5-028" "REQ-36331-5.5.2.5-029" "REQ-36331-5.5.2.5-030"]
def Object.qclUpdate (o : Object) (rem : List Nat) (add : Keyed) : Object :=
  { o with qcl := update o.qcl rem add }

/-- WLAN identifiers and transmission resource pools. -/
@[req "REQ-36331-5.5.2.5-024" "REQ-36331-5.5.2.5-025" "REQ-36331-5.5.2.5-026"
  "REQ-36331-5.5.2.5-027"]
def Object.listsUpdate (o : Object) (wlanRem wlanAdd poolRem poolAdd : List Nat) : Object :=
  { o with
    wlan := o.wlan.filter (fun w => !wlanRem.contains w) ++ wlanAdd
    pools := o.pools.filter (fun p => !poolRem.contains p) ++ poolAdd }

/-- `measDS-Config`: released, or other fields set and CSI-RS list kept. -/
structure Discovery where
  fields : Nat
  csiRs : Keyed
  deriving Repr, DecidableEq

/-- Setup stores the fields; release drops the configuration. -/
@[req "REQ-36331-5.5.2.5-019" "REQ-36331-5.5.2.5-021"]
def discovery (old : Option Discovery) (new : Option Nat) : Option Discovery :=
  new.map fun f => ⟨f, (old.map (·.csiRs)).getD []⟩

/-- The measurement objects. A new identity adds the received object. -/
@[req "REQ-36331-5.5.2.5-031"]
def addNew (objs : List (Nat × Object)) (id : Nat) (o : Object) : List (Nat × Object) :=
  if objs.any (·.1 == id) then objs else objs ++ [(id, o)]

/-- Reports and running timers, per measurement identity. -/
structure Running where
  reports : List Nat := []
  timers : List Nat := []
  deriving Repr, DecidableEq

/-- Drop the report entry and stop the timer of each listed identity. -/
def Running.reset (r : Running) (ids : List Nat) : Running :=
  ⟨r.reports.filter (fun i => !ids.contains i), r.timers.filter (fun i => !ids.contains i)⟩

/-- A change of an object resets its identities, unless only the SFTD cells
changed. -/
@[req "REQ-36331-5.5.2.5-022" "REQ-36331-5.5.2.5-023"]
def onObjectModified (r : Running) (onlySftdCells : Bool) (idsOfObject : List Nat) : Running :=
  if onlySftdCells then r else r.reset idsOfObject

/-- A new quantity configuration replaces the parameters of the RATs it
contains and resets every identity. -/
@[req "REQ-36331-5.5.2.8-002" "REQ-36331-5.5.2.8-003" "REQ-36331-5.5.2.8-004"]
def quantity (cfg : Keyed) (received : Keyed) (r : Running) (allIds : List Nat) :
    Keyed × Running :=
  (received.foldl put cfg, r.reset allIds)

/-- After a quantity configuration no identity in the list keeps a timer. -/
theorem quantity_no_timer (cfg received : Keyed) (r : Running) (ids : List Nat) (i : Nat)
    (h : i ∈ ids) : i ∉ (quantity cfg received r ids).2.timers := by
  simp [quantity, Running.reset, h]

/-- What a `reportConfig` may depend on. -/
structure Needs where
  servingCell : Bool := false
  wlanSet : Bool := false
  pool : Bool := false
  sftdPSCell : Bool := false
  deriving Repr, DecidableEq

/-- An identity whose event concerns something not configured is removed, with
its report and timer. -/
@[req "REQ-36331-5.5.2.2-006" "REQ-36331-5.5.2.2-007" "REQ-36331-5.5.2.2-008"]
def autoRemove (ids : List (Nat × Needs)) (configured : Needs) (r : Running) :
    List (Nat × Needs) × Running :=
  let lacks := fun (n : Needs) =>
    (n.servingCell && !configured.servingCell) || (n.wlanSet && !configured.wlanSet) ||
      (n.pool && !configured.pool) || (n.sftdPSCell && !configured.sftdPSCell)
  (ids.filter (fun e => !lacks e.2), r.reset ((ids.filter fun e => lacks e.2).map (·.1)))

/-- The parameters of `measConfig` stored directly in `VarMeasConfig`. -/
structure Params where
  sMeasure : Option Int := none
  speedState : Option Nat := none
  allowInterruptions : Option Bool := none
  gapSharing : Option Nat := none
  deriving Repr, DecidableEq

/-- What is handed to the CDMA2000 upper layers. -/
inductive ToCdma2000
  | preRegistrationInfoHrpd (info : Nat)
  deriving Repr, DecidableEq

/-- A received `preRegistrationInfoHRPD` is forwarded to CDMA2000. -/
@[req "REQ-36331-5.5.2.1-013"]
def preRegistrationForward (info : Option Nat) : Option ToCdma2000 :=
  info.map .preRegistrationInfoHrpd

/-- `s-Measure` is stored as the lowest value of the received RSRP range;
`preRegistrationInfoHRPD` goes to the CDMA2000 upper layers. -/
@[req "REQ-36331-5.5.2.1-012" "REQ-36331-5.5.2.1-014"
  "REQ-36331-5.5.2.1-015"]
def setParams (p : Params) (sMeasureRange : Option (Int × Int)) (hrpd : Option Nat)
    (speed : Option Nat) (interruptions : Option Bool) : Params × Option Nat :=
  ({ p with
    sMeasure := (sMeasureRange.map (·.1)).or p.sMeasure
    speedState := speed.or p.speedState
    allowInterruptions := interruptions.or p.allowInterruptions }, hrpd)

/-- `measGapSharingConfig`: setup with the received scheme, or release. -/
@[req "REQ-36331-5.5.2.12-002" "REQ-36331-5.5.2.12-003"]
def gapSharing (p : Params) (received : Option (Option Nat)) : Params :=
  match received with
  | none => p
  | some s => { p with gapSharing := s }

end FiveGLean.TS36331.MeasObjects
