/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38473.Base
import FiveGLean.RanAp.F1.Link

/-!
# F1 interface management (TS 38.473 clauses 8.2.3 to 8.2.8)

The served cells of a gNB-DU as the gNB-CU knows them, their activation in the gNB-DU, the
configuration updates of both nodes, the F1 Removal and the overload indication. The order
"F1 Setup first" is the link monitor of `FiveGLean.RanAp.F1`.
-/

namespace FiveGLean.TS38473.Interface

/-! ## F1 Setup comes first (8.2.3.1) -/

/-- On an interface instance that is not operational, the monitor accepts no UE-associated
message: F1 Setup is the first procedure after the TNL association is up. -/
@[req "REQ-38473-8.2.3.1-001"]
theorem setup_first (s : RanAp.LinkState) (p : RanAp.Pdu)
    (hacc : (RanAp.linkStep RanAp.F1.spec s p).2 = .accepted)
    (hue : RanAp.F1.spec.isUeAssoc p.code p.kind = true)
    (hfree : RanAp.F1.spec.freeCodes.contains p.code = false)
    (hsetup : RanAp.F1.spec.setupCodes.contains p.code = false) : s.up = true :=
  RanAp.accepted_ueAssoc_operational RanAp.F1.spec s p hacc hue hfree hsetup

/-! ## Served cells -/

/-- A cell served by a gNB-DU. `info` stands for the Served Cell Information. -/
structure Cell where
  cgi : Nat
  pci : Nat := 0
  info : Nat := 0
  active : Bool := false
  outOfService : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- A change of the served cells carried by a GNB-DU CONFIGURATION UPDATE. An absent list
is empty: the configuration it would change stays. -/
structure DuUpdate where
  add : List Cell := []
  modify : List (Nat × Cell) := []
  delete : List Nat := []
  deriving DecidableEq, Repr, Inhabited

/-- Overwrite the cell `old` with the information of `c`. -/
def overwrite (old : Nat) (c : Cell) (x : Cell) : Cell := if x.cgi == old then c else x

/-- Apply the updates to the cells the gNB-CU holds: modified cells are overwritten by the
new information, deleted ones removed, added ones appended. What the message does not name
is unchanged. -/
@[req "REQ-38473-8.2.4.2-001" "REQ-38473-8.2.4.2-003" "REQ-38473-8.2.4.2-005"
  "REQ-38473-8.2.4.2-007"]
def applyDuUpdate (cells : List Cell) (u : DuUpdate) : List Cell :=
  (u.modify.foldl (fun cs m => cs.map (overwrite m.1 m.2)) cells).filter
    (fun c => !u.delete.contains c.cgi) ++ u.add

/-- A received gNB-DU System Information IE replaces what the gNB-CU had stored; without
it the stored information stays. -/
@[req "REQ-38473-8.2.4.2-006"]
def storeSystemInformation (stored received : Option (List UInt8)) : Option (List UInt8) :=
  received.or stored

theorem storeSystemInformation_present (stored : Option (List UInt8)) (i : List UInt8) :
    storeSystemInformation stored (some i) = some i := rfl

/-- An empty update changes nothing. -/
theorem applyDuUpdate_empty (cells : List Cell) : applyDuUpdate cells {} = cells := by
  simp [applyDuUpdate]

/-- A cell to delete that is not re-added is gone. -/
theorem applyDuUpdate_deleted (cells : List Cell) (u : DuUpdate) (i : Nat) (hd : i ∈ u.delete)
    (ha : ∀ c ∈ u.add, c.cgi ≠ i) : ∀ c ∈ applyDuUpdate cells u, c.cgi ≠ i := by
  intro c hc
  unfold applyDuUpdate at hc
  rcases List.mem_append.mp hc with h | h
  · have := (List.mem_filter.mp h).2
    intro he
    subst he
    simp [hd] at this
  · exact ha c h

/-- A cell that the update does not name stays as it was. -/
theorem applyDuUpdate_keeps (cells : List Cell) (u : DuUpdate) (c : Cell) (hc : c ∈ cells)
    (hm : ∀ m ∈ u.modify, m.1 ≠ c.cgi) (hd : c.cgi ∉ u.delete) : c ∈ applyDuUpdate cells u := by
  have key : ∀ (ms : List (Nat × Cell)) (cs : List Cell), (∀ m ∈ ms, m.1 ≠ c.cgi) → c ∈ cs →
      c ∈ ms.foldl (fun cs m => cs.map (overwrite m.1 m.2)) cs := by
    intro ms
    induction ms with
    | nil => intro cs _ h; simpa using h
    | cons m ms ih =>
      intro cs hms h
      refine ih _ (fun x hx => hms x (List.mem_cons_of_mem _ hx)) ?_
      refine List.mem_map.mpr ⟨c, h, ?_⟩
      have := hms m List.mem_cons_self
      simp [overwrite, Ne.symm this]
  unfold applyDuUpdate
  refine List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨key _ _ hm hc, ?_⟩))
  simp [hd]

/-! ## Activation and deactivation of cells (8.2.3 to 8.2.5) -/

/-- An entry of a Cells to be Activated List: the cell and the NR PCI to configure, when
there is one. -/
abbrev Activation := Nat × Option Nat

/-- Activate one cell: a cell already active only has its information updated. -/
def activateCell (a : Activation) (c : Cell) : Cell :=
  if c.cgi == a.1 then { c with active := true, pci := a.2.getD c.pci, outOfService := false }
  else c

/-- The gNB-DU activates the listed cells and reconfigures their PCI when one is given. -/
@[req "REQ-38473-8.2.4.2-010" "REQ-38473-8.2.4.2-011" "REQ-38473-8.2.5.2-003"
  "REQ-38473-8.2.5.2-007"]
def activate (cells : List Cell) (l : List Activation) : List Cell :=
  l.foldl (fun cs a => cs.map (activateCell a)) cells

/-- The gNB-DU deactivates the listed cells. -/
@[req "REQ-38473-8.2.4.2-013" "REQ-38473-8.2.5.2-006"]
def deactivate (cells : List Cell) (l : List Nat) : List Cell :=
  cells.map fun c => if l.contains c.cgi then { c with active := false } else c

/-- The gNB-CU takes a cell that the gNB-DU failed to activate as out of service. -/
@[req "REQ-38473-8.2.5.2-028"]
def activationFailed (cells : List Cell) (l : List Nat) : List Cell :=
  cells.map fun c => if l.contains c.cgi then { c with active := false, outOfService := true }
    else c

theorem deactivate_listed (cells : List Cell) (l : List Nat) :
    ∀ c ∈ deactivate cells l, c.cgi ∈ l → c.active = false := by
  intro c hc hl
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
  by_cases h : l.contains x.cgi
  · rw [ite_eq_left h]
  · rw [ite_eq_right h] at hl ⊢
    simp only [List.contains_eq_mem, decide_eq_true_eq] at h
    exact absurd hl h

private theorem activateCell_cgi (a : Activation) (c : Cell) : (activateCell a c).cgi = c.cgi := by
  unfold activateCell
  split <;> rfl

private theorem activate_cgi (l : List Activation) (cells : List Cell) :
    (activate cells l).map (·.cgi) = cells.map (·.cgi) := by
  induction l generalizing cells with
  | nil => rfl
  | cons a l ih =>
    simp only [activate, List.foldl_cons]
    rw [show (l.foldl (fun cs a => cs.map (activateCell a)) (cells.map (activateCell a))) =
      activate (cells.map (activateCell a)) l from rfl, ih]
    simp [List.map_map, Function.comp_def, activateCell_cgi]

/-- Activation changes no cell identity. -/
theorem activate_keeps_cells (cells : List Cell) (l : List Activation) :
    (activate cells l).length = cells.length := by
  have := congrArg List.length (activate_cgi l cells)
  simpa using this

/-! ## The interface instance -/

/-- What a node keeps about the interface instance. -/
structure Instance where
  tnlUp : Bool := false
  operational : Bool := false
  cells : List Cell := []
  /-- The data exchanged by the setup and configuration procedures. -/
  config : List (String × Nat) := []
  deriving DecidableEq, Repr, Inhabited

/-- The F1 Setup succeeded: the data are stored, the interface is operational. -/
@[req "REQ-38473-8.2.3.2-001" "REQ-38473-8.2.3.2-002"]
def setupDone (i : Instance) (cells : List Cell) (config : List (String × Nat)) : Instance :=
  if i.tnlUp then { i with operational := true, cells, config } else i

/-- A configuration update replaces the data it names and keeps the rest; it lasts while the
TNL association is up, or until the next update. -/
@[req "REQ-38473-8.2.4.2-002" "REQ-38473-8.2.5.2-001" "REQ-38473-8.2.5.2-002"]
def storeUpdate (i : Instance) (new : List (String × Nat)) : Instance :=
  { i with config := new ++ i.config.filter (fun e => !new.any (·.1 == e.1)) }

/-- The TNL association is lost: the exchanged data are no longer used. -/
def tnlLost (i : Instance) : Instance := { i with tnlUp := false, operational := false,
                                                  cells := [], config := [] }

theorem setupDone_operational (i : Instance) (c : List Cell) (cfg : List (String × Nat))
    (h : i.tnlUp = true) : (setupDone i c cfg).operational = true := by
  simp [setupDone, h]

/-- A value that an update does not name survives it. -/
theorem storeUpdate_keeps (i : Instance) (new : List (String × Nat)) (k : String) (v : Nat)
    (h : (k, v) ∈ i.config) (hn : ∀ e ∈ new, e.1 ≠ k) : (k, v) ∈ (storeUpdate i new).config := by
  refine List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨h, ?_⟩))
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, beq_iff_eq]
  intro e he
  exact hn e he

/-! ## Failure of a setup or configuration procedure -/

/-- The unsuccessful outcome of a setup or configuration update. -/
structure Failure where
  cause : String
  timeToWait : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- The receiver accepts, or answers with a failure and an appropriate cause, changing
nothing. -/
def answer (acceptable : Bool) (cause : String) (ttw : Option Nat) (i : Instance)
    (apply : Instance → Instance) : Instance × Option Failure :=
  if acceptable then (apply i, none) else (i, some ⟨cause, ttw⟩)

/-- F1 Setup refused by the gNB-CU. -/
@[req "REQ-38473-8.2.3.3-001"]
def refuseSetup (acceptable : Bool) (cause : String) (ttw : Option Nat) (i : Instance) :
    Instance × Option Failure := answer acceptable cause ttw i id

/-- gNB-DU Configuration Update refused by the gNB-CU. -/
@[req "REQ-38473-8.2.4.3-001"]
def refuseDuUpdate (acceptable : Bool) (cause : String) (ttw : Option Nat) (i : Instance)
    (u : DuUpdate) : Instance × Option Failure :=
  answer acceptable cause ttw i fun x => { x with cells := applyDuUpdate x.cells u }

/-- gNB-CU Configuration Update refused by the gNB-DU. -/
@[req "REQ-38473-8.2.5.3-001"]
def refuseCuUpdate (acceptable : Bool) (cause : String) (ttw : Option Nat) (i : Instance)
    (on : List Activation) (off : List Nat) : Instance × Option Failure :=
  answer acceptable cause ttw i fun x => { x with cells := deactivate (activate x.cells on) off }

/-- A refused procedure changes nothing. -/
theorem answer_refused (cause : String) (ttw : Option Nat) (i : Instance)
    (apply : Instance → Instance) : (answer false cause ttw i apply).1 = i := rfl

/-- The initiator waits at least the Time To Wait before it starts the procedure again
towards the same peer. -/
@[req "REQ-38473-8.2.3.3-002" "REQ-38473-8.2.4.3-002" "REQ-38473-8.2.5.3-002"]
def mayRetry (failedAt : Nat) (f : Failure) (now : Nat) : Bool :=
  mayReinitiate failedAt (f.timeToWait.getD 0) now

theorem mayRetry_waits (failedAt now w : Nat) (cause : String)
    (h : mayRetry failedAt ⟨cause, some w⟩ now = true) : failedAt + w ≤ now := by
  simpa [mayRetry, mayReinitiate] using h

/-! ## Overload (8.2.7) -/

/-- The gNB-CU view of the overload of a gNB-DU. -/
structure Overload where
  overloaded : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Each GNB-DU STATUS INDICATION says whether the gNB-DU is overloaded. -/
def statusIndication (_ : Overload) (overloadInfo : Bool) : Overload := ⟨overloadInfo⟩

/-- The gNB-CU applies overload reduction until a new indication says it has ceased. -/
@[req "REQ-38473-8.2.7.2-001"]
def reducesLoad (o : Overload) : Bool := o.overloaded

theorem reducesLoad_until_ceased (o : Overload) (l : List Bool) (h : o.overloaded = true)
    (hl : ∀ b ∈ l, b = true) : reducesLoad (l.foldl statusIndication o) = true := by
  induction l generalizing o with
  | nil => simpa [reducesLoad] using h
  | cons b l ih =>
    have hb : b = true := hl b List.mem_cons_self
    exact ih (statusIndication o b) (by simp [statusIndication, hb])
      fun x hx => hl x (List.mem_cons_of_mem _ hx)

/-! ## F1 Removal (8.2.8) -/

/-- The answer to an F1 REMOVAL REQUEST. -/
inductive RemovalAnswer where
  | response
  | failure (cause : String)
  deriving DecidableEq, Repr, Inhabited

/-- The gNB-CU answers an F1 REMOVAL REQUEST with a response, or with a failure when it
cannot accept the removal. -/
@[req "REQ-38473-8.2.8.2-001" "REQ-38473-8.2.8.3-001"]
def removalAtCu (acceptable : Bool) (cause : String) : RemovalAnswer :=
  if acceptable then .response else .failure cause

/-- The gNB-DU does the same when the gNB-CU asks. -/
@[req "REQ-38473-8.2.8.2-004" "REQ-38473-8.2.8.3-002"]
def removalAtDu (acceptable : Bool) (cause : String) : RemovalAnswer :=
  removalAtCu acceptable cause

/-- After the response, a node may remove the TNL association and the resources of the
interface instance. -/
@[req "REQ-38473-8.2.8.2-002" "REQ-38473-8.2.8.2-003" "REQ-38473-8.2.8.2-005"
  "REQ-38473-8.2.8.2-006"]
def mayRemove (a : RemovalAnswer) : Bool := a == .response

/-- Resources are never removed after a refused removal. -/
theorem refused_keeps (cause : String) : mayRemove (removalAtCu false cause) = false := rfl

end FiveGLean.TS38473.Interface
