/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36300.Signalling

/-!
# TS 36.300 clauses 22.2 and 22.3: self-configuration, neighbour relations and PCI selection

The Neighbour Relation Table has three flags (no remove, no HO, no X2) and two EN-DC ones; PCI
selection picks from what is left after removing the values that are known to be in use.
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec

/-! ## Measurements and setup (22.2, 22.3.1, 22.3.2) -/

inductive SonPurpose where | selfConfiguration | selfOptimisation | normalOperation
  deriving DecidableEq, Repr

/-- The UE supports measurements and reporting for self-configuration and self-optimisation; the
reports of normal operation also feed self-optimisation. -/
@[req "REQ-36300-22.2-001" "REQ-36300-22.2-002" "REQ-36300-22.2-003"]
def usableForOptimisation : SonPurpose → Bool := fun _ => true

theorem normal_measurements_reused : usableForOptimisation .normalOperation = true := rfl

inductive EnbState where | preOperational | operational
  deriving DecidableEq, Repr

/-- TNL configuration can happen whether the eNB is pre-operational or operational; once SCTP is
up, eNB and MME exchange application data with the S1 Setup procedure. -/
@[req "REQ-36300-22.3.1.1-001"]
def tnlSetupAllowed : EnbState → Bool := fun _ => true

@[req "REQ-36300-22.3.1.3-001"]
def nextAfterSctp (sctpUp setupDone : Bool) : Option String :=
  if sctpUp && !setupDone then some "S1 Setup" else none

theorem setup_after_sctp : nextAfterSctp true false = some "S1 Setup" := rfl

/-- A candidate node of the application layer initialisation may be an en-gNB. -/
inductive CandidateNode where | enb | enGnb
  deriving DecidableEq, Repr

structure ServedCells where
  full : List Nat
  limitedRequested : Bool := false
  deriving Repr

/-- While X2 runs, an eNB keeps neighbours up to date with its whole list of served E-UTRA
cells; an en-gNB sends the full or partial list of NR cells, or a limited one on request. -/
@[req "REQ-36300-22.3.2.3-001" "REQ-36300-22.3.2.3-002" "REQ-36300-22.3.2.3-003"]
def servedCellUpdate (node : CandidateNode) (cells : ServedCells) (limit : Nat) : List Nat :=
  match node with
  | .enb => cells.full
  | .enGnb => if cells.limitedRequested then cells.full.take limit else cells.full

theorem enb_sends_all (c : ServedCells) (n : Nat) : servedCellUpdate .enb c n = c.full := rfl

theorem limited_bounded (c : ServedCells) (n : Nat) (h : c.limitedRequested = true) :
    (servedCellUpdate .enGnb c n).length ≤ n := by
  simp only [servedCellUpdate, h, ite_true, List.length_take]
  omega

/-! ## Neighbour relations (22.3.2.3 to 22.3.4) -/

structure NeighbourRelation where
  pci : Nat
  ecgi : Nat
  noRemove : Bool := false
  noHo : Bool := false
  noX2 : Bool := false
  noEnDc : Bool := false
  resourceCoordinationOnly : Bool := false
  deriving DecidableEq, Repr

abbrev Nrt := List NeighbourRelation

/-- A relation marked "No Remove" is not removed. -/
@[req "REQ-36300-22.3.2.3-004"]
def Nrt.remove (t : Nrt) (ecgi : Nat) : Nrt :=
  t.filter fun r => r.ecgi ≠ ecgi || r.noRemove

theorem no_remove_stays (t : Nrt) (e : Nat) (r : NeighbourRelation) (h : r ∈ t)
    (hr : r.noRemove = true) : r ∈ t.remove e := by
  exact List.mem_filter.mpr ⟨h, by simp [hr]⟩

theorem unmarked_removed (t : Nrt) (r : NeighbourRelation) (hr : r.noRemove = false) :
    r ∉ t.remove r.ecgi := by
  simp [Nrt.remove, List.mem_filter, hr]

/-- A relation marked "No HO" is not used for handover. -/
@[req "REQ-36300-22.3.2.3-005"]
def Nrt.handoverCandidates (t : Nrt) : Nrt := t.filter fun r => !r.noHo

theorem no_ho_never_candidate (t : Nrt) (r : NeighbourRelation) (h : r.noHo = true) :
    r ∉ t.handoverCandidates := by
  simp [Nrt.handoverCandidates, List.mem_filter, h]

/-- A relation marked "No X2" does not use X2 to reach the eNB of the target cell. -/
@[req "REQ-36300-22.3.2.3-006"]
def x2ProceduresAllowed (r : NeighbourRelation) : Bool := !r.noX2

/-- "No EN-DC": not used for EN-DC. "Resource Coordination Only": the X2 instance is used only
to coordinate resources between the E-UTRA and NR cell. -/
inductive X2Use where | enDc | resourceCoordination | generalX2
  deriving DecidableEq, Repr

@[req "REQ-36300-22.3.4-008" "REQ-36300-22.3.4-009"]
def allowedX2Use (r : NeighbourRelation) (u : X2Use) : Bool :=
  (match u with
    | .enDc => !r.noEnDc && !r.resourceCoordinationOnly
    | .resourceCoordination => true
    | .generalX2 => !r.resourceCoordinationOnly) && !r.noX2

theorem coordination_only (r : NeighbourRelation) (h : r.resourceCoordinationOnly = true)
    (u : X2Use) (hu : allowedX2Use r u = true) : u = .resourceCoordination := by
  cases u <;> simp [allowedX2Use, h] at hu ⊢

/-- The eNB instructs UEs to measure and report with policies of its own, over a list of
frequencies all of which are searched. -/
@[req "REQ-36300-22.3.3-001" "REQ-36300-22.3.4-001" "REQ-36300-22.3.4-002"
  "REQ-36300-22.3.4-010"]
def anrSearch (frequencies : List Nat) (policy : Nat → Nat) : List (Nat × Nat) :=
  frequencies.map fun f => (f, policy f)

theorem every_frequency_searched (l : List Nat) (p : Nat → Nat) :
    (anrSearch l p).map Prod.fst = l := by
  simp [anrSearch, Function.comp_def]

@[req "REQ-36300-22.3.4-011"]
def measurementInstruction (useReportPeriod : Bool) (period : Nat) : Option Nat :=
  if useReportPeriod then some period else none

/-- On a PCI report the eNB asks the UE to read the global identity of an unknown cell,
scheduling idle periods for it, and may then add the relation. -/
inductive AnrStep where
  | requestEcgi (idlePeriods : Bool)
  | addRelation (r : NeighbourRelation)
  | nothing
  deriving DecidableEq, Repr

@[req "REQ-36300-22.3.3-002" "REQ-36300-22.3.3-003" "REQ-36300-22.3.4-003"
  "REQ-36300-22.3.4-004"]
def anrOnReport (t : Nrt) (pci : Nat) (ecgi : Option Nat) (needIdle : Bool) : AnrStep :=
  if (t.map (·.pci)).contains pci then .nothing
  else match ecgi with
    | none => .requestEcgi needIdle
    | some e => .addRelation { pci, ecgi := e }

theorem known_pci_nothing (t : Nrt) (r : NeighbourRelation) (h : r ∈ t) (e : Option Nat)
    (b : Bool) : anrOnReport t r.pci e b = .nothing := by
  have : (t.map (·.pci)).contains r.pci = true := by
    rw [List.contains_iff_mem, List.mem_map]
    exact ⟨r, h, rfl⟩
  simp only [anrOnReport, this, ite_true]

/-- The eNB may schedule idle periods for the UE to read an inter-RAT or inter-frequency
neighbour; an NR cell without SIB1 may be reported as `noSIB1`; an X2 link to an en-gNB may be
set up. -/
inductive NeighbourInfo where
  | systemInformation (ecgi : Nat)
  | noSib1 (pci : Nat)
  deriving DecidableEq, Repr

@[req "REQ-36300-22.3.4-005" "REQ-36300-22.3.4-006"]
def readNeighbour (hasSib1 : Bool) (pci ecgi : Nat) : NeighbourInfo :=
  if hasSib1 then .systemInformation ecgi else .noSib1 pci

@[req "REQ-36300-22.3.4-007"]
def mayEstablishEnDcX2 (r : NeighbourRelation) : Bool := !r.noEnDc && !r.noX2

/-- When the UE reports that an ANR report is available, the eNB may fetch it while the UE is
connected. -/
@[req "REQ-36300-22.3.4-012"]
def fetchAnrReport (available connected : Bool) : Bool := available && connected

/-! ## PCI selection (22.3.5) -/

inductive PciAssignment where
  | centralised (value : Nat)
  | distributed (candidates : List Nat)
  deriving Repr

/-- The values left after removing those reported by UEs, those received over X2 and those
learnt otherwise. -/
@[req "REQ-36300-22.3.5-003" "REQ-36300-22.3.5-004" "REQ-36300-22.3.5-005"
  "REQ-36300-22.3.5-006"]
def remainingPcis (candidates fromUes fromX2 otherwise : List Nat) : List Nat :=
  candidates.filter fun p => !(fromUes.contains p || fromX2.contains p || otherwise.contains p)

/-- The eNB takes the value given centrally, or one value picked from the remaining list by a
random draw. -/
@[req "REQ-36300-22.3.5-001" "REQ-36300-22.3.5-002" "REQ-36300-22.3.5-007"]
def selectPci (a : PciAssignment) (fromUes fromX2 otherwise : List Nat) (draw : Nat) :
    Option Nat :=
  match a with
  | .centralised v => some v
  | .distributed c =>
    let r := remainingPcis c fromUes fromX2 otherwise
    r[draw % r.length]?

/-- A distributed selection never picks a PCI that is known to be in use. -/
theorem selected_pci_free (c u x o : List Nat) (d p : Nat)
    (h : selectPci (.distributed c) u x o d = some p) : p ∈ c ∧ p ∉ u ∧ p ∉ x ∧ p ∉ o := by
  simp only [selectPci] at h
  have := List.mem_of_getElem? h
  simp only [remainingPcis, List.mem_filter, Bool.not_eq_true', Bool.or_eq_false_iff,
    List.contains_eq_mem, decide_eq_false_iff_not] at this
  exact ⟨this.1, this.2.1.1, this.2.1.2, this.2.2⟩

/-! ## TNL address discovery and Xw setup (22.3.6, 22.3.7) -/

/-- The eNB may put the address of an en-gNB candidate in the eNB CONFIGURATION TRANSFER; an
MME that knows the en-gNB serves 5GS cells may relay the request to an AMF, and relay the reply
in MME CONFIGURATION TRANSFER. -/
@[req "REQ-36300-22.3.6.2-001"]
def configurationTransferFields (available : Bool) (info : List Nat) : List Nat :=
  if available then info else []

@[req "REQ-36300-22.3.6.3-001" "REQ-36300-22.3.6.3-002"]
def relayTnlDiscovery (serves5gs : Bool) (broadcastTac : Nat) (amfOfTac : Nat → Option Nat)
    (reply : Option Nat) : Option Nat × Option Nat :=
  if serves5gs then (amfOfTac broadcastTac, reply) else (none, none)

/-- Once SCTP is up the eNB and the candidate WT exchange configuration with Xw Setup. -/
@[req "REQ-36300-22.3.7.3-001"]
def nextAfterSctpXw (sctpUp setupDone : Bool) : Option String :=
  if sctpUp && !setupDone then some "Xw Setup" else none

end FiveGLean.TS36300
