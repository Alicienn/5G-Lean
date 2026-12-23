/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.SidelinkPower
import FiveGLean.TS38213.PsfchRules

/-!
# TS 38.213 clauses 16.2 to 16.4: sidelink power cases, prioritization and PSFCH reception

The power formulas are in `SidelinkPower`; this file adds the cases they are used in, the
prioritization between E-UTRA, NR uplink and sidelink and the reception of PSFCH.
-/

namespace FiveGLean.TS38213.SlRules2

/-! ### Power cases (clauses 16.2.0 to 16.2.3) -/

inductive Channel | ssb | pssch | psschWithPscch | pscch | psfch
  deriving Repr, DecidableEq

/-- Each sidelink channel has its own power determination per transmission occasion, capped by
`P_CMAX` of TS 38.101-1. -/
@[req "REQ-38213-16.2.0-001" "REQ-38213-16.2.0-004" "REQ-38213-16.2.1-001" "REQ-38213-16.2.1-004"]
def capped (pcmax power : Int) : Int := min pcmax power

theorem capped_le (a b : Int) : capped a b ≤ a := Int.min_le_left _ _

/-- With `dl-P0` provided the DL path loss term is used. -/
@[req "REQ-38213-16.2.1-006" "REQ-38213-16.2.3-002"]
def dlTerm (p0 : Option Int) (term : Int → Int) (cap : Int) : Int :=
  match p0 with
  | some v => min cap (term v)
  | none => cap

/-- The path loss RS is that of a PUSCH scheduled by DCI format 0_0 when the UE monitors it,
else the SSB of the MIB. -/
@[req "REQ-38213-16.2.1-014" "REQ-38213-16.2.1-015" "REQ-38213-16.2.3-012" "REQ-38213-16.2.3-013"]
def plReference {α : Type} (monitorsDci00 : Bool) (pusch mib : α) : α :=
  Sidelink.plRs monitorsDci00 pusch mib

/-- The reference signal power behind the sidelink path loss is the PSSCH power per RE summed
over the antenna ports (then filtered by higher layers); `M_RB` and `μ` of PSSCH and PSCCH enter
the formulas of `SidelinkPower`. -/
@[req "REQ-38213-16.2.1-016" "REQ-38213-16.2.1-025" "REQ-38213-16.2.1-027"]
def powerPerReOverPorts (ports : List Int) : Int := ports.sum

/-- The PSSCH power in symbols with PSCCH: `PSSCH2`, splitting with the PSCCH RBs. -/
@[req "REQ-38213-16.2.1-029" "REQ-38213-16.2.1-031" "REQ-38213-16.2.2-001" "REQ-38213-16.2.2-004"]
def split (pPssch : Int) (mPscch mPssch : Nat) : Int × Int := Sidelink.pscchSplit pPssch mPscch mPssch

/-- On a dedicated SL PRS pool the PSCCH power equals the SL PRS power of clause 16.2.3A. -/
@[req "REQ-38213-16.2.2-007" "REQ-38213-16.2.2-008"]
def pscchOnPrsPool (slPrsPower : Int) : Int := slPrsPower

/-- The PRBs of a PSFCH: its PRB, all PRBs of the interlace, or the subset in the second
interlace. -/
@[req "REQ-38213-16.2.3-006" "REQ-38213-16.2.3-007" "REQ-38213-16.2.3-008"]
def psfchPrbs (structureInterlace : Option Bool) (single : Nat) (interlace subset : Nat) : Nat :=
  match structureInterlace with
  | none => single
  | some true => interlace
  | some false => subset

/-- The bandwidth and offset terms of the PSFCH power are zero otherwise. -/
@[req "REQ-38213-16.2.3-029" "REQ-38213-16.2.3-050"]
def optionalTerm (applies : Bool) (v : Int) : Int := if applies then v else 0

/-- `P_CMAX` is determined for the `N_Tx,PSFCH` transmissions; the UE picks them by ascending
priority field over HARQ-ACK first, then conflict information, at least one. -/
@[req "REQ-38213-16.2.3-034" "REQ-38213-16.2.3-061"]
def chosen (harq conflict : List Nat) (k : Nat) : List Nat :=
  (harq.mergeSort (· ≤ ·) ++ conflict.mergeSort (· ≤ ·)).take (max 1 k)

/-- Pools with overlapping PSFCH resources have none or the same `dl-P0` and `dl-Alpha`. -/
@[req "REQ-38213-16.2.3-062"]
def poolsAgree (pools : List (Option Int × Option Int)) : Bool := pools.eraseDups.length ≤ 1

/-! ### E-UTRA and NR sidelink (clause 16.2.4.1) -/

structure Overlap where
  overlapsInTime : Bool
  prioritiesKnown : Bool

/-- When an E-UTRA channel and NR channels overlap and both sides know the priorities at least
`T ≤ 4 ms` before, only the RAT with the highest priority (lowest value) transmits. -/
@[req "REQ-38213-16.2.4.1-001" "REQ-38213-16.2.4.1-002" "REQ-38213-16.2.4.1-003"
  "REQ-38213-16.2.4.1-004"]
def applies (o : Overlap) : Bool := o.overlapsInTime && o.prioritiesKnown

inductive Rat | eutra | nr
  deriving Repr, DecidableEq

/-- The priority comes from SCI formats, higher layers (S-SS/PSBCH) or clause 16.2.4.2 (PSFCH). -/
@[req "REQ-38213-16.2.4.1-005" "REQ-38213-16.2.4.1-006" "REQ-38213-16.2.4.1-007"
  "REQ-38213-16.2.4.1-008"]
def winner (o : Overlap) (eutraPrio nrPrio : Nat) : Option Rat :=
  if applies o then some (if eutraPrio ≤ nrPrio then .eutra else .nr) else none

/-- The same with reception on one side. -/
@[req "REQ-38213-16.2.4.1-009" "REQ-38213-16.2.4.1-010" "REQ-38213-16.2.4.1-011"
  "REQ-38213-16.2.4.1-012"]
def appliesWithReception (o : Overlap) : Bool := applies o

@[req "REQ-38213-16.2.4.1-013" "REQ-38213-16.2.4.1-014" "REQ-38213-16.2.4.1-015"
  "REQ-38213-16.2.4.1-016"]
theorem winner_when_applies (o : Overlap) (a b : Nat) (h : appliesWithReception o = true) :
    (winner o a b).isSome = true := by
  unfold appliesWithReception at h
  simp [winner, h]

/-! ### PSFCH RB sets and UL/SL simultaneity (clauses 16.2.4.2, 16.2.4.3) -/

/-- Without non-contiguous or multiple RB set support, the UE uses the RB set(s) that hold the
PSFCH with the smallest priority value, with or without HARQ-ACK. -/
@[req "REQ-38213-16.2.4.2-011" "REQ-38213-16.2.4.2-012" "REQ-38213-16.2.4.2-013"
  "REQ-38213-16.2.4.2-014"]
def rbSetOfSmallest (psfch : List (Nat × Nat)) : Option Nat :=
  (psfch.foldl (fun best x => match best with
    | none => some x
    | some b => if x.1 < b.1 then some x else some b) none).map (·.2)

/-- UL and SL simultaneity cases: a UE that cannot transmit on both, or cannot transmit and
receive, prioritizes. -/
@[req "REQ-38213-16.2.4.3-001" "REQ-38213-16.2.4.3-002" "REQ-38213-16.2.4.3-003"]
def txTxConflict (wantsBoth capable : Bool) : Bool := wantsBoth && !capable

@[req "REQ-38213-16.2.4.3-005" "REQ-38213-16.2.4.3-006" "REQ-38213-16.2.4.3-007"]
def txRxConflict (ulTxSlRx sameCarrier capable : Bool) : Bool :=
  ulTxSlRx && (sameCarrier || !capable)

theorem txRx_same_carrier (c : Bool) : txRxConflict true true c = true := by
  simp [txRxConflict]

@[req "REQ-38213-16.2.4.3-009" "REQ-38213-16.2.4.3-010" "REQ-38213-16.2.4.3-011"
  "REQ-38213-16.2.4.3-012"]
def concurrentTx (capable ulWants slWants overlap : Bool) : Bool :=
  capable && ulWants && slWants && overlap

/-! ### Priorities (clause 16.2.4.3.1) -/

/-- Prioritization happens after the multiplexing of clauses 9 and 6.1 of TS 38.214. A PSFCH
takes the smallest priority value of the PSSCHs it gives feedback for. -/
@[req "REQ-38213-16.2.4.3.1-001" "REQ-38213-16.2.4.3.1-002" "REQ-38213-16.2.4.3.1-003"]
def psfchPriority (psschPriorities : List Nat) : Option Nat := psschPriorities.min?

/-- The S-SS/PSBCH priority is `sl-SSB-PriorityNR`; a PUSCH or PUCCH of priority index 1 is
compared with `sl-PriorityThreshold-UL-URLLC` when provided. -/
@[req "REQ-38213-16.2.4.3.1-004" "REQ-38213-16.2.4.3.1-006" "REQ-38213-16.2.4.3.1-007"]
def urllcWins (ulPriorityOne : Bool) (slPriority : Nat) (threshold : Option Nat) : Bool :=
  match threshold with
  | some t => ulPriorityOne && decide (t ≤ slPriority)
  | none => ulPriorityOne

@[req "REQ-38213-16.2.4.3.1-015"]
def pucchPriorityValue (bits : List Nat) : Option Nat := bits.min?

/-! ### Multiple carriers (clause 16.2.5) -/

/-- Synchronization and powers are determined per carrier; with several PSCCH/PSSCH of the
largest priority value the UE picks one to reduce. -/
@[req "REQ-38213-16.2.5-001" "REQ-38213-16.2.5-002" "REQ-38213-16.2.5-004"]
def perCarrier {α β : Type} (carriers : List α) (f : α → β) : List β := carriers.map f

@[req "REQ-38213-16.2.5-006"]
def reducedOne (largest : List Nat) : Option Nat := largest.head?

/-- PSFCHs on several carriers are considered together, aligned in time with one power, and the
carriers share the sidelink timing and numerology parameters. -/
@[req "REQ-38213-16.2.5-008" "REQ-38213-16.2.5-010" "REQ-38213-16.2.5-011"]
def carriersAligned (params : List (Nat × Nat × Nat × Nat)) : Bool := params.eraseDups.length ≤ 1

/-! ### PSFCH reception (clause 16.3.1) -/

/-- A UE that sent PSSCH with feedback enabled receives PSFCH on the resources of clause 16.3.0;
it never takes ACK and NACK for one resource, and reports for each reception occasion. -/
@[req "REQ-38213-16.3.1-001" "REQ-38213-16.3.1-002" "REQ-38213-16.3.1-003" "REQ-38213-16.3.1-004"]
def report (detected : List (Option Bool)) : List Bool := detected.map fun d => d.getD false

theorem report_length (d : List (Option Bool)) : (report d).length = d.length := by
  simp [report]

/-- With shared spectrum the UE tries the `n` occasions until one PSFCH from every expected UE is
detected. -/
@[req "REQ-38213-16.3.1-005" "REQ-38213-16.3.1-006"]
def stopWhenAll (expected detected : List Nat) : Bool := expected.all detected.contains

/-- The reserved resources of SCI 1-A with scheme 2 are checked for conflicts, and a detected
one is reported: the overlapping resources, or the whole slot with
`sl-SlotLevelResourceExclusion`. -/
@[req "REQ-38213-16.3.1-013" "REQ-38213-16.3.1-014" "REQ-38213-16.3.1-015" "REQ-38213-16.3.1-016"]
def excluded (slotLevel : Bool) (overlapping slotResources : List Nat) : List Nat :=
  if slotLevel then slotResources else overlapping

/-- The conflict PSFCH reception slot follows `sl-PSFCH-Occasion`, as for the transmitter. -/
@[req "REQ-38213-16.3.1-017" "REQ-38213-16.3.1-018" "REQ-38213-16.3.1-023"]
def receptionAnchor (slOccasionOne : Bool) : PsfchRules.Anchor :=
  PsfchRules.occasionAnchor slOccasionOne

/-- With `0`: the first PSFCH slot after the minimum gap, or with shared spectrum the first
`n` of them, each at least `T3` before the resource. -/
@[req "REQ-38213-16.3.1-019" "REQ-38213-16.3.1-020" "REQ-38213-16.3.1-021" "REQ-38213-16.3.1-022"]
def receptionFromSci (slots : List Nat) (pscch gap resource t3 n : Nat) : List Nat :=
  (slots.filter fun s =>
    PsfchRules.afterMinGap s pscch gap && Sidelink.conflictTimely s resource t3).take n

theorem receptionFromSci_timely (slots : List Nat) (p g r t n s : Nat)
    (h : s ∈ receptionFromSci slots p g r t n) : p + g ≤ s ∧ s + t ≤ r := by
  have h' := (List.mem_filter.1 (List.mem_of_mem_take h)).2
  rw [Bool.and_eq_true] at h'
  exact ⟨of_decide_eq_true h'.1, of_decide_eq_true h'.2⟩

/-- With `1`: the latest such slots before the resource, after the minimum gap. -/
@[req "REQ-38213-16.3.1-024" "REQ-38213-16.3.1-025" "REQ-38213-16.3.1-026" "REQ-38213-16.3.1-027"]
def receptionFromResource (slots : List Nat) (pscch gap resource t3 n : Nat) : List Nat :=
  PsfchRules.latestSlots (slots.filter fun s => PsfchRules.afterMinGap s pscch gap) resource t3 n

/-! ### PSCCH and SCI format 1-A (clause 16.4) -/

/-- The PSCCH starts at the lowest PRB of the lowest sub-channel, in the lowest RB set of its
PSSCH; with shared spectrum it stays in the lowest sub-channel. -/
@[req "REQ-38213-16.4-004" "REQ-38213-16.4-005" "REQ-38213-16.4-006" "REQ-38213-16.4-007"]
def pscchPrbs (subchannel : List Nat) (n : Nat) : List Nat := subchannel.take n

theorem pscchPrbs_length (s : List Nat) (n : Nat) : (pscchPrbs s n).length ≤ n :=
  List.length_take_le _ _

/-- The reservation period field of SCI 1-A in mode 2 is an index in
`sl-ResourceReservePeriodList`; each reserved resource has `L_subCH` contiguous sub-channels in
one slot of the pool. -/
@[req "REQ-38213-16.4-008" "REQ-38213-16.4-009" "REQ-38213-16.4-012" "REQ-38213-16.4-013"]
def reservationIndex (periods : List Nat) (period : Nat) : Option Nat := periods.idxOf? period

/-- In mode 1 the assignment fields give the `m`-th to `M`-th resources. -/
@[req "REQ-38213-16.4-015" "REQ-38213-16.4-017"]
def mode1Resources (resources : List Nat) (m : Nat) : List Nat := resources.drop (m - 1)

/-- The reserved bits may hold any value when decoding. -/
@[req "REQ-38213-16.4-018"]
def reservedBitsIgnored (bits reserved : List Bool) : List Bool :=
  bits.take (bits.length - reserved.length)

end FiveGLean.TS38213.SlRules2
