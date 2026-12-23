/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.Sidelink
import FiveGLean.TS36331.SyncPriority

/-!
# TS 36.331 clauses 5.10.8.2 and 5.10.8a: keeping and choosing the reference

Losing a selected SyncRef UE or GNSS, and choosing the synchronisation carrier
frequency. The priority groups are in `SyncPriority`; a lower group number means
a higher priority.
-/

namespace FiveGLean.TS36331.Procs.SidelinkSyncRef

open FiveGLean.TS36331.Sidelink (SyncRef TxSync syncRef)
open FiveGLean.TS36331.SyncPriority (Priority Reference selectCarrier)

/-- With `typeTxSync` GNSS, or none, a reliable GNSS is the reference in
coverage. -/
@[req "REQ-36331-5.10.8.2-001" "REQ-36331-5.10.8.2-008"]
theorem reliable_gnss_selected (type : Option TxSync) (slss : Bool) (h : type ≠ some .enb) :
    syncRef type true slss = .gnss := by
  cases type with
  | none => rfl
  | some t => cases t
              · exact absurd rfl h
              · rfl

/-- SLSSID 0 is searched when neither a cell nor GNSS can serve. -/
@[req "REQ-36331-5.10.8.2-004"]
def searchesSlssidZero (type : Option TxSync) (gnssReliable : Bool) : Bool :=
  type != some .enb && !gnssReliable

/-- Out of coverage all subframes and SLSSIDs are searched, except when a
synchronisation carrier provides the reference. -/
@[req "REQ-36331-5.10.8.2-009"]
def searchesAll (v2x noneSelectedListed : Bool) (syncFreqList : Option (List Nat))
    (syncCarrier : Option Nat) : Bool :=
  !v2x || syncFreqList.isNone || noneSelectedListed || syncCarrier.isNone

/-- A measured SyncRef UE: S-RSRP and priority group. -/
structure Measured where
  rsrp : Int
  group : Nat

/-- The measurement thresholds of TS 36.133 with the two hysteresis values. -/
structure Levels where
  minimum : Int
  minHyst : Int
  diffHyst : Int

def Levels.qualifies (l : Levels) (c : Measured) : Bool := decide (l.minimum + l.minHyst < c.rsrp)

/-- The selected SyncRef UE is given up for a clearly stronger one of the same
group, for a better group (a UE or GNSS), or when it falls below the minimum. -/
@[req "REQ-36331-5.10.8.2-010"]
def dropSyncRef (l : Levels) (current strongest : Measured) (gnssGroup : Nat)
    (gnssBecameReliable : Bool) : Bool :=
  (l.qualifies strongest &&
      ((strongest.group == current.group && decide (current.rsrp + l.diffHyst < strongest.rsrp)) ||
        decide (strongest.group < current.group))) ||
    (gnssBecameReliable && decide (gnssGroup < current.group)) ||
    decide (current.rsrp < l.minimum)

/-- A UE of the same group within the difference hysteresis does not replace the
selected one: no ping-pong. -/
theorem keeps_within_hysteresis (l : Levels) (cur s : Measured) (g : Nat)
    (hg : s.group = cur.group) (hd : s.rsrp ≤ cur.rsrp + l.diffHyst)
    (hm : l.minimum ≤ cur.rsrp) : dropSyncRef l cur s g false = false := by
  have h1 : ¬ cur.rsrp + l.diffHyst < s.rsrp := by omega
  have h2 : ¬ cur.rsrp < l.minimum := by omega
  simp [dropSyncRef, hg, h1, h2]

/-- Selected GNSS is given up for a better ranked UE or when unreliable. -/
@[req "REQ-36331-5.10.8.2-011"]
def dropGnss (l : Levels) (candidate : Option Measured) (gnssGroup : Nat)
    (gnssReliable : Bool) : Bool :=
  !gnssReliable ||
    (candidate.map fun c => l.qualifies c && decide (c.group < gnssGroup)) == some true

/-- With a synchronisation carrier selected its reference is used on the other
frequencies too. -/
@[req "REQ-36331-5.10.8.2-007" "REQ-36331-5.10.8.2-029"]
def referenceUsed {α : Type} (syncCarrier : Option Nat) (onCarrier : Nat → α) (own : α) : α :=
  match syncCarrier with
  | some f => onCarrier f
  | none => own

/-! ## The synchronisation carrier (clause 5.10.8a) -/

/-- The frequencies that may become the carrier. -/
def candidates (concerned syncFreqList : List Nat) : List Nat :=
  concerned.filter syncFreqList.contains

/-- In coverage: with an eNB or reliable GNSS timing any candidate, else one with
a SyncRef UE of SLSSID 0, else any one synchronised to a cell. -/
@[req "REQ-36331-5.10.8.2-030" "REQ-36331-5.10.8.2-031" "REQ-36331-5.10.8.2-032"
  "REQ-36331-5.10.8.2-033"]
def carrierInCoverage (type : Option TxSync) (gnssReliable : Bool) (cands : List Nat)
    (slssZero : Nat → Bool) : Option Nat :=
  if type == some .enb || gnssReliable then cands.head?
  else (cands.find? slssZero).orElse fun _ => cands.head?

theorem carrier_is_candidate (t : Option TxSync) (g : Bool) (c : List Nat) (z : Nat → Bool)
    (f : Nat) (h : carrierInCoverage t g c z = some f) : f ∈ c := by
  unfold carrierInCoverage at h
  split at h
  · exact List.mem_of_head? h
  · cases hf : c.find? z with
    | none => rw [hf] at h; exact List.mem_of_head? h
    | some x =>
      rw [hf] at h
      cases h
      exact List.mem_of_find?_eq_some hf

/-- Out of coverage: any candidate with GNSS priority and reliable GNSS, else the
one whose reference ranks best. -/
@[req "REQ-36331-5.10.8.2-035" "REQ-36331-5.10.8.2-036" "REQ-36331-5.10.8.2-037"]
def carrierOutOfCoverage (p : Priority) (gnssReliable : Bool) (cands : List Nat)
    (found : Nat → Option Reference) : Option Nat :=
  if p == .gnss && gnssReliable then cands.head?
  else selectCarrier p (cands.filterMap fun f => (found f).map (f, ·))

/-- The state of the reference on the selected carrier. -/
structure Health where
  usesGnss : Bool
  gnssReliable : Bool
  usesCell : Bool
  cellMeetsS : Bool
  usesUe : Bool
  ueAboveMinimum : Bool
  stillSelected : Bool

/-- In coverage the carrier is given up when its reference fails or the frequency
is no longer selected for communication. -/
@[req "REQ-36331-5.10.8.2-034"]
def loseCarrier (h : Health) : Bool :=
  (h.usesGnss && !h.gnssReliable) || (h.usesCell && !h.cellMeetsS) ||
    (h.usesUe && !h.ueAboveMinimum) || !h.stillSelected

/-- Out of coverage there is no cell to check. -/
@[req "REQ-36331-5.10.8.2-051"]
def loseCarrierOutOfCoverage (h : Health) : Bool :=
  (h.usesGnss && !h.gnssReliable) || (h.usesUe && !h.ueAboveMinimum) || !h.stillSelected

theorem healthy_carrier_kept (h : Health) (hg : h.gnssReliable = true) (hc : h.cellMeetsS = true)
    (hu : h.ueAboveMinimum = true) (hs : h.stillSelected = true) : loseCarrier h = false := by
  simp [loseCarrier, hg, hc, hu, hs]

end FiveGLean.TS36331.Procs.SidelinkSyncRef
