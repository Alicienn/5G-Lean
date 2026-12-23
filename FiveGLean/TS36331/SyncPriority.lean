/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.10.8.2: priority of sidelink synchronisation references

The priority group of each candidate reference (1 is the highest), for
sidelink communication and for V2X out of coverage with `syncPriority` set to
`enb` or `gnss`, and the groups used to pick a synchronisation carrier.

Not modelled: the S-RSRP measurements and their thresholds.
-/

namespace FiveGLean.TS36331.SyncPriority

/-- What the SLSSID of a SyncRef UE says. `zero` also records whether SLSS is
sent in the subframes of `syncOffsetIndicator3`. -/
inductive Slssid
  /-- In the set defined for in coverage, 0 to 167 (TS 36.211 clause 9.7),
  other than 0, which has its own constructor. -/
  | inCoverageSet
  | zero (onOffset3 : Bool)
  | n169
  | other
  deriving Repr, DecidableEq

/-- A candidate SyncRef UE: its SLSSID and the `inCoverage` bit of its
MasterInformationBlock-SL. -/
structure SyncUe where
  slssid : Slssid
  inCoverage : Bool
  deriving Repr, DecidableEq

/-- Sidelink communication and discovery. SLSSID 0 belongs to the set defined
for in coverage. -/
@[req "REQ-36331-5.10.8.2-012" "REQ-36331-5.10.8.2-013" "REQ-36331-5.10.8.2-014"]
def groupSl (u : SyncUe) : Nat :=
  if u.inCoverage then 1
  else match u.slssid with
    | .inCoverageSet | .zero _ => 2
    | _ => 3

/-- `syncPriority` of the frequency. -/
inductive Priority
  | enb
  | gnss
  deriving Repr, DecidableEq

/-- V2X, `syncPriority` `enb`. SLSSID 0 is also in the set defined for in
coverage; the rules that name SLSSID 0 are taken to prevail. -/
@[req "REQ-36331-5.10.8.2-015" "REQ-36331-5.10.8.2-016" "REQ-36331-5.10.8.2-018"
  "REQ-36331-5.10.8.2-019"]
def groupEnb (u : SyncUe) : Nat :=
  match u.slssid, u.inCoverage with
  | .inCoverageSet, true => 1
  | .inCoverageSet, false => 2
  | .zero offset3, c => if c || offset3 then 4 else 5
  | .n169, false => 5
  | _, _ => 6

/-- V2X, `syncPriority` `gnss`. -/
@[req "REQ-36331-5.10.8.2-023" "REQ-36331-5.10.8.2-024" "REQ-36331-5.10.8.2-025"
  "REQ-36331-5.10.8.2-026"]
def groupGnss (u : SyncUe) : Nat :=
  match u.slssid, u.inCoverage with
  | .inCoverageSet, true => 2
  | .inCoverageSet, false => 3
  | .zero offset3, c => if c || offset3 then 2 else 3
  | .n169, false => 3
  | _, _ => 4

/-- The group of a V2X candidate UE. -/
@[req "REQ-36331-5.10.8.2-020" "REQ-36331-5.10.8.2-021" "REQ-36331-5.10.8.2-027"
  "REQ-36331-5.10.8.2-028"]
def groupUe (p : Priority) (u : SyncUe) : Nat :=
  match p with
  | .enb => groupEnb u
  | .gnss => groupGnss u

/-- The group of a reliable GNSS. -/
@[req "REQ-36331-5.10.8.2-017" "REQ-36331-5.10.8.2-022"]
def groupOfGnss : Priority → Nat
  | .enb => 3
  | .gnss => 1

/-- With `gnss` priority no UE ranks above GNSS. -/
theorem gnss_first (u : SyncUe) : groupOfGnss .gnss < groupUe .gnss u := by
  rcases u with ⟨s, c⟩
  rcases s with _ | b | _ | _ <;> cases c <;> (try cases b) <;> decide

/-- A reference a synchronisation carrier can be chosen for. -/
inductive Reference
  | gnss
  | ue (u : SyncUe)
  deriving Repr, DecidableEq

/-- Group of a frequency when choosing the carrier, `syncPriority` `enb`. -/
@[req "REQ-36331-5.10.8.2-038" "REQ-36331-5.10.8.2-039" "REQ-36331-5.10.8.2-040"
  "REQ-36331-5.10.8.2-041"]
def carrierEnb : Reference → Nat
  | .gnss => groupOfGnss .enb
  | .ue u => groupEnb u

/-- With `gnss`, GNSS frequencies are chosen before this ranking, so the UE
groups move up by one. -/
@[req "REQ-36331-5.10.8.2-045" "REQ-36331-5.10.8.2-046" "REQ-36331-5.10.8.2-047"
  "REQ-36331-5.10.8.2-048"]
def carrierGnss (u : SyncUe) : Nat := groupGnss u - 1

/-- The remaining frequency groups. -/
@[req "REQ-36331-5.10.8.2-042" "REQ-36331-5.10.8.2-043" "REQ-36331-5.10.8.2-044"
  "REQ-36331-5.10.8.2-049"]
def carrier (p : Priority) (r : Reference) : Nat :=
  match p, r with
  | .enb, r => carrierEnb r
  | .gnss, .gnss => 0
  | .gnss, .ue u => carrierGnss u

/-- A UE that fits none of the listed descriptions is in the last group of the
`gnss` carrier ranking. -/
@[req "REQ-36331-5.10.8.2-050"]
theorem carrierGnss_other (b : Bool) :
    carrierGnss ⟨.other, b⟩ = 3 ∧ carrierGnss ⟨.n169, true⟩ = 3 := by
  cases b <;> decide

/-- Every UE stays in a group from 1 to 3 in the `gnss` carrier ranking. -/
theorem carrierGnss_range (u : SyncUe) : 1 ≤ carrierGnss u ∧ carrierGnss u ≤ 3 := by
  rcases u with ⟨s, c⟩
  rcases s with _ | b | _ | _ <;> cases c <;> (try cases b) <;> decide

/-- The carrier with the best group, the first one on a tie. -/
def selectCarrier (p : Priority) (found : List (Nat × Reference)) : Option Nat :=
  (found.foldl (fun best x =>
    match best with
    | none => some x
    | some b => if carrier p x.2 < carrier p b.2 then some x else some b) none).map (·.1)

end FiveGLean.TS36331.SyncPriority
