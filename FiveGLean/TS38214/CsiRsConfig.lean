/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clauses 5.2.2.3.1 and 5.2.2.4: NZP CSI-RS and CSI-IM resource configuration

* The parameters of an NZP CSI-RS resource (ports, density, CDM type, frequency occupation,
  periodicity, power offsets, scrambling identity) and the consistency rules of a resource set.
* The allowed combinations of number of ports, density and CDM type of Table 7.4.1.5.3-1 of
  TS 38.211, to which clause 5.2.2.3.1 refers for the allowable values, with the number of CDM
  groups and of resource elements per PRB derived from them (AMB-3834: the table is not in the
  converted text and is written from the published specification).
* The initial CRB and the bandwidth of a CSI-RS resource within the BWP (the equations are missing
  from the converted text, AMB-3835).
* The resource elements of a CSI-IM resource for `pattern0` and `pattern1` (AMB-3835).
-/

namespace FiveGLean.TS38214

/-! ### Density, CDM type, ports -/

/-- CSI-RS frequency density per port per PRB: 3 (single port only), 1, or 1/2 on even or odd
PRBs of the common resource block grid. -/
inductive CsiRsDensity where
  | three
  | one
  | halfEven
  | halfOdd
  deriving DecidableEq, Repr

/-- CDM type of the `resourceMapping`. -/
inductive CsiRsCdm where
  | noCdm
  | fdCdm2
  | cdm4Fd2Td2
  | cdm8Fd2Td4
  deriving DecidableEq, Repr

/-- Number of ports of a CDM group. -/
def CsiRsCdm.groupSize : CsiRsCdm → Nat
  | .noCdm => 1
  | .fdCdm2 => 2
  | .cdm4Fd2Td2 => 4
  | .cdm8Fd2Td4 => 8

/-- The allowed number of CSI-RS ports. -/
@[req "REQ-38214-5.2.2.3.1-008"]
def csiRsPortsAllowed (n : Nat) : Bool := [1, 2, 4, 8, 12, 16, 24, 32].contains n

/-- Allowed combinations of ports, density and CDM type (rows 1 to 18 of Table 7.4.1.5.3-1 of
TS 38.211). -/
@[req "REQ-38214-5.2.2.3.1-009" "REQ-38214-5.2.2.3.1-011"]
def csiRsComboAllowed (ports : Nat) (d : CsiRsDensity) (c : CsiRsCdm) : Bool :=
  let half := d == .halfEven || d == .halfOdd
  match ports with
  | 1 => (c == .noCdm) && (d == .three || d == .one || half)
  | 2 => (c == .fdCdm2) && (d == .one || half)
  | 4 => (c == .fdCdm2) && d == .one
  | 8 => (c == .fdCdm2 || c == .cdm4Fd2Td2) && d == .one
  | 12 => (c == .fdCdm2 || c == .cdm4Fd2Td2) && d == .one
  | 16 => (c == .fdCdm2 || c == .cdm4Fd2Td2) && (d == .one || half)
  | 24 => c != .noCdm && (d == .one || half)
  | 32 => c != .noCdm && (d == .one || half)
  | _ => false

/-- Every allowed combination has an allowed number of ports. -/
theorem csiRsComboAllowed_ports (n : Nat) (d : CsiRsDensity) (c : CsiRsCdm)
    (h : csiRsComboAllowed n d c = true) : csiRsPortsAllowed n = true := by
  unfold csiRsComboAllowed at h
  unfold csiRsPortsAllowed
  split at h <;> simp_all

/-- Number of CDM groups of a resource: the number of ports divided by the CDM group size
(1 for a single port). -/
def csiRsCdmGroups (ports : Nat) (c : CsiRsCdm) : Nat := ports / c.groupSize

/-- Number of resource elements of the resource in a PRB that carries it: 3 for density 3,
otherwise one per port. -/
def csiRsRePerPrb (ports : Nat) (d : CsiRsDensity) : Nat := if d == .three then 3 else ports

/-- In an allowed combination the CDM groups tile the ports exactly. -/
theorem csiRsCdmGroups_mul (n : Nat) (d : CsiRsDensity) (c : CsiRsCdm)
    (h : csiRsComboAllowed n d c = true) : csiRsCdmGroups n c * c.groupSize = n := by
  unfold csiRsComboAllowed at h
  unfold csiRsCdmGroups
  split at h <;> simp_all <;> cases c <;> simp_all [CsiRsCdm.groupSize]

/-- For density 1/2 the CSI-RS is present in the even or odd PRBs of the common resource block
grid (`crb` is the common resource block index); for density 1 and 3 in every PRB. -/
@[req "REQ-38214-5.2.2.3.1-010"]
def csiRsPrbPresent (d : CsiRsDensity) (crb : Nat) : Bool :=
  match d with
  | .three => true
  | .one => true
  | .halfEven => crb % 2 == 0
  | .halfOdd => crb % 2 == 1

/-- Even and odd density 1/2 allocations never share a PRB. -/
theorem csiRsPrbPresent_half_excl (crb : Nat) :
    (csiRsPrbPresent .halfEven crb && csiRsPrbPresent .halfOdd crb) = false := by
  simp [csiRsPrbPresent]

/-! ### Resource and resource set -/

/-- An NZP CSI-RS resource configuration. `powerControlOffset` in dB. -/
structure NzpCsiRsRes where
  ports : Nat
  density : CsiRsDensity
  cdm : CsiRsCdm
  startingRB : Nat
  nrofRBs : Nat
  periodicity : Nat := 0
  slotOffset : Nat := 0
  scramblingId : Nat := 0
  powerControlOffset : Int := 0
  deriving DecidableEq, Repr

/-- Each NZP CSI-RS resource set consists of `K ≥ 1` resources. -/
@[req "REQ-38214-5.2.2.3.1-002"]
def nzpSetSizeOk (k : Nat) : Bool := 1 ≤ k

/-- `powerControlOffset` takes values in `[-8, 15]` dB with 1 dB steps. -/
@[req "REQ-38214-5.2.2.3.1-012"]
def powerControlOffsetOk (db : Int) : Bool := -8 ≤ db && db ≤ 15

/-- `scramblingID` has a length of 10 bits. -/
@[req "REQ-38214-5.2.2.3.1-015"]
def csiRsScramblingIdOk (id : Nat) : Bool := id < 1024

/-- `nrofRBs` and `startingRB` are integer multiples of 4 RBs. -/
@[req "REQ-38214-5.2.2.3.1-033"]
def csiRsFreqOccupationOk (startingRB nrofRBs : Nat) : Bool :=
  startingRB % 4 == 0 && nrofRBs % 4 == 0

/-- All CSI-RS resources of a set are configured with the same periodicity (the slot offsets may
differ). -/
@[req "REQ-38214-5.2.2.3.1-006"]
def nzpSetPeriodicityOk (rs : List NzpCsiRsRes) : Bool :=
  match rs with
  | [] => true
  | r :: rest => rest.all fun x => x.periodicity == r.periodicity

/-- All the resources of a set have the same density and number of ports, except the resources used
for interference measurement (`forInterference`). In a set for channel measurement with
`2 ≤ K ≤ 4` resources linked to a Release 19 codebook (`r19Codebook`), resources of density 1/2
may use different odd or even PRBs. -/
@[req "REQ-38214-5.2.2.3.1-022"]
def nzpSetDensityPortsOk (forInterference r19Codebook : Bool) (rs : List NzpCsiRsRes) : Bool :=
  let half (d : CsiRsDensity) := d == .halfEven || d == .halfOdd
  forInterference ||
    match rs with
    | [] => true
    | r :: rest => rest.all fun x =>
        x.ports == r.ports && (x.density == r.density ||
          (r19Codebook && decide (2 ≤ rs.length ∧ rs.length ≤ 4) && half x.density &&
            half r.density))

/-- The UE expects the same starting RB, number of RBs and CDM type for all the resources of a
set. -/
@[req "REQ-38214-5.2.2.3.1-023"]
def nzpSetFreqCdmOk (rs : List NzpCsiRsRes) : Bool :=
  match rs with
  | [] => true
  | r :: rest => rest.all fun x =>
      x.startingRB == r.startingRB && x.nrofRBs == r.nrofRBs && x.cdm == r.cdm

/-- A set of identical resources is consistent. -/
theorem nzpSet_replicate_ok (r : NzpCsiRsRes) (n : Nat) :
    nzpSetPeriodicityOk (List.replicate n r) = true ∧ nzpSetFreqCdmOk (List.replicate n r) = true
      ∧ nzpSetDensityPortsOk false false (List.replicate n r) = true := by
  cases n <;> simp [nzpSetPeriodicityOk, nzpSetFreqCdmOk, nzpSetDensityPortsOk, List.replicate]

/-! ### Initial CRB and bandwidth -/

/-- Initial CRB of the CSI-RS: `N_start^BWP` if `startingRB` is below it, otherwise `startingRB`. -/
def csiRsInitialCrb (bwpStart startingRB : Nat) : Nat :=
  if startingRB < bwpStart then bwpStart else startingRB

/-- Bandwidth of the CSI-RS: `nrofRBs`, limited to the end of the BWP
(`N_size^BWP + N_start^BWP − N_initial`). -/
def csiRsBandwidth (bwpStart bwpSize startingRB nrofRBs : Nat) : Nat :=
  if nrofRBs > bwpSize + bwpStart - csiRsInitialCrb bwpStart startingRB then
    bwpSize + bwpStart - csiRsInitialCrb bwpStart startingRB
  else nrofRBs

/-- The initial CRB and the bandwidth the UE assumes for a CSI-RS resource. -/
@[req "REQ-38214-5.2.2.3.1-034"]
def csiRsOccupation (bwpStart bwpSize startingRB nrofRBs : Nat) : Nat × Nat :=
  (csiRsInitialCrb bwpStart startingRB, csiRsBandwidth bwpStart bwpSize startingRB nrofRBs)

/-- The UE expects a CSI-RS bandwidth of at least `min(24, N_size^BWP)` RBs. -/
@[req "REQ-38214-5.2.2.3.1-035"]
def csiRsBandwidthOk (bwpStart bwpSize startingRB nrofRBs : Nat) : Bool :=
  decide (min 24 bwpSize ≤ csiRsBandwidth bwpStart bwpSize startingRB nrofRBs)

/-- The CSI-RS never starts before the BWP. -/
theorem csiRsInitialCrb_ge (bwpStart startingRB : Nat) :
    bwpStart ≤ csiRsInitialCrb bwpStart startingRB := by
  unfold csiRsInitialCrb; split <;> omega

/-- The CSI-RS bandwidth is at most `nrofRBs`, and the CSI-RS ends inside the BWP when the
starting RB is inside it. -/
theorem csiRsBandwidth_le (bwpStart bwpSize startingRB nrofRBs : Nat) :
    csiRsBandwidth bwpStart bwpSize startingRB nrofRBs ≤ nrofRBs := by
  unfold csiRsBandwidth; split <;> omega

theorem csiRsBandwidth_end (bwpStart bwpSize startingRB nrofRBs : Nat)
    (h : startingRB < bwpStart + bwpSize) :
    csiRsInitialCrb bwpStart startingRB + csiRsBandwidth bwpStart bwpSize startingRB nrofRBs
      ≤ bwpStart + bwpSize := by
  unfold csiRsBandwidth csiRsInitialCrb
  split <;> split <;> omega

/-! ### CSI-IM (clause 5.2.2.4) -/

/-- `csi-IM-ResourceElementPattern`. -/
inductive CsiImPattern where
  | pattern0
  | pattern1
  deriving DecidableEq, Repr

/-- Each CSI-IM resource set consists of `K ≥ 1` resources. -/
@[req "REQ-38214-5.2.2.4-002"]
def csiImSetSizeOk (k : Nat) : Bool := 1 ≤ k

/-- Resource elements `(subcarrier, symbol)` of a CSI-IM resource in a configured PRB: `pattern0`
is a 2 by 2 block at subcarrier `k0` and symbol `l0`, `pattern1` four consecutive subcarriers in
symbol `l0`. -/
@[req "REQ-38214-5.2.2.4-010" "REQ-38214-5.2.2.4-011"]
def csiImRes (p : CsiImPattern) (k0 l0 : Nat) : List (Nat × Nat) :=
  match p with
  | .pattern0 => [(k0, l0), (k0 + 1, l0), (k0, l0 + 1), (k0 + 1, l0 + 1)]
  | .pattern1 => [(k0, l0), (k0 + 1, l0), (k0 + 2, l0), (k0 + 3, l0)]

/-- A CSI-IM resource occupies four resource elements per PRB. -/
theorem csiImRes_length (p : CsiImPattern) (k l : Nat) : (csiImRes p k l).length = 4 := by
  cases p <;> rfl

end FiveGLean.TS38214
