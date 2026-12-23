/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PdcchMonitoring
import FiveGLean.TS38213.Pdcch
import FiveGLean.TS38213.PdcchLimits

/-!
# TS 38.213 clause 10.1: search space set types and monitoring rules

Which DCI formats (by RNTI) each CSS and USS type carries, and the rules around the CSS sets
and the CORESET with index 0.
-/

namespace FiveGLean.TS38213.SearchSpaceSets

/-- Types of PDCCH search space sets. -/
inductive SsType
  | type0 | type0A | type0B | type1 | type1A | type2 | type2A | type3 | uss
  deriving Repr, DecidableEq

/-- The RNTIs that scramble the CRC of the DCI formats monitored in search space sets. -/
inductive Rnti
  | si | ra | msgB | tc | p | pei | c | mcsC | cs | spCsi | sl | slCs | slSpsV | ncr
  | int | sfi | tpcPusch | tpcPucch | tpcSrs | ci | cellDtrx | adaptSsb | ps
  | mcch | gBroadcast | multicastMcch | gMulticast | gCs
  deriving Repr, DecidableEq

def allSsTypes : List SsType :=
  [.type0, .type0A, .type0B, .type1, .type1A, .type2, .type2A, .type3, .uss]

/-- Type0-PDCCH CSS set of the primary cell: SI-RNTI, and with `searchSpaceID = 0` the MCCH and
MTCH DCI formats of broadcast. -/
@[req "REQ-38213-10.1-004" "REQ-38213-10.1-005" "REQ-38213-10.1-006" "REQ-38213-10.1-007"]
def type0Allows (r : Rnti) : Bool :=
  r == .si || r == .mcch || r == .gBroadcast || r == .multicastMcch || r == .gMulticast

/-- Type0A: other system information. -/
@[req "REQ-38213-10.1-008"]
def type0AAllows (r : Rnti) : Bool := r == .si

/-- Type0B: MCCH and MTCH of broadcast, and of multicast in RRC_INACTIVE. -/
@[req "REQ-38213-10.1-009" "REQ-38213-10.1-010" "REQ-38213-10.1-011"]
def type0BAllows (r : Rnti) : Bool :=
  r == .mcch || r == .gBroadcast || r == .multicastMcch || r == .gMulticast

/-- Type1 (random access) and Type1A (SDT). -/
@[req "REQ-38213-10.1-012"]
def type1Allows (r : Rnti) : Bool := r == .ra || r == .msgB || r == .tc

@[req "REQ-38213-10.1-013"]
def type1AAllows (r : Rnti) : Bool := r == .c || r == .cs

/-- Type2 (paging) and Type2A (paging early indication). -/
@[req "REQ-38213-10.1-014"]
def type2Allows (r : Rnti) : Bool := r == .p

@[req "REQ-38213-10.1-015"]
def type2AAllows (r : Rnti) : Bool := r == .pei

/-- Type3: the common DCI formats; C-RNTI, MCS-C-RNTI, CS-RNTI and PS-RNTI on the primary cell
only; the multicast RNTIs; broadcast on a secondary cell. -/
@[req "REQ-38213-10.1-016" "REQ-38213-10.1-017" "REQ-38213-10.1-018" "REQ-38213-10.1-019"]
def type3Allows (pcell : Bool) (r : Rnti) : Bool :=
  r == .int || r == .sfi || r == .tpcPusch || r == .tpcPucch || r == .tpcSrs || r == .ci ||
  r == .cellDtrx || r == .adaptSsb || r == .gMulticast || r == .gCs ||
  (pcell && (r == .c || r == .mcsC || r == .cs || r == .ps)) ||
  (!pcell && (r == .mcch || r == .gBroadcast))

/-- UE-specific search space sets. -/
@[req "REQ-38213-10.1-020" "REQ-38213-10.1-021"]
def ussAllows (r : Rnti) : Bool :=
  r == .c || r == .mcsC || r == .spCsi || r == .cs || r == .sl || r == .slCs ||
  r == .slSpsV || r == .ncr

/-- What a search space set of type `t` carries on a serving cell. -/
@[req "REQ-38213-10.1-001" "REQ-38213-10.1-002" "REQ-38213-10.1-003"]
def allows (t : SsType) (pcell : Bool) (r : Rnti) : Bool :=
  match t with
  | .type0 => pcell && type0Allows r
  | .type0A => pcell && type0AAllows r
  | .type0B => pcell && type0BAllows r
  | .type1 => pcell && type1Allows r
  | .type1A => pcell && type1AAllows r
  | .type2 => pcell && type2Allows r
  | .type2A => pcell && type2AAllows r
  | .type3 => type3Allows pcell r
  | .uss => ussAllows r

/-- Only Type3 CSS sets and USS sets exist on secondary cells. -/
theorem scell_only_type3_uss (t : SsType) (r : Rnti) (h : allows t false r = true) :
    t = .type3 ∨ t = .uss := by
  cases t <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd h (by simp [allows])

/-- The unicast, multicast and broadcast DCI formats. -/
inductive DciClass
  | unicast | multicast | broadcast | multicastInactive | other
  deriving Repr, DecidableEq

/-- Classification by RNTI; `inactive` is reception in RRC_INACTIVE. -/
@[req "REQ-38213-10.1-022"]
def dciClass (inactive : Bool) : Rnti → DciClass
  | .c => .unicast
  | .cs => .unicast
  | .mcsC => .unicast
  | .gCs => .multicast
  | .gMulticast => if inactive then .multicastInactive else .multicast
  | .mcch => .broadcast
  | .gBroadcast => .broadcast
  | .multicastMcch => .multicastInactive
  | _ => .other

/-- Table 10.1-1 gives the aggregation levels of the Type0, Type0A, Type2 and Type2A CSS sets
(for Type2A the maximum numbers of candidates). -/
@[req "REQ-38213-10.1-024" "REQ-38213-10.1-028" "REQ-38213-10.1-032" "REQ-38213-10.1-034"]
def usesTable1011 (t : SsType) : Bool :=
  t == .type0 || t == .type0A || t == .type2 || t == .type2A

/-- Table 10.1-1: aggregation levels and maximum candidates of the CSS sets of
`searchSpaceSIB1`. -/
@[req "REQ-38213-10.1-054"]
theorem table1011_rows : type0Candidates = [(4, 4), (8, 2), (16, 1)] := rfl

/-- With `searchSpaceID = 0` for the Type2A CSS set the occasions of clause 13 apply, with the
candidates of Table 10.1-1. -/
@[req "REQ-38213-10.1-035"]
def peiOccasionsFromClause13 (searchSpaceId pattern : Nat) : Bool :=
  searchSpaceId == 0 && (pattern == 2 || pattern == 3)

/-- The Type0 CSS set is CORESET 0 with search space set 0 on the initial BWP, on a BWP with the
same SCS and CP containing all RBs of CORESET 0, or containing the MBS frequency resource. -/
@[req "REQ-38213-10.1-025"]
def type0IsSet0 (initialBwp sameNumerology containsCoreset0 containsMbs : Bool) : Bool :=
  initialBwp || (sameNumerology && containsCoreset0) || containsMbs

/-- Broadcast DCI formats are monitored on an active BWP with the same numerology as the initial
one that contains the MBS frequency resource. -/
@[req "REQ-38213-10.1-026"]
def monitorsBroadcast (sameNumerology containsMbs searchSpaceProvided : Bool) : Bool :=
  sameNumerology && containsMbs && searchSpaceProvided

/-! ### Which SS/PBCH block the occasions follow -/

/-- Events that fix the SS/PBCH block that a zero `searchSpaceID` follows. -/
inductive Source
  | tciActivation
  | randomAccess (pdcchOrderCfra : Bool)
  | cgPuschInactive
  deriving Repr, DecidableEq

/-- Whether the event counts: a PDCCH-order contention-free random access does not. -/
@[req "REQ-38213-10.1-037" "REQ-38213-10.1-038" "REQ-38213-10.1-039"]
def Source.counts : Source → Bool
  | .tciActivation => true
  | .randomAccess cfra => !cfra
  | .cgPuschInactive => true

/-- The SS/PBCH block of the most recent event that counts. Events are oldest first, each with
its SS/PBCH block index. -/
def followedSsb (events : List (Source × Nat)) : Option Nat :=
  (events.filter (·.1.counts)).getLast?.map (·.2)

theorem followedSsb_ignores_cfra (e : List (Source × Nat)) (s : Nat) :
    followedSsb (e ++ [(.randomAccess true, s)]) = followedSsb e := by
  simp [followedSsb, List.filter_append, Source.counts]

/-! ### Quasi co-location, scrambling and SCS -/

/-- A CORESET configured by `pdcch-ConfigSIB1` with no TCI state is quasi co-located with the
SS/PBCH block; the DM-RS scrambling initialisation is the cell ID. -/
@[req "REQ-38213-10.1-041"]
def coreset0Qcl (tci : Option Nat) (ssb : Nat) : Nat := tci.getD ssb

@[req "REQ-38213-10.1-042"]
def coreset0ScramblingId (cellId : Nat) : Nat := cellId

/-- SCS of the CORESET: from the MIB, or that of the SS/PBCH block with shared spectrum and in
FR2-2. -/
@[req "REQ-38213-10.1-043" "REQ-38213-10.1-044"]
def css0Scs (sharedOrFr22 : Bool) (mibScs ssbScs : Nat) : Nat :=
  if sharedOrFr22 then ssbScs else mibScs

/-- A UE does not monitor a Type0/0A/0B/2/3 CSS or USS PDCCH without the same TypeD QCL as the
Type1 CSS when they overlap. -/
@[req "REQ-38213-10.1-045"]
def yieldsToType1 (singleOrSameBand sameTypeD overlapsType1 : Bool) : Bool :=
  singleOrSameBand && !sameTypeD && overlapsType1

/-- DCI formats 0_0 and 1_0 with C-RNTI, MCS-C-RNTI or CS-RNTI are monitored in the CSS sets
in slots where the UE monitors them with SI-, RA-, MsgB- or P-RNTI. -/
@[req "REQ-38213-10.1-046" "REQ-38213-10.1-047" "REQ-38213-10.1-048" "REQ-38213-10.1-049"]
def monitorsFallbackUnicast (hasCssSet hasUnicastRnti slotHasCommon : Bool) : Bool :=
  hasCssSet && hasUnicastRnti && slotHasCommon

/-! ### CORESET configuration -/

/-- At most 3 CORESETs, or 5 with two `coresetPoolIndex` values. -/
@[req "REQ-38213-10.1-059" "REQ-38213-10.1-060" "REQ-38213-10.1-061"]
def maxCoresets (twoPools : Bool) : Nat := if twoPools then 5 else 3

/-- The parameters of `ControlResourceSet`. The DM-RS scrambling and the precoder granularity
are optional. -/
structure CoresetConfig where
  index : Nat
  dmrsScrambling : Option Nat
  contiguousPrecoder : Bool
  duration : Nat
  frequencyDomain : List Bool
  interleaved : Bool
  tciState : Option Nat
  tciFieldPresent : Bool
  deriving Repr, DecidableEq

/-- With `allContiguousRBs` precoding the RBs of the CORESET form at most four non-contiguous
subsets. -/
@[req "REQ-38213-10.1-073" "REQ-38213-10.1-074"]
def precoderOk (contiguousPrecoder : Bool) (subsets : Nat) : Bool :=
  !contiguousPrecoder || subsets ≤ 4

/-- With two TCI states on a Type3 CSS CORESET the UE may assume both. -/
@[req "REQ-38213-10.1-078"]
def type3QclStates (tci : List Nat) : List Nat := tci.take 2

/-- The CORESET RBs are within the union of the RB sets of the BWP. -/
@[req "REQ-38213-10.1-082"]
def coresetInUnion (coreset : List Nat) (rbSets : List (List Nat)) : Bool :=
  coreset.all fun rb => rbSets.any fun s => s.contains rb

end FiveGLean.TS38213.SearchSpaceSets
