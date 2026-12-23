/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 6.3.2: physical layer configuration fields

Bandwidth parts, common downlink and uplink configuration, PDCCH, PUCCH,
PUSCH, SRS, SPS and NTN fields.
-/

namespace FiveGLean.TS38331.FieldPhy

open FiveGLean.Spec

/-! ## Bandwidth parts and carriers -/

/-- A resource indicator value in a grid of 275 resource blocks
(TS 38.214), giving start and length. -/
@[req "REQ-38331-6.3.2-011" "REQ-38331-6.3.2-419" "REQ-38331-6.3.2-420" "REQ-38331-6.3.2-421"]
def decodeRiv (riv : Nat) : Nat × Nat :=
  let q := riv / 275
  let r := riv % 275
  if q + r < 275 then (r, q + 1) else (274 - r, 275 - q + 1)

/-- The encoder the decoding inverts, for allocations that fit the grid. -/
def encodeRiv (start length : Nat) : Nat :=
  if length - 1 ≤ 137 then 275 * (length - 1) + start
  else 275 * (275 - length + 1) + (275 - 1 - start)

theorem decode_encode_short (s l : Nat) (hl : 1 ≤ l) (hs : l - 1 ≤ 137) (h : s + l ≤ 275) :
    decodeRiv (encodeRiv s l) = (s, l) := by
  have e : encodeRiv s l = 275 * (l - 1) + s := by simp [encodeRiv, hs]
  have hq : (275 * (l - 1) + s) / 275 = l - 1 := by omega
  have hr : (275 * (l - 1) + s) % 275 = s := by omega
  unfold decodeRiv
  rw [e]
  dsimp only
  rw [hq, hr]
  have : l - 1 + s < 275 := by omega
  rw [ite_eq_left this]
  have : l - 1 + 1 = l := by omega
  rw [this]

@[req "REQ-38331-6.3.2-010"]
def addBwp (configured : List Nat) (id : Nat) : List Nat :=
  if configured.contains id then configured else id :: configured

@[req "REQ-38331-6.3.2-418"]
def carrierFor12Or20 (twelve : Bool) : Nat := if twelve then 15 else 20

/-! ## Downlink dedicated and common -/

@[req "REQ-38331-6.3.2-012" "REQ-38331-6.3.2-013"]
def gapActivation (preconfigured networkControlled : Bool) : Option Bool :=
  if preconfigured then some networkControlled else none

/-- SPS configurations are released at any time; at most eight failure
detection resources for cell and beam link failure. -/
@[req "REQ-38331-6.3.2-014" "REQ-38331-6.3.2-015"]
def releaseSps (configured released : List Nat) : List Nat :=
  configured.filter fun i => !released.contains i

@[req "REQ-38331-6.3.2-016"]
def failureDetectionValid (resources : Nat) : Bool := decide (resources ≤ 8)

@[req "REQ-38331-6.3.2-495"]
def addSps (configured : List Nat) (id : Nat) : List Nat := addBwp configured id

@[req "REQ-38331-6.3.2-496" "REQ-38331-6.3.2-497" "REQ-38331-6.3.2-498"]
def spsSettings (table : Nat) (lowSe : Bool) (lowSeTable harq : Nat) (extended : Option Nat) :
    Nat × Nat :=
  (if lowSe then lowSeTable else table, extended.getD harq)

/-- The prioritisation flag chooses which of the two RA prioritisations
applies. -/
@[req "REQ-38331-6.3.2-018" "REQ-38331-6.3.2-019" "REQ-38331-6.3.2-020"]
def prioritisation {α : Type} (override : Option Bool) (slicing accessIdentity : α) : α :=
  if override == some true then slicing else accessIdentity

@[req "REQ-38331-6.3.2-017" "REQ-38331-6.3.2-021" "REQ-38331-6.3.2-022" "REQ-38331-6.3.2-023"]
def msg3Repetition (mcs repetitions : Option (List Nat)) : List Nat × List Nat :=
  (mcs.getD [0, 1, 2, 3, 4, 5, 6, 7], repetitions.getD [1, 2, 3, 4])

/-- The number of paging occasions mapping to one PEI is a multiple of Ns when
larger. -/
@[req "REQ-38331-6.3.2-127"]
def peiValid (perPei ns : Nat) : Bool := decide (perPei ≤ ns) || perPei % ns == 0

/-- The EPRE ratios of LP-WUS and LP-SS, in dB. -/
@[req "REQ-38331-6.3.2-128" "REQ-38331-6.3.2-129" "REQ-38331-6.3.2-130" "REQ-38331-6.3.2-131"]
def epreValid (wusLarger ssLarger : Bool) (wus ss : Int) : Bool :=
  if wusLarger == ssLarger then decide (wus - ss ≤ 3 ∧ ss - wus ≤ 3)
  else if !wusLarger then decide (-6 ≤ ss - wus ∧ ss - wus ≤ 0) else true

@[req "REQ-38331-6.3.2-132"]
def overlaidSequencePresent (fr1 : Bool) (overlaid m : Nat) (present : Bool) : Bool :=
  !(fr1 && overlaid == 16 / m) || present

/-! ## Frequency information -/

/-- Without the SSB frequency, the SSB related parameters are absent. -/
@[req "REQ-38331-6.3.2-143"]
def ssbParametersValid (ssbFrequency ssbParameters : Bool) : Bool := ssbFrequency || !ssbParameters

@[req "REQ-38331-6.3.2-144"]
def referenceCellValid (isSCell activated : Bool) : Bool := !isSCell || activated

/-- The extended band list has one entry per entry of the original, in the
same order. -/
@[req "REQ-38331-6.3.2-145" "REQ-38331-6.3.2-150"]
def bandListsValid (base extended : List Nat) : Bool := base.length == extended.length

/-- The NS values of the uplink carriers. -/
@[req "REQ-38331-6.3.2-146"]
def nsValid (applicable : Bool) (ns : List Nat) : Bool :=
  !applicable || ns.all fun n => n == 55 || n == 57 || n == 1

/-- The first listed band that the UE supports. -/
@[req "REQ-38331-6.3.2-149" "REQ-38331-6.3.2-151"]
def bandFor (listed supported : List Nat) : Option Nat := listed.find? supported.contains

@[req "REQ-38331-6.3.2-147" "REQ-38331-6.3.2-148" "REQ-38331-6.3.2-152"]
def maximumPower (fr2 : Bool) (pMax : Option Int) (rfLimit : Int) (others : List Int) : Int :=
  others.foldl min (if fr2 then rfLimit else (pMax.map (min rfLimit)).getD rfLimit)

/-- In FR2 `p-Max` has no effect. -/
theorem fr2_ignores_pmax (p q : Option Int) (l : Int) (o : List Int) :
    maximumPower true p l o = maximumPower true q l o := rfl

/-! ## NTN -/

inductive NtnField where
  | ephemerisInfo
  | epochTime
  | ulSyncValidity
  | taCommon
  | taCommonDrift
  | taCommonDriftVariant
  | other
  deriving Repr, DecidableEq

/-- Changes to these fields are neither notified nor change the value tag. -/
@[req "REQ-38331-6.3.2-227" "REQ-38331-6.3.2-228" "REQ-38331-6.3.2-229" "REQ-38331-6.3.2-231"]
def countsForSiChange (f : NtnField) : Bool := f == .other

@[req "REQ-38331-6.3.2-232" "REQ-38331-6.3.2-233"]
theorem ta_changes_not_notified :
    countsForSiChange .taCommonDrift = false ∧ countsForSiChange .taCommonDriftVariant = false :=
  ⟨rfl, rfl⟩

@[req "REQ-38331-6.3.2-230" "REQ-38331-6.3.2-234"]
def taReportInSdt (configured cgSdt : Bool) : Bool := configured && cgSdt

/-! ## PDCCH and search spaces -/

@[req "REQ-38331-6.3.2-247" "REQ-38331-6.3.2-248" "REQ-38331-6.3.2-249"]
def additionalCoreset (configured : Bool) (coreset : Nat) : Option Nat :=
  if configured then some coreset else none

/-- An (e)RedCap UE uses the search spaces of the initial BWP when it holds the
CD-SSB and CORESET#0. -/
@[req "REQ-38331-6.3.2-250" "REQ-38331-6.3.2-251" "REQ-38331-6.3.2-252" "REQ-38331-6.3.2-253"]
def initialBwpSearch (containsCdSsbAndCoreset0 : Bool) (space : Nat) : Option Nat :=
  if containsCdSsbAndCoreset0 then some space else none

@[req "REQ-38331-6.3.2-423"]
def coresetId (base : Nat) (r16 : Option Nat) : Nat := r16.getD base

/-- With extended cyclic prefix the last two bits of the symbol bitmap are
ignored. -/
@[req "REQ-38331-6.3.2-424" "REQ-38331-6.3.2-425"]
def symbolBitmap (extendedCp : Bool) (bits : List Bool) : List Bool :=
  if extendedCp then bits.take (bits.length - 2) else bits

/-- Search space 0 is that of the MIB and is not used in `SearchSpace`. -/
@[req "REQ-38331-6.3.2-426"]
def searchSpaceIdValid (id : Nat) : Bool := id != 0

/-- The two search spaces of intra-slot repetition have the same monitoring
pattern. -/
structure SearchSpaceSet where
  periodicity : Nat
  offset : Nat
  duration : Nat
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-427" "REQ-38331-6.3.2-428"]
def repetitionValid (a b : SearchSpaceSet) : Bool :=
  a.periodicity == b.periodicity && a.offset == b.offset && a.duration == b.duration

theorem repetition_same_set (a b : SearchSpaceSet) (h : repetitionValid a b = true) : a = b := by
  obtain ⟨p, o, d⟩ := a
  obtain ⟨q, r, e⟩ := b
  simp only [repetitionValid, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp [h1, h2, h3]

/-! ## PUCCH -/

@[req "REQ-38331-6.3.2-290" "REQ-38331-6.3.2-294"]
def dlDataToUlAck (base : List Nat) (extended : Option (List Nat)) : List Nat := extended.getD base

/-- The two spatial settings of a repeated resource alternate cyclically or in
two halves. -/
@[req "REQ-38331-6.3.2-291" "REQ-38331-6.3.2-305"]
def spatialIndex (cyclical : Bool) (repetition : Nat) : Nat :=
  if cyclical then repetition % 2 else repetition / 2 % 2

theorem spatial_two (c : Bool) (r : Nat) : spatialIndex c r < 2 := by
  unfold spatialIndex
  split <;> omega

/-- The two spatial relation lists form one. -/
@[req "REQ-38331-6.3.2-292" "REQ-38331-6.3.2-293"]
def spatialRelations (list listSizeExt : List (Nat × Nat)) : List (Nat × Nat) :=
  list ++ listSizeExt

@[req "REQ-38331-6.3.2-295"]
def interlaceValid (interlace0 interlace1 : Nat) : Bool :=
  [1, 9, 5].any fun x => interlace1 == (interlace0 + x) % 10

/-- A PUCCH resource set holds 1 to 32 resources, each up to a payload. -/
@[req "REQ-38331-6.3.2-296" "REQ-38331-6.3.2-297"]
def resourceSetValid (resources payload maxPayload : Nat) : Bool :=
  decide (1 ≤ resources ∧ resources ≤ 32 ∧ payload ≤ maxPayload)

/-! ## PUSCH -/

structure DmRs where
  others : Nat
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-303" "REQ-38331-6.3.2-304"]
def mappingTypesConsistent (a b : DmRs) : Bool := a == b

@[req "REQ-38331-6.3.2-306" "REQ-38331-6.3.2-307"]
def puschMcsTable (transformPrecoding : Bool) (table : Nat) (precoded : Option Nat) : Nat :=
  if transformPrecoding then precoded.getD 64 else table

/-- Bits of the DCI format 0_2 fields: absent priority indicator and semi
static beta offsets take none. -/
@[req "REQ-38331-6.3.2-308" "REQ-38331-6.3.2-309" "REQ-38331-6.3.2-310"]
def betaOffsetBits (priorityPresent dynamic : Bool) (configured : Nat) : Nat × Nat :=
  (if priorityPresent then 1 else 0, if dynamic then configured else 0)

/-! ## SRS -/

@[req "REQ-38331-6.3.2-501" "REQ-38331-6.3.2-502" "REQ-38331-6.3.2-505"]
def srsField {α : Type} (base : α) (extended : Option α) : α := extended.getD base

inductive SrsMapping where
  | base
  | r16
  /-- Release 17, using only symbol counts multiple of 4. -/
  | r17
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-503" "REQ-38331-6.3.2-504"]
def srsResourceMapping (r16 r17 : Bool) : SrsMapping :=
  if r17 && !r16 then .r17 else if r16 then .r16 else .base

@[req "REQ-38331-6.3.2-506" "REQ-38331-6.3.2-507" "REQ-38331-6.3.2-508" "REQ-38331-6.3.2-509"]
def triggersSrs (codepoint : Nat) (additional : List Nat) (configured : Nat) : Bool :=
  codepoint == configured || additional.contains codepoint

/-! ## Examples -/

#guard decodeRiv (encodeRiv 10 100) = (10, 100)
#guard decodeRiv (encodeRiv 5 260) = (5, 260)
#guard searchSpaceIdValid 1
#guard epreValid false false 0 3

end FiveGLean.TS38331.FieldPhy
