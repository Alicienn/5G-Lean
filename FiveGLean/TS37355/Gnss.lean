/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37355.NrCommon

/-!
# TS 37.355 clause 6.5.2: A-GNSS positioning

The models each constellation needs, the ignore rules of extended fields, integrity bounds,
time identifiers, SSR and RTK data, location measurements and capability fields.
-/

namespace FiveGLean.TS37355.Gnss

open FiveGLean.Spec

/-! ## Constellations and their models -/

inductive GnssId where
  | gps
  | sbas
  | qzss
  | galileo
  | glonass
  | bds
  | navic
  deriving DecidableEq, Repr

/-- The numbers of the clock, orbit, almanac and UTC models a target supports for a system when
it supports the matching assistance data. -/
structure Models where
  clock : Nat
  orbit : Nat
  almanac : Nat
  utc : Nat
  deriving DecidableEq, Repr

@[req "REQ-37355-6.5.2.10-006" "REQ-37355-6.5.2.10-013" "REQ-37355-6.5.2.10-020"
  "REQ-37355-6.5.2.10-027"]
def gpsModels : Models := ⟨2, 2, 2, 1⟩

@[req "REQ-37355-6.5.2.10-007" "REQ-37355-6.5.2.10-014" "REQ-37355-6.5.2.10-021"
  "REQ-37355-6.5.2.10-028"]
def sbasModels : Models := ⟨5, 5, 6, 4⟩

@[req "REQ-37355-6.5.2.10-008" "REQ-37355-6.5.2.10-015" "REQ-37355-6.5.2.10-022"
  "REQ-37355-6.5.2.10-029"]
def qzssModels : Models := ⟨2, 2, 2, 1⟩

@[req "REQ-37355-6.5.2.10-009" "REQ-37355-6.5.2.10-016" "REQ-37355-6.5.2.10-023"
  "REQ-37355-6.5.2.10-030"]
def galileoModels : Models := ⟨1, 1, 1, 1⟩

@[req "REQ-37355-6.5.2.10-010" "REQ-37355-6.5.2.10-017" "REQ-37355-6.5.2.10-024"
  "REQ-37355-6.5.2.10-031"]
def glonassModels : Models := ⟨4, 4, 5, 3⟩

@[req "REQ-37355-6.5.2.10-011" "REQ-37355-6.5.2.10-018" "REQ-37355-6.5.2.10-025"
  "REQ-37355-6.5.2.10-032"]
def bdsModels : Models := ⟨6, 6, 7, 5⟩

@[req "REQ-37355-6.5.2.10-012" "REQ-37355-6.5.2.10-019" "REQ-37355-6.5.2.10-026"
  "REQ-37355-6.5.2.10-033"]
def navicModels : Models := ⟨8, 8, 8, 2⟩

def GnssId.models : GnssId → Models
  | .gps => gpsModels
  | .sbas => sbasModels
  | .qzss => qzssModels
  | .galileo => galileoModels
  | .glonass => glonassModels
  | .bds => bdsModels
  | .navic => navicModels

/-- A navigation model always has clock and orbit models of the same number. -/
theorem clock_eq_orbit (g : GnssId) : g.models.clock = g.models.orbit := by
  cases g <;> rfl

/-- Capability fields that exist for one system only. -/
@[req "REQ-37355-6.5.2.10-001" "REQ-37355-6.5.2.10-002" "REQ-37355-6.5.2.10-003"]
def systemFieldAllowed (g : GnssId) (field : String) : Bool :=
  match field with
  | "DBDS-Sup" | "BDS-Sup" => g == .bds
  | "GLO-CPB-Sup" => g == .glonass
  | _ => true

@[req "REQ-37355-6.5.2.10-004" "REQ-37355-6.5.2.10-005"]
def navicFieldAllowed (g : GnssId) : Bool := g == .navic

/-- Data requests that exist for one system only. -/
@[req "REQ-37355-6.5.2.3-002" "REQ-37355-6.5.2.3-003" "REQ-37355-6.5.2.3-004"
  "REQ-37355-6.5.2.3-005"]
def requestFieldAllowed (g : GnssId) : GnssId → Bool
  | .bds => g == .bds
  | .navic => g == .navic
  | _ => true

/-- Which choices of a model belong to which system. -/
@[req "REQ-37355-6.5.2.2-055" "REQ-37355-6.5.2.2-056" "REQ-37355-6.5.2.2-057"]
def choiceSystem : Fin 3 → GnssId
  | 0 => .gps
  | 1 => .glonass
  | 2 => .bds

/-- Condition `GNSS-ID-BDS`: the BDS differential corrections and the BDS grid model may be
present only for the GNSS-ID `bds`. -/
@[req "REQ-37355-6.5.2.1-002"]
def bdsFieldsPermitted (g : GnssId) : Bool := g == .bds

/-! ## Assistance data request fields (6.5.2.3, 6.5.2.4) -/

/-- The periodic data requests after which `PerADReq` may be present. -/
inductive PeriodicRequest where
  | rtkObservations
  | gloRtkBias
  | rtkMacDifferences
  | rtkResiduals
  | rtkFkpGradients
  | ssrOrbit
  | ssrClock
  | ssrCodeBias
  | ssrUra
  | ssrPhaseBias
  | ssrStec
  | ssrGridded
  | integrityAlert
  | ssrOrbitSet2
  | ssrClockSet2
  | ssrUraSet2
  | ssrIodUpdate
  deriving DecidableEq, Repr

@[req "REQ-37355-6.5.2.3-006" "REQ-37355-6.5.2.3-007" "REQ-37355-6.5.2.3-008"
  "REQ-37355-6.5.2.3-009"]
def rtkRequests : List PeriodicRequest :=
  [.rtkObservations, .gloRtkBias, .rtkMacDifferences, .rtkResiduals]

@[req "REQ-37355-6.5.2.3-010" "REQ-37355-6.5.2.3-011" "REQ-37355-6.5.2.3-012"
  "REQ-37355-6.5.2.3-013"]
def correctionRequests : List PeriodicRequest :=
  [.rtkFkpGradients, .ssrOrbit, .ssrClock, .ssrCodeBias]

@[req "REQ-37355-6.5.2.3-014" "REQ-37355-6.5.2.3-015" "REQ-37355-6.5.2.3-016"
  "REQ-37355-6.5.2.3-017"]
def atmosphereRequests : List PeriodicRequest :=
  [.ssrUra, .ssrPhaseBias, .ssrStec, .ssrGridded]

@[req "REQ-37355-6.5.2.3-018" "REQ-37355-6.5.2.3-019" "REQ-37355-6.5.2.3-020"
  "REQ-37355-6.5.2.3-021"]
def secondSetRequests : List PeriodicRequest :=
  [.integrityAlert, .ssrOrbitSet2, .ssrClockSet2, .ssrUraSet2]

@[req "REQ-37355-6.5.2.3-022"]
def iodRequests : List PeriodicRequest := [.ssrIodUpdate]

/-- `PerADReq` is allowed only when one of the listed requests is present. -/
@[req "REQ-37355-6.5.2.3-001"]
def perAdRequestAllowed (present : List PeriodicRequest) : Bool :=
  present.any (rtkRequests ++ correctionRequests ++ atmosphereRequests ++ secondSetRequests ++
    iodRequests).contains

theorem perAdRequestAllowed_nonempty (p : List PeriodicRequest) :
    perAdRequestAllowed p = !p.isEmpty := by
  cases p with
  | nil => rfl
  | cons a l => cases a <;> simp [perAdRequestAllowed, rtkRequests, correctionRequests,
      atmosphereRequests, secondSetRequests, iodRequests]

/-- A bit map request sets at most three bits to one. -/
@[req "REQ-37355-6.5.2.4-001" "REQ-37355-6.5.2.4-004" "REQ-37355-6.5.2.4-005"]
def atMostThreeBits (bits : List Bool) : Bool := decide (bits.count true ≤ 3)

/-- The first three set bits of a wish list. -/
def limitBits : Nat → List Bool → List Bool
  | _, [] => []
  | n, true :: l => if n = 0 then false :: limitBits 0 l else true :: limitBits (n - 1) l
  | n, false :: l => false :: limitBits n l

theorem limitBits_count : ∀ (l : List Bool) (n : Nat), (limitBits n l).count true ≤ n
  | [], _ => by simp [limitBits]
  | true :: l, n => by
    unfold limitBits
    split
    · have := limitBits_count l 0
      simp_all
    · have := limitBits_count l (n - 1)
      simp only [List.count_cons_self]
      omega
  | false :: l, n => by
    have := limitBits_count l n
    simpa [limitBits] using this

@[req "REQ-37355-6.5.2.4-001"]
theorem limitBits_ok (l : List Bool) : atMostThreeBits (limitBits 3 l) = true := by
  simpa [atMostThreeBits] using limitBits_count l 3

/-- Values from 96 to 255 are not used by the sender. -/
@[req "REQ-37355-6.5.2.4-002"]
def senderToe (value : Fin 256) : Bool := decide (value.val < 96)

/-- The data bit assistance refers to the interval starting at the requested time of day. -/
@[req "REQ-37355-6.5.2.4-003"]
def inDataBitInterval (todReq interval t : Nat) : Bool := decide (todReq < t ∧ t < todReq + interval)

/-! ## Error reasons, time and time identifiers -/

/-- Uncertainties are encoded as `K` and saturate at 127. -/
@[req "REQ-37355-6.5.2.2-005" "REQ-37355-6.5.2.6-003"]
def encodeK (k : Nat) : Fin 128 := ⟨min k 127, by omega⟩

theorem encodeK_saturates (k : Nat) (h : 127 ≤ k) : (encodeK k).val = 127 := by
  simp [encodeK]
  omega

/-- The server estimates the relation between GNSS and network time within three seconds. -/
@[req "REQ-37355-6.5.2.2-001" "REQ-37355-6.5.2.2-002"]
def serverTimeAccurate (errorMs : Int) : Bool := decide (errorMs.natAbs ≤ 3000)

/-- A target adds the time elapsed since reception to the GNSS system time. -/
@[req "REQ-37355-6.5.2.2-003"]
def compensatedTime (systemTimeMs receivedAt usedAt : Nat) : Nat :=
  systemTimeMs + (usedAt - receivedAt)

/-- The time uncertainty field is present without reference times for cells, and depends on the
time identifier for GLONASS and GPS. -/
@[req "REQ-37355-6.5.2.2-004" "REQ-37355-6.5.2.2-007" "REQ-37355-6.5.2.2-008"]
def timeFieldPresence (forCells : Bool) (timeId : GnssId) : Bool × Bool × Bool :=
  (!forCells, timeId == .glonass, timeId == .gps)

/-- A flag given for several cells has the same value in all of them. -/
@[req "REQ-37355-6.5.2.2-006"]
def consistentFlag (flags : List Bool) : Prop := ∀ a ∈ flags, ∀ b ∈ flags, a = b

/-- With the extended EARFCN field the legacy field takes its maximum value. -/
@[req "REQ-37355-6.5.2.2-009"]
def earfcnFields (maxEarfcn earfcn : Nat) : Nat × Option Nat :=
  if maxEarfcn < earfcn then (maxEarfcn, some earfcn) else (earfcn, none)

/-- The GNSS time identifier of the system time is that of the generic assistance data element. -/
@[req "REQ-37355-6.5.2.2-027" "REQ-37355-6.5.2.2-058" "REQ-37355-6.5.2.2-070"
  "REQ-37355-6.5.2.2-074"]
def rtkTimeIdMatches (timeId elementId : GnssId) : Bool := timeId == elementId

@[req "REQ-37355-6.5.2.2-080" "REQ-37355-6.5.2.2-082" "REQ-37355-6.5.2.2-085"
  "REQ-37355-6.5.2.2-090"]
def ssrTimeIdMatches (timeId elementId : GnssId) : Bool := rtkTimeIdMatches timeId elementId

@[req "REQ-37355-6.5.2.2-094" "REQ-37355-6.5.2.2-097" "REQ-37355-6.5.2.2-101"
  "REQ-37355-6.5.2.2-105"]
def atmosphereTimeIdMatches (timeId elementId : GnssId) : Bool := rtkTimeIdMatches timeId elementId

/-- A server gives the time models of the system whose time it sends. -/
@[req "REQ-37355-6.5.2.2-029" "REQ-37355-6.5.2.2-030"]
def timeModelsFor (timeId : GnssId) (tA1 tA2 : Option Int) (week : Nat) :
    GnssId × Option Nat :=
  (timeId, if tA1.isSome || tA2.isSome then some week else none)

/-! ## Signal and satellite data -/

/-- The parameters a data identifier says to use: BeiDou's or NavIC's. -/
@[req "REQ-37355-6.5.2.2-010" "REQ-37355-6.5.2.2-011"]
def klobucharSystem (dataId : Fin 4) : Option GnssId :=
  match dataId with
  | 1 => some .bds
  | 2 => some .navic
  | _ => none

/-- For NavIC parameters, a supported extended coefficient replaces the legacy one; otherwise the
extension is ignored. -/
@[req "REQ-37355-6.5.2.2-012" "REQ-37355-6.5.2.2-013"]
def coefficient2 (navic supported : Bool) (legacy : Int) (ext : Option Int) : Int :=
  if navic && supported then ext.getD legacy else legacy

@[req "REQ-37355-6.5.2.2-014" "REQ-37355-6.5.2.2-015"]
def coefficient3 (navic supported : Bool) (legacy : Int) (ext : Option Int) : Int :=
  coefficient2 navic supported legacy ext

@[req "REQ-37355-6.5.2.2-016" "REQ-37355-6.5.2.2-017"]
def betaCoefficient2 (navic supported : Bool) (legacy : Int) (ext : Option Int) : Int :=
  coefficient2 navic supported legacy ext

@[req "REQ-37355-6.5.2.2-018" "REQ-37355-6.5.2.2-019"]
def betaCoefficient3 (navic supported : Bool) (legacy : Int) (ext : Option Int) : Int :=
  coefficient2 navic supported legacy ext

theorem coefficient2_unused (s : Bool) (l : Int) (e : Option Int) :
    coefficient2 false s l e = l := rfl

/-- A missing ionosphere disturbance flag means the condition is unknown. -/
@[req "REQ-37355-6.5.2.2-020" "REQ-37355-6.5.2.2-021"]
def ionosphereCondition (flag : Option Bool) : Option Bool := flag

/-- The information on the reference stations: whether it may be physical or virtual, and the set
of stations at one integer ambiguity level. -/
@[req "REQ-37355-6.5.2.2-022" "REQ-37355-6.5.2.2-075" "REQ-37355-6.5.2.2-079"]
structure ReferenceStation where
  physical : Bool
  physicalReference : Option Nat := none
  deriving Repr

/-- Either all reference stations are aligned, or the listed ones are, or none is. -/
@[req "REQ-37355-6.5.2.2-023"]
def alignedStations (allAligned : Bool) (list : Option (List Nat)) (stations : List Nat) :
    List Nat :=
  if allAligned then stations else list.getD []

/-- A clock status "not locked" may mean unreliable data. -/
@[req "REQ-37355-6.5.2.2-024"]
def dataReliable (externalClock : Nat) : Bool := externalClock != 2

/-- Divergence free smoothing runs over the whole time a satellite is visible. -/
@[req "REQ-37355-6.5.2.2-025"]
def smoothingWindow (visibleSince now : Nat) : Nat := now - visibleSince

/-- A network identifier is unique in the region served. -/
@[req "REQ-37355-6.5.2.2-026"]
def uniqueNetworkIds (ids : List Nat) : Prop := ids.Nodup

/-- The user differential range error is scaled by the factor of the satellite status. -/
@[req "REQ-37355-6.5.2.2-031"]
def finalUdre (udre scale : Nat) : Nat := udre * scale

/-- A server sends corrections without the navigation model when the target's stored model is
still suitable for them and corrections are supported. -/
@[req "REQ-37355-6.5.2.2-032"]
def dgnssOnly (requestedBoth modelSuitable dgnssSupported : Bool) : Bool × Bool :=
  if requestedBoth && modelSuitable && dgnssSupported then (false, true)
  else (requestedBoth, requestedBoth && dgnssSupported)

/-- Corrections carry the identifier of the navigation model they apply to, and a target uses them
only with that model. -/
@[req "REQ-37355-6.5.2.2-033" "REQ-37355-6.5.2.2-034" "REQ-37355-6.5.2.2-035"]
def applyCorrection (modelIod correctionIod : Nat) (correction : Int) : Option Int :=
  if modelIod = correctionIod then some correction else none

theorem applyCorrection_mismatch (m c : Nat) (x : Int) (h : m ≠ c) :
    applyCorrection m c x = none := by
  simp [applyCorrection, h]

/-- A signal the satellite does not support is marked unusable. -/
@[req "REQ-37355-6.5.2.2-036"]
def healthBit (supported healthy : Bool) : Bool := !supported || !healthy

/-- Clock model 1 is sent once or twice, according to the capability of the target. -/
@[req "REQ-37355-6.5.2.2-037"]
def clockModel1Count (targetNeedsBoth : Bool) : Nat := if targetNeedsBoth then 2 else 1

theorem clockModel1Count_range (b : Bool) :
    1 ≤ clockModel1Count b ∧ clockModel1Count b ≤ 2 := by
  cases b <;> decide

/-- A server includes the inter signal corrections of the signals a GPS target supports. -/
@[req "REQ-37355-6.5.2.2-038" "REQ-37355-6.5.2.2-039" "REQ-37355-6.5.2.2-040"
  "REQ-37355-6.5.2.2-041"]
def includeL1L2Corrections (gps l1c l1ca l2c : Bool) : Bool × Bool × Bool :=
  (gps && l1c, gps && l1ca, gps && l2c)

@[req "REQ-37355-6.5.2.2-042" "REQ-37355-6.5.2.2-043"]
def includeL5Corrections (gps l5 : Bool) : Bool := gps && l5

/-- The dual frequency GLONASS parameter is for dual frequency receivers, and the confidence of
the information is included. -/
@[req "REQ-37355-6.5.2.2-044" "REQ-37355-6.5.2.2-045"]
def includeGloDeltaTau (dualFrequency : Bool) (confidence : Nat) : Option Nat × Nat :=
  (if dualFrequency then some 0 else none, confidence)

/-- A target that supports the extended Doppler uncertainty uses it and ignores the legacy one;
a server sends it only to such targets. -/
@[req "REQ-37355-6.5.2.2-046" "REQ-37355-6.5.2.2-049" "REQ-37355-6.5.2.2-050"]
def dopplerUncertainty (supportsExt : Bool) (legacy : Nat) (ext : Option Nat) : Nat :=
  if supportsExt then ext.getD legacy else legacy

/-- The code phase value 1022 can carry one more bit; without it the phase lies in the interval
just below one millisecond, in units of 2 to the power of -10 ms. -/
@[req "REQ-37355-6.5.2.2-047" "REQ-37355-6.5.2.2-048"]
def codePhaseRange (codePhase : Nat) (flag : Option Bool) : Option (Nat × Nat) :=
  if codePhase = 1022 ∧ flag = none then some (1022, 1023) else none

/-- A long term model covers every satellite of the constellation, and the time of applicability
is given per satellite when it is not the same for all of them. -/
@[req "REQ-37355-6.5.2.2-051" "REQ-37355-6.5.2.2-052"]
def almanacToa (toaPerSatellite : List (Nat × Nat)) : Option Nat × List (Nat × Nat) :=
  match toaPerSatellite with
  | [] => (none, [])
  | (s, t) :: l =>
    if l.all (·.2 == t) then (some t, ((s, t) :: l).map fun x => (x.1, x.2))
    else (none, (s, t) :: l)

theorem almanacToa_common (s t : Nat) (l : List (Nat × Nat)) (h : ∀ x ∈ l, x.2 = t) :
    (almanacToa ((s, t) :: l)).1 = some t := by
  have : l.all (·.2 == t) = true := by simpa [List.all_eq_true] using h
  simp [almanacToa, this]

/-- With the extended week number the legacy one is ignored. -/
@[req "REQ-37355-6.5.2.2-053"]
def utcWeek (legacy : Nat) (ext : Option Nat) : Nat := ext.getD legacy

/-- Auxiliary information is given for the same satellites as the other satellite data of the
message. -/
@[req "REQ-37355-6.5.2.2-054"]
def auxiliaryFor (satellites : List Nat) (auxiliary : List (Nat × Nat)) : List (Nat × Nat) :=
  auxiliary.filter (satellites.contains ·.1)

/-! ## Phase ranges and RTK corrections -/

/-- The lock time indicator restarts from zero after a cycle slip. -/
@[req "REQ-37355-6.5.2.2-059"]
def lockTime (slipped : Bool) (previous : Nat) : Nat := if slipped then 0 else previous + 1

/-- Unresolved polarity is marked with a one bit, and a target without half cycle handling skips
such observables. -/
@[req "REQ-37355-6.5.2.2-060" "REQ-37355-6.5.2.2-061"]
def usableObservables (handlesHalfCycle : Bool) (obs : List (Nat × Bool)) : List Nat :=
  (obs.filter fun o => handlesHalfCycle || !o.2).map (·.1)

/-- How the measurement epoch of phaseranges is aligned, according to `cpbIndicator`. -/
inductive Alignment where
  | aligned
  | unaligned
  deriving DecidableEq, Repr

@[req "REQ-37355-6.5.2.2-062" "REQ-37355-6.5.2.2-063" "REQ-37355-6.5.2.2-064"
  "REQ-37355-6.5.2.2-065"]
def l1Alignment (cpbIndicator : Bool) : Alignment := if cpbIndicator then .unaligned else .aligned

@[req "REQ-37355-6.5.2.2-066" "REQ-37355-6.5.2.2-067" "REQ-37355-6.5.2.2-068"
  "REQ-37355-6.5.2.2-069"]
def l2Alignment (cpbIndicator : Bool) : Alignment := l1Alignment cpbIndicator

/-- The counter of unrecoverable cycle slips: it grows at a slip, at most once per minute. -/
structure SlipCounter where
  count : Nat := 0
  lastIncrease : Option Nat := none
  deriving Repr

@[req "REQ-37355-6.5.2.2-071" "REQ-37355-6.5.2.2-072"]
def SlipCounter.slip (c : SlipCounter) (nowSeconds : Nat) : SlipCounter :=
  match c.lastIncrease with
  | some t => if nowSeconds < t + 60 then c else ⟨c.count + 1, some nowSeconds⟩
  | none => ⟨c.count + 1, some nowSeconds⟩

theorem SlipCounter.slip_within_minute (c : SlipCounter) (t now : Nat)
    (h : c.lastIncrease = some t) (hn : now < t + 60) : (c.slip now).count = c.count := by
  simp [SlipCounter.slip, h, hn]

/-- Satellites whose cycle slips come more often than once per minute are not reported. -/
@[req "REQ-37355-6.5.2.2-073"]
def provideSatellite (slipsPerMinute : Nat) : Bool := decide (slipsPerMinute ≤ 1)

/-- The number of reference stations is never zero; a target ignores a message saying zero. -/
@[req "REQ-37355-6.5.2.2-076" "REQ-37355-6.5.2.2-077"]
def acceptStations (n : Nat) : Option Nat := if n = 0 then none else some n

/-- A target may use the gradients and the corrections of the state space representation. -/
@[req "REQ-37355-6.5.2.2-078"]
def distanceError (gradient distance : Int) : Int := gradient * distance

@[req "REQ-37355-6.5.2.2-081"]
def correctedPosition (broadcast correction : Int × Int × Int) : Int × Int × Int :=
  (broadcast.1 + correction.1, broadcast.2.1 + correction.2.1, broadcast.2.2 + correction.2.2)

@[req "REQ-37355-6.5.2.2-084"]
def correctedClock (broadcastClock : Int) (orbitIod clockIod : Nat) (correction : Int) :
    Option Int :=
  (applyCorrection orbitIod clockIod correction).map (broadcastClock + ·)

/-- Code and phase biases are added to the measurements of the matching signal. -/
@[req "REQ-37355-6.5.2.2-089" "REQ-37355-6.5.2.2-096"]
def addBias (measurement bias : Int) : Int := measurement + bias

/-- A change of the update interval keeps the data consistent: it takes effect with a new issue of
data. -/
structure SsrStream where
  interval : Nat
  issue : Nat
  deriving Repr, DecidableEq

@[req "REQ-37355-6.5.2.2-028" "REQ-37355-6.5.2.2-083" "REQ-37355-6.5.2.2-086"
  "REQ-37355-6.5.2.2-091"]
def SsrStream.setInterval (s : SsrStream) (interval : Nat) : SsrStream :=
  if interval = s.interval then s else ⟨interval, s.issue + 1⟩

@[req "REQ-37355-6.5.2.2-095" "REQ-37355-6.5.2.2-098" "REQ-37355-6.5.2.2-102"
  "REQ-37355-6.5.2.2-106"]
theorem SsrStream.changed_interval_new_issue (s : SsrStream) (i : Nat) :
    (s.setInterval i).interval = i ∧ (s.interval ≠ i → (s.setInterval i).issue ≠ s.issue) := by
  unfold SsrStream.setInterval
  split
  · simp_all
  · simp_all [eq_comm]

/-! ## Integrity bounds -/

/-- The bounds of clock and code bias errors, from the service parameters. -/
@[req "REQ-37355-6.5.2.2-087" "REQ-37355-6.5.2.2-088" "REQ-37355-6.5.2.2-092"
  "REQ-37355-6.5.2.2-093"]
def clockAndCodeBounds (f : Nat → Nat) (lo hi a : Nat) (entries : List (Int × Int)) :
    List (Option Int) :=
  entries.map fun e => NrCommon.integrityBound f lo hi a e.1 e.2

/-- The bounds of phase bias and ionosphere errors and their rates. -/
@[req "REQ-37355-6.5.2.2-099" "REQ-37355-6.5.2.2-100" "REQ-37355-6.5.2.2-103"
  "REQ-37355-6.5.2.2-104"]
def phaseAndIonosphereBounds (f : Nat → Nat) (lo hi a : Nat) (entries : List (Int × Int)) :
    List (Option Int) :=
  clockAndCodeBounds f lo hi a entries

/-- The bounds of the hydrostatic and wet troposphere delays and their rates. -/
@[req "REQ-37355-6.5.2.2-109" "REQ-37355-6.5.2.2-110" "REQ-37355-6.5.2.2-111"
  "REQ-37355-6.5.2.2-112"]
def troposphereBounds (f : Nat → Nat) (lo hi a : Nat) (entries : List (Int × Int)) :
    List (Option Int) :=
  clockAndCodeBounds f lo hi a entries

/-- The nominal tropospheric vertical delays in millimetres are added to the transmitted
corrections. -/
@[req "REQ-37355-6.5.2.2-107" "REQ-37355-6.5.2.2-108"]
def troposphereDelays (hydrostaticMm wetMm : Int) : Int × Int := (2300 + hydrostaticMm, 252 + wetMm)

/-! ## Location information (6.5.2.6, 6.5.2.8) -/

/-- What a target has measured and what the server asked. -/
structure MeasurementContext where
  networkTimeRequested : Bool := false
  networkTimeSupported : Bool := false
  adrIncluded : Bool := false
  velocityRequested : Bool := false
  adrRequested : Bool := false
  adrSupported : Bool := false
  adrEnhanced : Bool := false
  adrOutOfRange : Bool := false
  deriving Repr

@[req "REQ-37355-6.5.2.6-001" "REQ-37355-6.5.2.6-014"]
def includeNetworkTime (c : MeasurementContext) : Bool :=
  c.networkTimeRequested && c.networkTimeSupported

/-- With a network time association the measurements are valid at the cellular frame boundary it
defines. -/
@[req "REQ-37355-6.5.2.6-002"]
def validityInstant (frameBoundary : Option Nat) (measuredAt : Nat) : Nat :=
  frameBoundary.getD measuredAt

/-- With a network time relationship the uncertainty of the time of day is given. -/
@[req "REQ-37355-6.5.2.6-004" "REQ-37355-6.5.2.6-005"]
def todUncertainty (relationshipProvided : Bool) (k : Nat) : Option (Fin 128) :=
  if relationshipProvided then some (encodeK k) else none

/-- Without ambiguity of the code phase its ambiguity field is zero. -/
@[req "REQ-37355-6.5.2.6-006"]
def codePhaseAmbiguity (ambiguityMs : Option Nat) : Nat := ambiguityMs.getD 0

/-- The carrier to noise ratio in dB-Hz, from 0 to 63. -/
@[req "REQ-37355-6.5.2.6-007"]
def cNo (value : Int) : Fin 64 := ⟨min 63 value.toNat, by omega⟩

/-- Carrier phase quality and, for unresolved polarity, its bit accompany the accumulated range. -/
@[req "REQ-37355-6.5.2.6-008" "REQ-37355-6.5.2.6-009" "REQ-37355-6.5.2.6-010"]
def carrierQuality (c : MeasurementContext) (polarityResolved : Bool) : Option Bool :=
  if c.adrIncluded then some (!polarityResolved) else none

@[req "REQ-37355-6.5.2.6-011" "REQ-37355-6.5.2.6-012" "REQ-37355-6.5.2.6-013"]
def includedFields (c : MeasurementContext) : Bool × Bool × Bool :=
  (c.velocityRequested, c.adrRequested && c.adrSupported, c.adrEnhanced && c.adrOutOfRange)

/-- A target neither asks for assistance data nor measures systems not indicated, and at least one
system is indicated. -/
@[req "REQ-37355-6.5.2.8-001" "REQ-37355-6.5.2.8-002"]
def allowedSystems (indicated wanted : List GnssId) : Option (List GnssId) :=
  if indicated.isEmpty then none else some (wanted.filter indicated.contains)

theorem allowedSystems_subset (i w r : List GnssId) (h : allowedSystems i w = some r) :
    ∀ g ∈ r, g ∈ i := by
  unfold allowedSystems at h
  split at h
  · cases h
  · cases h
    intro g hg
    simpa using (List.mem_filter.1 hg).2

/-- The server may allow more assistance data requests, and ask for high accuracy methods and
metrics. -/
@[req "REQ-37355-6.5.2.8-003" "REQ-37355-6.5.2.8-004" "REQ-37355-6.5.2.8-005"]
structure Instructions where
  assistanceAvailability : Bool
  haRequested : Bool := false
  haMetricsRequested : Bool := false
  deriving Repr

/-! ## Capability fields (6.5.2.9) -/

/-- Capability fields are given when requested and supported, or whenever unsolicited and
supported. -/
def includeIf (requested unsolicited supported : Bool) : Bool := (requested || unsolicited) && supported

@[req "REQ-37355-6.5.2.9-001" "REQ-37355-6.5.2.9-002"]
def includeSupportList (req unsolicited aGnss : Bool) : Bool := includeIf req unsolicited aGnss

@[req "REQ-37355-6.5.2.9-003" "REQ-37355-6.5.2.9-004"]
def includeAssistanceList (req unsolicited anyData : Bool) : Bool := includeIf req unsolicited anyData

@[req "REQ-37355-6.5.2.9-005" "REQ-37355-6.5.2.9-006" "REQ-37355-6.5.2.9-007"
  "REQ-37355-6.5.2.9-008"]
def includeLocationTypes (req unsolicited ueBased : Bool) : Bool := includeIf req unsolicited ueBased

/-- Without the field, periodic reporting is supported for every positioning mode. -/
@[req "REQ-37355-6.5.2.9-009"]
def periodicReportingSupported (notSupported : Option (List Nat)) (mode : Nat) : Bool :=
  !(notSupported.getD []).contains mode

/-- The ADR enhancement field exists only with ADR support. -/
@[req "REQ-37355-6.5.2.9-010"]
def adrEnhancementField (adrSupport : Bool) (value : Bool) : Option Bool :=
  if adrSupport then some value else none

/-! ## Errors and common elements (6.5.2.12, 6.5.2.13) -/

inductive PeriodicCause where
  | periodicNotSupported
  | currentlyNotAvailable
  | partlyNotSupportedAndNotAvailable
  | undeliveredNotAvailable
  deriving DecidableEq, Repr

/-- The unconfirmed causes belong to the control transaction, the undelivered one to the data
transaction. -/
@[req "REQ-37355-6.5.2.12-001" "REQ-37355-6.5.2.12-002"]
def causeAllowed (controlTransaction : Bool) : PeriodicCause → Bool
  | .undeliveredNotAvailable => !controlTransaction
  | _ => controlTransaction

/-- When not all measurements are possible, the fields saying which ones are not are included. -/
@[req "REQ-37355-6.5.2.12-003" "REQ-37355-6.5.2.12-004"]
def measurementError (missing : List String) : Option (List String) :=
  if missing.isEmpty then none else some missing

/-- The value 32 of the delivery amount means unlimited. -/
@[req "REQ-37355-6.5.2.13-001"]
def gnssDeliveries (n : Nat) : Common.StopCondition := NrCommon.deliveries n

/-- With the extended signal identifier the legacy one is 7 and is ignored by the receiver. -/
@[req "REQ-37355-6.5.2.13-002"]
def signalId (legacy : Nat) (ext : Option Nat) : Nat := ext.getD legacy

/-- Entries of a table without an assignment are set to zero. -/
@[req "REQ-37355-6.5.2.13-003"]
def fillTable (size : Nat) (assigned : List (Nat × Nat)) : List Nat :=
  (List.range size).map fun i => (assigned.lookup i).getD 0

theorem fillTable_length (size : Nat) (a : List (Nat × Nat)) : (fillTable size a).length = size := by
  simp [fillTable]

end FiveGLean.TS37355.Gnss
