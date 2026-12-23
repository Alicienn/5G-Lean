/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38104.Bandwidth
import FiveGLean.TS38104.Emissions
import FiveGLean.TS38104.OtaRx

/-!
# TS 38.104 clause 12: requirements for SBFD-capable BS

Subband non-overlapping full duplex (SBFD) BS: configurations and their declaration, and the
requirements over SBFD symbols. Most of them reuse the requirement of clauses 6 to 11, often with the
BS channel bandwidth replaced by the SBFD UL subband bandwidth. Levels in tenths of dBm.
-/

namespace FiveGLean.TS38104

open FiveGLean.Spec

/-! ## General (clause 12.1) -/

/-- A declared SBFD configuration: a channel bandwidth, a subband pattern (clause 5.3.2), the UL
subband bandwidth and the DL subband sizes. -/
structure SbfdEntry where
  /-- BS channel bandwidth in MHz. -/
  bwMHz : Nat
  /-- Arrangement of the subbands. -/
  pattern : SbfdPattern
  /-- UL subband bandwidth in MHz. -/
  ulMHz : Nat
  /-- Resource blocks of the (first) DL subband. -/
  dlRB1 : Nat
  /-- Resource blocks of the second DL subband, zero for DU and UD. -/
  dlRB2 : Nat
  deriving DecidableEq, Repr

/-- The carriers of an SBFD-capable BS as (carrier, band) pairs, and the SBFD carriers. -/
structure SbfdCarriers where
  /-- Supported carriers with their band. -/
  carriers : List (Nat × Nat)
  /-- The carriers that have SBFD. -/
  sbfd : List Nat

/-- Single-carrier or multi-carrier operation within one band, with SBFD on exactly one carrier. -/
@[req "REQ-38104-12.1.2-001" "REQ-38104-12.1.2-002"]
def SbfdCarriers.WellFormed (c : SbfdCarriers) : Prop :=
  c.carriers ≠ [] ∧ (∀ a ∈ c.carriers, ∀ b ∈ c.carriers, a.2 = b.2) ∧ c.sbfd.length = 1 ∧
    ∀ i ∈ c.sbfd, i ∈ c.carriers.map (·.1)

/-- With one carrier, it is the SBFD carrier. -/
theorem sbfd_single_carrier (c : SbfdCarriers) (h : c.WellFormed) (i band : Nat)
    (hc : c.carriers = [(i, band)]) : c.sbfd = [i] := by
  obtain ⟨-, -, hlen, hmem⟩ := h
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
  have := hmem x (by rw [hx]; exact List.mem_singleton_self x)
  rw [hc] at this
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at this
  rw [hx, this]

/-- The BS operates only in declared configurations. -/
@[req "REQ-38104-12.1.2-003"]
def SbfdOnlyDeclared (declared operating : List SbfdEntry) : Prop := ∀ c ∈ operating, c ∈ declared

/-- Classification of table 12.1.3.1-1: FR1 Wide Area, and FR1 Medium Range from 36 dBm, are
configuration-limited. -/
def SbfdConfigurationLimited (fr2 : Bool) (cls : BsClass) (ratedDdBm : Int) : Prop :=
  fr2 = false ∧ (cls = .wideArea ∨ (cls = .mediumRange ∧ 360 ≤ ratedDdBm))

/-- A configuration-limited BS declares at most three configurations per channel bandwidth, which
cover both the DUD and the DU/UD patterns that it supports. Configurations of different patterns are
different entries, also with the same UL subband size. -/
@[req "REQ-38104-12.1.3.2-001" "REQ-38104-12.1.3.2-002" "REQ-38104-12.1.3.2-003"]
def SbfdLimitedCount (declared : List SbfdEntry) (supportsDud supportsDuUd : Bool) : Prop :=
  ∀ c ∈ declared,
    (declared.filter fun d => d.bwMHz = c.bwMHz).length ≤ 3 ∧
      (supportsDud = true → ∃ d ∈ declared, d.bwMHz = c.bwMHz ∧ d.pattern = .dud) ∧
      (supportsDuUd = true → ∃ d ∈ declared, d.bwMHz = c.bwMHz ∧ d.pattern ≠ .dud)

/-- The example of the clause: UD with 20 MHz uplink and DU with 20 MHz uplink, both in a 100 MHz
channel, are two configurations. -/
@[req "REQ-38104-12.1.3.2-004"]
theorem ud_du_count_twice :
    [(⟨100, .ud, 20, 217, 0⟩ : SbfdEntry), ⟨100, .du, 20, 217, 0⟩].Nodup := by
  decide

/-- For each channel bandwidth and UL subband size only one DL subband size is declared for DU/UD,
and only one for DUD. -/
@[req "REQ-38104-12.1.3.2-005" "REQ-38104-12.1.3.2-006"]
def SbfdOneDlSize (declared : List SbfdEntry) : Prop :=
  ∀ a ∈ declared, ∀ b ∈ declared, a.bwMHz = b.bwMHz → a.ulMHz = b.ulMHz →
    (a.pattern = .dud ↔ b.pattern = .dud) → a.dlRB1 = b.dlRB1 ∧ a.dlRB2 = b.dlRB2

/-- A configuration-limited BS does not operate in a declared configuration that was not tested. -/
@[req "REQ-38104-12.1.3.2-007"]
def SbfdLimitedOperation (declared tested operating : List SbfdEntry) : Prop :=
  ∀ c ∈ operating, c ∈ declared → c ∈ tested

/-- The declaration rules apply only to a configuration-limited BS: a configuration-flexible one may
declare any number of UL and DL subband sizes. -/
def SbfdDeclarationOk (limited : Bool) (declared : List SbfdEntry)
    (supportsDud supportsDuUd : Bool) : Prop :=
  limited = true → SbfdLimitedCount declared supportsDud supportsDuUd ∧ SbfdOneDlSize declared

/-- There is no restriction on the UL or DL subband sizes of a configuration-flexible BS. -/
@[req "REQ-38104-12.1.3.3-001" "REQ-38104-12.1.3.3-002"]
theorem sbfdFlexible_unrestricted (declared : List SbfdEntry) (dud duud : Bool) :
    SbfdDeclarationOk false declared dud duud := by
  intro h
  cases h

/-- The declared configurations with the channel bandwidth of `c` and the same kind of pattern. -/
def sbfdFamily (declared : List SbfdEntry) (c : SbfdEntry) : List SbfdEntry :=
  declared.filter fun d => d.bwMHz = c.bwMHz ∧ (d.pattern = .dud ↔ c.pattern = .dud)

/-- `t` has the worst-case DL transmission bandwidth of `cands`: the largest one, or for DUD the
largest first or the largest second DL subband. -/
def SbfdWorstDl (cands : List SbfdEntry) (t : SbfdEntry) : Prop :=
  t ∈ cands ∧ ((∀ c ∈ cands, c.dlRB1 ≤ t.dlRB1) ∨
    (t.pattern = .dud ∧ ∀ c ∈ cands, c.dlRB2 ≤ t.dlRB2))

/-- The tested configurations of a configuration-flexible BS: for each declared bandwidth and kind
of pattern the narrowest and the widest UL subband, each with its worst-case DL configuration. -/
@[req "REQ-38104-12.1.3.3-003"]
def SbfdFlexibleTested (declared tested : List SbfdEntry) : Prop :=
  ∀ c ∈ declared,
    (∃ t ∈ tested, (∀ d ∈ sbfdFamily declared c, t.ulMHz ≤ d.ulMHz) ∧
      SbfdWorstDl ((sbfdFamily declared c).filter fun d => d.ulMHz = t.ulMHz) t) ∧
    ∃ t ∈ tested, (∀ d ∈ sbfdFamily declared c, d.ulMHz ≤ t.ulMHz) ∧
      SbfdWorstDl ((sbfdFamily declared c).filter fun d => d.ulMHz = t.ulMHz) t

/-! ## Conducted transmitter (clause 12.2) -/

/-- The rated carrier output power of SBFD symbols is declared apart from that of the other
symbols; the accuracy of clause 6.2.3 is relative to it. -/
@[req "REQ-38104-12.2.2.1-001"]
def SbfdOutputPowerOk (sbfdSymbol : Bool) (rated ratedSbfd measured : Int) : Prop :=
  WithinTol measured (if sbfdSymbol then ratedSbfd else rated) (conductedPowerTolDdB .normal)

/-- The output power dynamics are met with the transmitted signal quality maintained. -/
@[req "REQ-38104-12.2.3.1-001" "REQ-38104-12.5.4.1-001"]
def SbfdDynamicsOk (dynamics quality : Prop) : Prop := dynamics ∧ quality

/-- A requirement applied at each TAB connector that transmits in the operating band. -/
def AtEachConnector (connectors : List TabConnector) (band : Nat) (ok : TabConnector → Prop) :
    Prop :=
  ∀ c ∈ connectors, band ∈ c.bands → ok c

/-- The RE power control and total power dynamic range of SBFD apply at each TAB connector. -/
@[req "REQ-38104-12.2.3.2.1-001" "REQ-38104-12.2.3.3.1-001" "REQ-38104-12.5.4.2.1-001"]
def SbfdDynamicsAtConnectors (connectors : List TabConnector) (band : Nat)
    (ok : TabConnector → Prop) : Prop :=
  AtEachConnector connectors band ok

/-- The OFDM symbol of the total power dynamic range carries PDSCH and no RS nor SSB. -/
@[req "REQ-38104-12.2.3.3.1-002"]
def SbfdDynamicRangeSymbol (pdsch rs ssb : Bool) : Prop :=
  pdsch = true ∧ rs = false ∧ ssb = false

/-- The total power dynamic range is at least `10 log10` of the DL resource blocks of SBFD, one
subband for DU and UD (`dlRB2 = 0`) and two for DUD: in linear power, the symbol at maximum power is
that many times a single resource block. -/
@[req "REQ-38104-12.2.3.3.2-001" "REQ-38104-12.5.4.3.2-001"]
def SbfdTotalDynamicRangeOk (dlRB1 dlRB2 maxPower singleRbPower : Nat) : Prop :=
  (dlRB1 + dlRB2) * singleRbPower ≤ maxPower

/-- The OFF power requirement is that of clauses 6.4 and 9.5 for the other symbols and does not
apply in SBFD symbols. -/
@[req "REQ-38104-12.2.4.1.1-001" "REQ-38104-12.2.4.1.2-001" "REQ-38104-12.5.5.1.1-001"
  "REQ-38104-12.5.5.1.2-001"]
def SbfdOffPowerOk (sbfdSymbol : Bool) (offPowerOk : Prop) : Prop :=
  sbfdSymbol = false → offPowerOk

/-- Frequency error, EVM and time alignment error as in clause 6.5. -/
@[req "REQ-38104-12.2.5.1-001" "REQ-38104-12.2.5.2-001"]
def SbfdSignalQualityOk (cls : BsClass) (carrierHz errorHz observationUs : Nat)
    (m : DlModulation) (freqKHz evmPermille : Nat) (tae : TaeCase) (timings : List Int) : Prop :=
  FrequencyErrorOk cls carrierHz errorHz observationUs ∧ EvmOk m freqKHz evmPermille ∧
    TaeOk tae timings

/-- Occupied bandwidth, ACLR, operating band unwanted emissions and spurious emissions as in
clause 6.6; the multi-band and non-contiguous parts do not apply. -/
@[req "REQ-38104-12.2.6.1-001" "REQ-38104-12.2.6.2-001"]
def SbfdEmissionsOk (occupiedKHz bwMHz : Nat) (ratioLimit ratio absLimit adjacentPsd : Int)
    (x limit : Nat) (obueGroups spurGroups : List (List Nat)) : Prop :=
  ObwWithinChannel occupiedKHz bwMHz ∧ AclrOk ratioLimit ratio absLimit adjacentPsd ∧
    ObueOk1H x limit obueGroups ∧ SpuriousOk1H none x limit spurGroups

/-- Transmitter intermodulation as in clause 6.7; no receiver requirement is tested with it. -/
@[req "REQ-38104-12.2.7.1-001" "REQ-38104-12.2.7.2-001"]
def SbfdTxImdOk {Position : Type} (positions : List Position)
    (aclrOk obueOk spurOk : Position → Prop) : Prop :=
  TxImdOk positions aclrOk obueOk spurOk

/-! ## Transient period between SBFD and non-SBFD symbols (clauses 12.2.8 and 12.5.10) -/

/-- The changes between SBFD and non-SBFD symbols. -/
inductive SbfdTransition where
  /-- SBFD symbol to DL symbol. -/
  | sbfdToDl
  /-- SBFD symbol to UL symbol. -/
  | sbfdToUl
  /-- DL symbol to SBFD symbol. -/
  | dlToSbfd
  /-- UL symbol to SBFD symbol. -/
  | ulToSbfd
  deriving DecidableEq, Repr

/-- The part of the channel whose transmitter state changes (tables 12.2.8.1-1 and 12.5.10.1-1):
`true` for the UL subband and guard bands, `false` for the DL subbands. -/
def transitionInUlRegion : SbfdTransition → Bool
  | .sbfdToDl | .dlToSbfd => true
  | .sbfdToUl | .ulToSbfd => false

/-- Whether that part switches from OFF to ON. -/
def transitionOffToOn : SbfdTransition → Bool
  | .sbfdToDl | .ulToSbfd => true
  | .sbfdToUl | .dlToSbfd => false

/-- The reverse transition. -/
def SbfdTransition.reverse : SbfdTransition → SbfdTransition
  | .sbfdToDl => .dlToSbfd
  | .dlToSbfd => .sbfdToDl
  | .sbfdToUl => .ulToSbfd
  | .ulToSbfd => .sbfdToUl

/-- The reverse transition concerns the same part of the channel with the opposite behaviour. -/
theorem transition_reverse (t : SbfdTransition) :
    transitionInUlRegion t.reverse = transitionInUlRegion t ∧
      transitionOffToOn t.reverse = !transitionOffToOn t := by
  cases t <;> decide

/-- The transient period is measured in the region of the transition, at each TAB connector. -/
@[req "REQ-38104-12.2.8.1-001" "REQ-38104-12.2.8.1-002" "REQ-38104-12.5.10.1-001"
  "REQ-38104-12.5.10.1-002"]
def SbfdTransientWhere (connectors : List TabConnector) (band : Nat)
    (measure : TabConnector → SbfdTransition → (ulRegion : Bool) → Prop) : Prop :=
  AtEachConnector connectors band fun c => ∀ t, measure c t (transitionInUlRegion t)

/-- The longest transient period in ns: 10 µs for BS types 1-H and 1-O, 3 µs for type 2-O. -/
def sbfdTransientLimitNs : BsType → Nat
  | .o2 => 3000
  | _ => 10000

/-- Both transient periods are shorter than the value of the BS type (tables 12.2.8.2-1,
12.5.10.2-1 and 12.5.10.3-1). -/
@[req "REQ-38104-12.2.8.2-001" "REQ-38104-12.5.10.2-001" "REQ-38104-12.5.10.3-001"]
def SbfdTransientOk (t : BsType) (offToOnNs onToOffNs : Nat) : Prop :=
  offToOnNs < sbfdTransientLimitNs t ∧ onToOffNs < sbfdTransientLimitNs t

/-- For BS type 1-H the SBFD transient period has the limit of the ON/OFF one of clause 6.4. -/
theorem sbfdTransient_1H (a b : Nat) : SbfdTransientOk .h1 a b ↔ TransientOk a b := by
  rfl

/-! ## In-channel adjacent subband leakage (clauses 12.2.9 and 12.5.11) -/

/-- ICASL absolute basic limit in `ddBm` per MHz of BS type 1-H (table 12.2.9.2-1). -/
def icaslBasicDdBm (cls : BsClass) (cat : Category) : Int :=
  match cls, cat with
  | .wideArea, .a => -130
  | .wideArea, .b => -150
  | .mediumRange, _ => -250
  | .localArea, _ => -320

/-- The leakage into the UL subband is measured with a square filter of its bandwidth during SBFD
symbols and stays within the limit. -/
@[req "REQ-38104-12.2.9.1-001" "REQ-38104-12.2.9.2-001" "REQ-38104-12.5.11.1-001"]
def SbfdIcaslOk (sbfdSymbol : Nat → Bool) (limit : Int) (icasl : Nat → Int) : Prop :=
  ∀ t, sbfdSymbol t = true → icasl t ≤ limit

/-- BS type 1-H: for every TX min cell group the summed leakage stays within the basic limit times
the counted transmitter units per cell; it may be shown by the sum over the connectors or by each
connector within its share. -/
@[req "REQ-38104-12.2.9.3-001" "REQ-38104-12.2.9.3-002" "REQ-38104-12.2.9.3-003"]
def SbfdIcasl1H (nCountedPerCell basicLin : Nat) (groups : List (List Nat)) : Prop :=
  ∀ g ∈ groups, GroupSumWithin nCountedPerCell basicLin g ∨
    EachScaledWithin nCountedPerCell basicLin g

/-- The ICASL limit of BS type 1-O at the RIB in `ddBm`: basic limit plus 9 dB. -/
def icasl1OLimitDdBm (cls : BsClass) (cat : Category) : Int := icaslBasicDdBm cls cat + 90

/-- ICASL absolute limit in `ddBm` per MHz of BS type 2-O (table 12.5.11.3-1). -/
def icasl2OLimitDdBm : BsClass → Int
  | .wideArea => -130
  | .mediumRange => -200
  | .localArea => -200

/-- BS type 1-O and 2-O limits. -/
@[req "REQ-38104-12.5.11.2-001" "REQ-38104-12.5.11.3-001"]
def SbfdIcaslOtaOk (t : BsType) (cls : BsClass) (cat : Category) (icasl : Int) : Prop :=
  match t with
  | .o2 => icasl ≤ icasl2OLimitDdBm cls
  | _ => icasl ≤ icasl1OLimitDdBm cls cat

/-! ## Conducted receiver (clause 12.3) -/

/-- The reference sensitivity of SBFD is a minimum power at which the throughput of the reference
channel is met in the UL subband. -/
@[req "REQ-38104-12.3.2.1-001"]
def SbfdRefSensitivity (meetsAt : Int → Prop) (refSens : Int) : Prop :=
  RefSensitivity meetsAt refSens

/-- A requirement of clause 7 (or 8, 10, 11) applied with the SBFD UL subband bandwidth in place of
the BS channel bandwidth. -/
def AtUlSubband (requirement : Nat → Prop) (c : SbfdEntry) : Prop := requirement c.ulMHz

/-- Reference sensitivity and dynamic range: the requirements of clauses 7.2.2 and 7.3.2 at the UL
subband bandwidth, met for a specified reference measurement channel. -/
@[req "REQ-38104-12.3.2.2-001" "REQ-38104-12.3.3.1-001" "REQ-38104-12.3.3.2-001"]
def SbfdSensitivityAndDynamicRange (cls : BsClass) (variant : RxVariant) (c : SbfdEntry)
    (maxTpS tpS : SensRow → Nat) (maxTpD tpD : WantedRow → Nat) : Prop :=
  AtUlSubband (fun bw => ∀ r ∈ rxSensRows, r.cls = cls → r.variant = variant → r.bwMHz = bw →
      Meets95 (maxTpS r) (tpS r)) c ∧
    AtUlSubband (fun bw => ∀ r ∈ rxDynRows, r.cls = cls → r.variant = variant → r.bwMHz = bw →
      Meets95 (maxTpD r) (tpD r)) c

/-- Interferer level of SBFD adjacent channel selectivity in `ddBm` (table 12.3.4.1.2-1); the
radiated table 12.6.5.1.2-1 uses it minus `Δ_OTAREFSENS`. -/
def sbfdAcsDdBm : BsClass → Int
  | .wideArea => -280
  | .mediumRange => -320
  | .localArea => -350

/-- Interferer level of SBFD in-band blocking in `ddBm` (table 12.3.4.2.2-1); the radiated table
12.6.5.2.2-1 uses it minus the RoAoA offset. -/
def sbfdBlockingDdBm : BsClass → Int
  | .wideArea => -250
  | .mediumRange => -320
  | .localArea => -350

/-- The SBFD interferers are at least as strong as the non-SBFD ones of clause 7.4. -/
theorem sbfdInterferers_stronger (cls : BsClass) :
    blockingInterfererDdBm cls ≤ sbfdBlockingDdBm cls ∧
      ∀ i, acsInterfererDdBm cls .general = some i → i < sbfdAcsDdBm cls := by
  cases cls <;> refine ⟨by decide, fun i h => ?_⟩ <;>
    simp only [acsInterfererDdBm, Option.some.injEq] at h <;> subst h <;> decide

/-- SBFD adjacent channel selectivity: wanted signal 6 dB above `P_REFSENS`, a 20 MHz interferer
at least 10 MHz from the edge; for DU and UD only when the DL subband is at that edge. -/
@[req "REQ-38104-12.3.4.1.2-001"]
def SbfdAcsOk (cls : BsClass) (refSens : Int) (dlAtEdge : Bool) (offsetKHz : Nat) (maxTp : Nat)
    (tpAt : Int → Int → Nat) : Prop :=
  dlAtEdge = true → 10000 ≤ offsetKHz → Meets95 maxTp (tpAt (refSens + 60) (sbfdAcsDdBm cls))

/-- SBFD general in-band blocking: wanted signal 6 dB above `P_REFSENS`, a 20 MHz interferer at
least 30 MHz from the edge; for DU and UD only when the DL subband is at that edge. -/
@[req "REQ-38104-12.3.4.2.2-001"]
def SbfdBlockingOk (cls : BsClass) (refSens : Int) (dlAtEdge : Bool) (offsetKHz : Nat)
    (maxTp : Nat) (tpAt : Int → Int → Nat) : Prop :=
  dlAtEdge = true → 30000 ≤ offsetKHz →
    Meets95 maxTp (tpAt (refSens + 60) (sbfdBlockingDdBm cls))

/-- Out-of-band and co-location blocking as in clauses 7.5.2 and 7.5.3. -/
@[req "REQ-38104-12.3.5.2-001" "REQ-38104-12.3.5.3-001"]
def SbfdOutOfBandOk (band : Nat) (applied : Bool) (cls : BsClass) (coLocated : ColocatedUl)
    (refSens : Int) (tpAt : Int → Int → Nat) (maxTp : Nat) : Prop :=
  OobBlockingOk band refSens tpAt maxTp ∧
    ColocationBlockingOk applied cls coLocated refSens tpAt maxTp

/-- Receiver spurious emissions as in clauses 7.6.1 and 7.6.4 for BS type 1-H. -/
@[req "REQ-38104-12.3.6.1-001" "REQ-38104-12.3.6.2-001"]
def SbfdRxSpuriousOk (g : RxGroups) (x limit : Nat) (groups : List (List Nat)) : Prop :=
  g.Mapped ∧ RxSpuriousOk1H none x limit groups

/-- The wanted signal and the interferer of in-channel selectivity, from `lo` to `hi` together, are
centred in the UL subband from `ulLo` to `ulHi` (all in kHz). -/
def CentredInSubband (lo hi ulLo ulHi : Nat) : Prop := lo + hi = ulLo + ulHi

/-- In-channel selectivity as in clause 7.8 during SBFD symbols, the aggregated wanted and
interfering signals centred in the UL subband. -/
@[req "REQ-38104-12.3.7-001" "REQ-38104-12.3.7-002"]
def SbfdIcsOk (cls : BsClass) (variant : RxVariant) (lo hi ulLo ulHi : Nat)
    (maxTp tp : WantedRow → Nat) : Prop :=
  CentredInSubband lo hi ulLo ulHi ∧ IcsOk cls variant maxTp tp

/-! ## In-channel adjacent subband blocking (clauses 12.3.8 and 12.6.9) -/

/-- Total interferer power of the in-channel adjacent subband blocking in `ddBm`, BS type 1-H
(table 12.3.8.2-1) and 1-O before the RoAoA offset (table 12.6.9.2-1). -/
def sbfdSubbandBlockingDdBm : BsClass → Int
  | .wideArea => -280
  | .mediumRange => -320
  | .localArea => -340

/-- The interferer bandwidth `X`: the largest transmission bandwidth configuration of the table
(at the interferer subcarrier spacing) not larger than the resource blocks of the DL subband. -/
def sbfdInterfererRB (table : List BwValue) (scsKHz dlRB : Nat) : Option Nat :=
  ((table.filter fun v => v.scsKHz = scsKHz ∧ v.value ≤ dlRB).map (·.value)).max?

/-- The interferer fits in the DL subband. -/
theorem sbfdInterfererRB_le (table : List BwValue) (scsKHz dlRB x : Nat)
    (h : sbfdInterfererRB table scsKHz dlRB = some x) : x ≤ dlRB := by
  unfold sbfdInterfererRB at h
  have hm := List.max?_mem h
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hm
  obtain ⟨v, ⟨-, -, hv⟩, rfl⟩ := hm
  exact hv

/-- The interferers: one at the centre of the DL subband, or for DUD one at the centre of each, both
with the same power spectral density. -/
@[req "REQ-38104-12.3.8.2-003" "REQ-38104-12.6.9.2-004" "REQ-38104-12.6.9.3-004"]
def SbfdInterfererPlacement (pattern : SbfdPattern) (dlCentres interfererCentres : List Nat)
    (psd : List Int) : Prop :=
  interfererCentres = dlCentres ∧ dlCentres.length = (if pattern = .dud then 2 else 1) ∧
    psd.length = dlCentres.length ∧ ∀ a ∈ psd, ∀ b ∈ psd, a = b

/-- BS type 1-H: with the interferers of the class on the DL subbands, at least 95 % throughput of
the wanted signal in the UL subband, 6 dB above `P_REFSENS` of the UL subband bandwidth. -/
@[req "REQ-38104-12.3.8.2-001" "REQ-38104-12.3.8.2-002"]
def SbfdSubbandBlockingOk (cls : BsClass) (c : SbfdEntry) (refSensAt : Nat → Int)
    (maxTp : Nat) (tpAt : Int → Int → Nat) : Prop :=
  AtUlSubband (fun bw => Meets95 maxTp
    (tpAt (refSensAt bw + 60) (sbfdSubbandBlockingDdBm cls))) c

/-- BS type 1-O: the same from the same direction of the OTA REFSENS or minSENS RoAoA, for each
polarization, the levels minus the offset of the RoAoA. -/
@[req "REQ-38104-12.6.9.2-001" "REQ-38104-12.6.9.2-002" "REQ-38104-12.6.9.2-003"]
def SbfdSubbandBlocking1OOk (cls : BsClass) (c : SbfdEntry) (fromRefSens : Bool)
    (sensAt : Nat → Int) (delta : Int) (refSensRoAoA minSensRoAoA polarizations : List Nat)
    (maxTp : Nat) (tpAt : Nat → Nat → Int → Int → Nat) : Prop :=
  OverPolarizations polarizations (fun p =>
    OverRoAoA (RoAoAFor fromRefSens refSensRoAoA minSensRoAoA) (fun d =>
      AtUlSubband (fun bw => Meets95 maxTp
        (tpAt p d (sensAt bw + 60) (sbfdSubbandBlockingDdBm cls - delta))) c))

/-- BS type 2-O: the interferer of table 12.6.9.3-1 is stated for Wide Area BS only, 34 dB above
`EIS_REFSENS_50M`. -/
@[req "REQ-38104-12.6.9.3-001" "REQ-38104-12.6.9.3-002" "REQ-38104-12.6.9.3-003"]
def SbfdSubbandBlocking2OOk (cls : BsClass) (c : SbfdEntry) (referenceDirection : Bool)
    (refSensAt : Nat → Int) (declared50M : Int) (roaoa : List Nat) (maxTp : Nat)
    (tpAt : Nat → Int → Int → Nat) : Prop :=
  cls = .wideArea → OverRoAoA roaoa (fun d => AtUlSubband (fun bw => Meets95 maxTp
    (tpAt d (refSensAt bw + 60) (declared50M + 340 + deltaFr2RefsensDdB referenceDirection))) c)

/-! ## Performance requirements (clauses 12.4 and 12.7) -/

/-- PUSCH (transform precoding disabled and enabled, UCI on PUSCH, synchronous interference) as in
clause 8.2, at the UL subband bandwidth. -/
@[req "REQ-38104-12.4.2.1-001" "REQ-38104-12.4.2.2-001" "REQ-38104-12.4.2.3-001"
  "REQ-38104-12.4.2.4-001"]
def SbfdPuschOk (tpDisabled tpEnabled uci syncInterference : Nat → Prop) (c : SbfdEntry) : Prop :=
  AtUlSubband tpDisabled c ∧ AtUlSubband tpEnabled c ∧ AtUlSubband uci c ∧
    AtUlSubband syncInterference c

/-- A row of tables 12.4.2.5.2-1 and -2: PUSCH with UL resource muting, 40 MHz, 30 kHz, one TX
antenna, TDLC300-100 (tested) and TDLC300-0 (interferers), FRC G-FR1-A4-15, 70 % throughput. -/
structure MutedPuschRow where
  /-- PUSCH mapping type B rather than A. -/
  typeB : Bool
  /-- Number of RX antennas. -/
  rxAntennas : Nat
  /-- Required SNR in tenths of dB. -/
  snrDdB : Int
  deriving DecidableEq, Repr

/-- Tables 12.4.2.5.2-1 (type A) and 12.4.2.5.2-2 (type B). -/
def mutedPuschRows : List MutedPuschRow :=
  [⟨false, 2, 165⟩, ⟨false, 4, 105⟩, ⟨false, 8, 65⟩, ⟨true, 2, 164⟩, ⟨true, 4, 98⟩,
    ⟨true, 8, 66⟩]

/-- More receive antennas need less SNR. -/
theorem mutedPusch_antitone :
    ∀ a ∈ mutedPuschRows, ∀ b ∈ mutedPuschRows, a.typeB = b.typeB → a.rxAntennas < b.rxAntennas →
      b.snrDdB < a.snrDdB := by
  decide +kernel

/-- At the SNR of the row, measured on the SBFD slots, the throughput is at least 70 % of the
maximum. -/
@[req "REQ-38104-12.4.2.5.2-001"]
def MutedPuschOk (maxTp : MutedPuschRow → Nat) (tpAt : MutedPuschRow → Int → Nat) : Prop :=
  ∀ r ∈ mutedPuschRows, ThroughputAtLeast 70 (maxTp r) (tpAt r r.snrDdB)

/-- DTX to ACK and PUCCH formats 0, 1 and 2 as in clause 8.3, at the UL subband bandwidth. -/
@[req "REQ-38104-12.4.3.1-001" "REQ-38104-12.4.3.2-001" "REQ-38104-12.4.3.3-001"
  "REQ-38104-12.4.3.4-001"]
def SbfdPucchLowFormatsOk (dtxAck f0 f1 f2 : Nat → Prop) (c : SbfdEntry) : Prop :=
  AtUlSubband dtxAck c ∧ AtUlSubband f0 c ∧ AtUlSubband f1 c ∧ AtUlSubband f2 c

/-- PUCCH formats 3 and 4 and multi-slot PUCCH as in clause 8.3, at the UL subband bandwidth. -/
@[req "REQ-38104-12.4.3.5-001" "REQ-38104-12.4.3.6-001" "REQ-38104-12.4.3.7-001"]
def SbfdPucchHighFormatsOk (f3 f4 multiSlot : Nat → Prop) (c : SbfdEntry) : Prop :=
  AtUlSubband f3 c ∧ AtUlSubband f4 c ∧ AtUlSubband multiSlot c

/-- PRACH as in clauses 8.4.1 to 8.4.2.2, at the UL subband bandwidth. -/
@[req "REQ-38104-12.4.4-001"]
def SbfdPrachOk (prach : Nat → Prop) (c : SbfdEntry) : Prop := AtUlSubband prach c

/-- A signal generator may get a synchronization signal from the BS, so that the wanted signal is
timed; the "RX antennas" of the radiated performance requirements are the demodulation branches,
at most two. -/
@[req "REQ-38104-12.7.1.1-001" "REQ-38104-12.7.1.1-002"]
def SbfdOtaTestSetup (syncProvided : Bool) (timingErrorNs rxAntennas demodBranches : Nat) : Prop :=
  (syncProvided = true → timingErrorNs = 0) ∧ rxAntennas = demodBranches ∧
    (demodBranches = 1 ∨ demodBranches = 2)

/-- BS type 2-O PUSCH as in clauses 11.2.2.1 to 11.2.2.3, at the UL subband bandwidth. -/
@[req "REQ-38104-12.7.2.2.1-001" "REQ-38104-12.7.2.2.2-001" "REQ-38104-12.7.2.2.3-001"]
def SbfdPusch2OOk (tpDisabled tpEnabled uci : Nat → Prop) (c : SbfdEntry) : Prop :=
  AtUlSubband tpDisabled c ∧ AtUlSubband tpEnabled c ∧ AtUlSubband uci c

/-- BS type 2-O PUCCH formats 0 to 3 as in clause 11.3.2, at the UL subband bandwidth. -/
@[req "REQ-38104-12.7.3.2.2-001" "REQ-38104-12.7.3.2.3-001" "REQ-38104-12.7.3.2.4-001"
  "REQ-38104-12.7.3.2.5-001"]
def SbfdPucch2OOk (f0 f1 f2 f3 : Nat → Prop) (c : SbfdEntry) : Prop :=
  AtUlSubband f0 c ∧ AtUlSubband f1 c ∧ AtUlSubband f2 c ∧ AtUlSubband f3 c

/-- BS type 2-O PUCCH format 4 and PRACH as in clauses 11.3.2.6 and 11.4, at the UL subband
bandwidth. -/
@[req "REQ-38104-12.7.3.2.6-001" "REQ-38104-12.7.4.2.1-001" "REQ-38104-12.7.4.2.2-001"]
def SbfdPucch4Prach2OOk (f4 falseAlarm detection : Nat → Prop) (c : SbfdEntry) : Prop :=
  AtUlSubband f4 c ∧ AtUlSubband falseAlarm c ∧ AtUlSubband detection c

/-! ## Radiated transmitter (clause 12.5) -/

/-- The radiated transmit power of SBFD symbols is claimed apart from that of the other symbols;
the accuracy of clause 9.2 is relative to it. -/
@[req "REQ-38104-12.5.2.1-001"]
def SbfdEirpOk (t : BsType) (cond : Conditions) (claimedSbfd measured : Int) : Prop :=
  EirpAccuracy1 t cond claimedSbfd measured

/-- The TRP of SBFD symbols is rated apart from that of the other symbols; the accuracy of clause
9.3 is relative to it. -/
@[req "REQ-38104-12.5.3.1-001"]
def SbfdTrpOk (t : BsType) (ratedSbfd measured : Int) : Prop := TrpAccuracy t ratedSbfd measured

/-- The OTA total power dynamic range applies at each RIB transmitting in the band. -/
@[req "REQ-38104-12.5.4.3.1-001"]
def SbfdDynamicRangeAtRibs (ribs : List Nat) (ok : Nat → Prop) : Prop := AtEveryRib ribs ok

/-- Frequency error and EVM of BS type 2-O as in clause 9.6; BS type 1-O meets the limits of
clause 6.5. -/
@[req "REQ-38104-12.5.6.1-001" "REQ-38104-12.5.6.2-001"]
def SbfdOtaSignalQualityOk (t : BsType) (cls : BsClass) (carrierHz errorHz : Nat)
    (m : DlModulation) (fr22 : Bool) (freqKHz evmPermille : Nat) : Prop :=
  match t with
  | .o2 => FrequencyErrorOk2O cls carrierHz errorHz ∧ EvmOk2O m fr22 evmPermille
  | _ => FrequencyErrorOk cls carrierHz errorHz 1000 ∧ EvmOk1O m freqKHz evmPermille

/-- OTA occupied bandwidth, ACLR, operating band unwanted and spurious emissions of BS type 1-O as
in clause 9.7; multi-band and non-contiguous operation do not apply. -/
@[req "REQ-38104-12.5.7.1-001" "REQ-38104-12.5.7.2-001"]
def SbfdOtaEmissionsOk (occupiedKHz bwMHz : Nat) (ratioLimit ratio absBasic adjacentPsd : Int)
    (mask : List Seg) (p : Int) (f : Nat) (obue basic trp : Int) : Prop :=
  OtaObwOk occupiedKHz bwMHz none ∧ AclrOk1O ratioLimit ratio absBasic adjacentPsd ∧
    ObueOk1O mask p f obue ∧ SpuriousOk1O none basic trp

/-- OTA transmitter intermodulation as in clause 9.8. -/
@[req "REQ-38104-12.5.8.1-001" "REQ-38104-12.5.8.2-001"]
def SbfdOtaTxImdOk (edges : List (Nat × Nat)) (spurOk obueOk aclrOk : Nat × Nat → Prop) : Prop :=
  OtaImdOk edges spurOk obueOk aclrOk

/-- Band n104, BS types 1-H and 1-O: during SBFD symbols the expected EIRP stays within table
9.9.2.2-1. -/
@[req "REQ-38104-12.5.9.2-001"]
def SbfdEeirpOk (sbfdSymbol : Bool) (t : BsType) (band freqKHz elevation : Nat) (eeirp : Int) :
    Prop :=
  sbfdSymbol = true → EeirpOk t band freqKHz elevation eeirp

/-! ## Radiated receiver (clause 12.6) -/

/-- The allowed sensitivity degradation in SBFD symbols with DL transmission: 0.7 dB. -/
def sbfdDesensDdB : Int := 7

/-- The OSDD description of clause 10.2.1.1 also applies to SBFD, with the minimum EIS level met
with 0.7 dB degradation at the UL subband bandwidth. -/
@[req "REQ-38104-12.6.2.1.1-001" "REQ-38104-12.6.2.1.2-001"]
def SbfdOtaSensitivityOk (o : Osdd) (active : List Nat) (c : SbfdEntry) (maxTp : Nat)
    (tpAt : Nat → Nat → Int → Nat) : Prop :=
  o.WellFormed ∧ ∀ e ∈ o.eis, e.1 = c.ulMHz →
    OverRoAoA active (fun d => Meets95 maxTp (tpAt d e.1 (e.2 + sbfdDesensDdB)))

/-- The OTA reference sensitivity of clause 10.3 with 0.7 dB degradation at the UL subband
bandwidth, for BS type 1-O. -/
@[req "REQ-38104-12.6.3.1-001" "REQ-38104-12.6.3.2-001"]
def SbfdOtaRefSensOk (cls : BsClass) (variant : RxVariant) (delta : Int) (roaoa : List Nat)
    (c : SbfdEntry) (maxTp : SensRow → Nat) (tpAt : SensRow → Nat → Int → Nat) : Prop :=
  ∀ r ∈ otaSensRows, r.cls = cls → r.variant = variant → r.bwMHz = c.ulMHz →
    OverRoAoA roaoa (fun d =>
      Meets95 (maxTp r) (tpAt r d (r.level - delta + sbfdDesensDdB)))

/-- BS type 2-O: the level of clause 10.3.3 for the UL subband bandwidth plus 0.7 dB. -/
@[req "REQ-38104-12.6.3.3-001"]
def SbfdOtaRefSens2OOk (fr22 referenceDirection : Bool) (scsKHz : Nat) (declared50M : Int)
    (roaoa : List Nat) (c : SbfdEntry) (maxTp : Nat) (tpAt : Nat → Int → Nat) : Prop :=
  ∀ o, fr2SensOffsetDdB fr22 c.ulMHz scsKHz = some o →
    OverRoAoA roaoa (fun d => Meets95 maxTp
      (tpAt d (declared50M + o + deltaFr2RefsensDdB referenceDirection + sbfdDesensDdB)))

/-- OTA dynamic range as in clauses 10.4.1 and 10.4.2 at the UL subband bandwidth. -/
@[req "REQ-38104-12.6.4.1-001" "REQ-38104-12.6.4.2-001"]
def SbfdOtaDynamicRangeOk (cls : BsClass) (variant : RxVariant) (delta : Int) (roaoa : List Nat)
    (c : SbfdEntry) (maxTp : WantedRow → Nat) (tpAt : WantedRow → Nat → Int → Int → Nat) : Prop :=
  ∀ r ∈ otaDynRows, r.cls = cls → r.variant = variant → r.bwMHz = c.ulMHz →
    OverRoAoA roaoa (fun d =>
      Meets95 (maxTp r) (tpAt r d (r.wanted - delta) (r.interferer - delta)))

/-- BS type 1-O SBFD adjacent channel selectivity: wanted signal 6 dB above `EIS_REFSENS`, the
interferer of the class minus `Δ_OTAREFSENS`, from the same direction of the minSENS RoAoA. -/
@[req "REQ-38104-12.6.5.1.2-001" "REQ-38104-12.6.5.1.2-002"]
def SbfdOtaAcsOk (cls : BsClass) (eisRefSens delta : Int) (minSensRoAoA : List Nat)
    (dlAtEdge : Bool) (maxTp : Nat) (tpAt : Nat → Int → Int → Nat) : Prop :=
  dlAtEdge = true → OverRoAoA minSensRoAoA (fun d =>
    Meets95 maxTp (tpAt d (eisRefSens + 60) (sbfdAcsDdBm cls - delta)))

/-- BS type 1-O SBFD general blocking: wanted signal 6 dB above the sensitivity level, interferer
of the class minus the offset of its RoAoA, for each polarization. -/
@[req "REQ-38104-12.6.5.2.2-001" "REQ-38104-12.6.5.2.2-002"]
def SbfdOtaBlocking1OOk (cls : BsClass) (fromRefSens : Bool) (sens delta : Int)
    (refSensRoAoA minSensRoAoA polarizations : List Nat) (dlAtEdge : Bool) (maxTp : Nat)
    (tpAt : Nat → Nat → Int → Int → Nat) : Prop :=
  dlAtEdge = true → OverPolarizations polarizations (fun p =>
    OverRoAoA (RoAoAFor fromRefSens refSensRoAoA minSensRoAoA) (fun d =>
      Meets95 maxTp (tpAt p d (sens + 60) (sbfdBlockingDdBm cls - delta))))

/-- BS type 2-O SBFD general blocking in FR2-1: the interferer 37 dB above `EIS_REFSENS_50M`. -/
@[req "REQ-38104-12.6.5.2.3-001" "REQ-38104-12.6.5.2.3-002"]
def SbfdOtaBlocking2OOk (referenceDirection : Bool) (eisRefSens declared50M : Int)
    (roaoa : List Nat) (dlAtEdge : Bool) (maxTp : Nat) (tpAt : Nat → Int → Int → Nat) : Prop :=
  dlAtEdge = true → OverRoAoA roaoa (fun d => Meets95 maxTp (tpAt d (eisRefSens + 60)
    (declared50M + 370 + deltaFr2RefsensDdB referenceDirection)))

/-- OTA receiver spurious emissions as in clause 10.7. -/
@[req "REQ-38104-12.6.7.1-001" "REQ-38104-12.6.7.2-001" "REQ-38104-12.6.7.3-001"]
def SbfdOtaRxSpuriousOk (t : BsType) (txOff : Bool) (fKHz : Nat) (s : FStep) (power : Int) :
    Prop :=
  match t with
  | .o2 => OtaRxSpurious2OOk txOff s (fKHz / 1000) power
  | _ => OtaRxSpurious1OOk .tdd txOff none fKHz power

/-- OTA in-channel selectivity as in clause 10.9 during SBFD symbols, the aggregated wanted and
interfering signals centred in the UL subband. -/
@[req "REQ-38104-12.6.8-001" "REQ-38104-12.6.8-002"]
def SbfdOtaIcsOk (cls : BsClass) (variant : RxVariant) (deltaMinSens : Int) (roaoa : List Nat)
    (lo hi ulLo ulHi : Nat) (maxTp : WantedRow → Nat)
    (tpAt : WantedRow → Nat → Int → Int → Nat) : Prop :=
  CentredInSubband lo hi ulLo ulHi ∧ OtaIcs1OOk cls variant deltaMinSens roaoa maxTp tpAt

end FiveGLean.TS38104
