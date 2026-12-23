/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.1.5: antenna ports quasi co-location

* TCI states and the QCL types, with the combinations each target signal may use.
* Activation of TCI states, the indicated TCI state of the unified framework and
  the time it applies from.
* The QCL assumption of a PDSCH: `pdschQcl` chooses among the DCI, the CORESET
  and the default rules. Its main property is that with a short scheduling offset
  and a `typeD` state it never depends on the TCI field of the DCI.
-/

namespace FiveGLean.TS38214

/-! ### TCI states -/

/-- QCL types. -/
inductive QclType where
  | typeA
  | typeB
  | typeC
  | typeD
  deriving DecidableEq, Repr

/-- Quasi co-location parameters. -/
inductive QclParam where
  | dopplerShift
  | dopplerSpread
  | averageDelay
  | delaySpread
  | spatialRx
  deriving DecidableEq, Repr

/-- The parameters of each QCL type. -/
@[req "REQ-38214-5.1.5-006" "REQ-38214-5.1.5-007" "REQ-38214-5.1.5-008"
  "REQ-38214-5.1.5-009"]
def QclType.params : QclType → List QclParam
  | .typeA => [.dopplerShift, .dopplerSpread, .averageDelay, .delaySpread]
  | .typeB => [.dopplerShift, .dopplerSpread]
  | .typeC => [.dopplerShift, .averageDelay]
  | .typeD => [.spatialRx]

/-- Kinds of downlink reference signals that a TCI state can refer to. -/
inductive TciRsKind where
  /-- SS/PBCH block, possibly of a PCI other than the serving cell's. -/
  | ssb (otherPci : Bool)
  /-- CSI-RS in a set with `trs-Info`. -/
  | trs (periodic : Bool)
  /-- CSI-RS in a set with `repetition`. -/
  | repetition
  /-- CSI-RS in a set with neither. -/
  | plain
  deriving DecidableEq, Repr

/-- A reference signal. -/
structure TciRs where
  kind : TciRsKind
  id : Nat
  deriving DecidableEq, Repr

/-- `QCL-Info`: a reference signal and its `qcl-Type`. -/
structure QclInfo where
  rs : TciRs
  type : QclType
  deriving DecidableEq, Repr

/-- A TCI state: `qcl-Type1` and, if configured, `qcl-Type2`. -/
@[req "REQ-38214-5.1.5-002" "REQ-38214-5.1.5-003" "REQ-38214-5.1.5-005"]
structure TciState where
  id : Nat
  first : QclInfo
  second : Option QclInfo := none
  deriving DecidableEq, Repr

/-- With two reference signals the QCL types differ. -/
@[req "REQ-38214-5.1.5-004"]
def TciState.ok (s : TciState) : Bool :=
  match s.second with
  | none => true
  | some q => q.type != s.first.type

/-- The number of configured TCI states is bounded: `M` per the capability, and
128 for `dl-OrJointTCI-StateList`. -/
@[req "REQ-38214-5.1.5-001" "REQ-38214-5.1.5-010"]
def tciListOk (unified : Bool) (m : Nat) (states : List TciState) : Bool :=
  decide (states.length ≤ if unified then 128 else m)

/-- Without TCI states in a BWP, those of the reference BWP of the reference CC
(`unifiedTCI-StateRef`) apply. -/
@[req "REQ-38214-5.1.5-011"]
def tciListFor (bwp ref : Option (List TciState)) : Option (List TciState) := bwp <|> ref

/-- The cell and BWP of a QCL source RS default to those where the state applies. -/
@[req "REQ-38214-5.1.5-017"]
def qclSourceBwp (configured : Option (Nat × Nat)) (applies : Nat × Nat) : Nat × Nat :=
  configured.getD applies

/-! ### Allowed QCL types of each target signal -/

/-- The signals whose QCL configuration is restricted by clause 5.1.5. -/
inductive QclTarget where
  | periodicTrs
  | aperiodicTrs
  | csiRsForCsi
  | csiRsRepetition
  | pdcchDmrs (unified : Bool)
  | pdschDmrs (unified : Bool)
  deriving DecidableEq, Repr

/-- The kind is an SS/PBCH block. -/
def TciRsKind.isSsb : TciRsKind → Bool
  | .ssb _ => true
  | _ => false

/-- The second reference of a state is absent or of `typeD` satisfying `p`. -/
def secondD (s : TciState) (p : TciRs → Bool) : Bool :=
  match s.second with
  | none => true
  | some q => q.type == .typeD && p q.rs

/-- `typeC` with an SS/PBCH block, `typeD` with the same block or with a CSI-RS
with repetition: periodic TRS. -/
@[req "REQ-38214-5.1.5-112" "REQ-38214-5.1.5-113" "REQ-38214-5.1.5-115"]
def periodicTrsAllowed (s : TciState) : Bool :=
  s.first.type == .typeC && s.first.rs.kind.isSsb &&
    secondD s (fun d => d == s.first.rs || d.kind == .repetition)

/-- `typeA` with a periodic TRS and `typeD` with the same resource: aperiodic
TRS. -/
@[req "REQ-38214-5.1.5-118"]
def aperiodicTrsAllowed (s : TciState) : Bool :=
  s.first.type == .typeA && s.first.rs.kind == .trs true && secondD s (· == s.first.rs)

/-- CSI-RS without `trs-Info` and `repetition`: `typeA` with a TRS and `typeD` with
the same, an SS/PBCH block or a CSI-RS with repetition, or `typeB` alone when
`typeD` is not applicable. -/
@[req "REQ-38214-5.1.5-119" "REQ-38214-5.1.5-120" "REQ-38214-5.1.5-121"
  "REQ-38214-5.1.5-123"]
def csiRsForCsiAllowed (typeDApplicable : Bool) (s : TciState) : Bool :=
  let trs := match s.first.rs.kind with | .trs _ => true | _ => false
  trs &&
    ((s.first.type == .typeA &&
        secondD s (fun d => d == s.first.rs || d.kind.isSsb || d.kind == .repetition)) ||
      (s.first.type == .typeB && !typeDApplicable && s.second.isNone))

/-- CSI-RS with `repetition`: `typeA` with a TRS and `typeD` with the same or a CSI-RS
with repetition, or `typeC` with an SS/PBCH block and `typeD` with the same block. -/
@[req "REQ-38214-5.1.5-125" "REQ-38214-5.1.5-126" "REQ-38214-5.1.5-127"
  "REQ-38214-5.1.5-128"]
def csiRsRepetitionAllowed (s : TciState) : Bool :=
  ((match s.first.rs.kind with | .trs _ => true | _ => false) && s.first.type == .typeA &&
      secondD s (fun d => d == s.first.rs || d.kind == .repetition)) ||
    (s.first.type == .typeC && s.first.rs.kind.isSsb && secondD s (· == s.first.rs))

/-- DM-RS of PDCCH or PDSCH: `typeA` with a TRS and `typeD` with the same resource or
a CSI-RS with repetition; without the unified framework also a CSI-RS without
`trs-Info` and `repetition` with `typeD` on itself. -/
@[req "REQ-38214-5.1.5-130" "REQ-38214-5.1.5-142" "REQ-38214-5.1.5-146"
  "REQ-38214-5.1.5-149"]
def dmrsAllowed (unified : Bool) (s : TciState) : Bool :=
  s.first.type == .typeA &&
    (((match s.first.rs.kind with | .trs _ => true | _ => false) &&
        secondD s (fun d => d == s.first.rs || d.kind == .repetition)) ||
      (!unified && s.first.rs.kind == .plain && secondD s (· == s.first.rs)))

/-- The configuration the UE expects for each target. -/
@[req "REQ-38214-5.1.5-131" "REQ-38214-5.1.5-143" "REQ-38214-5.1.5-147"
  "REQ-38214-5.1.5-150"]
def qclAllowed (typeDApplicable : Bool) (s : TciState) : QclTarget → Bool
  | .periodicTrs => periodicTrsAllowed s
  | .aperiodicTrs => aperiodicTrsAllowed s
  | .csiRsForCsi => csiRsForCsiAllowed typeDApplicable s
  | .csiRsRepetition => csiRsRepetitionAllowed s
  | .pdcchDmrs u => dmrsAllowed u s
  | .pdschDmrs u => dmrsAllowed u s

/-- Every allowed state satisfies the general rule that the two QCL types differ. -/
theorem TciState.ok_of_qclAllowed (td : Bool) (s : TciState) (t : QclTarget)
    (h : qclAllowed td s t = true) : s.ok = true := by
  unfold TciState.ok
  cases hs : s.second with
  | none => rfl
  | some q =>
    have key : ∀ p, secondD s p = true → q.type = .typeD := by
      intro p hp
      simp only [secondD, hs, Bool.and_eq_true, beq_iff_eq] at hp
      exact hp.1
    have ne : q.type = .typeD → s.first.type ≠ .typeD → (q.type != s.first.type) = true := by
      intro hq hf
      simp only [bne_iff_ne, hq]
      exact fun e => hf e.symm
    cases t <;> simp only [qclAllowed, periodicTrsAllowed, aperiodicTrsAllowed,
      csiRsForCsiAllowed, csiRsRepetitionAllowed, dmrsAllowed, Bool.and_eq_true,
      Bool.or_eq_true, beq_iff_eq] at h
    · exact ne (key _ h.2) (by rw [h.1.1]; decide)
    · exact ne (key _ h.2) (by rw [h.1.1]; decide)
    · rcases h.2 with ⟨ha, hd⟩ | ⟨_, hn⟩
      · exact ne (key _ hd) (by rw [ha]; decide)
      · simp [hs] at hn
    · rcases h with ⟨⟨_, ha⟩, hd⟩ | ⟨⟨ha, _⟩, hd⟩
      · exact ne (key _ hd) (by rw [ha]; decide)
      · exact ne (key _ hd) (by rw [ha]; decide)
    all_goals
      rcases h.2 with ⟨_, hd⟩ | ⟨⟨_, _⟩, hd⟩
      · exact ne (key _ hd) (by rw [h.1]; decide)
      · exact ne (key _ hd) (by rw [h.1]; decide)

/-- For periodic and semi-persistent CSI-RS with the unified framework the
indicated TCI state is not applied. -/
def indicatedAppliesToCsiRs (aperiodic : Bool) : Bool := aperiodic

/-- The SS/PBCH blocks of the serving cell and of another PCI may be assumed to
share centre frequency, SCS and SFN offset. -/
structure SsbTiming where
  centerFrequency : Nat
  scs : Nat
  sfnOffset : Nat
  deriving DecidableEq, Repr

/-- What the UE may assume about an SS/PBCH block of another PCI: same centre
frequency, SCS and SFN offset as the serving cell's. -/
@[req "REQ-38214-5.1.5-114" "REQ-38214-5.1.5-116" "REQ-38214-5.1.5-122"
  "REQ-38214-5.1.5-129"]
def ssbTimingAssumed (serving otherPci : SsbTiming) : Bool :=
  otherPci.centerFrequency == serving.centerFrequency && otherPci.scs == serving.scs &&
    otherPci.sfnOffset == serving.sfnOffset

/-! ### Activation and indication -/

/-- A codepoint of the DCI field 'Transmission Configuration Indication': up to two
DL and two UL TCI state IDs. -/
structure TciCodepoint where
  dl1 : Option Nat := none
  dl2 : Option Nat := none
  ul1 : Option Nat := none
  ul2 : Option Nat := none
  deriving DecidableEq, Repr

/-- The activation command maps at most 8 codepoints (and at most one pair per
codepoint in the legacy format). -/
@[req "REQ-38214-5.1.5-014" "REQ-38214-5.1.5-052" "REQ-38214-5.1.5-055"]
def activationOk (cps : List TciCodepoint) : Bool := decide (cps.length ≤ 8)

/-- Separate DL and UL sets with up to two states each. -/
def TciCodepoint.states (c : TciCodepoint) : List Nat × List Nat :=
  (c.dl1.toList ++ c.dl2.toList, c.ul1.toList ++ c.ul2.toList)

theorem TciCodepoint.states_le_two (c : TciCodepoint) :
    c.states.1.length ≤ 2 ∧ c.states.2.length ≤ 2 := by
  cases h1 : c.dl1 <;> cases h2 : c.dl2 <;> cases h3 : c.ul1 <;> cases h4 : c.ul2 <;>
    simp [TciCodepoint.states, h1, h2, h3, h4]

/-- A set of multiple DCI cells excludes two states per codepoint and two
`coresetPoolIndex` values. -/
@[req "REQ-38214-5.1.5-054"]
def mcDciCompatible (cps : List TciCodepoint) (twoPools : Bool) : Bool :=
  !twoPools && cps.all fun c => c.dl2.isNone && c.ul2.isNone

/-- DCI format 1_2 with `S` codepoints uses the first `S` activated ones. -/
@[req "REQ-38214-5.1.5-057"]
def codepointsDci12 (s : Nat) (cps : List TciCodepoint) : List TciCodepoint := cps.take s

theorem codepointsDci12_prefix (s : Nat) (cps : List TciCodepoint) :
    codepointsDci12 s cps <+: cps := List.take_prefix s cps

/-- The same activated IDs apply to every DL and UL BWP of the indicated CCs. -/
@[req "REQ-38214-5.1.5-015"]
def activatedForBwps (bwps : List (Nat × Nat)) (ids : List Nat) :
    List ((Nat × Nat) × List Nat) :=
  bwps.map fun b => (b, ids)

theorem activatedForBwps_same (bwps : List (Nat × Nat)) (ids : List Nat) :
    ∀ p ∈ activatedForBwps bwps ids, p.2 = ids := by
  intro p hp
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
  rfl

/-- With a single codepoint the activated states are indicated without a DCI. -/
@[req "REQ-38214-5.1.5-016"]
def indicatedByActivation : List TciCodepoint → Option TciCodepoint
  | [c] => some c
  | _ => none

/-- With two `coresetPoolIndex` values there is one activation per pool. -/
structure PerPoolActivation where
  pool0 : List TciCodepoint
  pool1 : List TciCodepoint

/-- The activated states of one pool refer to the serving cell's PCI and those of the
other may refer to another PCI. -/
@[req "REQ-38214-5.1.5-051"]
def poolPcisOk (servingPci : Nat) (additionalPciConfigured : Bool) (pci pci' : Nat) : Bool :=
  (pci == servingPci || pci' == servingPci) &&
    (additionalPciConfigured || (pci == servingPci && pci' == servingPci))

/-- A DCI format 1_1/1_2 may carry the TCI indication without a DL assignment, then
with CS-RNTI, `RV` and `MCS` all ones, `NDI = 0` and the FDRA pattern of its
type. -/
structure TciDci where
  csRnti : Bool
  rvAllOnes : Bool
  mcsAllOnes : Bool
  ndi : Nat
  fdra : List Bool
  fdraType : Nat
  dynamicSwitch : Bool
  deriving Repr

/-- The FDRA bits of a DCI without DL assignment: all zeros for type 0, all ones for
type 1, all zeros for `dynamicSwitch`. -/
@[req "REQ-38214-5.1.5-027"]
def tciDciFdraOk (d : TciDci) : Bool :=
  if d.dynamicSwitch then d.fdra.all (!·)
  else if d.fdraType == 0 then d.fdra.all (!·)
  else d.fdra.all (·)

/-- The pattern identifying a TCI-only DCI. -/
@[req "REQ-38214-5.1.5-022" "REQ-38214-5.1.5-024" "REQ-38214-5.1.5-025"
  "REQ-38214-5.1.5-026"]
def isTciOnlyDci (d : TciDci) : Bool :=
  d.csRnti && d.rvAllOnes && d.mcsAllOnes && d.ndi == 0 && tciDciFdraOk d

/-- DCI formats that can indicate the TCI state: 1_1, 1_2 and 1_3. -/
inductive TciDciFormat where
  | f10
  | f11
  | f12
  | f13
  | f42
  deriving DecidableEq, Repr

/-- DCI 1_3 indicates for the CCs of `scheduledCellListDCI-1-3` if it schedules a
PDSCH on one of them. -/
@[req "REQ-38214-5.1.5-019"]
def dci13Ccs (cellList scheduled : List Nat) : List Nat :=
  if scheduled.any cellList.contains then cellList else []

/-- The indicated states of a UE: up to two DL and two UL. -/
abbrev IndicatedTci := TciCodepoint

/-- A received codepoint replaces the states it carries and keeps the others. -/
@[req "REQ-38214-5.1.5-047" "REQ-38214-5.1.5-048"]
def updateIndicated (old : IndicatedTci) (c : TciCodepoint) : IndicatedTci :=
  { dl1 := c.dl1 <|> old.dl1, dl2 := c.dl2 <|> old.dl2,
    ul1 := c.ul1 <|> old.ul1, ul2 := c.ul2 <|> old.ul2 }

theorem updateIndicated_empty (old : IndicatedTci) : updateIndicated old {} = old := rfl

theorem updateIndicated_idem (old : IndicatedTci) (c : TciCodepoint) :
    updateIndicated (updateIndicated old c) c = updateIndicated old c := by
  have h : ∀ a b : Option Nat, (a <|> (a <|> b)) = (a <|> b) := by
    intro a b; cases a <;> rfl
  simp only [updateIndicated, h]

/-- A DCI without DL assignment that indicates TCI states may not indicate more
than one SLIV in the row of the multi-PDSCH list. -/
@[req "REQ-38214-5.1.5-049"]
def tciOnlySlivsOk (slivs : Nat) : Bool := decide (slivs ≤ 1)

/-! ### Application times -/

/-- The mapping from the activation command applies from the first slot after
`n + 3 N_slot^subframe,μ + (2^μ / 2^μKmac) · k_mac`, `n` the slot of the
HARQ-ACK. `μKmac = 0` in FR1 and FR2-NTN. -/
@[req "REQ-38214-5.1.5-058"]
def activationSlot (n mu muKmac kmac : Nat) : Nat :=
  n + 3 * 2 ^ mu + 2 ^ mu / 2 ^ muKmac * kmac + 1

theorem activationSlot_after (n mu muKmac kmac : Nat) : n < activationSlot n mu muKmac kmac := by
  unfold activationSlot; omega

/-- The smallest SCS among the BWPs of the CCs applying the states. -/
@[req "REQ-38214-5.1.5-045"]
def beamAppMu (mus : List Nat) : Option Nat := mus.min?

/-- The first slot at least `beamAppTime` symbols after the last symbol of the PUCCH
or PUSCH with the HARQ-ACK; symbols are counted from slot 0. -/
def beamAppSlot (lastSymbol beamAppTime symPerSlot : Nat) : Nat :=
  (lastSymbol + 1 + beamAppTime + symPerSlot - 1) / symPerSlot

theorem beamAppSlot_spec (l b s : Nat) (hs : 0 < s) :
    l + 1 + b ≤ beamAppSlot l b s * s ∧ beamAppSlot l b s * s < l + 1 + b + s := by
  unfold beamAppSlot
  have h1 := Nat.div_add_mod (l + 1 + b + s - 1) s
  have h2 := Nat.mod_lt (l + 1 + b + s - 1) hs
  have h3 : (l + 1 + b + s - 1) / s * s = s * ((l + 1 + b + s - 1) / s) := Nat.mul_comm _ _
  omega

/-- Of two indications applying from the same time, the one of the latest DCI wins. -/
def latestIndication (inds : List (Nat × TciCodepoint)) : Option TciCodepoint :=
  inds.foldl (fun a p => match a with
    | none => some p
    | some q => if q.1 ≤ p.1 then some p else some q) (none : Option (Nat × TciCodepoint))
    |>.map (·.2)

/-- The indicated states of a slot are among the states activated in that slot. -/
def indicatedFromActivated (cps : List TciCodepoint) (i : Nat) : Option TciCodepoint := cps[i]?

theorem indicatedFromActivated_mem (cps : List TciCodepoint) (i : Nat) (c : TciCodepoint)
    (h : indicatedFromActivated cps i = some c) : c ∈ cps :=
  List.mem_of_getElem? h

/-! ### Before the first activation -/

/-- Where the QCL assumption comes from before the first indication or activation. -/
inductive InitialQcl where
  /-- The only configured TCI state. -/
  | singleState
  /-- `CandidateTCI-State` of the LTM Cell Switch Command MAC CE. -/
  | ltmCandidate
  /-- Determined candidate state of a RACH-less conditional LTM switch. -/
  | rachLessCandidate
  /-- SS/PBCH block of the random access of a RACH-based conditional LTM switch. -/
  | rachSsb
  /-- SS/PBCH block or CSI-RS of the Reconfiguration with sync random access; for the uplink, the
  spatial filter of the RAR-scheduled or MsgA PUSCH of that random access. -/
  | syncRs
  /-- SS/PBCH block of initial access. -/
  | initialSsb
  /-- Given by the random access procedure itself, outside these rules. -/
  | rachProcedure
  deriving DecidableEq, Repr

/-- The state of a UE after configuration and before the first TCI indication. -/
structure InitialContext where
  usableStates : Nat
  ltmMacCandidate : Bool := false
  rachLessConditional : Bool := false
  rachBasedConditional : Bool := false
  reconfigWithSync : Bool := false
  /-- The signal is received or transmitted during the random access procedure. -/
  duringRach : Bool := false
  deriving Repr

/-- The QCL assumption of DM-RS (and of the CSI-RS applying the indicated state). -/
@[req "REQ-38214-5.1.5-029" "REQ-38214-5.1.5-030" "REQ-38214-5.1.5-031"
  "REQ-38214-5.1.5-032"]
def initialQcl (c : InitialContext) : InitialQcl :=
  if c.usableStates == 1 then .singleState
  else if c.ltmMacCandidate then
    if c.duringRach then .rachProcedure else .ltmCandidate
  else if c.rachLessConditional then .rachLessCandidate
  else if c.rachBasedConditional then .rachSsb
  else if c.reconfigWithSync then .syncRs
  else .initialSsb

/-- With one usable TCI state its QCL assumption applies. -/
@[req "REQ-38214-5.1.5-042"]
theorem initialQcl_single (c : InitialContext) (h : c.usableStates = 1) :
    initialQcl c = .singleState := by
  simp [initialQcl, h]

/-- With several states and no LTM switch, a Reconfiguration with sync gives the RS of
its random access. -/
@[req "REQ-38214-5.1.5-039"]
theorem initialQcl_sync (n : Nat) (h : n ≠ 1) :
    initialQcl { usableStates := n, reconfigWithSync := true } = .syncRs := by
  simp [initialQcl, h]

/-- With several states and nothing else, the SS/PBCH block of initial access. -/
theorem initialQcl_multi (n : Nat) (h : n ≠ 1) :
    initialQcl { usableStates := n } = .initialSsb := by
  simp [initialQcl, h]

/-- The UL spatial filter before the first indication, from the same sources; the
last two cases are the Msg3 or MsgA PUSCH filter. -/
@[req "REQ-38214-5.1.5-034" "REQ-38214-5.1.5-035" "REQ-38214-5.1.5-036"
  "REQ-38214-5.1.5-037"]
def initialUlFilter (c : InitialContext) : InitialQcl := initialQcl c

/-- With one usable TCI state the UL spatial filter comes from it. -/
@[req "REQ-38214-5.1.5-043"]
theorem initialUlFilter_single (c : InitialContext) (h : c.usableStates = 1) :
    initialUlFilter c = .singleState := by
  simp [initialUlFilter, initialQcl, h]

/-- With several states, after a Reconfiguration with sync the UL filter is that of the
random access it initiated. -/
@[req "REQ-38214-5.1.5-041"]
theorem initialUlFilter_sync (n : Nat) (h : n ≠ 1) :
    initialUlFilter { usableStates := n, reconfigWithSync := true } = .syncRs := by
  simp [initialUlFilter, initialQcl, h]

/-- The PDSCH before the first activation of TCI states, with `timeDurationForQCL`
elapsed. `duringRach` is the random access of a RACH-based LTM. -/
@[req "REQ-38214-5.1.5-060" "REQ-38214-5.1.5-061" "REQ-38214-5.1.5-062"]
def initialPdschQcl (c : InitialContext) : InitialQcl :=
  if c.ltmMacCandidate then
    if c.duringRach then .rachProcedure else .ltmCandidate
  else if c.rachLessConditional then .rachLessCandidate
  else if c.rachBasedConditional then .rachSsb
  else .initialSsb

@[req "REQ-38214-5.1.5-063"]
theorem initialPdschQcl_default (n : Nat) :
    initialPdschQcl { usableStates := n } = .initialSsb := rfl

/-! ### QCL assumption of the PDSCH -/

/-- The TCI field is present in DCI 1_1/1_3 (and 4_2 for multicast) with
`tci-PresentInDCI`, and in DCI 1_2 with `tci-PresentDCI-1-2`. -/
@[req "REQ-38214-5.1.5-064" "REQ-38214-5.1.5-065" "REQ-38214-5.1.5-066"]
def tciFieldPresent (f : TciDciFormat) (presentInDci presentDci12 : Bool) : Bool :=
  match f with
  | .f11 | .f13 | .f42 => presentInDci
  | .f12 => presentDci12
  | .f10 => false

/-- The DCI provides the indicated TCI state(s): format 1_1 or 1_3 with
`tci-PresentInDCI`, or format 1_2 with `tci-PresentDCI-1-2`. -/
@[req "REQ-38214-5.1.5-018"]
def providesIndicatedTci (f : TciDciFormat) (presentInDci presentDci12 : Bool) : Bool :=
  f != .f42 && tciFieldPresent f presentInDci presentDci12

/-- The source of the QCL assumption of a PDSCH. -/
inductive PdschQcl where
  /-- The TCI state of the DCI TCI field. -/
  | dciTci
  /-- The indicated TCI state(s) of the unified framework. -/
  | indicated
  /-- The CORESET of the scheduling PDCCH. -/
  | schedulingCoreset
  /-- The first state of the scheduling CORESET. -/
  | schedulingCoresetFirst
  /-- The CORESET with lowest ID in the latest monitored slot. -/
  | lowestCoreset
  /-- Its first TCI state. -/
  | lowestCoresetFirst
  /-- The lowest CORESET among those of the same `coresetPoolIndex`. -/
  | lowestCoresetSamePool
  /-- The states of the lowest codepoint with two TCI states. -/
  | twoStateCodepoint
  /-- The lowest-ID activated TCI state of the scheduled cell. -/
  | lowestActivatedState
  /-- A configuration the UE does not expect. -/
  | notExpected
  deriving DecidableEq, Repr

/-- What clause 5.1.5 distinguishes when choosing the PDSCH QCL. -/
structure PdschQclContext where
  /-- `dl-OrJointTCI-StateList` is provided. -/
  unified : Bool
  format : TciDciFormat
  tciFieldPresent : Bool
  /-- Scheduling offset below `timeDurationForQCL`. -/
  shortOffset : Bool
  /-- Some TCI state of the scheduled cell has `typeD`. -/
  typeDConfigured : Bool
  sfnPdsch : Bool
  sfnPdcch : Bool
  sfnPdcchSchemeA : Bool
  /-- `sfn-DefaultDL-BeamSetup-r17` is supported. -/
  sfnDefaultBeam : Bool
  coresetTwoStates : Bool
  lowestCoresetTwoStates : Bool
  twoStateCodepoint : Bool
  /-- `enableDefaultTCI-StatePerCoresetPoolIndex` with two pool indices. -/
  perPoolDefault : Bool
  enableTwoDefault : Bool
  /-- `enableDefaultBeamForCCS` or for multi-cell scheduling. -/
  ccsDefaultBeam : Bool
  /-- The indicated state is associated with another PCI. -/
  indicatedOtherPci : Bool
  deriving Repr

/-- The QCL rule of the PDSCH for scheduling offsets below `timeDurationForQCL`
when a `typeD` state is configured. -/
@[req "REQ-38214-5.1.5-080" "REQ-38214-5.1.5-084" "REQ-38214-5.1.5-087"]
def shortOffsetQcl (c : PdschQclContext) : PdschQcl :=
  if c.ccsDefaultBeam then .lowestActivatedState
  else if c.unified then
    if c.indicatedOtherPci then .lowestCoreset else .indicated
  else if c.perPoolDefault then .lowestCoresetSamePool
  else if c.enableTwoDefault && c.twoStateCodepoint then .twoStateCodepoint
  else if !c.sfnPdsch && c.sfnPdcchSchemeA && !c.twoStateCodepoint &&
      c.lowestCoresetTwoStates then .lowestCoresetFirst
  else .lowestCoreset

/-- The rule for offsets of at least `timeDurationForQCL`. -/
@[req "REQ-38214-5.1.5-067" "REQ-38214-5.1.5-069" "REQ-38214-5.1.5-071"
  "REQ-38214-5.1.5-073"]
def longOffsetQcl (c : PdschQclContext) : PdschQcl :=
  if c.unified then .indicated
  else if c.tciFieldPresent then .dciTci
  else if c.ccsDefaultBeam then .lowestActivatedState
  else if c.sfnPdsch && c.sfnPdcch then
    if c.sfnDefaultBeam then .schedulingCoreset
    else if c.format == .f10 then .schedulingCoreset else .notExpected
  else if c.sfnPdsch && c.format != .f10 then .notExpected
  else if c.sfnPdcchSchemeA && !c.sfnPdsch && !c.twoStateCodepoint && c.coresetTwoStates then
    .schedulingCoresetFirst
  else .schedulingCoreset

/-- With `sfnSchemePDSCH` and without `sfnSchemePDCCH`, the TCI field is expected to be present in
DCI format 1_1 or 1_2 when the offset is at least `timeDurationForQCL`. -/
@[req "REQ-38214-5.1.5-072"]
def sfnPdschTciFieldExpected (sfnPdsch sfnPdcch : Bool) (format : TciDciFormat)
    (offsetAtLeastThreshold : Bool) : Bool :=
  sfnPdsch && !sfnPdcch && (format == .f11 || format == .f12) && offsetAtLeastThreshold

/-- The QCL assumption of a PDSCH. Without any `typeD` state the indication of the
DCI applies whatever the offset. -/
@[req "REQ-38214-5.1.5-074" "REQ-38214-5.1.5-075" "REQ-38214-5.1.5-094"
  "REQ-38214-5.1.5-105"]
def pdschQcl (c : PdschQclContext) : PdschQcl :=
  if !c.typeDConfigured then
    if c.unified then .indicated
    else if c.ccsDefaultBeam && c.shortOffset then .lowestActivatedState
    else if c.tciFieldPresent then .dciTci else longOffsetQcl c
  else if c.shortOffset then shortOffsetQcl c
  else longOffsetQcl c

/-- Unified framework with a short offset: the indicated state applies if it belongs
to the serving cell's PCI, and otherwise the QCL of the lowest-ID CORESET. -/
@[req "REQ-38214-5.1.5-096" "REQ-38214-5.1.5-097"]
theorem shortOffsetQcl_unified (c : PdschQclContext) (hu : c.unified = true)
    (hc : c.ccsDefaultBeam = false) :
    shortOffsetQcl c = if c.indicatedOtherPci then .lowestCoreset else .indicated := by
  simp [shortOffsetQcl, hu, hc]

/-- With `sfnSchemePDSCH` but no `sfnSchemePDCCH`, DCI 1_1/1_2 is expected to carry the
TCI field. -/
theorem longOffsetQcl_sfnPdsch_needs_field (c : PdschQclContext) (hu : c.unified = false)
    (hf : c.tciFieldPresent = false) (hc : c.ccsDefaultBeam = false)
    (hp : c.sfnPdsch = true) (hn : c.sfnPdcch = false)
    (h : c.format = .f11 ∨ c.format = .f12) : longOffsetQcl c = .notExpected := by
  rcases h with h | h <;> simp [longOffsetQcl, hu, hf, hc, hp, hn, h]

/-- With a short offset and `typeD` the assumption does not depend on the TCI field:
the UE cannot use a DCI it has not decoded when it must tune its receive beam. -/
theorem pdschQcl_short_offset_ignores_dci (c : PdschQclContext) (b : Bool)
    (hs : c.shortOffset = true) (hd : c.typeDConfigured = true) :
    pdschQcl { c with tciFieldPresent := b } = pdschQcl c := by
  simp [pdschQcl, shortOffsetQcl, hs, hd]

theorem pdschQcl_short_offset_ne_dciTci (c : PdschQclContext) (hs : c.shortOffset = true)
    (hd : c.typeDConfigured = true) : pdschQcl c ≠ .dciTci := by
  simp only [pdschQcl, shortOffsetQcl, hs, hd, Bool.not_true, Bool.false_eq_true, ite_false,
    ite_true]
  repeat' split
  all_goals decide

/-- Above the threshold, the indicated state applies to a PDSCH of a CORESET that
does not follow it, and the unified framework always yields the indicated state. -/
@[req "REQ-38214-5.1.5-101"]
theorem pdschQcl_unified_long (c : PdschQclContext) (hu : c.unified = true)
    (hs : c.shortOffset = false) : pdschQcl c = .indicated := by
  simp [pdschQcl, longOffsetQcl, hu, hs]

/-- A UE with a CORESET for cross-carrier or multi-cell scheduling and no default beam
expects the TCI field and, with `typeD`, an offset of at least the threshold. -/
@[req "REQ-38214-5.1.5-078"]
def crossCarrierExpected (ccsDefaultBeam present typeD shortOffset : Bool) : Bool :=
  ccsDefaultBeam || (present && (!typeD || !shortOffset))

/-- Without the SFN dynamic switching capabilities the CORESET has two states. -/
@[req "REQ-38214-5.1.5-070"]
def sfnCoresetExpected (dynamicSwitching coresetTwoStates : Bool) : Bool :=
  dynamicSwitching || coresetTwoStates

/-- The threshold: `timeDurationForQCL`, plus `d · 2^μPDSCH / 2^μPDCCH` when the
PDCCH numerology is smaller; the subcarrier spacing is that of the PDSCH. -/
@[req "REQ-38214-5.1.5-104"]
def qclThreshold (timeDuration muPdcch muPdsch d : Nat) : Nat :=
  if muPdcch < muPdsch then timeDuration + d * 2 ^ (muPdsch - muPdcch) else timeDuration

theorem le_qclThreshold (t a b d : Nat) : t ≤ qclThreshold t a b d := by
  unfold qclThreshold; split <;> omega

/-- With two linked PDCCH candidates the later ending one gives the offset. -/
@[req "REQ-38214-5.1.5-110"]
def pdcchEndForQcl (e1 e2 : Nat) : Nat := max e1 e2

/-- With two candidates the CORESETs agree on the TCI presence, and without the field
the CORESET with the lower ID gives the PDSCH QCL. -/
@[req "REQ-38214-5.1.5-111"]
def twoCandidateCoreset (present1 present2 : Bool) (id1 id2 : Nat) : Option Nat :=
  if present1 == present2 then some (min id1 id2) else none

/-- A multi-slot PDSCH takes the activated states of its first slot, the same in all
its slots. -/
@[req "REQ-38214-5.1.5-076" "REQ-38214-5.1.5-077"]
def activatedStatesOfPdsch (slots : List (List Nat)) : Option (List Nat) :=
  match slots with
  | [] => none
  | a :: rest => if rest.all (· == a) then some a else none

/-- Of two overlapping PDSCH and PDCCH with different `typeD`, the UE prioritises
the PDCCH of the CORESET used for the assumption. -/
@[req "REQ-38214-5.1.5-081" "REQ-38214-5.1.5-092" "REQ-38214-5.1.5-099"]
def prioritizesPdcch (overlapping typeDDiffers : Bool) : Bool := overlapping && typeDDiffers

/-- With per pool defaults, only CORESETs of the pool of the PDCCH count. -/
@[req "REQ-38214-5.1.5-085"]
def prioritizesPdcchPool (overlapping typeDDiffers samePool : Bool) : Bool :=
  overlapping && typeDDiffers && samePool

/-- In a band, the `typeD` of the PDSCH DM-RS of the CC with the lowest ID applies to
all CCs with PDSCH in the slot. -/
@[req "REQ-38214-5.1.5-098"]
def bandTypeD (ccs : List (Nat × Nat)) : Option Nat :=
  (ccs.map (·.1)).min?.bind fun m => (ccs.find? (·.1 == m)).map (·.2)

/-- The states of the TDM repetition schemes for a short offset: those of the lowest
codepoint with two states. -/
def lowestTwoStateCodepoint (cps : List TciCodepoint) : Option TciCodepoint :=
  cps.find? fun c => c.dl1.isSome && c.dl2.isSome

/-- `SFN` schemes with two TCI states: scheme B drops Doppler shift and spread of the
second state. -/
@[req "REQ-38214-5.1.5-134" "REQ-38214-5.1.5-135" "REQ-38214-5.1.5-152"
  "REQ-38214-5.1.5-153"]
def sfnQclParams (schemeB : Bool) (second : Bool) : List QclParam :=
  if schemeB && second then
    QclType.typeA.params.filter fun p => p != .dopplerShift && p != .dopplerSpread
  else QclType.typeA.params

/-- CJT schemes A to E. -/
inductive CjtScheme where
  | a | b | c | d | e
  deriving DecidableEq, Repr

/-- The parameters that the second indicated state of a CJT scheme does not give. -/
def CjtScheme.excluded : CjtScheme → List QclParam
  | .a => []
  | .b => [.dopplerShift, .dopplerSpread]
  | .c => [.dopplerShift]
  | .d => [.averageDelay]
  | .e => [.dopplerShift, .averageDelay]

/-- `typeA` parameters taken from indicated state `0` or `1` of a CJT scheme. -/
@[req "REQ-38214-5.1.5-137" "REQ-38214-5.1.5-138" "REQ-38214-5.1.5-139"
  "REQ-38214-5.1.5-140"]
def cjtQclParams (s : CjtScheme) (second : Bool) : List QclParam :=
  if second then QclType.typeA.params.filter fun p => !s.excluded.contains p
  else QclType.typeA.params

/-- The first state gives all of `typeA` in every scheme. -/
@[req "REQ-38214-5.1.5-141"]
theorem cjtQclParams_first (s : CjtScheme) :
    cjtQclParams s false = QclType.typeA.params ∧
      cjtQclParams .e true = [.dopplerSpread, .delaySpread] := by
  exact ⟨rfl, by decide⟩

/-- Indicated states applied to a PDSCH by the two-state UE. -/
inductive AppliedStates where
  | first
  | second
  | both
  deriving DecidableEq, Repr

/-- The codepoint of the 'TCI selection' field: `00`, `01` or `10`. -/
@[req "REQ-38214-5.1.5-166" "REQ-38214-5.1.5-167" "REQ-38214-5.1.5-168"
  "REQ-38214-5.1.5-169"]
def tciSelection : Nat → Option AppliedStates
  | 0 => some .first
  | 1 => some .second
  | 2 => some .both
  | _ => none

/-- DCI 1_1/1_2 without the selection field apply both states. -/
@[req "REQ-38214-5.1.5-170"]
def appliedByDci11 (selection : Option Nat) : Option AppliedStates :=
  match selection with
  | none => some .both
  | some cp => tciSelection cp

/-- DCI 1_0: `applyIndicatedTCI-StateDCI-1-0`, default the first state. -/
@[req "REQ-38214-5.1.5-162" "REQ-38214-5.1.5-164" "REQ-38214-5.1.5-165"]
def appliedByDci10 (configured : Option AppliedStates) (type0Css : Bool) :
    Option AppliedStates :=
  match configured with
  | none => some .first
  | some .both => if type0Css then none else some .both
  | some s => some s

/-- `both` can only be configured for CJT or SFN schemes. -/
@[req "REQ-38214-5.1.5-163"]
def applyBothAllowed (cjtConfigured cjtReported sfn : Bool) : Bool :=
  (cjtConfigured && cjtReported) || sfn

/-- With two indicated states and a short offset in FR2, a UE without
`defaultQCL-TwoTCI` applies the first one. -/
@[req "REQ-38214-5.1.5-155" "REQ-38214-5.1.5-160" "REQ-38214-5.1.5-161"]
def appliedTwoStates (fr2 defaultQclTwoTci shortOffset : Bool) (chosen : AppliedStates) :
    AppliedStates :=
  if fr2 && !defaultQclTwoTci && shortOffset then .first else chosen

/-- With two pool indices and without `defaultQCL-PerCORESETPoolIndex` in FR2: short
offsets use the state of pool 0 and are not expected from pool 1. -/
@[req "REQ-38214-5.1.5-157" "REQ-38214-5.1.5-158"]
def shortOffsetPool (pool : Nat) : Option Nat := if pool == 0 then some 0 else none

/-- Priority of the PDCCH with two indicated states or two pools in FR2. -/
@[req "REQ-38214-5.1.5-172" "REQ-38214-5.1.5-175"]
def prioritizesPdcchNoCapability (capable overlapping : Bool) (pdschD : Nat)
    (pdcchD : List Nat) : Bool :=
  !capable && overlapping && pdcchD.any (· != pdschD)

/-! ### Uplink filter for channel access and on-demand SS/PBCH -/

/-- The spatial domain filter for channel access of a UE with beam correspondence:
that of the SRI, of `SRS-spatialRelationInfo`, or of the reception of the RS of the
indicated TCI state. -/
inductive LbtFilter where
  | sri (i : Nat)
  | spatialRelation (rs : Nat)
  | tciReception (rs : Nat)
  deriving DecidableEq, Repr

/-- The choice of the filter. -/
@[req "REQ-38214-5.1.5-107" "REQ-38214-5.1.5-108" "REQ-38214-5.1.5-109"]
def lbtFilter (sri spatialRelation tciRs : Option Nat) : Option LbtFilter :=
  (sri.map .sri) <|> (spatialRelation.map .spatialRelation) <|> (tciRs.map .tciReception)

/-- The UE does not expect the SS/PBCH block of an applied TCI state to be
deactivated. -/
@[req "REQ-38214-5.1.5-177" "REQ-38214-5.1.5-178"]
def odSsbExpected (ssbIndex : Nat) (odPositions cellPositions deactivated : List Nat) : Bool :=
  !(deactivated.contains ssbIndex && odPositions.contains ssbIndex &&
    !cellPositions.contains ssbIndex)

/-! ### Checks -/

private def base : PdschQclContext :=
  { unified := false, format := .f11, tciFieldPresent := true, shortOffset := false,
    typeDConfigured := true, sfnPdsch := false, sfnPdcch := false, sfnPdcchSchemeA := false,
    sfnDefaultBeam := false, coresetTwoStates := false, lowestCoresetTwoStates := false,
    twoStateCodepoint := false, perPoolDefault := false, enableTwoDefault := false,
    ccsDefaultBeam := false, indicatedOtherPci := false }

#guard pdschQcl base = .dciTci
#guard pdschQcl { base with shortOffset := true } = .lowestCoreset
#guard pdschQcl { base with tciFieldPresent := false } = .schedulingCoreset
#guard qclThreshold 14 0 1 8 = 30
#guard beamAppSlot 13 3 14 = 2
#guard activationSlot 4 1 0 0 = 11
#guard bandTypeD [(3, 7), (1, 9), (2, 8)] = some 9

end FiveGLean.TS38214
