/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clauses 6.1 and 6.1.1: PUSCH scheduling and transmission schemes

Grant types, where the parameters of a transmission come from, HARQ process IDs of
multi-PUSCH grants, the timing restrictions against configured grants, the TCI
states of the unified framework and the codebook and non-codebook based
transmission schemes.
-/

namespace FiveGLean.TS38214

/-! ### Grants and parameters (clause 6.1) -/

/-- How a PUSCH is granted. -/
inductive PuschGrant where
  | dynamic
  | type1
  | type2
  deriving DecidableEq, Repr

/-- A configured grant is Type 1 with `rrc-ConfiguredUplinkGrant`, Type 2 without it
and activated by DCI. -/
@[req "REQ-38214-6.1-001" "REQ-38214-6.1-002" "REQ-38214-6.1-003"]
def configuredGrantType (hasRrcGrant activationDci : Bool) : Option PuschGrant :=
  if hasRrcGrant then some .type1 else if activationDci then some .type2 else none

/-- Several configured grants, of either type, may be active on a BWP, and a
configured grant has at most 4 layers. -/
@[req "REQ-38214-6.1-004" "REQ-38214-6.1-011"]
def configuredGrantsOk (layers : List Nat) : Bool := layers.all (· ≤ 4)

/-- A UE has at most 64 `TCI-UL-State`s per BWP. -/
@[req "REQ-38214-6.1-005"]
def ulTciListOk (n : Nat) : Bool := decide (n ≤ 64)

/-- The parameters that stay in `pusch-Config` for a configured grant. -/
inductive PuschParamName where
  | dataScramblingIdentity
  | txConfig
  | codebookSubset
  | maxRank
  | uciScaling
  | ra1Granularity
  | p0NominalWithoutGrant
  | p0Alpha
  | powerControlLoop
  | pathlossReference
  | mcsTable
  | transformPrecoder
  | other
  deriving DecidableEq, Repr

/-- The configuration source of a parameter. -/
inductive PuschConfigSource where
  | configuredGrantConfig
  | puschConfig
  deriving DecidableEq, Repr

/-- The parameters of a configured grant PUSCH: `configuredGrantConfig` except the
listed ones; `ra1Granularity` only for activation by DCI 0_2. -/
@[req "REQ-38214-6.1-010" "REQ-38214-6.1-012"]
def cgParamSource (dci02 : Bool) : PuschParamName → PuschConfigSource
  | .dataScramblingIdentity | .txConfig | .codebookSubset | .maxRank | .uciScaling =>
    .puschConfig
  | .ra1Granularity => if dci02 then .puschConfig else .configuredGrantConfig
  | _ => .configuredGrantConfig

/-- A CS-RNTI retransmission (NDI = 1) uses `pusch-Config` except the grant-free power
control, MCS tables and transform precoder. -/
@[req "REQ-38214-6.1-025"]
def retxParamSource : PuschParamName → PuschConfigSource
  | .p0NominalWithoutGrant | .p0Alpha | .powerControlLoop | .pathlossReference | .mcsTable
  | .transformPrecoder => .configuredGrantConfig
  | _ => .puschConfig

/-- A configured grant with `transformPrecoder` applies `tp-pi2BPSK` of
`pusch-Config`. -/
@[req "REQ-38214-6.1-013"]
def cgPi2Bpsk (transformPrecoderConfigured pi2BpskInPuschConfig : Bool) : Bool :=
  transformPrecoderConfigured && pi2BpskInPuschConfig

/-- For an 8 port Type 1 grant with more than 4 layers allowed, the precoding field
is interpreted as for a maximum of 4. -/
@[req "REQ-38214-6.1-014"]
def cgType1PrecodingMaxRank (configured : Nat) : Nat := min configured 4

/-- A retransmission uses the same uplink (normal or supplementary) as the initial
transmission. -/
@[req "REQ-38214-6.1-026"]
def retxUplinkOk (initial retx : Nat) : Bool := initial == retx

/-- A detected DCI 0_0/0_1/0_2/0_3 gives a PUSCH unless no transport block is made;
with `UL-SCH indicator` 0 and only CSI with `reportQuantity` `none`, only the CSI
request is used and no PUSCH is sent. -/
@[req "REQ-38214-6.1-027" "REQ-38214-6.1-028" "REQ-38214-6.1-029"]
def transmitsPusch (ulSchIndicator : Bool) (csiRequest : Nat) (allReportsNone noTb : Bool) :
    Bool :=
  !(!ulSchIndicator && decide (0 < csiRequest) && allReportsNone) && !noTb

/-! ### HARQ process IDs -/

/-- Number of HARQ processes the UE may assume at most: configured, else 16; up to 32
by capability. -/
@[req "REQ-38214-6.1-066" "REQ-38214-6.1-067"]
def ulHarqProcesses (configured : Option Nat) : Nat := configured.getD 16

/-- The HARQ process IDs of the PUSCHs of one DCI: the DCI value for the first valid one,
then `+1` for each valid one, modulo the number of processes; `none` for PUSCHs
not transmitted because of DL or SS/PBCH symbols. -/
@[req "REQ-38214-6.1-030" "REQ-38214-6.1-031" "REQ-38214-6.1-032"]
def multiPuschHarqIds (n : Nat) : Nat → List Bool → List (Option Nat)
  | _, [] => []
  | h, true :: rest => some (h % n) :: multiPuschHarqIds n (h % n + 1) rest
  | h, false :: rest => none :: multiPuschHarqIds n h rest

theorem multiPuschHarqIds_length (n h : Nat) (v : List Bool) :
    (multiPuschHarqIds n h v).length = v.length := by
  induction v generalizing h with
  | nil => rfl
  | cons a t ih => cases a <;> simp [multiPuschHarqIds, ih]

theorem multiPuschHarqIds_lt (n h : Nat) (hn : 0 < n) (v : List Bool) :
    ∀ i ∈ (multiPuschHarqIds n h v).filterMap id, i < n := by
  induction v generalizing h with
  | nil => simp [multiPuschHarqIds]
  | cons a t ih =>
    cases a
    · simpa [multiPuschHarqIds] using ih h
    · intro i hi
      simp only [multiPuschHarqIds, List.filterMap_cons, id, List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact Nat.mod_lt _ hn
      · exact ih _ i hi

/-! ### Scheduling restrictions -/

/-- Two PUSCHs on a serving cell do not overlap in time, whatever the HARQ
processes. -/
@[req "REQ-38214-6.1-033"]
def puschNoOverlap (puschs : List (Nat × Nat)) : Bool :=
  decide (puschs.Pairwise fun a b => a.2 ≤ b.1 ∨ b.2 ≤ a.1)

/-- A scheduling: the symbol where the PDCCH ends and the first symbol of the
PUSCH. -/
structure PuschSchedule where
  pdcchEnd : Nat
  puschStart : Nat
  puschEnd : Nat
  deriving DecidableEq, Repr

/-- In-order scheduling: a later ending PDCCH does not give an earlier PUSCH. -/
@[req "REQ-38214-6.1-034" "REQ-38214-6.1-038"]
def inOrderOk (a b : PuschSchedule) (differentPoolsWithCapability : Bool) : Bool :=
  differentPoolsWithCapability ||
    (decide (a.pdcchEnd < b.pdcchEnd → a.puschStart < b.puschStart) &&
      decide (b.pdcchEnd < a.pdcchEnd → b.puschStart < a.puschStart))

/-- With two PDCCH candidates the later ending one defines the PDCCH end. -/
@[req "REQ-38214-6.1-035"]
def pdcchEndSymbol (e1 e2 : Nat) : Nat := max e1 e2

/-- A new grant for a HARQ process is not expected before the end of its previous
PUSCH, for TC-RNTI after a RAR or TC-RNTI grant and for C-RNTI, CS-RNTI and
MCS-C-RNTI after grants of the same kind. -/
@[req "REQ-38214-6.1-036" "REQ-38214-6.1-037"]
def harqReuseOk (dciArrival previousPuschEnd : Nat) : Bool := decide (previousPuschEnd ≤ dciArrival)

/-- A dynamic PUSCH overlapping a configured grant occasion starting at `j` needs `N_2`
symbols and `T_switch` between the PDCCH end `i` and `j`. -/
@[req "REQ-38214-6.1-050" "REQ-38214-6.1-053" "REQ-38214-6.1-054" "REQ-38214-6.1-057"]
def dgCgGapOk (pdcchEnd cgStart n2 tSwitch : Nat) : Bool :=
  decide (pdcchEnd + 1 + n2 + tSwitch ≤ cgStart)

/-- The restriction applies unless the two PUSCHs have different priorities with the
prioritisation parameters, or are on different pools with `sTx-2Panel`. -/
@[req "REQ-38214-6.1-051" "REQ-38214-6.1-052"]
def dgCgRestrictionApplies (prioParams samePriority sTx2Panel samePool : Bool) : Bool :=
  (!prioParams || samePriority) && (!sTx2Panel || samePool)

/-- An ACK in CG-DFI terminates the repetitions starting at least `N_2` symbols after
the PDCCH end. -/
@[req "REQ-38214-6.1-055" "REQ-38214-6.1-056"]
def cgDfiTerminates (pdcchEnd repetitionStart n2 : Nat) : Bool :=
  decide (pdcchEnd + 1 + n2 ≤ repetitionStart)

/-! ### Spatial relation and TCI states of PUSCH -/

/-- DCI 0_0 follows the spatial relation of the lowest-ID dedicated PUCCH resource, the
relation with the lower ID when it has two. -/
@[req "REQ-38214-6.1-060" "REQ-38214-6.1-061"]
def dci00SpatialRelation (pucch : List (Nat × List Nat)) : Option Nat :=
  ((pucch.map (·.1)).min?.bind fun m => pucch.find? (·.1 == m)).bind (·.2.min?)

/-- Without PUCCH resources, or none with a spatial relation, and with
`enableDefaultBeamPL-ForPUSCH0-0` in connected mode, the CORESET QCL applies; its
first state with SFN and `sfn-DefaultUL-BeamSetup-r17`. -/
@[req "REQ-38214-6.1-062" "REQ-38214-6.1-063" "REQ-38214-6.1-064" "REQ-38214-6.1-065"]
def dci00DefaultState (enabled connected pucchHasRelation : Bool) (coresetStates : List Nat) :
    Option Nat :=
  if enabled && connected && !pucchHasRelation then coresetStates.head? else none

/-- The reference RS types of the UL spatial filter: CSI-RS with repetition or
`trs-Info`, and for `TCI-UL-State` also SRS for beam management or SS/PBCH. -/
inductive UlFilterRs where
  | csiRsRepetition
  | csiRsTrs
  | srsBeamManagement
  | ssb
  | other
  deriving DecidableEq, Repr

/-- Allowed reference RS of the indicated state: `typeD` of a joint state, or the RS of
a UL state. -/
@[req "REQ-38214-6.1-016" "REQ-38214-6.1-017" "REQ-38214-6.1-018"]
def ulFilterRsOk (ulState : Bool) : UlFilterRs → Bool
  | .csiRsRepetition | .csiRsTrs => true
  | .srsBeamManagement | .ssb => ulState
  | .other => false

/-- The indicated states applied to PUSCH. -/
inductive PuschTciChoice where
  | first
  | second
  | both
  deriving DecidableEq, Repr

/-- With two indicated states: DCI 0_0 takes the first; a Type 1 grant follows
`applyIndicatedTCI-State`; with two pools they are those of pool 0 and 1 and both is
not allowed. -/
@[req "REQ-38214-6.1-021" "REQ-38214-6.1-022" "REQ-38214-6.1-024"]
def puschTci (dci00 : Bool) (configured : Option PuschTciChoice) (twoPools : Bool) :
    Option PuschTciChoice :=
  if dci00 then some .first
  else configured.filter fun c => !(twoPools && c == .both)

/-- With `both`, the first state goes with the occasions or ports of the first SRS
resource set and the second with those of the second. -/
@[req "REQ-38214-6.1-023" "REQ-38214-6.1-046"]
def puschTciOfSrsSet (choice : PuschTciChoice) (srsSet : Fin 2) : Nat :=
  match choice with
  | .first => 0
  | .second => 1
  | .both => srsSet.val

/-- Each TCI state has at most one TAG per `coresetPoolIndex`, and with one pool a
`tag-Id-ptr` selects the TAG. -/
@[req "REQ-38214-6.1-007" "REQ-38214-6.1-008" "REQ-38214-6.1-009"]
def tagPerPoolOk (states : List (Nat × Nat)) : Bool :=
  states.all fun a => states.all fun b => a.1 != b.1 || a.2 == b.2

/-- With two SRS resource sets and two pools with `sTx-2Panel` (or SDM/SFN): the same
number of SRS resources in both sets and one PT-RS port. -/
@[req "REQ-38214-6.1-043" "REQ-38214-6.1-044" "REQ-38214-6.1-047" "REQ-38214-6.1-048"]
def stx2PanelConfigOk (srsSetSizes : List Nat) (ptrsMaxPorts : Option Nat) : Bool :=
  srsSetSizes.length == 2 && (srsSetSizes.all fun a => srsSetSizes.all (· == a)) &&
    ptrsMaxPorts.all (· == 1)

/-- Two PUSCHs of different `coresetPoolIndex` values may overlap in time, each
associated with its SRS resource set; without the SRS resource set indicator. -/
@[req "REQ-38214-6.1-039" "REQ-38214-6.1-040" "REQ-38214-6.1-041" "REQ-38214-6.1-042"]
def overlappingPuschAllowed (stx2Panel twoPools : Bool) (pool1 pool2 : Nat) (sriSetIndicator : Bool) :
    Bool :=
  stx2Panel && twoPools && pool1 != pool2 && !sriSetIndicator

/-- With a single SRS resource set for DCI 0_2 and `sTx-2Panel`, only CORESETs of
pool 0 are monitored. -/
@[req "REQ-38214-6.1-049"]
def monitoredPool (dci02SingleSet : Bool) (pool : Nat) : Bool := !dci02SingleSet || pool == 0

/-! ### Transmission schemes (clause 6.1.1) -/

/-- `txConfig` of `pusch-Config`. -/
inductive TxConfig where
  | codebook
  | nonCodebook
  deriving DecidableEq, Repr

/-- DCI formats that schedule PUSCH. -/
inductive PuschDciFormat where
  | f00 | f01 | f02 | f03
  deriving DecidableEq, Repr

/-- Without `txConfig` only DCI 0_0 schedules PUSCH, with a single antenna port. -/
@[req "REQ-38214-6.1.1-001" "REQ-38214-6.1.1-002" "REQ-38214-6.1.1-003"
  "REQ-38214-6.1.1-004"]
def puschSchemeFor (cfg : Option TxConfig) : PuschDciFormat → Option (Option TxConfig)
  | .f00 => some none
  | _ => cfg.map some

/-- DCI 0_0 in FR2 connected mode needs a PUCCH resource with spatial relation in the
BWP unless the default beam is enabled. -/
@[req "REQ-38214-6.1.1-005"]
def dci00Fr2Expected (fr2 connected pucchWithRelation defaultBeamEnabled : Bool) : Bool :=
  !(fr2 && connected) || pucchWithRelation || defaultBeamEnabled

/-- At most two SRS resource sets with usage `codebook` or `nonCodebook`, one for a
cell in a multi-cell DCI 0_3 set. -/
@[req "REQ-38214-6.1.1.1-005" "REQ-38214-6.1.1.1-007" "REQ-38214-6.1.1.2-008"
  "REQ-38214-6.1.1.2-010"]
def srsSetCountOk (sets : Nat) (inMultiCellList : Bool) : Bool :=
  decide (1 ≤ sets) && decide (sets ≤ if inMultiCellList then 1 else 2)

/-- Codebook subsets. -/
inductive CodebookSubset where
  | fullyAndPartialAndNonCoherent
  | partialAndNonCoherent
  | nonCoherent
  deriving DecidableEq, Repr

/-- Coherence order: a subset needs the capability for it. -/
def CodebookSubset.level : CodebookSubset → Nat
  | .fullyAndPartialAndNonCoherent => 2
  | .partialAndNonCoherent => 1
  | .nonCoherent => 0

/-- The configured subset does not exceed the reported capability. -/
@[req "REQ-38214-6.1.1.1-041" "REQ-38214-6.1.1.1-052" "REQ-38214-6.1.1.1-053"]
def codebookSubsetAllowed (capability configured : CodebookSubset) : Bool :=
  decide (configured.level ≤ capability.level)

/-- With three ports only `nonCoherent`; no `partialAndNonCoherent` with at most 2 SRS
ports; only `nonCoherent` for 4 ports with `fourPortSRS-3Tx`. -/
@[req "REQ-38214-6.1.1.1-042" "REQ-38214-6.1.1.1-055" "REQ-38214-6.1.1.1-056"]
def codebookSubsetPortsOk (ports maxSrsPorts : Nat) (threeTx : Bool) (s : CodebookSubset) :
    Bool :=
  (ports != 3 || s == .nonCoherent) &&
    !(maxSrsPorts == 2 && s == .partialAndNonCoherent) && (!threeTx || s == .nonCoherent)

/-- The `CodebookTypeUL` values of 8 port transmission. -/
inductive CodebookTypeUl where
  | codebook1 | codebook2 | codebook3 | codebook4
  deriving DecidableEq, Repr

/-- The 8 port codebook type is one the UE reported. -/
@[req "REQ-38214-6.1.1.1-043" "REQ-38214-6.1.1.1-054"]
def codebookTypeAllowed (reported : List CodebookTypeUl) (c : CodebookTypeUl) : Bool :=
  reported.contains c

/-- `ul-FullPowerTransmission`. -/
inductive FullPowerMode where
  | off | mode0 | mode1 | mode2
  deriving DecidableEq, Repr

/-- `fullpowerMode1` excludes the fully coherent subset and `codebook1`; modes 1 and 2
exclude `fourPortSRS-3Tx`. -/
@[req "REQ-38214-6.1.1.1-060" "REQ-38214-6.1.1.1-061" "REQ-38214-6.1.1.1-062"]
def fullPowerConfigOk (m : FullPowerMode) (subset : Option CodebookSubset)
    (cbType : Option CodebookTypeUl) (threeTx : Bool) : Bool :=
  !(m == .mode1 && subset == some .fullyAndPartialAndNonCoherent) &&
    !(m == .mode1 && cbType == some .codebook1) && !((m == .mode1 || m == .mode2) && threeTx)

/-- With `fullpowerMode2` a smaller SRS resource gets `nonCoherent`; `codebook2` lets the
4 port subset be `partialAndNonCoherent`, `codebook3` makes it `nonCoherent`. -/
@[req "REQ-38214-6.1.1.1-046" "REQ-38214-6.1.1.1-048" "REQ-38214-6.1.1.1-049"
  "REQ-38214-6.1.1.1-050"]
def smallResourceSubsetOk (maxPorts resourcePorts : Nat) (cbType : Option CodebookTypeUl)
    (s : CodebookSubset) : Bool :=
  if maxPorts == 4 && resourcePorts == 2 then s == .nonCoherent
  else if maxPorts == 8 && resourcePorts == 2 then
    cbType != some .codebook2 || s == .nonCoherent
  else if maxPorts == 8 && resourcePorts == 4 then
    (cbType != some .codebook3 || s == .nonCoherent) && s.level ≤ 1
  else true

/-- The codebook antenna port count is 3 with `fourPortSRS-3Tx`, else the SRS port
count. -/
@[req "REQ-38214-6.1.1.1-009" "REQ-38214-6.1.1.1-015" "REQ-38214-6.1.1.1-024"]
def codebookPorts (fourPortSrs3Tx : Bool) (srsPorts : Nat) : Nat :=
  if fourPortSrs3Tx then 3 else srsPorts

/-- At least one SRS resource; at most 2 for codebook transmission, except
`fullpowerMode2` allowing 4 by capability; all with the same port count outside
mode 2. -/
@[req "REQ-38214-6.1.1.1-010" "REQ-38214-6.1.1.1-058" "REQ-38214-6.1.1.1-065"
  "REQ-38214-6.1.1.1-069"]
def codebookSrsOk (mode2 : Bool) (maxMode2 : Nat) (ports : List Nat) : Bool :=
  !ports.isEmpty && decide (ports.length ≤ if mode2 then maxMode2 else 2) &&
    (mode2 || ports.all fun a => ports.all (· == a))

/-- In mode 2 the resources may have different ports, with at most 2 spatial
relations. -/
@[req "REQ-38214-6.1.1.1-066" "REQ-38214-6.1.1.1-067" "REQ-38214-6.1.1.1-068"]
def mode2SpatialRelationsOk (relations : List Nat) : Bool := decide (relations.eraseDups.length ≤ 2)

/-- The meaning of the `SRS resource set indicator` codepoints with two sets: `00`
first set, `01` second set, `10` both, `11` reserved. -/
inductive SrsSetUse where
  | firstSet
  | secondSet
  | bothSets
  deriving DecidableEq, Repr

/-- Codepoints of the field. -/
@[req "REQ-38214-6.1.1.1-021" "REQ-38214-6.1.1.1-022" "REQ-38214-6.1.1.1-023"
  "REQ-38214-6.1.1.2-018"]
def srsSetIndicator : Nat → Option SrsSetUse
  | 0 => some .firstSet
  | 1 => some .secondSet
  | 2 => some .bothSets
  | _ => none

/-- The number of SRIs and TPMIs that are used: two only for both sets. -/
@[req "REQ-38214-6.1.1.2-015" "REQ-38214-6.1.1.2-017" "REQ-38214-6.1.1.2-023"
  "REQ-38214-6.1.1.2-024"]
def srisUsed (codepoint : Nat) : Option Nat :=
  (srsSetIndicator codepoint).map fun u => if u == .bothSets then 2 else 1

/-- The multi panel schemes of PUSCH. -/
inductive PanelScheme where
  | none | sdm | sfn
  deriving DecidableEq, Repr

/-- Layer ranges of the two SRIs: SDM (and no scheme) stacks the layers of the second
set after the first; SFN gives both sets the same layers. -/
@[req "REQ-38214-6.1.1.1-020" "REQ-38214-6.1.1.1-030" "REQ-38214-6.1.1.2-014"
  "REQ-38214-6.1.1.2-020"]
def sriLayers (s : PanelScheme) (v1 v2 : Nat) : List Nat × List Nat :=
  match s with
  | .sfn => (List.range v1, List.range v1)
  | _ => (List.range v1, List.range' v1 v2)

/-- With SDM the two sets use different layers. -/
theorem sriLayers_sdm_disjoint (v1 v2 : Nat) :
    ∀ l ∈ (sriLayers .sdm v1 v2).1, l ∉ (sriLayers .sdm v1 v2).2 := by
  intro l h1 h2
  simp only [sriLayers, List.mem_range, List.mem_range'] at h1 h2
  obtain ⟨i, _, e⟩ := h2
  omega

/-- The two SRIs use different antenna ports and the same number of ports and
resources. -/
@[req "REQ-38214-6.1.1.1-016" "REQ-38214-6.1.1.1-025" "REQ-38214-6.1.1.1-026"
  "REQ-38214-6.1.1.2-016"]
def twoSriOk (ports1 ports2 : List Nat) : Bool :=
  ports1.length == ports2.length && ports1.all (!ports2.contains ·)

/-- Non-codebook two SRIs: the same number of SRS resources. -/
@[req "REQ-38214-6.1.1.2-021" "REQ-38214-6.1.1.2-022"]
def twoSriResourcesOk (res1 res2 : List Nat) : Bool :=
  res1.length == res2.length && res1.all (!res2.contains ·)

/-- The SRI refers to the most recent transmission of the SRS resource before the PDCCH;
with two PDCCH candidates, before the one starting earlier. -/
@[req "REQ-38214-6.1.1.1-011" "REQ-38214-6.1.1.1-018" "REQ-38214-6.1.1.1-040"
  "REQ-38214-6.1.1.2-012"]
def sriTransmission (transmissions : List Nat) (candidateStarts : List Nat) : Option Nat :=
  let start := candidateStarts.min?.getD 0
  (transmissions.filter (· < start)).max?

theorem sriTransmission_before (t c : List Nat) (x : Nat) (h : sriTransmission t c = some x) :
    x ∈ t ∧ x < c.min?.getD 0 := by
  have := List.max?_mem h
  simp only [List.mem_filter, decide_eq_true_eq] at this
  exact this

/-- The PUSCH uses the SRS ports of the indicated resources. -/
@[req "REQ-38214-6.1.1.1-063" "REQ-38214-6.1.1.2-040"]
def puschAntennaPorts (indicatedResourcePorts : List (List Nat)) : List Nat :=
  indicatedResourcePorts.flatten

/-- One-to-one mapping of the indicated SRIs to DM-RS ports and layers in increasing
order. -/
@[req "REQ-38214-6.1.1.2-039"]
def sriLayerMap (sris : List Nat) : List (Nat × Nat) := sris.zipIdx

/-- Non-codebook SRS resources have one port, occupy the same RBs when simultaneous
and are not partially overlapped; a set has at most 1, 2, 3, 4 or 8 by
capability. -/
@[req "REQ-38214-6.1.1.2-005" "REQ-38214-6.1.1.2-006" "REQ-38214-6.1.1.2-007"
  "REQ-38214-6.1.1.2-011"]
def nonCodebookSrsOk (maxResources : Nat) (ports : List Nat) : Bool :=
  [1, 2, 3, 4, 8].contains maxResources && decide (ports.length ≤ maxResources) && ports.all (· == 1)

/-- One associated NZP CSI-RS resource or set per SRS resource set. -/
@[req "REQ-38214-6.1.1.2-030" "REQ-38214-6.1.1.2-038" "REQ-38214-6.1.1.3-003"]
def associatedCsiRsOk (associated : List (Option Nat)) : Bool := associated.all (·.isSome)

/-- An SRS resource with `spatialRelationInfo` and a set with `associatedCSI-RS` are not
combined. -/
@[req "REQ-38214-6.1.1.2-042"]
def spatialRelationWithAssociatedOk (hasSpatialRelation hasAssociated : Bool) : Bool :=
  !(hasSpatialRelation && hasAssociated)

/-- The UE need not update the SRS precoder when the gap after the aperiodic CSI-RS is
under `42 · 2^max(0, μ−3)` symbols, `μ` the smaller SCS. -/
@[req "REQ-38214-6.1.1.2-033"]
def srsPrecoderUpdateExpected (gap muCsi muSrs : Nat) : Bool :=
  decide (42 * 2 ^ (min muCsi muSrs - 3) ≤ gap)

/-- Aperiodic SRS with aperiodic CSI-RS: the SRS request is not `00` and not used across
carriers or BWPs, the CSI-RS is in the DCI slot, no `typeD` states and no minimum
scheduling offset. -/
@[req "REQ-38214-6.1.1.2-034" "REQ-38214-6.1.1.2-035" "REQ-38214-6.1.1.2-036"
  "REQ-38214-6.1.1.2-037"]
def aperiodicCsiRsForSrs (srsRequest : Nat) (crossScheduling : Bool) (k0Min : Nat)
    (typeDStates : Bool) : Option Bool :=
  if typeDStates then none
  else if srsRequest != 0 && decide (0 < k0Min) then none
  else some (srsRequest != 0 && !crossScheduling)

/-! ### SRS association with symbol types (clause 6.1.1.3) -/

/-- Symbol types of SBFD operation. -/
inductive SymbolType where
  | sbfd
  | nonSbfd
  deriving DecidableEq, Repr

/-- The most recent transmission of the SRI with the symbol type of the PUSCH (SBFD
PUSCH uses SBFD SRS), before the PDCCH. -/
@[req "REQ-38214-6.1.1.3-006" "REQ-38214-6.1.1.3-009" "REQ-38214-6.1.1.3-010"
  "REQ-38214-6.1.1.3-014"]
def sriTransmissionOfType (t : SymbolType) (transmissions : List (Nat × SymbolType))
    (pdcch : Nat) : Option Nat :=
  ((transmissions.filter fun p => p.2 == t && decide (p.1 < pdcch)).map (·.1)).max?

/-- The SRS resource set of the precoding field is that of the PUSCH symbol type. -/
@[req "REQ-38214-6.1.1.3-007" "REQ-38214-6.1.1.3-011" "REQ-38214-6.1.1.3-012"
  "REQ-38214-6.1.1.3-015"]
def srsSetOfType (sets : List (Nat × SymbolType)) (t : SymbolType) : List Nat :=
  (sets.filter (·.2 == t)).map (·.1)

/-- With `sbfd-Config2-Transmission` the SRI applies to the sets of both types; with one
resource in each the SRI field is absent. -/
@[req "REQ-38214-6.1.1.3-008" "REQ-38214-6.1.1.3-016" "REQ-38214-6.1.1.3-021"]
def sriFieldPresent (config2 : Bool) (sbfdResources nonSbfdResources : Nat) : Bool :=
  !config2 || !(sbfdResources == 1 && nonSbfdResources == 1)

/-- A Type 1 grant expects neither `srs-ResourceSetId` with `srs-ResourceIndicator2`, nor
`precodingAndNumberOfLayers2` with codebook transmission. -/
@[req "REQ-38214-6.1.1.3-001" "REQ-38214-6.1.1.3-002"]
def type1GrantOk (setId sri2 precoding2 : Bool) (cfg : TxConfig) : Bool :=
  !(setId && sri2) && !(cfg == .codebook && precoding2)

/-! ### Checks -/

#guard multiPuschHarqIds 16 14 [true, false, true, true] = [some 14, none, some 15, some 0]
#guard dci00SpatialRelation [(3, [7, 4]), (1, [9, 2])] = some 2
#guard sriTransmission [1, 5, 9] [8, 6] = some 5
#guard srisUsed 2 = some 2 && srisUsed 3 = none

end FiveGLean.TS38214
