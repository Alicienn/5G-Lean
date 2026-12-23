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
@[req "REQ-38214-6.1-002" "REQ-38214-6.1-003"]
def configuredGrantType (hasRrcGrant activationDci : Bool) : Option PuschGrant :=
  if hasRrcGrant then some .type1 else if activationDci then some .type2 else none

/-- A PUSCH is scheduled dynamically by an UL grant in a DCI, or is a configured grant of Type 1
or Type 2. -/
@[req "REQ-38214-6.1-001"]
def puschGrantKind (dynamicUlGrant hasRrcGrant activationDci : Bool) : Option PuschGrant :=
  if dynamicUlGrant then some .dynamic else configuredGrantType hasRrcGrant activationDci

/-- A configured grant PUSCH has at most 4 layers. -/
@[req "REQ-38214-6.1-011"]
def configuredGrantsOk (layers : List Nat) : Bool := layers.all (· ≤ 4)

/-- With `configuredGrantConfigToAddModList`, more than one configured grant configuration, of
Type 1 or Type 2, may be active at the same time on an active BWP; otherwise at most one. -/
@[req "REQ-38214-6.1-004"]
def activeConfiguredGrantsOk (addModListConfigured : Bool) (active : Nat) : Bool :=
  addModListConfigured || decide (active ≤ 1)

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
  | mcsTableTransformPrecoder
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
  | .mcsTableTransformPrecoder | .transformPrecoder => .configuredGrantConfig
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

/-- What the UE does with a detected UL DCI. -/
inductive PuschDciOutcome where
  | transmit
  /-- All fields but the CSI request are ignored and the PUSCH is not transmitted. -/
  | csiRequestOnly
  /-- No transport block is generated (TS 38.321). -/
  | noTransportBlock
  deriving DecidableEq, Repr

/-- DCI 0_0, 0_1, 0_2 or 0_3: the UE transmits the PUSCH unless it generates no transport block.
With `UL-SCH indicator` 0, a non-zero CSI request and `reportQuantity` `none` for all triggered
reports, it uses only the CSI request and transmits no PUSCH. -/
@[req "REQ-38214-6.1-027" "REQ-38214-6.1-028"]
def puschDciOutcome (ulSchIndicator : Bool) (csiRequest : Nat) (allReportsNone noTb : Bool) :
    PuschDciOutcome :=
  if !ulSchIndicator && decide (0 < csiRequest) && allReportsNone then .csiRequestOnly
  else if ulSchIndicator && noTb then .noTransportBlock
  else .transmit

/-- The serving cells whose PUSCH DCI 0_3 gives: when it only requests CSI with `reportQuantity`
`none`, the fields of the PUSCH that would carry the report, on the scheduled cell with the
smallest index, are ignored and that PUSCH is not transmitted. -/
@[req "REQ-38214-6.1-029"]
def dci03PuschCells (ulSchIndicator : Bool) (csiRequest : Nat) (allReportsNone : Bool)
    (cells : List Nat) : List Nat :=
  if !ulSchIndicator && decide (0 < csiRequest) && allReportsNone then
    cells.filter fun c => some c != cells.min?
  else cells

/-! ### HARQ process IDs -/

/-- A cell supports 16 uplink HARQ processes, or up to 32 by capability. -/
@[req "REQ-38214-6.1-066"]
def ulHarqSupported (capability32 : Bool) (processes : Nat) : Bool :=
  decide (processes ≤ if capability32 then 32 else 16)

/-- The number of uplink HARQ processes the UE may assume at most: `nrofHARQ-ProcessesForPUSCH`,
16 without it. -/
@[req "REQ-38214-6.1-067"]
def ulHarqProcesses (configured : Option Nat) : Nat := configured.getD 16

/-- What the symbols of one PUSCH of a multi-PUSCH DCI or of one configured grant occasion
collide with. -/
structure GrantSymbols where
  /-- A DL symbol of the TDD configuration that is not indicated as SBFD. -/
  dlSymbol : Bool := false
  /-- A symbol of an SS/PBCH block of `ssb-PositionsInBurst`. -/
  ssbSymbol : Bool := false
  /-- A symbol that is not of the valid symbol type (clause 6.1.2.1a). -/
  invalidSymbolType : Bool := false
  /-- SBFD and non-SBFD symbols together (clause 6.1.2.1a). -/
  acrossSbfd : Bool := false

/-- The PUSCH is transmitted: it collides with none of these. -/
def GrantSymbols.valid (g : GrantSymbols) : Bool :=
  !(g.dlSymbol || g.ssbSymbol || g.invalidSymbolType || g.acrossSbfd)

/-- The HARQ process IDs of the PUSCHs of one DCI: the DCI value for the first one that does not
collide, then `+1` for each further one in the scheduled order, modulo
`nrofHARQ-ProcessesForPUSCH` (16 without it); a colliding PUSCH has none and does not advance
the ID. -/
@[req "REQ-38214-6.1-030" "REQ-38214-6.1-031" "REQ-38214-6.1-032"]
def multiPuschHarqIds (configured : Option Nat) : Nat → List GrantSymbols → List (Option Nat)
  | _, [] => []
  | h, g :: rest =>
    if g.valid then
      some (h % ulHarqProcesses configured) ::
        multiPuschHarqIds configured (h % ulHarqProcesses configured + 1) rest
    else none :: multiPuschHarqIds configured h rest

theorem multiPuschHarqIds_length (c : Option Nat) (h : Nat) (v : List GrantSymbols) :
    (multiPuschHarqIds c h v).length = v.length := by
  induction v generalizing h with
  | nil => rfl
  | cons a t ih =>
    unfold multiPuschHarqIds
    split <;> simp [ih]

theorem multiPuschHarqIds_lt (c : Option Nat) (h : Nat) (hn : 0 < ulHarqProcesses c)
    (v : List GrantSymbols) :
    ∀ i ∈ (multiPuschHarqIds c h v).filterMap id, i < ulHarqProcesses c := by
  induction v generalizing h with
  | nil => simp [multiPuschHarqIds]
  | cons a t ih =>
    intro i hi
    unfold multiPuschHarqIds at hi
    split at hi
    · simp only [List.filterMap_cons, id, List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact Nat.mod_lt _ hn
      · exact ih _ i hi
    · simp only [List.filterMap_cons, id] at hi
      exact ih _ i hi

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

/-- For two HARQ processes of a cell: a PUSCH scheduled by a later ending PDCCH does not start
before the end of the earlier scheduled PUSCH. With two `coresetPoolIndex` values, PDCCHs of
different pools and the out-of-order capability, it may. -/
@[req "REQ-38214-6.1-034" "REQ-38214-6.1-038"]
def inOrderOk (a b : PuschSchedule) (differentPoolsWithCapability : Bool) : Bool :=
  differentPoolsWithCapability ||
    (decide (a.pdcchEnd < b.pdcchEnd → a.puschEnd ≤ b.puschStart) &&
      decide (b.pdcchEnd < a.pdcchEnd → b.puschEnd ≤ a.puschStart))

/-- With two PDCCH candidates the later ending one defines the PDCCH end. -/
@[req "REQ-38214-6.1-035"]
def pdcchEndSymbol (e1 e2 : Nat) : Nat := max e1 e2

/-- What scheduled a PUSCH. -/
inductive PuschGrantSource where
  /-- DCI 0_0 with CRC scrambled by TC-RNTI. -/
  | dci00TcRnti
  /-- The UL grant of a random access response. -/
  | rarGrant
  /-- DCI with CRC scrambled by C-RNTI, CS-RNTI or MCS-C-RNTI. -/
  | dciCRnti
  | other
  deriving DecidableEq, Repr

/-- A new DCI for a HARQ process is not expected before the end of the last PUSCH of that
process: DCI 0_0 with TC-RNTI after a PUSCH of DCI 0_0 with TC-RNTI or of a RAR grant, a DCI
with C-RNTI, CS-RNTI or MCS-C-RNTI after a PUSCH of such a DCI. -/
@[req "REQ-38214-6.1-036" "REQ-38214-6.1-037"]
def harqReuseOk (new previous : PuschGrantSource) (dciArrival previousPuschEnd : Nat) : Bool :=
  let restricted :=
    (new == .dci00TcRnti && (previous == .dci00TcRnti || previous == .rarGrant)) ||
      (new == .dciCRnti && previous == .dciCRnti)
  !restricted || decide (previousPuschEnd ≤ dciArrival)

/-- A dynamic PUSCH overlapping a configured grant occasion starting at `j` needs `N_2`
symbols and `T_switch` between the PDCCH end `i` and `j`. -/
def dgCgGapOk (pdcchEnd cgStart n2 tSwitch : Nat) : Bool :=
  decide (pdcchEnd + 1 + n2 + tSwitch ≤ cgStart)

/-- The restriction applies unless the two PUSCHs have different priorities with the
prioritisation parameters, or are on different pools with `sTx-2Panel`. -/
@[req "REQ-38214-6.1-051" "REQ-38214-6.1-052"]
def dgCgRestrictionApplies (prioParams samePriority sTx2Panel samePool : Bool) : Bool :=
  (!prioParams || samePriority) && (!sTx2Panel || samePool)

/-- An ACK in CG-DFI terminates the repetitions starting at least `N_2` symbols after
the PDCCH end. -/
@[req "REQ-38214-6.1-055"]
def cgDfiTerminates (pdcchEnd repetitionStart n2 : Nat) : Bool :=
  decide (pdcchEnd + 1 + n2 ≤ repetitionStart)

/-- A PDCCH does not schedule a PUSCH overlapping a configured grant occasion starting at `j`
unless `N_2` symbols and `T_switch` separate the PDCCH end `i` and `j`, when the priority and
panel conditions of `dgCgRestrictionApplies` hold. -/
@[req "REQ-38214-6.1-050"]
def dgCgOverlapOk (overlapsOccasion prioParams samePriority sTx2Panel samePool : Bool)
    (pdcchEnd cgStart n2 tSwitch : Nat) : Bool :=
  !(overlapsOccasion && dgCgRestrictionApplies prioParams samePriority sTx2Panel samePool) ||
    dgCgGapOk pdcchEnd cgStart n2 tSwitch

/-- Nor a PUSCH of a HARQ process with a configured grant occasion of that process starting
after `i` closer than `N_2` symbols and `T_switch`. -/
@[req "REQ-38214-6.1-057"]
def dgCgSameHarqOk (sameHarqProcess : Bool) (pdcchEnd cgStart n2 tSwitch : Nat) : Bool :=
  !(sameHarqProcess && decide (pdcchEnd < cgStart)) || dgCgGapOk pdcchEnd cgStart n2 tSwitch

/-- The subcarrier spacing of `N_2` and of the symbol duration in these timelines: the smaller
one of the PUSCH and of the PDCCH (scheduling the PUSCH or indicating CG-DFI). -/
@[req "REQ-38214-6.1-053" "REQ-38214-6.1-056" "REQ-38214-6.1-058"]
def cgTimelineMu (muPusch muPdcch : Nat) : Nat := min muPusch muPdcch

/-! ### Spatial relation and TCI states of PUSCH -/

/-- DCI 0_0 follows the spatial relation of the lowest-ID dedicated PUCCH resource, the
relation with the lower ID when it has two. -/
@[req "REQ-38214-6.1-060" "REQ-38214-6.1-061"]
def dci00SpatialRelation (pucch : List (Nat × List Nat)) : Option Nat :=
  ((pucch.map (·.1)).min?.bind fun m => pucch.find? (·.1 == m)).bind (·.2.min?)

/-- With `enableDefaultBeamPL-ForPUSCH0-0` in connected mode, without PUCCH resources or with
none configured with a spatial relation, DCI 0_0 follows the `typeD` RS of the QCL assumption of
the CORESET with the lowest ID; of a CORESET with two TCI states the first, when
`sfnSchemePdcch` is configured and the UE supports `sfn-DefaultUL-BeamSetup-r17`.
`pucchRelations` lists the spatial relations of each PUCCH resource, `coresets` the ID and TCI
states of each CORESET. -/
@[req "REQ-38214-6.1-062" "REQ-38214-6.1-063" "REQ-38214-6.1-064" "REQ-38214-6.1-065"]
def dci00DefaultState (enabled connected : Bool) (pucchRelations : List (List Nat))
    (coresets : List (Nat × List Nat)) (sfnSchemePdcch sfnDefaultUlBeam : Bool) : Option Nat :=
  if enabled && connected && pucchRelations.all List.isEmpty then
    ((coresets.map (·.1)).min?.bind fun m => coresets.find? (·.1 == m)).bind fun c =>
      match c.2 with
      | [state] => some state
      | [first, _] => if sfnSchemePdcch && sfnDefaultUlBeam then some first else none
      | _ => none
  else none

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
@[req "REQ-38214-6.1-021"]
def puschTci (dci00 : Bool) (configured : Option PuschTciChoice) (twoPools : Bool) :
    Option PuschTciChoice :=
  if dci00 then some .first
  else configured.filter fun c => !(twoPools && c == .both)

/-- A UE with a Type 1 configured grant is expected to have `applyIndicatedTCI-State`, naming the
first, the second or both indicated states. -/
@[req "REQ-38214-6.1-022"]
def type1CgTciConfigured (applyIndicatedTciState : Option PuschTciChoice) : Bool :=
  applyIndicatedTciState.isSome

/-- With two `coresetPoolIndex` values the first and second indicated states are those of pool 0
and 1, and `applyIndicatedTCI-State` does not indicate both. -/
@[req "REQ-38214-6.1-024"]
def poolOfAppliedState : PuschTciChoice → Option Nat
  | .first => some 0
  | .second => some 1
  | .both => none

/-- A Type 1 grant of `multiPanelSchemeSDM` or `SFN` without `srs-ResourceIndicator2` and
`precodingAndNumberOfLayers2` goes with the SRS resource set of the indicated state that
applies: the first set for the first state, the second for the second. -/
@[req "REQ-38214-6.1-045"]
def multiPanelCgSrsSet (multiPanelScheme hasSecondIndication : Bool) :
    PuschTciChoice → Option (Fin 2)
  | .first => if multiPanelScheme && !hasSecondIndication then some 0 else none
  | .second => if multiPanelScheme && !hasSecondIndication then some 1 else none
  | .both => none

/-- With `both`, the first state goes with the occasions or ports of the first SRS
resource set and the second with those of the second. -/
@[req "REQ-38214-6.1-023" "REQ-38214-6.1-046"]
def puschTciOfSrsSet (choice : PuschTciChoice) (srsSet : Fin 2) : Nat :=
  match choice with
  | .first => 0
  | .second => 1
  | .both => srsSet.val

/-- The TCI states associated with one `coresetPoolIndex` do not correspond to two TAGs
(`states` lists the pool and TAG of each). -/
@[req "REQ-38214-6.1-008"]
def tagPerPoolOk (states : List (Nat × Nat)) : Bool :=
  states.all fun a => states.all fun b => a.1 != b.1 || a.2 == b.2

/-- With `tag2-Id` and a `dl-OrJointTCI-StateList` or `TCI-UL-State` list, each TCI state has a
`tag-Id-ptr` for the uplink timing, with two `coresetPoolIndex` values as with one or none. -/
@[req "REQ-38214-6.1-007" "REQ-38214-6.1-009"]
def tagPointersOk (tag2Configured tciStateList : Bool) (tagPointers : List (Option Nat)) : Bool :=
  !(tag2Configured && tciStateList) || tagPointers.all Option.isSome

/-- With `sTx-2Panel` and two `coresetPoolIndex` values: two SRS resource sets for codebook or
non-codebook use, with the same number of resources, and one PT-RS port if UL PT-RS is
configured. -/
@[req "REQ-38214-6.1-043" "REQ-38214-6.1-044" "REQ-38214-6.1-048"]
def stx2PanelConfigOk (stx2Panel twoPools : Bool) (srsSetSizes : List Nat)
    (ptrsMaxPorts : Option Nat) : Bool :=
  !(stx2Panel && twoPools) ||
    (srsSetSizes.length == 2 && (srsSetSizes.all fun a => srsSetSizes.all (· == a)) &&
      ptrsMaxPorts.all (· == 1))

/-- How a PUSCH is associated with a `coresetPoolIndex`. -/
inductive PuschPoolLink where
  /-- A Type 1 grant: by `srs-ResourceSetId`, the first or the second SRS resource set. -/
  | type1 (srsSet : Fin 2)
  /-- A DCI: by the pool of its CORESET. -/
  | dci (coresetPool : Nat)
  deriving DecidableEq, Repr

/-- The pool of an association. -/
def PuschPoolLink.pool : PuschPoolLink → Nat
  | .type1 srsSet => srsSet.val
  | .dci coresetPool => coresetPool

/-- With two SRS resource sets, `sTx-2Panel` and two pools, two PUSCHs of different pools, from
DCIs or configured grants, may overlap in time, whatever their frequency allocations; no DCI
has the SRS Resource Set Indicator field. -/
@[req "REQ-38214-6.1-040" "REQ-38214-6.1-041" "REQ-38214-6.1-042"]
def overlappingPuschAllowed (twoSrsSets stx2Panel twoPools : Bool) (first second : PuschPoolLink)
    (sriSetIndicator : Bool) : Bool :=
  twoSrsSets && stx2Panel && twoPools && first.pool != second.pool && !sriSetIndicator

/-- With `sTx-2Panel` and two pools, a UE monitoring DCI 0_2 with a single SRS resource set in
`srs-ResourceSetToAddModListDCI-0-2` monitors only CORESETs of pool 0. -/
@[req "REQ-38214-6.1-049"]
def monitoredPool (stx2Panel twoPools monitorsDci02SingleSet : Bool) (pool : Nat) : Bool :=
  !(stx2Panel && twoPools && monitorsDci02SingleSet) || pool == 0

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

/-- How a PUSCH is transmitted: on a single antenna port, or with one of the two transmission
schemes, codebook based and non-codebook based. -/
inductive PuschTransmission where
  | singlePort
  | codebookBased
  | nonCodebookBased
  deriving DecidableEq, Repr

/-- The scheme a UE is configured with by `txConfig`. -/
def TxConfig.scheme : TxConfig → PuschTransmission
  | .codebook => .codebookBased
  | .nonCodebook => .nonCodebookBased

/-- DCI 0_0 transmits on a single antenna port; DCI 0_1, 0_2 and 0_3 use the scheme of
`txConfig` and are not expected (`none`) without it. -/
@[req "REQ-38214-6.1.1-001" "REQ-38214-6.1.1-002" "REQ-38214-6.1.1-003"
  "REQ-38214-6.1.1-004"]
def puschSchemeFor (cfg : Option TxConfig) : PuschDciFormat → Option PuschTransmission
  | .f00 => some .singlePort
  | _ => cfg.map TxConfig.scheme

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
@[req "REQ-38214-6.1.1.1-052" "REQ-38214-6.1.1.1-053"]
def codebookSubsetAllowed (capability configured : CodebookSubset) : Bool :=
  decide (configured.level ≤ capability.level)

/-- With three ports only `nonCoherent`; no `partialAndNonCoherent` with at most 2 SRS
ports; only `nonCoherent` for 4 ports with `fourPortSRS-3Tx`. -/
@[req "REQ-38214-6.1.1.1-055" "REQ-38214-6.1.1.1-056"]
def codebookSubsetPortsOk (ports maxSrsPorts : Nat) (threeTx : Bool) (s : CodebookSubset) :
    Bool :=
  (ports != 3 || s == .nonCoherent) &&
    !(maxSrsPorts == 2 && s == .partialAndNonCoherent) && (!threeTx || s == .nonCoherent)

/-- The `CodebookTypeUL` values of 8 port transmission. -/
inductive CodebookTypeUl where
  | codebook1 | codebook2 | codebook3 | codebook4
  deriving DecidableEq, Repr

/-- The 8 port codebook type is one the UE reported. -/
@[req "REQ-38214-6.1.1.1-054"]
def codebookTypeAllowed (reported : List CodebookTypeUl) (c : CodebookTypeUl) : Bool :=
  reported.contains c

/-- The codebook subset of 2, 3 or 4 port transmission: `codebookSubsetDCI-0-2` for DCI 0_2,
`codebookSubset` for DCI 0_1 and 0_3. It may not exceed the capability of the UE, and with three
ports it is `nonCoherent`. -/
@[req "REQ-38214-6.1.1.1-041" "REQ-38214-6.1.1.1-042"]
def codebookSubsetSelected (format : PuschDciFormat) (ports : Nat)
    (subset subset02 capability : CodebookSubset) : Option CodebookSubset :=
  let configured := if format = .f02 then subset02 else subset
  if (ports != 3 || configured == .nonCoherent) && codebookSubsetAllowed capability configured then
    some configured
  else none

/-- The 8 port codebook of a PUSCH of DCI 0_1 or 0_2: `CodebookTypeUL`, one the UE reported. -/
@[req "REQ-38214-6.1.1.1-043"]
def codebookType8 (format : PuschDciFormat) (configured : CodebookTypeUl)
    (reported : List CodebookTypeUl) : Option CodebookTypeUl :=
  if (format = .f01 ∨ format = .f02) ∧ codebookTypeAllowed reported configured = true then
    some configured
  else none

/-- The maximum rank: `maxRankDCI-0-2` for DCI 0_2, `maxRank` for DCI 0_1 and 0_3. -/
@[req "REQ-38214-6.1.1.1-051"]
def maxRankFor (format : PuschDciFormat) (maxRank maxRank02 : Nat) : Nat :=
  if format = .f02 then maxRank02 else maxRank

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

/-- With `fullpowerMode2`: in a codebook SRS resource set with 4 port and 2 port resources and the
`partialAndNonCoherent` subset, the 2 port subset is `nonCoherent`; in a set with an 8 port
resource and a 2 or 4 port one, `codebook2` gives 2 port resources `nonCoherent` and lets the
4 port subset be `partialAndNonCoherent` or `nonCoherent`, `codebook3` gives 4 port resources
`nonCoherent`. `s` is the subset of the resource with `resourcePorts` ports. -/
@[req "REQ-38214-6.1.1.1-046" "REQ-38214-6.1.1.1-048" "REQ-38214-6.1.1.1-049"
  "REQ-38214-6.1.1.1-050"]
def fullPowerSmallSubsetOk (mode2 : Bool) (setPorts : List Nat) (cbType : Option CodebookTypeUl)
    (configured : CodebookSubset) (resourcePorts : Nat) (s : CodebookSubset) : Bool :=
  if !mode2 then true
  else if setPorts.contains 8 then
    if !(setPorts.contains 2 || setPorts.contains 4) then true
    else if resourcePorts == 2 && cbType == some .codebook2 then s == .nonCoherent
    else if resourcePorts == 4 && cbType == some .codebook2 then decide (s.level ≤ 1)
    else if resourcePorts == 4 && cbType == some .codebook3 then s == .nonCoherent
    else true
  else if setPorts.contains 4 && setPorts.contains 2 && configured == .partialAndNonCoherent &&
      resourcePorts == 2 then s == .nonCoherent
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
  "REQ-38214-6.1.1.1-067"]
def codebookSrsOk (mode2 : Bool) (maxMode2 : Nat) (ports : List Nat) : Bool :=
  !ports.isEmpty && decide (ports.length ≤ if mode2 then maxMode2 else 2) &&
    (mode2 || ports.all fun a => ports.all (· == a))

/-- With `fullpowerMode2`, a set supports 2 SRS resources, or 4 by capability. -/
@[req "REQ-38214-6.1.1.1-069"]
def mode2MaxResources (capability4 : Bool) : Nat := if capability4 then 4 else 2

/-- In mode 2 the resources of a set have at most 2 different spatial relations. -/
@[req "REQ-38214-6.1.1.1-068"]
def mode2SpatialRelationsOk (relations : List Nat) : Bool := decide (relations.eraseDups.length ≤ 2)

/-- The meaning of the `SRS resource set indicator` codepoints with two sets: `00`
first set, `01` second set, `10` both, `11` reserved. -/
inductive SrsSetUse where
  | firstSet
  | secondSet
  | bothSets
  deriving DecidableEq, Repr

/-- Codepoints of the field. -/
@[req "REQ-38214-6.1.1.1-023" "REQ-38214-6.1.1.2-018"]
def srsSetIndicator : Nat → Option SrsSetUse
  | 0 => some .firstSet
  | 1 => some .secondSet
  | 2 => some .bothSets
  | _ => none

/-- The number of SRIs and TPMIs that are used: two only for both sets. -/
@[req "REQ-38214-6.1.1.2-024"]
def srisUsed (codepoint : Nat) : Option Nat :=
  (srsSetIndicator codepoint).map fun u => if u == .bothSets then 2 else 1

/-- The multi panel schemes of PUSCH. -/
inductive PanelScheme where
  | none | sdm | sfn
  deriving DecidableEq, Repr

/-- Layers of the SRIs under `multipanelSchemeSDM` or `multipanelSchemeSFN`: with codepoint
`10` of the SRS resource set indicator, or with `srs-ResourceIndicator2`, both SRIs are used, on
stacked layers for SDM and on the same layers for SFN. With `00` or `01` the second SRI is
reserved and `11` is reserved. No SRI indicates more than `Lmax` layers. -/
@[req "REQ-38214-6.1.1.2-015" "REQ-38214-6.1.1.2-017" "REQ-38214-6.1.1.2-020"
  "REQ-38214-6.1.1.2-023"]
def multiPanelSriLayers (s : PanelScheme) (codepoint : Nat) (indicator2Provided : Bool)
    (v1 v2 lmax : Nat) : Option (List Nat × Option (List Nat)) :=
  if codepoint == 2 || indicator2Provided then
    if decide (v1 ≤ lmax) && decide (v2 ≤ lmax) then
      match s with
      | .sdm => some (List.range v1, some (List.range' v1 v2))
      | .sfn => if v1 == v2 then some (List.range v1, some (List.range v1)) else none
      | .none => none
    else none
  else if codepoint == 0 || codepoint == 1 then
    if v1 ≤ lmax then some (List.range v1, none) else none
  else none

/-- With SDM the two SRIs never share a layer. -/
theorem multiPanelSriLayers_sdm_disjoint (cp : Nat) (i2 : Bool) (v1 v2 lmax : Nat)
    (a b : List Nat) (h : multiPanelSriLayers .sdm cp i2 v1 v2 lmax = some (a, some b)) :
    ∀ l ∈ a, l ∉ b := by
  unfold multiPanelSriLayers at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      intro l h1 h2
      simp only [List.mem_range, List.mem_range'] at h1 h2
      obtain ⟨i, _, e⟩ := h2
      omega
    · simp at h
  · split at h
    · split at h
      · simp at h
      · simp at h
    · simp at h

/-- Two indicated SRIs name SRS resources with the same number of SRS antenna ports
(`nrofSRS-Ports`). -/
@[req "REQ-38214-6.1.1.1-016" "REQ-38214-6.1.1.1-026"]
def twoSriPortCountsOk (ports1 ports2 : Nat) : Bool := ports1 == ports2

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
@[req "REQ-38214-6.1.1.1-063"]
def puschAntennaPorts (indicatedResourcePorts : List (List Nat)) : List Nat :=
  indicatedResourcePorts.flatten

/-- Non-codebook PUSCH antenna ports: the SRS port of the `(i+1)`-th resource of the set is
`1000 + i`, and the PUSCH uses the ports of the indicated resources. -/
@[req "REQ-38214-6.1.1.2-040"]
def indicatedSrsAntennaPorts (indicatedPositions : List Nat) : List Nat :=
  indicatedPositions.map (1000 + ·)

/-- One-to-one mapping of the indicated SRIs to DM-RS ports and layers in increasing
order. -/
@[req "REQ-38214-6.1.1.2-039"]
def sriLayerMap (sris : List Nat) : List (Nat × Nat) := sris.zipIdx

/-- What schedules a PUSCH: a DCI format or a configured grant. -/
inductive PuschScheduling where
  | dci (f : PuschDciFormat)
  | configuredGrant
  deriving DecidableEq, Repr

/-- Non-codebook based PUSCH is scheduled by DCI 0_0 or, when at least one SRS resource is
configured in the set with usage `nonCodebook`, by DCI 0_1, 0_2, 0_3 or a configured grant. -/
@[req "REQ-38214-6.1.1.2-001" "REQ-38214-6.1.1.2-043"]
def nonCodebookSchedulable (resources : Nat) : PuschScheduling → Bool
  | .dci .f00 => true
  | _ => decide (1 ≤ resources)

/-- Where two SRIs come from: two DCI fields, or `srs-ResourceIndicator` and
`srs-ResourceIndicator2` of the configured grant. -/
inductive SriSource where
  | dciFields
  | configuredGrantIndicators
  deriving DecidableEq, Repr

/-- With `multipanelSchemeSDM` or `SFN` and two SRS resource sets, DCI 0_1 and 0_2 carry two SRI
fields and a configured grant has two SRS resource indicators. -/
@[req "REQ-38214-6.1.1.2-014"]
def multiPanelSriSource (s : PanelScheme) (sets : Nat) : PuschScheduling → Option SriSource
  | .dci .f01 | .dci .f02 => if s != .none && sets == 2 then some .dciFields else none
  | .configuredGrant => if s != .none && sets == 2 then some .configuredGrantIndicators else none
  | .dci _ => none

/-- SRS resources of a `nonCodebook` set that are transmitted simultaneously occupy the same
resource blocks. -/
@[req "REQ-38214-6.1.1.2-005"]
def simultaneousSrsRbsOk (rbSets : List (List Nat)) : Bool :=
  rbSets.all (· == rbSets.headD [])

/-- Resources of a `nonCodebook` set in one carrier do not partially overlap in time: two of
them use the same symbols or no common symbol. -/
@[req "REQ-38214-6.1.1.2-006"]
def nonCodebookSrsTimesOk (symbols : List (List Nat)) : Bool :=
  symbols.all fun a => symbols.all fun b => a == b || a.all (!b.contains ·)

/-- Non-codebook SRS resources have one port, and a set has at most 1, 2, 3, 4 or 8 of them by
capability. -/
@[req "REQ-38214-6.1.1.2-007" "REQ-38214-6.1.1.2-011"]
def nonCodebookSrsOk (maxResources : Nat) (ports : List Nat) : Bool :=
  [1, 2, 3, 4, 8].contains maxResources && decide (ports.length ≤ maxResources) && ports.all (· == 1)

/-- At most one NZP CSI-RS resource or resource set is configured for each SRS resource set with
usage `nonCodebook`; `associated` lists those of each set. -/
@[req "REQ-38214-6.1.1.2-030"]
def oneCsiRsPerSrsSet (associated : List (List Nat)) : Bool :=
  associated.all fun l => decide (l.length ≤ 1)

/-- The higher layer parameters of `SRS-ResourceSet` that name the CSI-RS to measure. -/
inductive SrsCsiRsParameter where
  | associatedCsiRs
  | associatedCsiRsSet
  deriving DecidableEq, Repr

/-- For a periodic or semi-persistent SRS resource set the CSI-RS resource is named by
`associatedCSI-RS` and a resource set by `associatedCSI-RS-Set`. -/
@[req "REQ-38214-6.1.1.2-038"]
def periodicSrsCsiRsParameter (aperiodicSrs isResourceSet : Bool) : Option SrsCsiRsParameter :=
  if aperiodicSrs then none
  else some (if isResourceSet then .associatedCsiRsSet else .associatedCsiRs)

/-- With `txConfig` `nonCodebook` in SBFD operation, every SRS resource set has an associated
CSI-RS. -/
@[req "REQ-38214-6.1.1.3-003"]
def sbfdAssociatedCsiRsOk (cfg : TxConfig) (associated : List (Option Nat)) : Bool :=
  cfg != .nonCodebook || associated.all (·.isSome)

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

/-- Aperiodic SRS with aperiodic CSI-RS: the CSI-RS is present when the SRS request is not `00`
and not used across carriers or BWPs; a request other than `00` is not expected with a minimum
scheduling offset above 0, and no `typeD` TCI state is configured. -/
@[req "REQ-38214-6.1.1.2-034" "REQ-38214-6.1.1.2-035" "REQ-38214-6.1.1.2-037"]
def aperiodicCsiRsForSrs (srsRequest : Nat) (crossScheduling : Bool) (k0Min : Nat)
    (typeDStates : Bool) : Option Bool :=
  if typeDStates then none
  else if srsRequest != 0 && decide (0 < k0Min) then none
  else some (srsRequest != 0 && !crossScheduling)

/-- The CSI-RS of an aperiodic SRS is in the slot of the SRS request field. -/
@[req "REQ-38214-6.1.1.2-036"]
def aperiodicCsiRsSlotOk (csiRsSlot srsRequestSlot : Nat) : Bool := csiRsSlot == srsRequestSlot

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

/-- With `sbfd-Config2-Transmission` the SRI applies to the sets of both symbol types, otherwise
to the sets of the symbol type of the PUSCH. -/
@[req "REQ-38214-6.1.1.3-008" "REQ-38214-6.1.1.3-016"]
def sriApplicableSets (config2 : Bool) (sets : List (Nat × SymbolType)) (t : SymbolType) :
    List Nat :=
  if config2 then sets.map (·.1) else srsSetOfType sets t

/-- With `sbfd-Config2-Transmission` and one SRS resource in the sets of each type, the SRI field
is absent. -/
@[req "REQ-38214-6.1.1.3-021"]
def sriFieldPresent (config2 : Bool) (sbfdResources nonSbfdResources : Nat) : Bool :=
  !config2 || !(sbfdResources == 1 && nonSbfdResources == 1)

/-- A Type 1 grant expects neither `srs-ResourceSetId` with `srs-ResourceIndicator2`, nor
`precodingAndNumberOfLayers2` with codebook transmission. -/
@[req "REQ-38214-6.1.1.3-001" "REQ-38214-6.1.1.3-002"]
def type1GrantOk (setId sri2 precoding2 : Bool) (cfg : TxConfig) : Bool :=
  !(setId && sri2) && !(cfg == .codebook && precoding2)

/-! ### Checks -/

#guard multiPuschHarqIds none 14 [{}, { dlSymbol := true }, {}, {}] =
  [some 14, none, some 15, some 0]
#guard dci00SpatialRelation [(3, [7, 4]), (1, [9, 2])] = some 2
#guard sriTransmission [1, 5, 9] [8, 6] = some 5
#guard srisUsed 2 = some 2 && srisUsed 3 = none
#guard multiPanelSriLayers .sdm 2 false 2 1 2 = some ([0, 1], some [2])
#guard multiPanelSriLayers .sfn 2 false 2 2 2 = some ([0, 1], some [0, 1])
#guard multiPanelSriLayers .sdm 1 false 2 0 2 = some ([0, 1], none)
#guard multiPanelSriLayers .sdm 3 false 1 1 2 = none
#guard nonCodebookSrsTimesOk [[12], [12], [13]] && !nonCodebookSrsTimesOk [[12, 13], [13]]
#guard indicatedSrsAntennaPorts [0, 2] = [1000, 1002]

end FiveGLean.TS38214
