/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.CsiPart2

/-!
# TS 38.214 clause 5.2.4: CSI reporting on PUCCH and CSI acquisition for a candidate cell

* The CSI contents each PUCCH format and time-domain behaviour supports.
* Activation of semi-persistent reporting and its suspension with the BWP.
* The configuration a UE expects from `ltm-CSI-ReportConfig` and `earlyCSI-Acquisition`.
* The PUSCH carrying the CSI report after a cell switch.
-/

namespace FiveGLean.TS38214.CsiPucch

/-! ### Formats and contents -/

/-- PUCCH formats used for CSI. -/
inductive Format where
  | f2 | f3 | f4
  deriving DecidableEq, Repr

/-- The CSI contents of a PUCCH report. -/
inductive CsiContent where
  /-- Type I or refined Type I, wideband. -/
  | typeIWideband
  /-- Type I or refined Type I, sub-band. -/
  | typeISubband
  /-- Part 1 of a Type II report. -/
  | typeIIPart1
  /-- A full Type II report. -/
  | typeIIFull
  deriving DecidableEq, Repr

/-- Contents of periodic CSI reporting on PUCCH formats 2, 3 and 4. -/
@[req "REQ-38214-5.2.4-004"]
def periodicSupports (c : CsiContent) : Bool := c == .typeIWideband

/-- Contents of semi-persistent CSI reporting on PUCCH; Type II Part 1 on formats 3 and 4 needs
the capability `type2-SP-CSI-Feedback-LongPUCCH`. -/
@[req "REQ-38214-5.2.4-007" "REQ-38214-5.2.4-008" "REQ-38214-5.2.4-009"
  "REQ-38214-5.2.4-022"]
def semiPersistentSupports (f : Format) (type2Capability : Bool) : CsiContent → Bool
  | .typeIWideband => true
  | .typeISubband => f != .f2
  | .typeIIPart1 => f != .f2 && type2Capability
  | .typeIIFull => false

/-- A semi-persistent report on format 3 or 4 never carries Part 2 of a Type II report. -/
theorem semiPersistent_no_full_type2 (f : Format) (c : Bool) :
    semiPersistentSupports f c .typeIIFull = false := rfl

/-- On formats 3 and 4 a semi-persistent Type II report consists of Part 1 alone: the parts
that are sent. -/
@[req "REQ-38214-5.2.4-021"]
def semiPersistentTypeIIParts (f : Format) (type2Capability : Bool) : List Nat :=
  if semiPersistentSupports f type2Capability .typeIIPart1 then [1] else []

/-- The wideband Type I payload is zero padded to one size, so that it is the same on format 2
and on formats 3 and 4 whatever RI and CRI are reported. -/
@[req "REQ-38214-5.2.4-010"]
def widebandPayload (_format : Format) (size : Nat) (bits : List Bool) : List Bool :=
  CsiPart2.padPart1 size bits

theorem length_widebandPayload (f : Format) (size : Nat) (bits : List Bool)
    (h : bits.length ≤ size) : (widebandPayload f size bits).length = size :=
  CsiPart2.length_padPart1 size bits h

/-- Sub-band Type I reporting on formats 3 and 4 splits the payload into two parts; wideband
reports have one, with the same payload in every format. -/
@[req "REQ-38214-5.2.4-012"]
def pucchParts : CsiContent → Nat
  | .typeISubband => 2
  | _ => 1

/-- A configuration with two resource groups and `N` pairs can only be wideband with
`csi-ReportMode = 'Mode1'` and `numberOfSingleTRP-CSI-Mode1 = X = 0`. -/
@[req "REQ-38214-5.2.4-011"]
def pairsWidebandAllowed (mode1 : Bool) (x : Nat) : Bool := mode1 && x == 0

/-- Part 1 for each sub-configuration: its RI, CRI and first codeword CQI, each if reported. -/
@[req "REQ-38214-5.2.4-017"]
def subConfigPart1 (subs : List (Bool × Bool × Bool)) : List (List CsiField) :=
  subs.map fun s => (typeIParts s.1 s.2.1 s.2.2 false false 0).1

/-- Part 2 of a sub-band report with sub-configurations or with `M` CRIs: one set for each. -/
@[req "REQ-38214-5.2.4-018" "REQ-38214-5.2.4-020"]
def perSetPart2 (sets : List CsiPart2.ReportedSet) : List (List CsiField) :=
  CsiPart2.part2Sets sets

/-- Semi-persistent reporting on PUCCH takes place while active and the configured BWP is the
active one; otherwise it is suspended. -/
@[req "REQ-38214-5.2.4-025"]
def semiPersistentReports (activated deactivated : Bool) (configuredBwp activeBwp : Nat) : Bool :=
  activated && !deactivated && configuredBwp == activeBwp

/-! ### CSI acquisition for a candidate or target cell -/

/-- The resource set of `ltm-ResourcesForChannelMeasurement`: `Z ≥ 1` NZP CSI-RS resource
indices and as many candidate ids, each id being that of the resource at its place. -/
@[req "REQ-38214-5.2.4-041"]
def ltmResourceList (resources candidates : List Nat) : Option (List (Nat × Nat)) :=
  if 1 ≤ resources.length && resources.length == candidates.length then
    some (resources.zip candidates)
  else none

/-- The resources for channel and for interference measurement: with two Resource Settings the
NZP CSI-RS of the first and the CSI-IM of the second, with one the same for both. -/
@[req "REQ-38214-5.2.4-039"]
def measurementResources (first : List Nat) (second : Option (List Nat)) : List Nat × List Nat :=
  (first, second.getD first)

/-- With two Resource Settings too, at most 128 NZP CSI-RS ports are expected. -/
@[req "REQ-38214-5.2.4-040"]
def twoSettingPortsAllowed (settings nzpPorts : Nat) : Bool :=
  settings != 2 || decide (nzpPorts ≤ 128)

/-- The configuration of `ltm-CSI-ReportConfig` or `earlyCSI-Acquisition`. -/
structure AcquisitionConfig where
  /-- Number of resource settings. -/
  settings : Nat
  /-- NZP CSI-RS ports in the channel measurement resource set. -/
  nzpPorts : Nat
  /-- NZP CSI-RS resources measured for channel measurement. -/
  nzpResources : Nat
  /-- CSI-IM resources, when a second setting is configured. -/
  imResources : Nat
  widebandCqi : Bool
  widebandPmi : Bool
  typeISinglePanel : Bool
  criRiPmiCqi : Bool
  deriving DecidableEq, Repr

/-- The configuration a UE expects. -/
@[req "REQ-38214-5.2.4-036" "REQ-38214-5.2.4-038" "REQ-38214-5.2.4-044"
  "REQ-38214-5.2.4-045"]
def AcquisitionConfig.valid (c : AcquisitionConfig) : Bool :=
  (c.settings == 1 || c.settings == 2) && decide (c.nzpPorts ≤ 128) &&
    (c.settings == 1 || c.nzpResources == c.imResources) &&
    c.widebandCqi && c.widebandPmi && c.typeISinglePanel && c.criRiPmiCqi

theorem valid_fields (c : AcquisitionConfig) (h : c.valid = true) :
    c.nzpPorts ≤ 128 ∧ c.widebandCqi = true ∧ c.widebandPmi = true ∧
      c.typeISinglePanel = true := by
  unfold AcquisitionConfig.valid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_, hp⟩, _⟩, hcqi⟩, hpmi⟩, hcb⟩, _⟩ := h
  exact ⟨hp, hcqi, hpmi, hcb⟩

theorem valid_im (c : AcquisitionConfig) (h : c.valid = true) (h2 : c.settings = 2) :
    c.nzpResources = c.imResources ∧ c.criRiPmiCqi = true := by
  unfold AcquisitionConfig.valid at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨_, him⟩, _⟩, _⟩, _⟩, hq⟩ := h
  rcases him with h1 | h1
  · omega
  · exact ⟨h1, hq⟩

/-- The report fields a UE expects: wideband CQI and PMI, the Type I single panel codebook and
`cri-RI-PMI-CQI`. -/
@[req "REQ-38214-5.2.4-046" "REQ-38214-5.2.4-047" "REQ-38214-5.2.4-048" "REQ-38214-5.2.4-049"]
def reportFieldsExpected (c : AcquisitionConfig) : Bool :=
  c.widebandCqi && c.widebandPmi && c.typeISinglePanel && c.criRiPmiCqi

/-- The NZP CSI-RS resources of the candidate under which the report setting is configured: those
whose candidate id equals it. -/
@[req "REQ-38214-5.2.4-042"]
def candidateResources (resources : List (Nat × Nat)) (candidate : Nat) : List Nat :=
  (resources.filter (fun r => r.2 == candidate)).map Prod.fst

/-- The CSI-IM resource associated with each channel measurement resource, by order. -/
@[req "REQ-38214-5.2.4-043"]
def imAssociation (nzp im : List Nat) : List (Nat × Nat) := nzp.zip im

theorem length_imAssociation (nzp im : List Nat) (h : nzp.length = im.length) :
    (imAssociation nzp im).length = nzp.length := by
  unfold imAssociation
  rw [List.length_zip, ← h, Nat.min_self]

/-! ### The PUSCH with the report after the switch -/

/-- How the UE accesses the candidate or target cell. -/
inductive Access where
  | rachLess
  | contentionFree
  | contentionBased
  deriving DecidableEq, Repr

/-- The kind of the first PUSCH that carries the report. -/
inductive PuschKind where
  | dynamicOrConfigured
  | rarOrMsgA
  | afterContentionResolution
  deriving DecidableEq, Repr

@[req "REQ-38214-5.2.4-052" "REQ-38214-5.2.4-053"]
def reportPusch : Access → PuschKind
  | .rachLess => .dynamicOrConfigured
  | .contentionFree => .rarOrMsgA
  | .contentionBased => .afterContentionResolution

/-- After a switch command or a reconfiguration with sync the UE measures and reports to the new
cell; before it only with the capability. -/
@[req "REQ-38214-5.2.4-057"]
def mayMeasure (switched capabilityBefore : Bool) : Bool := switched || capabilityBefore

/-- What the response of a contention-based random access gives: a downlink assignment whose
PDSCH is acknowledged in some slot, or an uplink grant for a PUSCH. -/
inductive ContentionResponse where
  | dlAssignment (ackSlot : Nat)
  | ulGrant (puschSlot : Nat)
  deriving DecidableEq, Repr

/-- The slot of the PUSCH with the report after a contention-based access: the first dynamic or
configured grant PUSCH after the HARQ-ACK, or the first PUSCH the response itself schedules. -/
@[req "REQ-38214-5.2.4-054"]
def contentionBasedPusch (grantPuschs : List Nat) : ContentionResponse → Option Nat
  | .dlAssignment ack => (grantPuschs.filter fun s => ack < s).min?
  | .ulGrant s => some s

/-- After an LTM cell switch command or a reconfiguration with sync, with the acquisition
configured, the report goes to the candidate or target cell. -/
@[req "REQ-38214-5.2.4-050" "REQ-38214-5.2.4-051"]
def reportDestination (switchReceived acquisitionConfigured : Bool) (cell : Nat) : Option Nat :=
  if switchReceived && acquisitionConfigured then some cell else none

/-- With repetition, only the first (type A) or first actual (type B) repetition carries the
report. -/
@[req "REQ-38214-5.2.4-055"]
def carriesReport (repetition : Nat) : Bool := repetition == 0

/-- Without a valid CSI the report contains the lowest CQI index. -/
@[req "REQ-38214-5.2.4-056"]
def reportedCqi (valid : Option Nat) : Nat := valid.getD 0

end FiveGLean.TS38214.CsiPucch
