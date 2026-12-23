/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.10.3: DRB establishment and modification in dual connectivity

The actions on PDCP and RLC entities as a function of the current DRB type and
of the received entries. The security configuration of a type change is in
`DrbType.lean`.
-/

namespace FiveGLean.TS36331.DrbDc

/-- A cell group. -/
inductive Group
  | mcg
  | scg
  deriving Repr, DecidableEq

/-- An action on the entities of one DRB. `secondary` marks the second RLC
entity of PDCP duplication; an RLC action includes its DTCH logical channel. -/
inductive Act
  | establishPdcp (security : Group)
  | reconfigurePdcp
  | establishRlc (g : Group) (secondary : Bool)
  | reconfigureRlc (g : Group) (secondary : Bool)
  | releaseRlc (g : Group) (secondary : Bool)
  /-- The secondary bearer is associated with the E-UTRA PDCP entity. -/
  | associateEutraPdcp
  | indicateEstablished
  deriving Repr, DecidableEq

/-- `rlc-BearerConfigSecondary`. -/
inductive Secondary
  | release
  | setup
  deriving Repr, DecidableEq

/-- Which of the optional configurations the received entries of the DRB
contain: `pdcp-Config`, the MCG `rlc-Config` or `logicalChannelConfig`, and the
SCG `rlc-ConfigSCG` or `logicalChannelConfigSCG`. A reconfiguration only
happens for what is included. -/
structure Included where
  pdcpConfig : Bool := true
  mcgRlc : Bool := true
  scgRlc : Bool := true

/-- Reconfigure the PDCP entity if `pdcp-Config` is included. -/
def pdcpStep (i : Included) : List Act := if i.pdcpConfig then [.reconfigurePdcp] else []

/-- Reconfigure the primary MCG RLC entity or DTCH if included. -/
def mcgStep (i : Included) : List Act :=
  if i.mcgRlc then [.reconfigureRlc .mcg false] else []

/-- Reconfigure the primary SCG RLC entity or DTCH if included. -/
def scgStep (i : Included) : List Act :=
  if i.scgRlc then [.reconfigureRlc .scg false] else []

/-- The secondary RLC entity: released, established and associated with the
E-UTRA PDCP entity when there is none, else reconfigured. -/
def secondary (g : Group) (present : Bool) : Option Secondary → List Act
  | none => []
  | some .release => [.releaseRlc g true]
  | some .setup =>
    if present then [.reconfigureRlc g true] else [.establishRlc g true, .associateEutraPdcp]

/-- A new secondary RLC bearer is always associated with the PDCP entity. -/
theorem secondary_associated (g : Group) :
    .associateEutraPdcp ∈ secondary g false (some .setup) := by
  simp [secondary]

/-- The type of a configured DRB. -/
inductive Kind
  | split
  | scg
  | mcg
  deriving Repr, DecidableEq

/-- What a reconfiguration asks for one configured DRB. -/
structure Change where
  /-- The current type of the DRB. -/
  kind : Kind
  /-- Its entry of `drb-ToAddModList` has `drb-TypeChange` set to `toMCG`. -/
  toMcg : Bool := false
  /-- `drb-ToAddModListSCG` includes it. -/
  inScgList : Bool := false
  /-- The `drb-Type` of that entry. -/
  drbType : Option Kind := none
  deriving Repr, DecidableEq

/-- A step of the DC specific establishment of a new DRB. -/
inductive DcStep
  | establishPdcp (security : Group)
  | establishRlc (g : Group) (secondary : Bool)
  /-- The secondary bearer is associated with the E-UTRA PDCP entity. -/
  | associateEutraPdcp
  /-- Upper layers hear of the DRB and its `eps-BearerIdentity`. -/
  | indicate (epsBearerIdentity : Nat)
  deriving Repr, DecidableEq

/-- A new DRB that `drb-ToAddModList` also lists is added as a split DRB. -/
@[req "REQ-36331-5.3.10.3-022" "REQ-36331-5.3.10.3-023" "REQ-36331-5.3.10.3-024"]
def establishSplit (inMcgList : Bool) : List DcStep :=
  if inMcgList then
    [.establishPdcp .mcg, .establishRlc .mcg false, .establishRlc .scg false]
  else []

/-- Otherwise it is an SCG DRB, with its optional secondary RLC bearer. -/
@[req "REQ-36331-5.3.10.3-025" "REQ-36331-5.3.10.3-026" "REQ-36331-5.3.10.3-027"]
def establishScg (inMcgList dup : Bool) : List DcStep :=
  if inMcgList then []
  else [.establishPdcp .scg, .establishRlc .scg false] ++
    (if dup then [.establishRlc .scg true, .associateEutraPdcp] else [])

/-- The DC specific establishment of a DRB listed in `drb-ToAddModListSCG`
that is not part of the configuration. -/
@[req "REQ-36331-5.3.10.3-028"]
def establishDc (inMcgList dup : Bool) (epsBearerIdentity : Nat) : List DcStep :=
  establishSplit inMcgList ++ establishScg inMcgList dup ++ [.indicate epsBearerIdentity]

/-- A split DRB changed to MCG: the SCG RLC goes, the MCG side is reconfigured. -/
@[req "REQ-36331-5.3.10.3-029" "REQ-36331-5.3.10.3-030" "REQ-36331-5.3.10.3-031"
  "REQ-36331-5.3.10.3-032"]
def splitToMcg (c : Change) (i : Included) (setupSecondary : Bool) : List Act :=
  if c.kind = .split ∧ c.toMcg = true then
    .releaseRlc .scg false :: (pdcpStep i ++ mcgStep i ++
      (if setupSecondary then [.establishRlc .mcg true, .associateEutraPdcp] else []))
  else []

/-- A split DRB that stays split. -/
@[req "REQ-36331-5.3.10.3-033" "REQ-36331-5.3.10.3-034" "REQ-36331-5.3.10.3-035"]
def reconfigureSplit (c : Change) (i : Included) : List Act :=
  if c.kind = .split ∧ c.toMcg = false then pdcpStep i ++ mcgStep i ++ scgStep i else []

/-- SCG DRB to MCG: after the move, the MCG RLC and its secondary. -/
@[req "REQ-36331-5.3.10.3-038" "REQ-36331-5.3.10.3-039" "REQ-36331-5.3.10.3-040"
  "REQ-36331-5.3.10.3-041"]
def scgToMcgRlc (c : Change) (i : Included) (present : Bool) (s : Option Secondary) :
    List Act :=
  if c.kind = .scg ∧ c.toMcg = true then mcgStep i ++ secondary .mcg present s else []

/-- The secondary SCG RLC bearer of an SCG DRB that stays in the SCG. -/
@[req "REQ-36331-5.3.10.3-044" "REQ-36331-5.3.10.3-045" "REQ-36331-5.3.10.3-046"]
def secondaryScg (c : Change) (present : Bool) (s : Option Secondary) : List Act :=
  if c.kind = .scg ∧ c.toMcg = false ∧ c.inScgList = true then secondary .scg present s else []

/-- An SCG DRB that stays in the SCG. -/
@[req "REQ-36331-5.3.10.3-042" "REQ-36331-5.3.10.3-043"]
def reconfigureScg (c : Change) (i : Included) (present : Bool) (s : Option Secondary) :
    List Act :=
  if c.kind = .scg ∧ c.toMcg = false ∧ c.inScgList = true then
    pdcpStep i ++ scgStep i ++ secondaryScg c present s
  else []

/-- MCG to split: the MCG secondary may be released, an SCG RLC is added. -/
@[req "REQ-36331-5.3.10.3-047" "REQ-36331-5.3.10.3-048" "REQ-36331-5.3.10.3-049"
  "REQ-36331-5.3.10.3-050"]
def mcgToSplit (c : Change) (i : Included) (releaseSecondary : Bool) : List Act :=
  if c.kind = .mcg ∧ c.inScgList = true ∧ c.drbType = some .split then
    pdcpStep i ++ mcgStep i ++
      (if releaseSecondary then [.releaseRlc .mcg true] else []) ++ [.establishRlc .scg false]
  else []

/-- MCG to SCG: after the move, the SCG RLC and its secondary. -/
@[req "REQ-36331-5.3.10.3-053" "REQ-36331-5.3.10.3-054" "REQ-36331-5.3.10.3-055"
  "REQ-36331-5.3.10.3-056"]
def mcgToScgRlc (c : Change) (i : Included) (present : Bool) (s : Option Secondary) : List Act :=
  if c.kind = .mcg ∧ c.inScgList = true ∧ c.drbType = some .scg then
    scgStep i ++ secondary .scg present s
  else []

/-- A split DRB that moves to the MCG keeps no SCG entity. -/
theorem splitToMcg_no_scg_left (i : Included) (dup : Bool) :
    Act.establishRlc .scg false ∉ splitToMcg { kind := .split, toMcg := true } i dup ∧
      Act.releaseRlc .scg false ∈ splitToMcg { kind := .split, toMcg := true } i dup := by
  rcases i with ⟨p, m, s⟩
  cases p <;> cases m <;> cases s <;> cases dup <;> decide

end FiveGLean.TS36331.DrbDc
