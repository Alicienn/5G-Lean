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

/-- The secondary RLC entity: released, established when there is none, else
reconfigured. -/
def secondary (g : Group) (present : Bool) : Option Secondary → List Act
  | none => []
  | some .release => [.releaseRlc g true]
  | some .setup => [if present then .reconfigureRlc g true else .establishRlc g true]

theorem secondary_setup_once (g : Group) (p : Bool) :
    (secondary g p (some .setup)).length = 1 := by
  simp [secondary]

/-- DC specific establishment: a split DRB when `drb-ToAddModList` also lists
it, else an SCG DRB. -/
@[req "REQ-36331-5.3.10.3-022" "REQ-36331-5.3.10.3-023" "REQ-36331-5.3.10.3-024"]
def establishSplit : List Act :=
  [.establishPdcp .mcg, .establishRlc .mcg false, .establishRlc .scg false,
    .indicateEstablished]

/-- The SCG DRB, with its optional secondary RLC bearer. -/
@[req "REQ-36331-5.3.10.3-025" "REQ-36331-5.3.10.3-026" "REQ-36331-5.3.10.3-027"
  "REQ-36331-5.3.10.3-028"]
def establishScg (dup : Bool) : List Act :=
  [.establishPdcp .scg, .establishRlc .scg false] ++
    (if dup then [.establishRlc .scg true] else []) ++ [.indicateEstablished]

/-- Split to MCG: the SCG RLC goes, the MCG side is reconfigured. -/
@[req "REQ-36331-5.3.10.3-029" "REQ-36331-5.3.10.3-030" "REQ-36331-5.3.10.3-031"
  "REQ-36331-5.3.10.3-032"]
def splitToMcg (i : Included) (dup : Bool) : List Act :=
  .releaseRlc .scg false :: (pdcpStep i ++ mcgStep i ++
    (if dup then [.establishRlc .mcg true] else []))

/-- A split DRB that stays split. -/
@[req "REQ-36331-5.3.10.3-033" "REQ-36331-5.3.10.3-034" "REQ-36331-5.3.10.3-035"]
def reconfigureSplit (i : Included) : List Act := pdcpStep i ++ mcgStep i ++ scgStep i

/-- SCG DRB to MCG: after the move, the MCG RLC and its secondary. -/
@[req "REQ-36331-5.3.10.3-038" "REQ-36331-5.3.10.3-039" "REQ-36331-5.3.10.3-040"
  "REQ-36331-5.3.10.3-041"]
def scgToMcgRlc (i : Included) (present : Bool) (s : Option Secondary) : List Act :=
  mcgStep i ++ secondary .mcg present s

/-- The secondary SCG RLC bearer of an SCG DRB that stays in the SCG. -/
@[req "REQ-36331-5.3.10.3-044" "REQ-36331-5.3.10.3-045" "REQ-36331-5.3.10.3-046"]
def secondaryScg (present : Bool) (s : Option Secondary) : List Act := secondary .scg present s

/-- An SCG DRB that stays in the SCG. -/
@[req "REQ-36331-5.3.10.3-042" "REQ-36331-5.3.10.3-043"]
def reconfigureScg (i : Included) (present : Bool) (s : Option Secondary) : List Act :=
  pdcpStep i ++ scgStep i ++ secondaryScg present s

/-- MCG to split: the MCG secondary may be released, an SCG RLC is added. -/
@[req "REQ-36331-5.3.10.3-047" "REQ-36331-5.3.10.3-048" "REQ-36331-5.3.10.3-049"
  "REQ-36331-5.3.10.3-050"]
def mcgToSplit (i : Included) (releaseSecondary : Bool) : List Act :=
  pdcpStep i ++ mcgStep i ++
    (if releaseSecondary then [.releaseRlc .mcg true] else []) ++ [.establishRlc .scg false]

/-- MCG to SCG: after the move, the SCG RLC and its secondary. -/
@[req "REQ-36331-5.3.10.3-053" "REQ-36331-5.3.10.3-054" "REQ-36331-5.3.10.3-055"
  "REQ-36331-5.3.10.3-056"]
def mcgToScgRlc (i : Included) (present : Bool) (s : Option Secondary) : List Act :=
  scgStep i ++ secondary .scg present s

/-- A split DRB that moves to the MCG keeps no SCG entity. -/
theorem splitToMcg_no_scg_left (i : Included) (dup : Bool) :
    Act.establishRlc .scg false ∉ splitToMcg i dup ∧
      Act.releaseRlc .scg false ∈ splitToMcg i dup := by
  rcases i with ⟨p, m, s⟩
  cases p <;> cases m <;> cases s <;> cases dup <;> decide

end FiveGLean.TS36331.DrbDc
