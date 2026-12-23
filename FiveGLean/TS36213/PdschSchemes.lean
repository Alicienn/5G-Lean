/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.Common

/-!
# TS 36.213 clause 7.1: PDSCH transmission schemes and DCI combinations

Which transmission scheme a PDSCH uses is decided by the RNTI of the control channel, the
channel (PDCCH, EPDCCH, MPDCCH or SPDCCH), the DCI format, the search space and, for C-RNTI
and SPS C-RNTI, the transmission mode (Tables 7.1-1 to 7.1-9). The schemes themselves and the
precoding of TS 36.211 a UE may assume are in clauses 7.1.1 to 7.1.5B.
-/

namespace FiveGLean.TS36213.Pdsch

/-- The DCI formats that carry downlink assignments. -/
inductive DlFormat where
  | f1 | f1A | f1B | f1C | f1D | f2 | f2A | f2B | f2C | f2D
  | f6_1A | f6_1B | f6_2
  | f7_1A | f7_1B | f7_1C | f7_1D | f7_1E | f7_1F | f7_1G
deriving DecidableEq, Repr

/-- Search spaces of the combination tables. -/
inductive SearchSpace where
  | common
  | ueSpecific
  | type0Common
  | type1Common
  | type1ACommon
  | type2Common
  | type2ACommon
deriving DecidableEq, Repr

/-- The transmission schemes of clauses 7.1.1 to 7.1.5B. -/
inductive Scheme where
  | singlePort (ports : List Nat)
  | txDiversity (ports : List Nat)
  | largeDelayCdd
  | closedLoop
  | closedLoopOneLayer
  | muMimo
  | dualLayer
  | upTo8Layers (maxLayers : Nat)
deriving DecidableEq, Repr

/-- The scheme that follows the number of PBCH antenna ports: port 0 when there is one,
transmit diversity otherwise. -/
def cellScheme (pbchOnePort : Bool) : Scheme :=
  if pbchOnePort then .singlePort [0] else .txDiversity [0]

/-! ### The precoding a UE may assume (clauses 7.1.1 to 7.1.5B) -/

/-- The TS 36.211 clause that describes the eNB transmission a UE may assume. -/
@[req "REQ-36213-7.1.1-001" "REQ-36213-7.1.2-001" "REQ-36213-7.1.3-001" "REQ-36213-7.1.4-001"]
def precodingClause : Scheme → String
  | .singlePort _ => "6.3.4.1"
  | .txDiversity _ => "6.3.4.3"
  | .largeDelayCdd => "6.3.4.2.2"
  | .closedLoop | .closedLoopOneLayer | .muMimo => "6.3.4.2.1"
  | .dualLayer | .upTo8Layers _ => "6.3.4.4"

/-- The layers and antenna ports a UE may assume: one layer for multi-user MIMO, two layers on
ports 7 and 8 for dual layer transmission, up to 8 on ports 7 to 14 for the up to 8 layer
scheme. -/
@[req "REQ-36213-7.1.5-001" "REQ-36213-7.1.5A-001" "REQ-36213-7.1.5B-001"]
def layersAndPorts : Scheme → Nat × List Nat
  | .singlePort p => (1, p)
  | .txDiversity p => (1, p)
  | .muMimo => (1, [])
  | .dualLayer => (2, [7, 8])
  | .upTo8Layers n => (min n 8, (List.range (min n 8)).map (7 + ·))
  | .closedLoopOneLayer => (1, [])
  | .largeDelayCdd | .closedLoop => (4, [])

/-- The up to 8 layer scheme stays within antenna ports 7 to 14. -/
theorem upTo8Layers_ports (n p : Nat) (h : p ∈ (layersAndPorts (.upTo8Layers n)).2) :
    7 ≤ p ∧ p ≤ 14 := by
  simp only [layersAndPorts, List.mem_map, List.mem_range] at h
  obtain ⟨k, hk, rfl⟩ := h
  omega

/-! ### SI, paging, random access and group RNTIs -/

/-- A row of a combination table: DCI format, search space and allowed schemes. -/
structure Combination where
  format : DlFormat
  space : SearchSpace
  schemes : List Scheme
deriving DecidableEq, Repr

/-- The rows of PDCCH formats 1C and 1A in the common search space, both with the cell
specific scheme (Tables 7.1-1, 7.1-2, 7.1-3 and 7.1-4). -/
def commonPdcch (pbchOnePort : Bool) : List Combination :=
  [⟨.f1C, .common, [cellScheme pbchOnePort]⟩, ⟨.f1A, .common, [cellScheme pbchOnePort]⟩]

/-- SI-RNTI: Table 7.1-1. -/
@[req "REQ-36213-7.1-021"]
def siPdcch (onePort : Bool) : List Combination := commonPdcch onePort

/-- SI of a BL/CE UE: PDSCH by SI-RNTI follows Table 7.1-1A. -/
@[req "REQ-36213-7.1-023"]
def siBlCeScheme (onePort : Bool) : Scheme := cellScheme onePort

/-- SI-RNTI on MPDCCH with `ce-ETWS-CMAS-RxInConn`: Table 7.1-1B. -/
@[req "REQ-36213-7.1-024"]
def siMpdcch : List (DlFormat × SearchSpace) := [(.f6_1A, .type0Common), (.f6_1B, .type0Common)]

/-- P-RNTI: Table 7.1-2 and, on MPDCCH, Table 7.1-2A. -/
@[req "REQ-36213-7.1-025"]
def pagingPdcch (onePort : Bool) : List Combination := commonPdcch onePort

/-- See `pagingPdcch`. -/
@[req "REQ-36213-7.1-026"]
def pagingMpdcch (onePort : Bool) : List Combination :=
  [⟨.f6_2, .type1Common, [cellScheme onePort]⟩]

/-- RA-RNTI: Table 7.1-3. -/
@[req "REQ-36213-7.1-027"]
def raPdcch (onePort : Bool) : List Combination := commonPdcch onePort

/-- RA-RNTI on MPDCCH: Table 7.1-3A. -/
@[req "REQ-36213-7.1-028"]
def raMpdcch (onePort : Bool) : List Combination :=
  [⟨.f6_1A, .type2Common, [cellScheme onePort]⟩, ⟨.f6_1B, .type2Common, [cellScheme onePort]⟩]

/-- G-RNTI or SC-RNTI: Table 7.1-4. -/
@[req "REQ-36213-7.1-029"]
def groupPdcch (onePort : Bool) : List Combination := commonPdcch onePort

/-- SC-N-RNTI: Table 7.1-4A, DCI format 1C in the common search space (no PDSCH). -/
@[req "REQ-36213-7.1-030"]
def scNotificationPdcch : List (DlFormat × SearchSpace) := [(.f1C, .common)]

/-- SC-RNTI on MPDCCH: Table 7.1-4B. -/
@[req "REQ-36213-7.1-031"]
def scMpdcch (onePort : Bool) : List Combination :=
  [⟨.f6_2, .type1ACommon, [cellScheme onePort]⟩]

/-- G-RNTI on MPDCCH: Table 7.1-4C. -/
@[req "REQ-36213-7.1-032"]
def groupMpdcch (onePort : Bool) : List Combination :=
  [⟨.f6_1A, .type2ACommon, [cellScheme onePort]⟩, ⟨.f6_1B, .type2ACommon, [cellScheme onePort]⟩]

/-- On an MBMS dedicated carrier with two SI-RNTI values the SI procedure is applied for each
of them. -/
@[req "REQ-36213-7.1-022"]
def siRntisToProcess (mbmsDedicated : Bool) (first second : Nat) : List Nat :=
  if mbmsDedicated then [first, second] else [first]

/-! ### C-RNTI (Tables 7.1-5 to 7.1-5C) -/

/-- What the C-RNTI and SPS C-RNTI rows depend on besides the mode and the DCI format. -/
structure SchemeEnv where
  pbchOnePort : Bool := false
  mbsfnSubframe : Bool := false
  semiOpenLoop : Bool := false
deriving Repr

/-- The scheme of DCI format 1A with C-RNTI (and 6-1A in the common space of mode 9). -/
def format1ASchemes (mode : Nat) (e : SchemeEnv) : List Scheme :=
  if mode = 1 then [.singlePort [0]]
  else if 2 ≤ mode ∧ mode ≤ 6 then [.txDiversity [0]]
  else if mode = 7 ∨ mode = 8 then [cellScheme e.pbchOnePort]
  else if mode = 9 ∨ mode = 10 then
    if e.mbsfnSubframe then [.singlePort [7]] else [cellScheme e.pbchOnePort]
  else []

/-- Table 7.1-5 (PDCCH with C-RNTI): the schemes of a mode (1 to 10) and DCI format; empty
when the table has no such combination. -/
@[req "REQ-36213-7.1-041"]
def cRntiSchemes (mode : Nat) (f : DlFormat) (e : SchemeEnv) : List Scheme :=
  match f with
  | .f1A => format1ASchemes mode e
  | .f1 | .f7_1A =>
    if mode = 1 then [.singlePort [0]] else if mode = 2 then [.txDiversity [0]]
    else if mode = 7 ∧ f = .f1 then [.singlePort [5]] else []
  | .f2A | .f7_1B => if mode = 3 then [.largeDelayCdd, .txDiversity [0]] else []
  | .f2 | .f7_1C => if mode = 4 then [.closedLoop, .txDiversity [0]] else []
  | .f1D => if mode = 5 then [.muMimo] else []
  | .f1B => if mode = 6 then [.closedLoopOneLayer] else []
  | .f7_1D => if mode = 6 then [.closedLoopOneLayer, .txDiversity [0]] else []
  | .f2B => if mode = 8 then [.dualLayer, .singlePort [7, 8]] else []
  | .f7_1E => if mode = 8 then [.dualLayer, .singlePort [7, 8], .txDiversity [7, 8]] else []
  | .f2C | .f2D =>
    if (f = .f2C ∧ mode = 9) ∨ (f = .f2D ∧ mode = 10) then
      if e.semiOpenLoop then [.txDiversity [7, 8], .dualLayer, .singlePort [7, 8, 11, 13]]
      else [.upTo8Layers 8, .singlePort [7, 8, 11, 13]]
    else []
  | .f7_1F | .f7_1G =>
    if (f = .f7_1F ∧ mode = 9) ∨ (f = .f7_1G ∧ mode = 10) then
      if e.semiOpenLoop then [.txDiversity [7, 8]]
      else [.upTo8Layers 4, .singlePort [7, 8], .txDiversity [7, 8]]
    else []
  | _ => []

/-- Every transmission mode admits the fallback DCI format 1A. -/
theorem cRnti_format1A_nonempty (e : SchemeEnv) :
    ∀ mode ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10], cRntiSchemes mode .f1A e ≠ [] := by
  intro mode h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [cRntiSchemes, format1ASchemes] <;> split <;> simp

/-- Table 7.1-5A (EPDCCH with C-RNTI): the rows of Table 7.1-5 without the slot formats, in
the UE specific search space. -/
@[req "REQ-36213-7.1-043"]
def cRntiEpdcchSchemes (mode : Nat) (f : DlFormat) (e : SchemeEnv) : List Scheme :=
  match f with
  | .f7_1A | .f7_1B | .f7_1C | .f7_1D | .f7_1E | .f7_1F | .f7_1G => []
  | _ => cRntiSchemes mode f e

/-- Table 7.1-5B (MPDCCH with C-RNTI, BL/CE): modes 1, 2, 6 and 9. -/
@[req "REQ-36213-7.1-044"]
def cRntiMpdcchSchemes (mode : Nat) (f : DlFormat) (space : SearchSpace) (onePort : Bool) :
    List Scheme :=
  match mode, f, space with
  | 1, .f6_1A, .type0Common | 1, .f6_1A, .ueSpecific | 1, .f6_1B, .ueSpecific =>
    [.singlePort [0]]
  | 2, .f6_1A, .type0Common | 2, .f6_1A, .ueSpecific | 2, .f6_1B, .ueSpecific =>
    [.txDiversity [0]]
  | 6, .f6_1A, .type0Common => [.txDiversity [0]]
  | 6, .f6_1A, .ueSpecific => [.closedLoopOneLayer]
  | 9, .f6_1A, .type0Common => [cellScheme onePort]
  | 9, .f6_1A, .ueSpecific => [.singlePort [7, 8]]
  | 9, .f6_1B, .ueSpecific => [.singlePort [7]]
  | _, _, _ => []

/-- A UE in CEModeA monitors DCI format 6-1A and a UE in CEModeB format 6-1B. -/
@[req "REQ-36213-7.1-045" "REQ-36213-7.1-046"]
def ceFormat (ceModeB : Bool) : DlFormat := if ceModeB then .f6_1B else .f6_1A

/-- PDCCH DCI formats 7-1A to 7-1G are decoded only by a UE configured with `shortTTI`. -/
@[req "REQ-36213-7.1-042"]
def decodesSlotFormat (shortTti : Bool) (f : DlFormat) : Bool :=
  match f with
  | .f7_1A | .f7_1B | .f7_1C | .f7_1D | .f7_1E | .f7_1F | .f7_1G => shortTti
  | _ => true

/-- Table 7.1-5C (SPDCCH with C-RNTI, UE configured with `shortTTI`). -/
@[req "REQ-36213-7.1-047"]
def cRntiSpdcchSchemes (shortTti : Bool) (mode : Nat) (f : DlFormat) (e : SchemeEnv) :
    List Scheme :=
  if shortTti then
    match f with
    | .f7_1A | .f7_1B | .f7_1C | .f7_1D | .f7_1E | .f7_1F | .f7_1G => cRntiSchemes mode f e
    | _ => []
  else []

/-! ### SPS C-RNTI (Tables 7.1-6, 7.1-6A, 7.1-6B) -/

/-- Table 7.1-6 (PDCCH with SPS C-RNTI). The PDCCH and PDSCH are on the primary cell. -/
@[req "REQ-36213-7.1-051"]
def spsSchemes (mode : Nat) (f : DlFormat) (e : SchemeEnv) : List Scheme :=
  let p78 : List Scheme := [.singlePort [7, 8]]
  let p9 : List Scheme :=
    if e.semiOpenLoop then [.txDiversity [7, 8], .singlePort [7, 8, 11, 13]]
    else [.singlePort [7, 8, 11, 13]]
  match f, mode with
  | .f1A, 1 | .f1, 1 | .f7_1A, 1 => [.singlePort [0]]
  | .f1A, 2 | .f1A, 3 | .f1A, 4 | .f1A, 5 | .f1A, 6 => [.txDiversity [0]]
  | .f1, 2 | .f7_1A, 2 | .f2A, 3 | .f7_1B, 3 | .f2, 4 | .f7_1C, 4 | .f7_1D, 6 =>
    [.txDiversity [0]]
  | .f1A, 7 | .f1, 7 => [.singlePort [5]]
  | .f1A, 8 | .f1A, 9 | .f1A, 10 => [.singlePort [7]]
  | .f2B, 8 | .f7_1E, 8 => p78
  | .f2C, 9 | .f2D, 10 => p9
  | .f7_1F, 9 | .f7_1G, 10 => if e.semiOpenLoop then [.txDiversity [7, 8]] else p78
  | _, _ => []

/-- Table 7.1-6A (EPDCCH with SPS C-RNTI): the PDCCH rows without the slot formats. -/
@[req "REQ-36213-7.1-052"]
def spsEpdcchSchemes (mode : Nat) (f : DlFormat) (e : SchemeEnv) : List Scheme :=
  match f with
  | .f7_1A | .f7_1B | .f7_1C | .f7_1D | .f7_1E | .f7_1F | .f7_1G => []
  | _ => spsSchemes mode f e

/-- Table 7.1-6B (MPDCCH with SPS C-RNTI, CEModeA). -/
@[req "REQ-36213-7.1-053"]
def spsMpdcchSchemes (mode : Nat) (f : DlFormat) : List Scheme :=
  match mode, f with
  | 1, .f6_1A => [.singlePort [0]]
  | 2, .f6_1A => [.txDiversity [0]]
  | 6, .f6_1A => [.txDiversity [0]]
  | 9, .f6_1A => [.singlePort [7, 8]]
  | _, _ => []

/-- SPS never uses a spatial multiplexing scheme: every row is a single port or transmit
diversity. -/
theorem spsSchemes_no_multiplexing (mode : Nat) (f : DlFormat) (e : SchemeEnv) (s : Scheme)
    (h : s ∈ spsSchemes mode f e) : (layersAndPorts s).1 = 1 := by
  obtain ⟨_, _, semi⟩ := e
  rcases mode with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> cases f <;> cases semi <;>
    simp [spsSchemes] at h <;> (try subst h) <;> (try rfl) <;> (rcases h with rfl | rfl <;> rfl)

/-! ### Temporary C-RNTI, CB-RNTI and PUR-RNTI -/

/-- Temporary C-RNTI without C-RNTI on PDCCH: Table 7.1-7. -/
@[req "REQ-36213-7.1-056"]
def temporaryPdcch (onePort : Bool) : List Combination :=
  [⟨.f1A, .common, [cellScheme onePort]⟩, ⟨.f1, .ueSpecific, [cellScheme onePort]⟩]

/-- Temporary C-RNTI, C-RNTI during random access, or CB-RNTI on MPDCCH: Table 7.1-8 (only DCI
format 6-1A for CB-RNTI). -/
@[req "REQ-36213-7.1-057" "REQ-36213-7.1-058" "REQ-36213-7.1-059"]
def temporaryMpdcch (onePort : Bool) (cbRnti : Bool) : List Combination :=
  ⟨.f6_1A, .type2Common, [cellScheme onePort]⟩ ::
    (if cbRnti then [] else [⟨.f6_1B, .type2Common, [cellScheme onePort]⟩])

/-- PUR-RNTI on MPDCCH: Table 7.1-9. -/
@[req "REQ-36213-7.1-060"]
def purMpdcch (onePort : Bool) : List Combination :=
  [⟨.f6_1A, .ueSpecific, [cellScheme onePort]⟩, ⟨.f6_1B, .ueSpecific, [cellScheme onePort]⟩]

end FiveGLean.TS36213.Pdsch
