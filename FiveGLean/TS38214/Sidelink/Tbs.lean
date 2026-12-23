/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.Sidelink.Alloc
import FiveGLean.TS38214.Tbs

/-!
# TS 38.214 clauses 8.1.3 and 8.3: sidelink MCS, transport block size and reception

The MCS table of a PSSCH comes from SCI 1-A (clause 8.1.3.1). The number of
resource elements is counted as in clause 8.1.3.2 and then steps 2 to 4 of
clause 5.1.3.2 (`TS38214.tbs`) give the transport block size.
-/

namespace FiveGLean.TS38214.Sidelink

open FiveGLean.TS38214

/-! ### MCS table (clause 8.1.3.1) -/

/-- Table 8.1.3.1-1: one bit of `Additional MCS table indicator`, with one
additional table configured. -/
@[req "REQ-38214-8.1.3.1-005" "REQ-38214-8.1.3.1-006"]
def slMcsTable1 (t1 : PdschMcsTable) (bit : Fin 2) : PdschMcsTable :=
  if bit = 0 then .qam64 else t1

/-- Table 8.1.3.1-2: two bits, with two additional tables; codepoint `11` is
reserved. -/
@[req "REQ-38214-8.1.3.1-009" "REQ-38214-8.1.3.1-010" "REQ-38214-8.1.3.1-011"
  "REQ-38214-8.1.3.1-012"]
def slMcsTable2 (t1 t2 : PdschMcsTable) : Fin 4 → Option PdschMcsTable
  | 0 => some .qam64
  | 1 => some t1
  | 2 => some t2
  | 3 => none

/-- The MCS table of a PSSCH: Table 5.1.3.1-1 when `sl-Additional-MCS-Table` is
not configured, else by the indicator field of SCI 1-A. `additional` lists the
configured additional tables. -/
@[req "REQ-38214-8.1.3.1-002"]
def slMcsTable (additional : List PdschMcsTable) (indicator : Nat) : Option PdschMcsTable :=
  match additional with
  | [] => some .qam64
  | [t1] => if h : indicator < 2 then some (slMcsTable1 t1 ⟨indicator, h⟩) else none
  | [t1, t2] => if h : indicator < 4 then slMcsTable2 t1 t2 ⟨indicator, h⟩ else none
  | _ => none

theorem slMcsTable_none_configured (i : Nat) : slMcsTable [] i = some .qam64 := rfl

/-- `Q_m` and `R` of the PSSCH from the `I_MCS` field of SCI 1-A and the MCS
table. -/
@[req "REQ-38214-8.1.3.1-001" "REQ-38214-8.1.3.1-013"]
def slMcs (additional : List PdschMcsTable) (indicator imcs : Nat) : Option McsEntry :=
  (slMcsTable additional indicator).bind fun t => pdschMcs t imcs

/-- The redundancy version is the `Redundancy version` field of the second stage
SCI. -/
@[req "REQ-38214-8.1.3-001"]
def slRedundancyVersion (sci2RvField : Fin 4) : Nat := sci2RvField.val

/-! ### Transport block size (clause 8.1.3.2) -/

/-- The highest MCS index for which a TBS is determined: 27 with Table
5.1.3.1-2, else 28; larger indices are not expected. -/
@[req "REQ-38214-8.1.3.2-001" "REQ-38214-8.1.3.2-031"]
def slMaxImcs (t : PdschMcsTable) : Nat := if t = .qam256 then 27 else 28

/-- Inputs of the sidelink RE count. -/
structure SlReParams where
  /-- `sl-LengthSymbols`. -/
  lengthSymbols : Nat
  /-- `sl-NumRefSymbolLength`, when two starting symbols are provided. -/
  refSymbolLength : Option Nat := none
  /-- `sl-PSFCH-Period` (0, 1, 2 or 4). -/
  psfchPeriod : Nat
  /-- `PSFCH overhead indication` of SCI 1-A. -/
  psfchOverhead : Bool
  /-- OFDM symbols used for SL PRS, from SCI 2-D (0 otherwise). -/
  slPrsSymbols : Nat := 0
  /-- `sl-X-Overhead`. -/
  xOverhead : Nat := 0
  /-- `sl-PSSCH-DMRS-TimePatternList` entry used. -/
  dmrsPattern : List Nat
  /-- REs of the PSCCH and its DM-RS. -/
  reSci1 : Nat
  /-- Coded modulation symbols of the second stage SCI, with `γ = 0`. -/
  reSci2 : Nat
  deriving Repr

/-- `N_symb^sh = sl-LengthSymbols − 2`, with the reference length replacing
`sl-LengthSymbols` when two starting symbols are provided. -/
@[req "REQ-38214-8.1.3.2-005" "REQ-38214-8.1.3.2-006"]
def slSymbolsShared (lengthSymbols : Nat) (refLength : Option Nat) : Nat :=
  refLength.getD lengthSymbols - 2

/-- `N_symb^PSFCH`: 0 for period 0, 3 for period 1, and for periods 2 and 4 three
if the SCI indicates PSFCH overhead. -/
@[req "REQ-38214-8.1.3.2-007" "REQ-38214-8.1.3.2-008" "REQ-38214-8.1.3.2-009"]
def slPsfchSymbols (period : Nat) (overhead : Bool) : Nat :=
  if period = 0 then 0 else if period = 1 then 3 else if overhead then 3 else 0

/-- Table 8.1.3.2-1: `N_RE^DMRS` per time domain DM-RS pattern. -/
@[req "REQ-38214-8.1.3.2-017" "REQ-38214-8.1.3.2-018" "REQ-38214-8.1.3.2-019"
  "REQ-38214-8.1.3.2-020"]
def slDmrsRe : List Nat → Option Nat
  | [2] => some 12
  | [3] => some 18
  | [4] => some 24
  | [2, 3] => some 15
  | [2, 4] => some 18
  | [3, 4] => some 21
  | [2, 3, 4] => some 18
  | _ => none

/-- The last three rows of Table 8.1.3.2-1. -/
@[req "REQ-38214-8.1.3.2-021" "REQ-38214-8.1.3.2-022" "REQ-38214-8.1.3.2-023"]
theorem slDmrsRe_rest :
    [slDmrsRe [2, 4], slDmrsRe [3, 4], slDmrsRe [2, 3, 4]] = [some 18, some 21, some 18] := by
  decide

/-- `N'_RE = N_sc^RB (N_symb^sh − N_symb^PSFCH − N_symb^SL-PRS) − N_oh^PRB −
N_RE^DMRS`. -/
@[req "REQ-38214-8.1.3.2-003" "REQ-38214-8.1.3.2-004" "REQ-38214-8.1.3.2-010"
  "REQ-38214-8.1.3.2-011"]
def slRePerPrb (p : SlReParams) : Option Nat :=
  (slDmrsRe p.dmrsPattern).map fun dmrs =>
    nscRB * (slSymbolsShared p.lengthSymbols p.refSymbolLength -
      slPsfchSymbols p.psfchPeriod p.psfchOverhead - p.slPrsSymbols) - p.xOverhead - dmrs

/-- `n_PRB` with `contiguousRB`: `n_subCHsize · n_subCH`. -/
@[req "REQ-38214-8.1.3.2-025" "REQ-38214-8.1.3.2-027"]
def slNPrbContig (subchSize nSubch : Nat) : Nat := subchSize * nSubch

/-- `n_PRB` with `interlaceRB`: `n_ref · n_inter,subCH · n_subCH · n_RB-set`,
where `n_ref` is `sl-NumReferencePRBs-OfInterlace`. -/
@[req "REQ-38214-8.1.3.2-026"]
def slNPrbInterlace (nRef nInter nSubch nRbSet : Nat) : Nat := nRef * nInter * nSubch * nRbSet

/-- `N_RE = N'_RE · n_PRB − N_RE^SCI,1 − N_RE^SCI,2`. -/
@[req "REQ-38214-8.1.3.2-002" "REQ-38214-8.1.3.2-024" "REQ-38214-8.1.3.2-028"
  "REQ-38214-8.1.3.2-029"]
def slNre (p : SlReParams) (nPrb : Nat) : Option Nat :=
  (slRePerPrb p).map fun re => re * nPrb - p.reSci1 - p.reSci2

/-- The transport block size of a PSSCH: the RE count of clause 8.1.3.2 followed
by steps 2 to 4 of clause 5.1.3.2. `none` for a reserved or unexpected MCS index. -/
@[req "REQ-38214-8.1.3.2-030"]
def slTbs (p : SlReParams) (nPrb : Nat) (t : PdschMcsTable) (imcs layers : Nat) : Option Nat :=
  if slMaxImcs t < imcs then none else
    match pdschMcs t imcs, slNre p nPrb with
    | some (.rate qm r), some n => some (tbs { nre := n, r2048 := r, qm, layers })
    | _, _ => none

/-- No transport block size is determined for an unexpected MCS index. -/
theorem slTbs_unexpected (p : SlReParams) (n : Nat) (t : PdschMcsTable) (i l : Nat)
    (h : slMaxImcs t < i) : slTbs p n t i l = none := by
  unfold slTbs
  exact ite_eq_left h

/-! ### PSSCH reception (clause 8.3) -/

/-- What a UE decodes in a resource allocation mode, and its UE capability. -/
structure SlRxCapability where
  supportsTable : PdschMcsTable → Bool
  secondStart : Bool

/-- Upon detecting SCI 1-A the UE decodes the PSSCH, with the second stage SCI
format it indicates, in either resource allocation mode; a UE is not required to
decode the second stage SCI or the PSSCH if it does not support the MCS table. -/
@[req "REQ-38214-8.3-001" "REQ-38214-8.3-003" "REQ-38214-8.3-005"]
def decodeRequired (c : SlRxCapability) (sci1Detected : Bool) (t : PdschMcsTable) : Bool :=
  sci1Detected && c.supportsTable t

theorem decodeRequired_unsupported (c : SlRxCapability) (d : Bool) (t : PdschMcsTable)
    (h : c.supportsTable t = false) : decodeRequired c d t = false := by
  simp [decodeRequired, h]

/-- The UE is not required to decode more than one PSCCH per candidate. -/
@[req "REQ-38214-8.3-002" "REQ-38214-8.3-004"]
def requiredPscchPerCandidate (transmitted : Nat) : Nat := min transmitted 1

/-- Without PSFCH symbols, decoding may start at the first candidate starting
symbol, and at the second one subject to capability (two starting symbols
provided). -/
@[req "REQ-38214-8.3-006"]
def rxStartingSymbols (c : SlRxCapability) (first second : Nat) : List Nat :=
  if c.secondStart then [first, second] else [first]

/-! ### Checks -/

private def example1 : SlReParams :=
  { lengthSymbols := 14, psfchPeriod := 0, psfchOverhead := false, dmrsPattern := [2],
    reSci1 := 120, reSci2 := 60 }

#guard slRePerPrb example1 = some 132
#guard slNre example1 10 = some 1140
#guard (slTbs example1 10 .qam64 10 1).isSome
#guard slTbs example1 10 .qam256 28 1 = none

end FiveGLean.TS38214.Sidelink
