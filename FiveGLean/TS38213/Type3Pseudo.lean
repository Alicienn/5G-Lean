/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.HarqAckExtra

/-!
# TS 38.213 clause 9.1.4: the steps of the Type-3 codebook and its trigger

The loops of the pseudo-code are the folds of `HarqAckExtra`; here their branches are stated as
facts about the bits of one HARQ process, plus the conditions of the DCI trigger.
-/

namespace FiveGLean.TS38213.Type3

open FiveGLean.TS38213.HarqAckExtra

/-! ### Indices and loops -/

/-- The sizes `N_cells` and `N_HARQ,c`: those configured, or those of the selected entry. -/
@[req "REQ-38213-9.1.4-006" "REQ-38213-9.1.4-008"]
def size (configured : Nat) (indicated : Option Nat) : Nat := indicated.getD configured

/-- The loops over cells, processes, transport blocks and CBGs start at zero. -/
structure Cursor where
  cell : Nat
  process : Nat
  tb : Nat
  cbg : Nat
  bit : Nat
  deriving Repr, DecidableEq

@[req "REQ-38213-9.1.4-013" "REQ-38213-9.1.4-014" "REQ-38213-9.1.4-015" "REQ-38213-9.1.4-016"]
def start : Cursor := ⟨0, 0, 0, 0, 0⟩

/-- Each written bit advances `j`; each TB ends with `g = 0`, and each process with `t = 0`. -/
@[req "REQ-38213-9.1.4-017" "REQ-38213-9.1.4-018" "REQ-38213-9.1.4-019"]
def more (c : Cursor) (nCells nHarq : Nat) : Bool := decide (c.cell < nCells) && decide (c.process < nHarq)

/-! ### Branches of one HARQ process -/

/-- A process contributes only when its HARQ-ACK is enabled, also by
`harq-feedbackEnablingforSPSactive` for the first SPS PDSCH after an activation. -/
@[req "REQ-38213-9.1.4-020"]
def enabledFor (disabledConfig : Option Bool) (spsEnable firstAfterActivation : Bool) : Bool :=
  disabledConfig.getD true || (spsEnable && firstAfterActivation)

theorem procBits_disabled (p : T3Params) (h : HarqProc) (hd : h.enabled = false) :
    procBits p h = [] := by simp [procBits, hd]

/-- With `NDI_HARQ = 0`, the NDI branch: each transport block gives its CBG bits and then the NDI
value, and with no CBG configuration its single bit and the NDI. -/
@[req "REQ-38213-9.1.4-022" "REQ-38213-9.1.4-025" "REQ-38213-9.1.4-029" "REQ-38213-9.1.4-036"]
theorem ndi_branch (p : T3Params) (h : HarqProc) (he : h.enabled = true) (hn : p.ndi = true) :
    procBits p h = repeatBits p.nTb fun t => tbAck p h t ++ [ndiOf h t] := by
  simp [procBits, he, hn]

/-- The CBG loop writes `N_CBG` bits per transport block, incrementing `j` and `g`. -/
@[req "REQ-38213-9.1.4-023" "REQ-38213-9.1.4-024" "REQ-38213-9.1.4-026" "REQ-38213-9.1.4-027"]
theorem cbg_loop_length (p : T3Params) (h : HarqProc) (t : Nat) :
    (tbAck p h t).length = p.nCbg := tbAck_length p h t

/-- The NDI bit is one more bit per transport block, then `g = 0` and the next one. -/
@[req "REQ-38213-9.1.4-030" "REQ-38213-9.1.4-031" "REQ-38213-9.1.4-032" "REQ-38213-9.1.4-037"]
theorem ndi_length (p : T3Params) (h : HarqProc) (t : Nat) :
    (tbAck p h t ++ [ndiOf h t]).length = p.nCbg + 1 := by simp [tbAck_length]

/-- Without CBG feedback the NDI branch writes per transport block the bit, then the NDI
value. -/
@[req "REQ-38213-9.1.4-035" "REQ-38213-9.1.4-038" "REQ-38213-9.1.4-039" "REQ-38213-9.1.4-040"]
theorem tb_loop (p : T3Params) (h : HarqProc) (he : h.enabled = true) (hn : p.ndi = true)
    (h1 : p.nCbg = 1) : (procBits p h).length = p.nTb * 2 := by
  rw [procBits_length]; simp [he, hn, h1]

/-- Without the NDI branch, unreported information is written, NACK otherwise. -/
@[req "REQ-38213-9.1.4-046" "REQ-38213-9.1.4-047" "REQ-38213-9.1.4-049" "REQ-38213-9.1.4-055"]
theorem fresh_branch (p : T3Params) (h : HarqProc) (he : h.enabled = true) (hn : p.ndi = false)
    (hb : p.bundling = false) :
    procBits p h = repeatBits p.nTb fun t =>
      if !h.acks.isEmpty && !h.reported then tbAck p h t else List.replicate p.nCbg false := by
  simp [procBits, he, hn, hb]

/-- The loops of the fresh branch advance `j`, `g` and `t`. -/
@[req "REQ-38213-9.1.4-048" "REQ-38213-9.1.4-050" "REQ-38213-9.1.4-051" "REQ-38213-9.1.4-061"]
theorem fresh_length (p : T3Params) (h : HarqProc) (he : h.enabled = true) (hn : p.ndi = false)
    (hb : p.bundling = false) : (procBits p h).length = p.nTb * p.nCbg := by
  rw [procBits_length]; simp [he, hn, hb]

/-- With spatial bundling one AND bit is written per `N_TB,max`. -/
@[req "REQ-38213-9.1.4-066" "REQ-38213-9.1.4-067" "REQ-38213-9.1.4-070" "REQ-38213-9.1.4-073"]
theorem bundled_branch (p : T3Params) (h : HarqProc) (he : h.enabled = true) (hn : p.ndi = false)
    (hb : p.bundling = true) (h1 : p.nCbg = 1) :
    procBits p h = repeatBits p.nTb fun _ =>
      [if !h.acks.isEmpty && !h.reported then bundledAck h else false] := by
  simp [procBits, he, hn, hb, h1]

/-- A single transport block of a PDSCH belongs to the first one, and a PDSCH without CBG
support repeats its bit. -/
@[req "REQ-38213-9.1.4-089" "REQ-38213-9.1.4-090"]
def noCbgBits (nCbg : Nat) (bit : Bool) : List (List Bool) := singleTbAssociation (repeatTbAck nCbg bit)

/-! ### The DCI trigger -/

/-- A DCI format with the one-shot request determines the PUCCH or PUSCH, and the slot and
cell with `pucch-sSCellPattern`; only the Type-3 codebook is multiplexed. -/
@[req "REQ-38213-9.1.4-091" "REQ-38213-9.1.4-092" "REQ-38213-9.1.4-093"]
def onlyType3 (oneShot : Bool) (others : List Bool) (type3 : List Bool) : List Bool :=
  if oneShot then type3 else others

/-- Type-1 or Type-2 HARQ-ACK of the slot belongs to processes of the Type-3 codebook. -/
@[req "REQ-38213-9.1.4-094"]
def processesCovered (type12 type3 : List Nat) : Bool := type12.all type3.contains

/-- The frequency domain resource assignment values that mark "no PDSCH". -/
inductive Allocation | type0 | type1 | dynamicSwitch
  deriving Repr, DecidableEq

@[req "REQ-38213-9.1.4-099" "REQ-38213-9.1.4-100" "REQ-38213-9.1.4-101"]
def noPdschField (alloc : Allocation) (bits : List Bool) : Bool :=
  match alloc with
  | .type0 => bits.all (!·)
  | .type1 => bits.all id
  | .dynamicSwitch => bits.all (!·) || bits.all id

/-- A DCI format with the request and CRC of C-RNTI or MCS-C-RNTI whose assignment is such a
value requests the report without scheduling a PDSCH. -/
@[req "REQ-38213-9.1.4-095" "REQ-38213-9.1.4-096" "REQ-38213-9.1.4-097" "REQ-38213-9.1.4-102"]
def requestWithoutPdsch (oneShot cRnti : Bool) (cells : List (Allocation × List Bool)) : Bool :=
  oneShot && cRnti && cells.any fun c => noPdschField c.1 c.2

/-- The indicated sets of cells and processes come from the entry of the enhanced codebook
index, which without the indicator field is the MCS field of clause 9.1.4. -/
@[req "REQ-38213-9.1.4-103" "REQ-38213-9.1.4-104"]
def enhIndex (field : Option Nat) (mcs : Nat) : Nat := field.getD mcs

/-- The MCS field used by DCI format: transport block 1 for 1_1, the MCS field for 1_2, and
that of the smallest cell for 1_3. -/
@[req "REQ-38213-9.1.4-105" "REQ-38213-9.1.4-106" "REQ-38213-9.1.4-107"]
def mcsOfFormat (fmt : DciFmt) (mcsTb1 : Nat) (cells : List Nat) (mcsOfCell : Nat → Nat) :
    Option Nat := enhType3IndexFromMcs fmt mcsTb1 cells mcsOfCell

/-- Without a PDSCH the report is due `N` symbols after the PDCCH, `N` as for an SPS release. -/
@[req "REQ-38213-9.1.4-108"]
def reportDue (pdcchEnd n : Nat) : Nat := pdcchEnd + n

/-- On a PUSCH the codebook uses the PUSCH spatial bundling parameter. -/
@[req "REQ-38213-9.1.4-109"]
def bundlingFor (onPusch pucch pusch : Bool) : Bool := if onPusch then pusch else pucch

end FiveGLean.TS38213.Type3
