/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clauses 5.1.3.2 and 5.1.4.2: transport blocks, MBS overhead and ZP CSI-RS

Which transport blocks of a two codeword DCI are disabled, how the enabled ones map to
codewords, which higher layer parameter gives `N_oh^PRB` for an MBS PDSCH, and which ZP
CSI-RS resources a multicast PDSCH is rate matched around.
-/

namespace FiveGLean.TS38214.MbsTb

/-! ### Disabled transport blocks -/

/-- With two codewords configured, `I_MCS = 26` with `rv_id = 1` disables a block; with several
PDSCHs per DCI it takes `rv_id = 2`, for that block in all of them. -/
@[req "REQ-38214-5.1.3.2-001" "REQ-38214-5.1.3.2-002"]
def tbDisabled (twoCodewords : Bool) (mcs rvid : Nat) : Bool :=
  twoCodewords && mcs == 26 && rvid == 1

@[req "REQ-38214-5.1.3.2-003"]
def tbDisabledMultiPdsch (perPdsch : List (Nat × Nat)) : Bool :=
  !perPdsch.isEmpty && perPdsch.all fun p => p.1 == 26 && p.2 == 2

/-- The codewords of the enabled blocks, in block order. -/
@[req "REQ-38214-5.1.3.2-004" "REQ-38214-5.1.3.2-005"]
def codewords (tb1 tb2 : Bool) : List Nat := ([tb1, tb2].zip [1, 2]).filterMap fun p =>
  if p.1 then some p.2 else none

/-- With both enabled, block 1 is codeword 0 and block 2 codeword 1; a single enabled block is
codeword 0: the position in this list is the codeword. -/
theorem codewords_cases :
    codewords true true = [1, 2] ∧ codewords true false = [1] ∧ codewords false true = [2] := by
  decide

/-! ### Overhead of MBS PDSCHs -/

/-- The kinds of MBS PDSCH for the overhead. -/
inductive Kind where
  /-- G-RNTI for multicast, G-CS-RNTI, or multicast SPS. -/
  | multicast
  | mcchBroadcast | broadcast | mcchMulticast | multicastInactive
  deriving DecidableEq, Repr

/-- The configured `xOverhead` values, `none` when not configured. -/
structure Overheads where
  /-- `xOverhead-Multicast` in `pdsch-ConfigMulticast`. -/
  multicast : Option Nat
  /-- `pdsch-ConfigMCCH`. -/
  mcch : Option Nat
  /-- `pdsch-ConfigMTCH`, when that configuration is present. -/
  mtch : Option (Option Nat)
  /-- `pdsch-ConfigMCCH` for MBS multicast. -/
  mcchMulticast : Option Nat
  /-- `pdsch-ConfigMTCH-r18`, when that configuration is present. -/
  mtchR18 : Option (Option Nat)

@[req "REQ-38214-5.1.3.2-012" "REQ-38214-5.1.3.2-014" "REQ-38214-5.1.3.2-016"
  "REQ-38214-5.1.3.2-017"]
def overheadParameter (o : Overheads) : Kind → Option Nat
  | .multicast => o.multicast
  | .mcchBroadcast => o.mcch
  | .broadcast => (o.mtch.getD o.mcch)
  | .mcchMulticast => o.mcchMulticast
  | .multicastInactive => (o.mtchR18.getD o.mcchMulticast)

/-- `N_oh^PRB`, 0 when the parameter is not configured. -/
@[req "REQ-38214-5.1.3.2-013" "REQ-38214-5.1.3.2-015" "REQ-38214-5.1.3.2-018"
  "REQ-38214-5.1.3.2-019"]
def nOh (o : Overheads) (k : Kind) : Nat := (overheadParameter o k).getD 0

theorem nOh_unconfigured (k : Kind) : nOh ⟨none, none, none, none, none⟩ k = 0 := by
  cases k <;> rfl

/-! ### ZP CSI-RS of multicast PDSCHs (clause 5.1.4.2) -/

/-- The configuration a ZP CSI-RS resource set comes from. -/
inductive ZpSource where
  | unicast | multicast
  deriving DecidableEq, Repr

/-- The REs of a ZP CSI-RS set are unavailable only to PDSCHs of its own kind: a set of
`pdsch-ConfigMulticast` for group common PDSCH, a set of `PDSCH-Config` for unicast. -/
@[req "REQ-38214-5.1.4.2-028" "REQ-38214-5.1.4.2-029" "REQ-38214-5.1.4.2-034"]
def zpApplies (source : ZpSource) (groupCommon : Bool) : Bool :=
  source == (if groupCommon then .multicast else .unicast)

/-- A semi-persistent multicast set also needs its activation by unicast PDSCH to be
applied. -/
@[req "REQ-38214-5.1.4.2-033"]
def spZpBlocks (activationApplied : Bool) (source : ZpSource) (groupCommon : Bool) : Bool :=
  activationApplied && zpApplies source groupCommon

/-- Every resource set applies to exactly one of unicast and group common PDSCHs. -/
theorem zpApplies_exclusive (source : ZpSource) :
    zpApplies source true = !zpApplies source false := by
  cases source <;> rfl

/-! ### Tests -/

example : nOh ⟨none, some 6, some none, none, none⟩ .broadcast = 0 := by decide
example : nOh ⟨none, some 6, none, none, none⟩ .broadcast = 6 := by decide
example : tbDisabledMultiPdsch [(26, 2), (26, 1)] = false := by decide
example : tbDisabled false 26 1 = false := by decide

end FiveGLean.TS38214.MbsTb
