/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.2.2.9 and 5.2.2.12: applying SIB2 and SIB5

Which maximum transmit power and additional spectrum emission apply to a
neighbour frequency (SIB5), and what SIB2 changes or leaves alone, including the
release of a preconfigured uplink resource that the cell does not support.
-/

namespace FiveGLean.TS36331.SibActions

/-- One `NS-PmaxList` entry: an additional spectrum emission and, optionally, its
own maximum power. -/
structure NsPmax where
  emission : Nat
  additionalPmax : Option Int := none
  deriving Repr, DecidableEq

/-- The first listed emission value that the UE supports. -/
def firstSupported (supported : List Nat) (list : List NsPmax) : Option NsPmax :=
  list.find? fun e => supported.contains e.emission

/-- The emission entry that applies to a neighbour frequency, in `RRC_IDLE` or
with T311 running (`applies`), on a band that is not downlink only: aerial UEs
use the aerial list, and only UEs capable of `multiNS-Pmax` pick an entry. -/
@[req "REQ-36331-5.2.2.12-003" "REQ-36331-5.2.2.12-004" "REQ-36331-5.2.2.12-010"]
def neighbourEmission (applies dlOnly aerial multiNsPmax : Bool) (supported : List Nat)
    (list aerialList : Option (List NsPmax)) : Option NsPmax :=
  if !applies || dlOnly || !multiNsPmax then none
  else (if aerial then aerialList else list).bind (firstSupported supported)

/-- The power that one block gives: the selected entry's own value, else
`p-Max`. -/
def blockPower (multiNsPmax : Bool) (supported : List Nat) (list : Option (List NsPmax))
    (pMax : Int) : Int :=
  ((if multiNsPmax then list.bind (firstSupported supported) else none).bind
    (·.additionalPmax)).getD pMax

/-- Aerial UEs, with the aerial list. -/
@[req "REQ-36331-5.2.2.12-005" "REQ-36331-5.2.2.12-006" "REQ-36331-5.2.2.12-007"]
def aerialMaxPower (multiNsPmax : Bool) (supported : List Nat)
    (aerialList : Option (List NsPmax)) (pMax : Int) : Int :=
  blockPower multiNsPmax supported aerialList pMax

/-- The other UEs, with the ordinary list. -/
@[req "REQ-36331-5.2.2.12-011" "REQ-36331-5.2.2.12-012" "REQ-36331-5.2.2.12-013"]
def terrestrialMaxPower (multiNsPmax : Bool) (supported : List Nat)
    (list : Option (List NsPmax)) (pMax : Int) : Int :=
  blockPower multiNsPmax supported list pMax

/-- The maximum power of the neighbour frequency. `none` when the UE applies
nothing from this block. -/
def maxPower (applies dlOnly aerial multiNsPmax : Bool) (supported : List Nat)
    (list aerialList : Option (List NsPmax)) (pMax : Int) : Option Int :=
  if !applies || dlOnly then none
  else some (if aerial then aerialMaxPower multiNsPmax supported aerialList pMax
    else terrestrialMaxPower multiNsPmax supported list pMax)

/-- A UE without the multiple `NS-Pmax` capability always uses `p-Max`. -/
theorem maxPower_single (a : Bool) (s : List Nat) (l m : Option (List NsPmax)) (p : Int) :
    maxPower true false a false s l m p = some p := by
  simp [maxPower, aerialMaxPower, terrestrialMaxPower, blockPower]

/-- The selected entry is one of the broadcast ones that the UE supports. -/
theorem firstSupported_sound (s : List Nat) (l : List NsPmax) (e : NsPmax)
    (h : firstSupported s l = some e) : e ∈ l ∧ e.emission ∈ s := by
  unfold firstSupported at h
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  exact List.contains_iff_mem.mp this

/-- A connected UE outside T311 that supports multi-band cells or
`multipleNS-Pmax` disregards the `additionalSpectrumEmission` and
`ul-CarrierFreq` of SIB2. -/
@[req "REQ-36331-5.2.2.9-008"]
def sib2DisregardsUplink (connected t311Running multiBandUe multipleNsPmax : Bool) : Bool :=
  connected && !t311Running && (multiBandUe || multipleNsPmax)

/-- The preconfigured uplink resource kinds a cell may support. -/
structure PurSupport where
  upPur5gc : Bool := false
  upPurEpc : Bool := false
  cpPur5gc : Bool := false
  cpPurEpc : Bool := false
  deriving Repr, DecidableEq

/-- Whether SIB2 supports the kind of the UE's suspended or idle connection. -/
def supports (s : PurSupport) (suspended fiveGc : Bool) : Bool :=
  match suspended, fiveGc with
  | true, true => s.upPur5gc
  | true, false => s.upPurEpc
  | false, true => s.cpPur5gc
  | false, false => s.cpPurEpc

/-- A stored `pur-Config` is released when the cell does not support its kind. -/
@[req "REQ-36331-5.2.2.9-023" "REQ-36331-5.2.2.9-024"]
def releasesPur (s : PurSupport) (suspended fiveGc idle configured : Bool) : Bool :=
  idle && configured && !supports s suspended fiveGc

/-- A supporting cell keeps the configuration. -/
theorem keeps_supported (s : PurSupport) (a b i c : Bool) (h : supports s a b = true) :
    releasesPur s a b i c = false := by
  simp [releasesPur, h]

/-- Without any configuration nothing is released. -/
theorem nothing_to_release (s : PurSupport) (a b i : Bool) :
    releasesPur s a b i false = false := by
  simp [releasesPur]

end FiveGLean.TS36331.SibActions
