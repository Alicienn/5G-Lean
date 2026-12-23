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
@[req "REQ-36331-5.2.2.12-003" "REQ-36331-5.2.2.12-004" "REQ-36331-5.2.2.12-010"]
def firstSupported (supported : List Nat) (list : List NsPmax) : Option NsPmax :=
  list.find? fun e => supported.contains e.emission

/-- The maximum power of the neighbour frequency: the selected entry's own
value, else `p-Max`. -/
@[req "REQ-36331-5.2.2.12-005" "REQ-36331-5.2.2.12-006" "REQ-36331-5.2.2.12-007"
  "REQ-36331-5.2.2.12-011"]
def maxPower (multiNsPmax : Bool) (supported : List Nat) (list : List NsPmax)
    (pMax : Int) : Int :=
  if multiNsPmax then
    ((firstSupported supported list).bind (·.additionalPmax)).getD pMax
  else pMax

/-- A UE without the multiple `NS-Pmax` capability always uses `p-Max`. -/
@[req "REQ-36331-5.2.2.12-012" "REQ-36331-5.2.2.12-013"]
theorem maxPower_single (s : List Nat) (l : List NsPmax) (p : Int) :
    maxPower false s l p = p := rfl

/-- The selected entry is one of the broadcast ones that the UE supports. -/
theorem firstSupported_sound (s : List Nat) (l : List NsPmax) (e : NsPmax)
    (h : firstSupported s l = some e) : e ∈ l ∧ e.emission ∈ s := by
  unfold firstSupported at h
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  exact List.contains_iff_mem.mp this

/-- What SIB2 changes. -/
structure Sib2Effects where
  appliesCommonConfig : Bool
  /-- `additionalSpectrumEmission` and `ul-CarrierFreq` are ignored. -/
  disregardsUplink : Bool
  /-- Timers and constants other than T300 are left alone. -/
  keepsTimersExceptT300 : Bool
  appliesTimeAlignmentTimerCommon : Bool
  deriving Repr, DecidableEq

/-- Apply SIB2. -/
@[req "REQ-36331-5.2.2.9-002" "REQ-36331-5.2.2.9-005" "REQ-36331-5.2.2.9-006"
  "REQ-36331-5.2.2.9-008"]
def sib2 (connected rlfTimersConfigured t311Running multiBand : Bool) : Sib2Effects :=
  ⟨true, connected && !t311Running && multiBand, connected && rlfTimersConfigured, false⟩

/-- NB-IoT applies the same parts and keeps dedicated timers. -/
@[req "REQ-36331-5.2.2.9-017" "REQ-36331-5.2.2.9-020" "REQ-36331-5.2.2.9-021"]
theorem nb_keeps_timers (t m : Bool) :
    (sib2 true true t m).keepsTimersExceptT300 = true := rfl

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
