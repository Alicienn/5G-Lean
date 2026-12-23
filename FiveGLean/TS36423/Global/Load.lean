/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.EnDc.Context
import FiveGLean.TS36423.EnDc.Interface

/-!
# Load Indication and Error Indication (TS 36.423 clauses 8.3.1 and 8.3.2)

Interference coordination information between eNBs. Each kind of information stays valid until
a `LOAD INFORMATION` message carries an update of it; two kinds can start at a given subframe.
Contents are opaque numbers, or lists of resource units.
-/

namespace FiveGLean.TS36423.Global

open FiveGLean.TS36423.EnDc (newer Instanced)

/-- A value that applies from an absolute subframe number on. -/
structure Timed where
  value : Nat
  /-- `Start SFN` and `Start Subframe Number`, `none` meaning immediately. -/
  from_ : Option Nat := none
  deriving DecidableEq, Repr

/-- `NAICS Information`. -/
inductive Naics where
  | active (parameters : Nat)
  | inactive
  deriving DecidableEq, Repr

/-- The information elements of `LOAD INFORMATION` for one cell. -/
structure LoadInfo where
  ulOverload : Option Nat := none
  /-- PRBs with high uplink interference. -/
  ulHighInterference : Option (List Nat) := none
  rntp : Option Nat := none
  enhancedRntp : Option Timed := none
  measurementSubset : Option Nat := none
  /-- Almost blank subframes. -/
  abs : Option (List Nat) := none
  /-- `Invoke Indication`: `true` for "Start NAICS Information", `false` to stop. -/
  invokeNaics : Option Bool := none
  naics : Option Naics := none
  intendedUlDl : Option Nat := none
  extendedUlOverload : Option Nat := none
  comp : Option Timed := none
  deriving DecidableEq, Repr

/-- The information kept about a peer's cell. -/
structure LoadState where
  info : LoadInfo := {}
  /-- Timed information that is not yet valid, and the one it replaces. -/
  previousEnhancedRntp : Option Timed := none
  previousComp : Option Timed := none
  deriving DecidableEq, Repr

/-- Receive a `LOAD INFORMATION`: what it carries replaces the stored information, the rest stays
valid. NAICS information that is inactive is dropped. -/
@[req "REQ-36423-8.3.1.2-001" "REQ-36423-8.3.1.2-003" "REQ-36423-8.3.1.2-004"
  "REQ-36423-8.3.1.2-015"]
def LoadState.receive (s : LoadState) (m : LoadInfo) : LoadState :=
  { info :=
      { ulOverload := newer m.ulOverload s.info.ulOverload
        ulHighInterference := newer m.ulHighInterference s.info.ulHighInterference
        rntp := newer m.rntp s.info.rntp
        enhancedRntp := newer m.enhancedRntp s.info.enhancedRntp
        measurementSubset := newer m.measurementSubset s.info.measurementSubset
        abs := newer m.abs s.info.abs
        invokeNaics := newer m.invokeNaics s.info.invokeNaics
        naics := match m.naics with
          | some .inactive => none
          | some n => some n
          | none => s.info.naics
        intendedUlDl := newer m.intendedUlDl s.info.intendedUlDl
        extendedUlOverload := newer m.extendedUlOverload s.info.extendedUlOverload
        comp := newer m.comp s.info.comp }
    previousEnhancedRntp := if m.enhancedRntp.isSome then s.info.enhancedRntp
      else s.previousEnhancedRntp
    previousComp := if m.comp.isSome then s.info.comp else s.previousComp }

/-- A message without an IE leaves that information as it was. -/
@[req "REQ-36423-8.3.1.2-009" "REQ-36423-8.3.1.2-017" "REQ-36423-8.3.1.2-018"]
theorem receive_keeps (s : LoadState) (m : LoadInfo) (h₁ : m.abs = none)
    (h₂ : m.intendedUlDl = none) (h₃ : m.extendedUlOverload = none) :
    (s.receive m).info.abs = s.info.abs ∧ (s.receive m).info.intendedUlDl = s.info.intendedUlDl
      ∧ (s.receive m).info.extendedUlOverload = s.info.extendedUlOverload := by
  simp [LoadState.receive, newer, h₁, h₂, h₃]

/-- NAICS information that is inactive is invalid. -/
@[req "REQ-36423-8.3.1.2-016"]
theorem receive_naics_inactive (s : LoadState) (m : LoadInfo) (h : m.naics = some .inactive) :
    (s.receive m).info.naics = none := by
  simp [LoadState.receive, h]

/-- Any other NAICS information is kept, for the receiver to configure interference
mitigation assistance with. -/
@[req "REQ-36423-8.3.1.2-014"]
theorem receive_naics_kept (s : LoadState) (m : LoadInfo) (n) (h : m.naics = some n)
    (ha : n ≠ .inactive) : (s.receive m).info.naics = some n := by
  cases n <;> simp_all [LoadState.receive]

/-- The timed information valid at subframe `t`: the new one from its start on, else the one it
replaces. -/
@[req "REQ-36423-8.3.1.2-005" "REQ-36423-8.3.1.2-020" "REQ-36423-8.3.1.2-021"
  "REQ-36423-8.3.1.2-022"]
def validAt (new previous : Option Timed) (t : Nat) : Option Timed :=
  match new with
  | some v => if v.from_.all (· ≤ t) then some v else previous
  | none => previous

/-- Without a start subframe the information is valid immediately. -/
theorem validAt_immediate (v : Nat) (previous : Option Timed) (t : Nat) :
    validAt (some { value := v }) previous t = some { value := v } := rfl

/-- Whether to schedule a cell edge UE on a PRB: not where the peer reports high interference. -/
@[req "REQ-36423-8.3.1.2-002"]
def scheduleEdgeUe (s : LoadState) (prb : Nat) : Bool :=
  !(s.info.ulHighInterference.getD []).contains prb

/-- A subframe the sender designates almost blank: an ABS, also where it is an MBSFN subframe. -/
@[req "REQ-36423-8.3.1.2-010" "REQ-36423-8.3.1.2-008"]
def isAlmostBlank (s : LoadState) (subframe : Nat) : Bool :=
  (s.info.abs.getD []).contains subframe

/-- An MBSFN subframe in the ABS pattern is still almost blank. -/
theorem abs_in_mbsfn (s : LoadState) (m : LoadInfo) (l : List Nat) (n : Nat)
    (h : m.abs = some l) (hn : n ∈ l) : isAlmostBlank (s.receive m) n = true := by
  simp [isAlmostBlank, LoadState.receive, newer, h, hn]

/-- What a sender includes the first time after "Start NAICS Information": all parameters. -/
@[req "REQ-36423-8.3.1.2-012"]
def naicsToSend (firstAfterStart : Bool) (all changed : Nat) : Nat :=
  if firstAfterStart then all else changed

/-- Whether to go on signalling NAICS parameters for a cell: not after "Stop NAICS
Information". -/
@[req "REQ-36423-8.3.1.2-013" "REQ-36423-8.3.1.2-011"]
def signalNaics (s : LoadState) : Bool := s.info.invokeNaics.getD false

/-- A stop indication ends the signalling of NAICS parameters. -/
theorem signalNaics_stop (s : LoadState) (m : LoadInfo) (h : m.invokeNaics = some false) :
    signalNaics (s.receive m) = false := by
  simp [signalNaics, LoadState.receive, newer, h]

/-- What the receiver may take into account for RRM and measurement configuration: the CoMP
information and the measurement subset. -/
@[req "REQ-36423-8.3.1.2-019" "REQ-36423-8.3.1.2-007" "REQ-36423-8.3.1.2-006"]
def rrmInputs (s : LoadState) (t : Nat) : Option Timed × Option Nat :=
  (validAt s.info.comp s.previousComp t, s.info.measurementSubset)

/-! ## Error Indication -/

/-- `ERROR INDICATION`. -/
structure ErrorIndication where
  cause : Option Nat := none
  criticalityDiagnostics : Option Nat := none
  oldUeId : Option Nat := none
  newUeId : Option Nat := none
  deriving DecidableEq, Repr

/-- Build an error indication: there is none without a cause or criticality diagnostics. -/
@[req "REQ-36423-8.3.2.2-001"]
def errorIndication (cause diagnostics oldUeId newUeId : Option Nat) : Option ErrorIndication :=
  if cause.isSome || diagnostics.isSome then
    some { cause := cause, criticalityDiagnostics := diagnostics, oldUeId := oldUeId,
           newUeId := newUeId }
  else none

theorem errorIndication_content (c d o n : Option Nat) (e : ErrorIndication)
    (h : errorIndication c d o n = some e) :
    e.cause.isSome ∨ e.criticalityDiagnostics.isSome := by
  unfold errorIndication at h
  split at h
  · rename_i hc
    cases h
    simpa using hc
  · cases h

/-- A UE associated error in handover, dual connectivity or EN-DC signalling carries both UE
X2AP IDs. -/
@[req "REQ-36423-8.3.2.2-002" "REQ-36423-8.3.2.2-003"]
def ueErrorIndication (cause : Nat) (oldUeId newUeId : Nat) : ErrorIndication :=
  { cause := some cause, oldUeId := some oldUeId, newUeId := some newUeId }

/-- Why the UE X2AP IDs of an erroneous message are refused. -/
inductive IdCause where
  | unknownOld
  | unknownNew
  | unknownPair
  deriving DecidableEq, Repr

/-- The cause for incorrect UE IDs, given which of them are known and whether they belong
together. -/
@[req "REQ-36423-8.3.2.2-004"]
def idCause (oldKnown newKnown paired : Bool) : Option IdCause :=
  if !oldKnown && !newKnown then some .unknownPair
  else if !oldKnown then some .unknownOld
  else if !newKnown then some .unknownNew
  else if !paired then some .unknownPair
  else none

theorem idCause_none_iff (a b c : Bool) : idCause a b c = none ↔ a ∧ b ∧ c := by
  cases a <;> cases b <;> cases c <;> simp [idCause]

/-- A non UE-associated error indication names the interface instance in network sharing. -/
@[req "REQ-36423-8.3.2.2-005"]
def nonUeErrorIndication (instanceId : Option Nat) (cause : Nat) : Instanced ErrorIndication :=
  Instanced.send instanceId { cause := some cause }

end FiveGLean.TS36423.Global
