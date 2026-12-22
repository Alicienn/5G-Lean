/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# gNB synchronization (TS 38.401 clause 9)

The SFN formula of clause 9.1 is an equation lost in the conversion of the
specification; it is written from knowledge and listed in
`docs/FROM_MEMORY.md`.
-/

namespace FiveGLean.TS38401

/-- What the logical synchronization port delivers. -/
inductive SyncKind where
  | phase | time | frequency
  deriving DecidableEq, Repr

structure SyncPort where
  kinds : List SyncKind
  /-- Meets the maximum relative phase difference of the TDD-unicast area. -/
  meetsPhaseAccuracy : Bool
  /-- Continuous time without leap seconds. -/
  continuousTime : Bool
  traceableToCommonReference : Bool
  referenceIsUtc : Bool
  commonSfnInit : Bool
  deriving DecidableEq, Repr

@[req "REQ-38401-9.1-001"]
structure GnbSync where
  port : SyncPort
  lteTddOffsetConfigurable : Bool

inductive AreaKind where
  | tddUnicast | fddIcic | other
  deriving DecidableEq, Repr

structure Area where
  kind : AreaKind
  isolated : Bool
  deriving DecidableEq, Repr

/-- Requirements on a gNB in a synchronized TDD-unicast area. -/
@[req "REQ-38401-9.1-002" "REQ-38401-9.1-003" "REQ-38401-9.1-004" "REQ-38401-9.1-005"]
def phaseTimeCompliant (a : Area) (p : SyncPort) : Bool :=
  a.kind != .tddUnicast ||
    (p.kinds.contains .phase && p.kinds.contains .time && p.meetsPhaseAccuracy &&
      p.continuousTime && p.traceableToCommonReference && (a.isolated || p.referenceIsUtc))

@[req "REQ-38401-9.1-007" "REQ-38401-9.1-015"]
def tddUnicastCompliant (a : Area) (g : GnbSync) : Bool :=
  a.kind != .tddUnicast ||
    (phaseTimeCompliant a g.port && g.port.commonSfnInit && g.lteTddOffsetConfigurable)

/-- An FDD area may also provide the phase and time port: no constraint. -/
@[req "REQ-38401-9.1-006"]
theorem fdd_port_optional (i : Bool) (p : SyncPort) :
    phaseTimeCompliant ⟨.fddIcic, i⟩ p = true := rfl

/-! ## Common SFN initialization time and SFN -/

/-- Recommended common SFN initialization time: 1980-01-06T00:00:19 TAI, as
(year, month, day, hour, minute, second). -/
@[req "REQ-38401-9.1-009"]
def sfnEpochTai : Nat × Nat × Nat × Nat × Nat × Nat := (1980, 1, 6, 0, 0, 19)

/-- SFN period in radio frames. -/
def sfnPeriod : Nat := 1024

/-- SFN from the time elapsed since the common initialization time, in
milliseconds: the time in units of 10 ms modulo the SFN period. -/
@[req "REQ-38401-9.1-010"]
def sfn (millisSinceEpoch : Nat) : Fin sfnPeriod :=
  ⟨millisSinceEpoch / 10 % sfnPeriod, Nat.mod_lt _ (by decide)⟩

/-- The SFN repeats every 10240 ms. -/
theorem sfn_periodic (t : Nat) : sfn (t + 10240) = sfn t := by
  apply Fin.ext
  simp only [sfn, sfnPeriod]
  omega

/-- A radio frame starts with the second of the reference: at a whole second
since the epoch, the elapsed time is a whole number of frames. -/
@[req "REQ-38401-9.1-008"]
theorem frame_aligned_with_second (s : Nat) : s * 1000 % 10 = 0 := by omega

#guard (sfn 0).val == 0 && (sfn 10).val == 1 && (sfn 10239).val == 1023 && (sfn 10240).val == 0

/-! ## Frequency synchronization -/

inductive TransportPort where
  | tdm | syncEthernet | otherEthernet
  deriving DecidableEq, Repr

/-- TDM and Synchronous Ethernet interfaces may be used for frequency
synchronization. -/
@[req "REQ-38401-9.1-011" "REQ-38401-9.1-013"]
def mayFrequencySync : TransportPort → Bool
  | .tdm | .syncEthernet => true
  | .otherEthernet => false

/-- The jitter and wander limits the clock design takes into account. -/
@[req "REQ-38401-9.1-012" "REQ-38401-9.1-014"]
def clockDesignReferences : TransportPort → List String
  | .tdm => ["ITU-T G.823", "ITU-T G.824", "ITU-T G.825"]
  | .syncEthernet => ["ITU-T G.8261/Y.1361 clause 9.2.1"]
  | .otherEthernet => []

end FiveGLean.TS38401
