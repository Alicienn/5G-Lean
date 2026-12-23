/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36211.Sync
import FiveGLean.TS36211.Dmrs

/-!
# TS 36.211: sidelink synchronization signals, reference signal parameters and priorities

Clauses 9.1.3, 9.7 and 9.8.
-/

namespace FiveGLean.TS36211.Sidelink

open FiveGLean.Spec
open FiveGLean.TS36211.Dmrs (Sidelink)

/-! ## Synchronization signals (clause 9.7) -/

/-- Root index of the primary sidelink synchronization signal for `N_ID^SL` in `0 .. 335`:
26 for identities in coverage (`0 .. 167`), 37 out of coverage. -/
def psssRoot (nId : Nat) : Nat := if nId ≤ 167 then 26 else 37

/-- The two root sequences are complex conjugates of each other. -/
theorem psss_conjugate : ∀ n < 62, (Sync.pssPhase 26 n + Sync.pssPhase 37 n) % 126 = 0 := by
  decide

/-- `(N_ID^(1), N_ID^(2))` of the secondary signal. -/
def sssIdentity (nId : Nat) : Nat × Nat := (nId % 168, nId / 168)

/-- The 336 identities have different pairs, with `N_ID^(2) < 2`. -/
theorem sssIdentity_spec (nId : Nat) (h : nId < 336) :
    (sssIdentity nId).1 < 168 ∧ (sssIdentity nId).2 < 2 ∧
      168 * (sssIdentity nId).2 + (sssIdentity nId).1 = nId := by
  simp only [sssIdentity]
  omega

/-- The secondary signal is that of subframe 0 in transmission modes 1 and 2, of subframe 5 in
modes 3 and 4. -/
def ssss (mode34 : Bool) (nId i : Nat) : Int :=
  Sync.sss (sssIdentity nId).1 (sssIdentity nId).2 mode34 i

/-- Subcarrier of element `n` of either signal. -/
def subcarrier (nRbSl n : Nat) : Nat := n + nRbSl * 12 / 2 - 31

/-- Elements `(k, slot, l)` of the primary signal, on antenna port 1020: the sequence in two
symbols of the first slot. -/
@[req "REQ-36211-9.7.1.2-001"]
def psssElements (ext : Bool) (nRbSl : Nat) : List (Nat × Nat × Nat) :=
  (if ext then [0, 1] else [1, 2]).flatMap fun l =>
    (List.range 62).map fun n => (subcarrier nRbSl n, 0, l)

/-- Elements of the secondary signal, in two symbols of the second slot. -/
@[req "REQ-36211-9.7.2.2-001"]
def ssssElements (ext : Bool) (nRbSl : Nat) : List (Nat × Nat × Nat) :=
  (if ext then [3, 4] else [4, 5]).flatMap fun l =>
    (List.range 62).map fun n => (subcarrier nRbSl n, 1, l)

/-- The two signals share no element. -/
theorem psss_ssss_disjoint (ext : Bool) (nRbSl : Nat) :
    ∀ e ∈ psssElements ext nRbSl, e ∉ ssssElements ext nRbSl := by
  intro e he h
  simp only [psssElements, ssssElements, List.mem_flatMap, List.mem_map] at he h
  obtain ⟨_, _, _, _, rfl⟩ := he
  obtain ⟨_, _, _, _, h⟩ := h
  simp at h

/-- With an even or odd number of resource blocks of at least six, the signals stay inside the
grid. -/
theorem subcarrier_lt (nRbSl n : Nat) (hn : n < 62) (h : 6 ≤ nRbSl) :
    subcarrier nRbSl n < nRbSl * 12 := by
  unfold subcarrier
  omega

/-! ## Reference signal parameters (Tables 9.8-1 to 9.8-3) -/

/-- The parameters of clause 5.5.2.1 for a sidelink reference signal. -/
structure Params where
  groupHopping : Bool
  /-- Sequence-shift pattern `f_ss`. -/
  fss : Nat
  /-- Cyclic shift `n_cs`. -/
  ncs : Nat
  /-- Orthogonal sequence. -/
  cover : List Int
  deriving DecidableEq, Repr

/-- The sequence of `len` ones, or alternating signs when the identity is odd. -/
def orthogonal (len nId : Nat) : List Int :=
  (List.range len).map fun i => if nId % 2 = 1 ∧ i % 2 = 1 then -1 else 1

/-- Tables 9.8-1 to 9.8-3. `nId` is `n_ID^SA` (PSSCH modes 1 and 2), `n_ID^X` (modes 3 and 4) or
`N_ID^SL` (PSBCH); `shift34` the cyclic shift chosen for PSCCH in modes 3 and 4. No sequence
hopping is used. -/
@[req "REQ-36211-9.8-002"]
def params (mode34 : Bool) (ch : Sidelink) (nId shift34 : Nat) : Params :=
  match ch with
  | .pssch =>
    { groupHopping := true
      fss := if mode34 then nId / 16 % 30 else nId % 30
      ncs := nId / 2 % 8
      cover := orthogonal (if mode34 then 4 else 2) nId }
  | .psccch =>
    { groupHopping := false
      fss := if mode34 then 8 else 0
      ncs := if mode34 then shift34 else 0
      cover := orthogonal (if mode34 then 4 else 2) 0 }
  | .psdch => { groupHopping := false, fss := 0, ncs := 0, cover := orthogonal 2 0 }
  | .psbch =>
    { groupHopping := false
      fss := nId / 16 % 30
      ncs := nId / 2 % 8
      cover := orthogonal (if mode34 then 3 else 2) nId }

/-- The orthogonal sequence has one value per reference symbol of the subframe of Table 9.8, and
per value of `m`. -/
theorem params_cover_length (mode34 ext : Bool) (ch : Sidelink) (nId s : Nat)
    (h : mode34 = true → ch ≠ .psdch) :
    (params mode34 ch nId s).cover.length =
      (Dmrs.sidelinkDmrsSymbols mode34 ext ch).1.length +
        (Dmrs.sidelinkDmrsSymbols mode34 ext ch).2.length ∧
    (params mode34 ch nId s).cover.length = Dmrs.sidelinkMValues mode34 ch := by
  cases mode34 <;> cases ch <;>
    simp [params, orthogonal, Dmrs.sidelinkDmrsSymbols, Dmrs.sidelinkMValues] at h ⊢

/-- The cyclic shift of PSCCH in modes 3 and 4 is one of 0, 3, 6 and 9, the same for all
reference symbols of the subframe. -/
@[req "REQ-36211-9.8-011"]
def validPscchShift (shift : Nat) : Bool := [0, 3, 6, 9].contains shift

/-- Table 9.2.1-1: antenna ports of the sidelink channels, `none` for the synchronization
signals. -/
@[req "REQ-36211-9.8-004"]
def antennaPort : Option Sidelink → Nat
  | some .pssch | some .psccch | some .psdch => 1000
  | some .psbch => 1010
  | none => 1020

/-! ## Simultaneous transmissions and receptions (clause 9.1.3) -/

/-- Kinds of transmission or reception that may compete. -/
inductive Activity
  /-- PRACH (uplink only). -/
  | prach
  /-- Any other uplink or downlink transmission. -/
  | cellular
  /-- PSSS, SSSS, PSBCH, PSSCH, PSCCH. -/
  | communication
  /-- PSDCH or SLSS for PSDCH, on a carrier configured by the eNodeB. -/
  | discovery
  /-- Discovery on a carrier not configured by the eNodeB. -/
  | discoveryOther
  deriving DecidableEq, Repr

/-- Priority (0 highest) of a transmission of a UE with limited capabilities, `gap` in a subframe of
`discTxGapConfig`: there discovery goes before uplink other than PRACH; elsewhere uplink goes
first. Communication goes before discovery. -/
@[req "REQ-36211-9.1.3-006" "REQ-36211-9.1.3-007" "REQ-36211-9.1.3-008"]
def txPriority (gap : Bool) : Activity → Nat
  | .prach => 0
  | .cellular => if gap then 3 else 0
  | .communication => 1
  | .discovery | .discoveryOther => 2

/-- Priority of a reception: in a subframe of `discRxGapConfig` discovery goes before downlink;
elsewhere downlink goes first, then communication, discovery on configured carriers, and
discovery on other ones. -/
@[req "REQ-36211-9.1.3-009" "REQ-36211-9.1.3-010" "REQ-36211-9.1.3-011"]
def rxPriority (gap : Bool) : Activity → Nat
  | .prach | .cellular => if gap then 4 else 0
  | .communication => 1
  | .discovery => 2
  | .discoveryOther => 3

/-- Outside the gaps, cellular traffic is never preempted by sidelink. -/
theorem no_gap_cellular_first (a : Activity) :
    txPriority false .cellular ≤ txPriority false a ∧
      rxPriority false .cellular ≤ rxPriority false a := by
  cases a <;> decide

/-- In a transmission gap only PRACH and sidelink communication rank above discovery. -/
theorem gap_discovery (a : Activity) (h : txPriority true a < txPriority true .discovery) :
    a = .prach ∨ a = .communication := by
  cases a <;> simp [txPriority] at h ⊢

/-- In a `discTxGapConfig` subframe, an uplink transmission other than PRACH that overlaps PSDCH or
its SLSS is not sent. -/
@[req "REQ-36211-9.1.3-001"]
def uplinkBlocked (gap prach overlapsDiscovery : Bool) : Bool := gap && !prach && overlapsDiscovery

/-- Otherwise (modes 1 and 2 and discovery) no sidelink transmission overlaps an uplink one. -/
@[req "REQ-36211-9.1.3-002"]
def sidelinkBlocked (gap overlapsUplink : Bool) : Bool := !gap && overlapsUplink

/-- No PSDCH, PSCCH or PSSCH in a sidelink subframe configured for synchronization. -/
@[req "REQ-36211-9.1.3-003"]
def allowedInSyncSubframe : Option Sidelink → Bool
  | some .pssch | some .psccch | some .psdch => false
  | some .psbch | none => true

/-- No sidelink transmission in a subframe where the UE sends SRS, except PSSCH in mode 1 with the
cyclic prefix of PUSCH. -/
@[req "REQ-36211-9.1.3-005"]
def allowedWithSrs (ch : Option Sidelink) (mode1 sameCpAsPusch : Bool) : Bool :=
  ch == some .pssch && mode1 && sameCpAsPusch

end FiveGLean.TS36211.Sidelink
