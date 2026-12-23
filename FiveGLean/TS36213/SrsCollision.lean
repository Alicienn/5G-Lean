/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.SrsConfig

/-!
# TS 36.213 clause 8.2: collisions of the sounding reference signal

Which of SRS, PUSCH, PUCCH and PRACH is sent when they meet: between SRS trigger types, on the
same or another serving cell, with the shortened PUCCH formats, on a BL/CE UE and on the
switched-to TDD cells without PUSCH.
-/

namespace FiveGLean.TS36213.Srs

/-! ### Between trigger types -/

/-- The SRS transmissions left in a subframe: type 0 gives way to type 1 on the same cell,
before any other rule; type 2 is sent beside either. -/
@[req "REQ-36213-8.2-006" "REQ-36213-8.2-007" "REQ-36213-8.2-008" "REQ-36213-8.2-009"]
def prioritise (due : List Trigger) : List Trigger :=
  if .type1 ∈ due then due.filter (· != .type0) else due

/-- Types 0 and 1 are never both sent. -/
theorem prioritise_not_both (due : List Trigger) :
    ¬ (Trigger.type0 ∈ prioritise due ∧ Trigger.type1 ∈ prioritise due) := by
  unfold prioritise
  split
  · simp [List.mem_filter]
  · rename_i h
    exact fun ⟨_, h1⟩ => h h1

/-- Type 2 is never dropped by the type priority, and nothing new appears. -/
theorem prioritise_keeps (due : List Trigger) (t : Trigger) (ht : t ≠ .type0) :
    t ∈ prioritise due ↔ t ∈ due := by
  unfold prioritise
  split <;> simp [List.mem_filter, ht]

/-! ### With PUSCH -/

/-- The capability and configuration conditions under which type 0/1 SRS gives way to PUSCH and
normal PUCCH on the same symbol. -/
structure Setup where
  multipleTags : Bool
  upPtsAddType1 : Bool
  type2Configured : Bool
  differentCp : Bool
  pucchFdd : Bool

/-- The two cases of single timing advance group in which the plain rules apply. -/
def Setup.plain (s : Setup) : Bool :=
  !s.multipleTags && ((!s.upPtsAddType1 && !s.type2Configured) ||
    (!s.differentCp && !s.type2Configured))

/-- Type 0/1 SRS is not sent in a symbol it shares with PUSCH (in the plain cases, or PUSCH in
UpPTS), except on a TDD cell without PUSCH/PUCCH. -/
@[req "REQ-36213-8.2-026"]
def dropSrsForPusch (s : Setup) (puschInUpPts switchedCell : Bool) : Bool :=
  (s.plain || puschInUpPts) && !switchedCell

/-- The UE may drop SRS that overlaps PUSCH or PUCCH of another cell of the same timing advance
group, band and cyclic prefix. -/
@[req "REQ-36213-8.2-027" "REQ-36213-8.2-028"]
def mayDropOtherCell (t : Trigger) (sameTag sameBand sameCp pusch pucch : Bool) : Bool :=
  sameTag && sameBand && sameCp && (pusch || (t == .type2 && pucch))

/-! ### With PUCCH -/

/-- The PUCCH content that can meet SRS in a subframe. -/
inductive Pucch where
  | format2 (withHarq : Bool)
  | format2a2b
  | harqOrSr (shortened : Bool)
deriving DecidableEq, Repr

/-- What is sent of an SRS and a PUCCH that coincide: `(srs, pucch)`. -/
@[req "REQ-36213-8.2-029" "REQ-36213-8.2-030" "REQ-36213-8.2-031"]
def format2Collision (t : Trigger) (p : Pucch) : Bool × Bool :=
  match t, p with
  | .type0, .format2 _ => (false, true)
  | .type0, .format2a2b => (false, true)
  | .type1, .format2a2b => (false, true)
  | .type1, .format2 true => (false, true)
  | .type1, .format2 false => (true, false)
  | _, _ => (true, true)

/-- Type 0 SRS always gives way to format 2; type 1 wins only over format 2 without HARQ-ACK,
which is then not sent. -/
theorem format2Collision_one (p : Pucch) (hp : p ≠ .harqOrSr true ∧ p ≠ .harqOrSr false) :
    (format2Collision .type0 p).1 = false ∧
      ((format2Collision .type1 p) = (true, false) ↔ p = .format2 false) := by
  obtain ⟨h1, h2⟩ := hp
  cases p with
  | format2 b => cases b <;> simp [format2Collision]
  | format2a2b => simp [format2Collision]
  | harqOrSr b => cases b <;> simp_all

/-- Whether type 0/1 SRS is sent when it meets a PUCCH with HARQ-ACK and/or positive SR.
`symbolOverlap`: in FDD-TDD with an FDD primary cell the shortened format overlaps the SRS
symbol. -/
@[req "REQ-36213-8.2-032" "REQ-36213-8.2-033" "REQ-36213-8.2-034" "REQ-36213-8.2-035"]
def srsWithHarq (simultaneous shortened symbolOverlap : Bool) : Bool :=
  simultaneous && shortened && !symbolOverlap

/-- With `ackNackSRS-SimultaneousTransmission` false, or with the normal format, SRS is never
sent together with HARQ-ACK. -/
theorem srsWithHarq_false (sh o : Bool) : srsWithHarq false sh o = false ∧
    srsWithHarq true false o = false := by
  cases sh <;> cases o <;> decide

/-- PUCCH formats. -/
inductive PucchFormat where
  | f1 | f1a | f1b | f3 | f4 | f5
deriving DecidableEq, Repr

/-- Whether the UCI uses the shortened PUCCH format: in cell-specific SRS subframes of the
primary cell, whether or not the UE sends SRS there; formats 4 and 5 only when they overlap the
cell-specific SRS bandwidth, or when the UE sends SRS in the last symbol. Otherwise the normal
format. -/
@[req "REQ-36213-8.2-045" "REQ-36213-8.2-046" "REQ-36213-8.2-047" "REQ-36213-8.2-048"]
def shortenedPucch (f : PucchFormat) (cellSrsSubframe overlapsSrsBw sendsSrsLast : Bool) : Bool :=
  match f with
  | .f4 | .f5 => (cellSrsSubframe && overlapsSrsBw) || sendsSrsLast
  | _ => cellSrsSubframe

/-- For formats 1 to 3 the choice does not depend on the UE's own SRS. -/
theorem shortenedPucch_independent (f : PucchFormat) (hf : f ≠ .f4) (hf5 : f ≠ .f5)
    (c o a b : Bool) : shortenedPucch f c o a = shortenedPucch f c o b := by
  cases f <;> simp_all [shortenedPucch]

/-- With simultaneous transmission of HARQ-ACK and SRS, the shortened format of 1/1a/1b/3 is
used and the last symbol of HARQ-ACK or SR is punctured. -/
@[req "REQ-36213-8.2-044"]
def harqSymbols (simultaneous cellSrsSubframe : Bool) (normal : Nat) : Nat :=
  if simultaneous && cellSrsSubframe then normal - 1 else normal

/-! ### UpPTS and the BL/CE UE -/

/-- No SRS in UpPTS where it overlaps the PRACH region of preamble format 4 or leaves the uplink
bandwidth. -/
@[req "REQ-36213-8.2-036"]
def upPtsSrsAllowed (first len bandwidth : Nat) (prach : Nat → Bool) : Bool :=
  decide (first + len ≤ bandwidth) && (List.range' first len).all fun p => !prach p

/-- A BL/CE UE without `srs-UpPtsAdd` sends SRS only inside the narrowband of its PUSCH/PUCCH of
this and the next subframe. -/
@[req "REQ-36213-8.2-049"]
def blceSrsAllowed (srsPrbs : List Nat) (narrowbandNow narrowbandNext : Option (Nat → Bool)) :
    Bool :=
  [narrowbandNow, narrowbandNext].all fun nb => nb.all fun f => srsPrbs.all f

/-- Without PUSCH/PUCCH in either subframe there is no restriction. -/
theorem blceSrsAllowed_idle (p : List Nat) : blceSrsAllowed p none none = true := rfl

/-- The same UE does not send SRS in UpPTS at a frequency other than the DwPTS narrowband. -/
@[req "REQ-36213-8.2-050"]
def blceUpPtsAllowed (srsNarrowband dwPtsNarrowband : Nat) : Bool :=
  srsNarrowband == dwPtsNarrowband

/-! ### Carrier switching to a TDD cell without PUSCH -/

/-- Serving cell properties used to build the set `S(d)`. -/
structure CellInfo where
  band : Nat
  cp : Nat
  tag : Nat
deriving DecidableEq, Repr

/-- The cells that must be interrupted when `s_0(d)` is: same band, cyclic prefix and timing
advance group. -/
@[req "REQ-36213-8.2-037"]
def interruptedSet (cells : List CellInfo) (s0 : CellInfo) : List CellInfo :=
  cells.filter fun c => c == s0 || (c.band == s0.band && c.cp == s0.cp && c.tag == s0.tag)

/-- A cell of `S(d)` other than `s_0` agrees with it in band, cyclic prefix and group. -/
theorem interruptedSet_agrees (cells : List CellInfo) (s0 c : CellInfo)
    (h : c ∈ interruptedSet cells s0) : c.band = s0.band ∧ c.cp = s0.cp ∧ c.tag = s0.tag := by
  simp only [interruptedSet, List.mem_filter, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
  rcases h.2 with rfl | ⟨⟨h1, h2⟩, h3⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨h1, h2, h3⟩

/-- What is transmitted on a cell of `S(d)`. -/
inductive Other where
  /-- PUSCH or PUCCH with HARQ-ACK, positive SR, RI, PTI, CRI or wideband PMI only, or PRACH. -/
  | priority
  | puschAperiodicCsi
  | pusch (symbols : Nat)
  | pucch
  | srs (t : Trigger)
deriving DecidableEq, Repr

/-- What gives way when the SRS of the switched-to cell `d` overlaps a transmission in
`S(d)`: the SRS itself, or the other transmission. -/
inductive Drop where
  | srs
  | other
deriving DecidableEq, Repr

/-- The collision rules of carrier switching, in their order. -/
@[req "REQ-36213-8.2-038" "REQ-36213-8.2-039" "REQ-36213-8.2-040" "REQ-36213-8.2-041"]
def switchingDrop (srsType : Trigger) : Other → Drop
  | .priority => .srs
  | .puschAperiodicCsi => if srsType = .type0 then .srs else .other
  | .pusch n => if 1 < n then .other else .srs
  | .pucch => .other
  | .srs _ => .other

/-- The other PUCCH, SRS of type 0/1 and the overlapped type 2 symbols give way to the SRS of the
switched-to cell. -/
@[req "REQ-36213-8.2-042" "REQ-36213-8.2-043"]
theorem switchingDrop_other (t s : Trigger) :
    switchingDrop t .pucch = .other ∧ switchingDrop t (.srs s) = .other := ⟨rfl, rfl⟩

/-- A UE is not configured for SRS on a switched-to cell overlapping PDCCH monitoring of
subframes 0 or 5 of a cell it cannot receive and transmit beside. -/
@[req "REQ-36213-8.2-051"]
def switchingConfigValid (overlapsPdcch05 simultaneousCapable : Bool) : Bool :=
  simultaneousCapable || !overlapsPdcch05

/-! ### Subframes without SRS -/

/-- Type 0 SRS of an eIMTA cell in a frame without a detected UL/DL indication: not in a
subframe that the HARQ reference configuration makes downlink, unless PUSCH is sent there. -/
@[req "REQ-36213-8.2-052"]
def eimtaType0Allowed (indicationDetected referenceDownlink pusch : Bool) : Bool :=
  indicationDetected || !referenceDownlink || pusch

/-- No SRS in a subframe indicated as downlink by eIMTA, on a LAA SCell whose uplink ends at
symbol 3 or 6, or together with a Msg3 PUSCH. -/
@[req "REQ-36213-8.2-059" "REQ-36213-8.2-060" "REQ-36213-8.2-061"]
def srsSubframeAllowed (eimtaDownlink : Bool) (laaEndSymbol : Option Nat) (msg3Pusch : Bool) :
    Bool :=
  !eimtaDownlink && !(laaEndSymbol == some 3 || laaEndSymbol == some 6) && !msg3Pusch

/-- With slot transmission, type 2 SRS gives way in the overlapped symbol to slot PUSCH/PUCCH,
and to PRACH of the same cell. -/
@[req "REQ-36213-8.2-062" "REQ-36213-8.2-063"]
def type2Sent (ulSttiLength slotChannel prach : Bool) : Bool :=
  !(ulSttiLength && slotChannel) && !prach

end FiveGLean.TS36213.Srs
