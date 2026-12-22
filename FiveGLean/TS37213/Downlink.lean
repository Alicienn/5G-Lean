/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37213.Contention
import FiveGLean.TS37213.Energy

/-!
# TS 37.213 clauses 4.1, 4.1.2, 4.1.3 and 4.1.6: downlink

Which channel access procedure a DL transmission uses, the rules for sharing a
channel occupancy, and access to several channels (Type A and Type B). The
selection of a channel, the random draws and the sensing results are inputs.
-/

namespace FiveGLean.TS37213

/-! ## Scope and Type 1 applicability (4.1, 4.1.1) -/

/-- The nodes that access the channel with the procedures of clause 4.1: an eNB
on LAA SCells, and a gNB unless `channelAccessMode-r16 = 'semiStatic'`. -/
@[req "REQ-37213-4.1-001" "REQ-37213-4.1-003"]
def usesDlProcedures (node : Node) (semiStatic : Bool) : Bool :=
  match node with
  | .eNB => true
  | .gNB => !semiStatic

/-- A DL transmission of an eNB or gNB. -/
structure DlTx where
  node : Node
  /-- Carries PDSCH, PDCCH or EPDCCH. -/
  dataOrControl : Bool
  durationUs : Nat
  discoveryBurst : Bool := false
  pdsch : Bool := false
  unicast : Bool := false
  /-- Discovery burst duty cycle is at most 1/20. -/
  dutyAtMost20th : Bool := false
  deriving Repr

/-- Type 1 applies to every gNB transmission and to eNB transmissions with
PDSCH, PDCCH or EPDCCH. -/
@[req "REQ-37213-4.1.1-002" "REQ-37213-4.1.1-003" "REQ-37213-4.1.1-004"]
def type1Applies (t : DlTx) : Bool :=
  match t.node with
  | .gNB => true
  | .eNB => t.dataOrControl

/-! ## Type 2 applicability (4.1.2) -/

/-- How a transmission follows a UE transmission in a shared occupancy. -/
abbrev GapUs := Nat

/-- Type 2A without a preceding UE transmission: a discovery burst (eNB without
PDSCH; gNB alone or with non-unicast information, duty cycle at most 1/20) of
at most 1 ms. -/
@[req "REQ-37213-4.1.2-003" "REQ-37213-4.1.2-004" "REQ-37213-4.1.2-005"]
def type2aForDiscovery (t : DlTx) : Bool :=
  t.discoveryBurst && decide (t.durationUs ≤ 1000) &&
  match t.node with
  | .eNB => !t.pdsch
  | .gNB => !t.unicast && t.dutyAtMost20th

/-- Type 2 types allowed after a gap following a UE transmission in a shared
occupancy: a 25 µs gap allows 2A, a 16 µs gap 2B, a gap of up to 16 µs 2C. -/
@[req "REQ-37213-4.1.2-006" "REQ-37213-4.1.2-007"]
def type2AfterUl (node : Node) (gap : GapUs) : List Type2 :=
  match node with
  | .eNB => if gap = 25 then [.a] else []
  | .gNB =>
    (if gap = 25 then [.a] else []) ++ (if gap = 16 then [.b] else []) ++
    (if gap ≤ 16 then [.c] else [])

/-- An eNB performing Type 2 uses Type 2A. -/
@[req "REQ-37213-4.1.2-002"]
def enbType2 : Type2 := .a

/-! ## Sharing an occupancy initiated by a UE (4.1.3) -/

/-- The DCI content of an eNB transmission that follows autonomous PUSCH. -/
structure CotSharingPdcch where
  symbols : Nat
  containsAulDfiOrGrant : Bool
  containsPdsch : Bool := false
  deriving Repr

/-- eNB sharing: AUL-UCI indicating `1` in subframe `n` allows a PDCCH-only
transmission of at most two symbols in subframe `n + X` after Type 2A. -/
@[req "REQ-37213-4.1.3-001" "REQ-37213-4.1.3-002"]
def enbCotShareSubframe (cotSharingInd : Bool) (n x : Nat) (p : CotSharingPdcch) : Option Nat :=
  if cotSharingInd && decide (p.symbols ≤ 2) && !p.containsPdsch && p.containsAulDfiOrGrant
  then some (n + x) else none

/-- A gNB transmission inside a UE initiated occupancy. -/
structure SharedDl where
  /-- Contains a transmission to the initiating UE. -/
  toInitiator : Bool
  /-- UEs that get unicast user plane data. -/
  unicastDataUes : List Nat
  durationSymbols : Nat
  deriving Repr

/-- Maximum symbols of a shared DL transmission without a sharing threshold,
per subcarrier spacing in kHz. -/
def sharedDlMaxSymbols (scsKhz : Nat) : Nat :=
  if scsKhz = 15 then 2 else if scsKhz = 30 then 4 else 8

/-- The content rule: the transmission includes the initiating UE, and unicast
user plane data goes only to it. -/
@[req "REQ-37213-4.1.3-003" "REQ-37213-4.1.3-004"]
def sharedDlContentOk (initiator : Nat) (d : SharedDl) : Bool :=
  d.toInitiator && d.unicastDataUes.all (· == initiator)

/-- Without `ul-toDL-COT-SharingED-Threshold-r16`: no unicast user data and at
most 2, 4 or 8 symbols at 15, 30 or 60 kHz. -/
@[req "REQ-37213-4.1.3-005" "REQ-37213-4.1.3-014"]
def sharedDlNoThresholdOk (scsKhz : Nat) (d : SharedDl) : Bool :=
  d.unicastDataUes.isEmpty && decide (d.durationSymbols ≤ sharedDlMaxSymbols scsKhz)

/-- Allowed Type 2 procedures of the gNB for a gap after the UE transmission in
the UE initiated occupancy: up to 16 µs 2C, 25 µs 2A, 16 µs 2B. -/
@[req "REQ-37213-4.1.3-006" "REQ-37213-4.1.3-007"]
def gnbTypesInUeCot (gap : GapUs) : List Type2 := type2AfterUl .gNB gap

/-- One row of `cg-COT-SharingList-r16`. `none` is the "not available" row. -/
structure CotSharingRow where
  duration : Nat
  offset : Nat
  capc : Capc
  deriving DecidableEq, Repr

/-- The configured table. -/
abbrev CotSharingTable := List (Option CotSharingRow)

/-- The table has a row that says sharing is not available. -/
@[req "REQ-37213-4.1.3-009" "REQ-37213-4.1.3-010" "REQ-37213-4.1.3-011"]
def cotTableOk (t : CotSharingTable) : Bool := t.contains none

/-- CG-UCI in slot `n` with row `i`: the gNB may share from slot `n + O` for `D`
slots with class `p`. The result is `(firstSlot, endSlot, p)`. -/
@[req "REQ-37213-4.1.3-008" "REQ-37213-4.1.3-012"]
def cgSharedSlots (t : CotSharingTable) (i n : Nat) : Option (Nat × (Nat × Capc)) :=
  match t[i]? with
  | some (some row) => some (n + row.offset, n + row.offset + row.duration, row.capc)
  | _ => none

/-- Without the threshold, indication `1` lets the gNB start `X =
cg-COT-SharingOffset * 14` symbols after the end of the slot with CG-UCI. -/
@[req "REQ-37213-4.1.3-013"]
def cgSharedStartSymbol (indication : Bool) (slotEndSymbol offsetSlots : Nat) : Option Nat :=
  if indication then some (slotEndSymbol + offsetSlots * 14) else none

/-- In the gNB initiated occupancy shared with a UE, the gNB may transmit after
the UE if every gap is at most 25 µs. -/
@[req "REQ-37213-4.1.3-015" "REQ-37213-4.1.3-016"]
def gnbMayResumeAfterUl (gaps : List GapUs) : Bool := gaps.all (fun g => decide (g ≤ 25))

/-- The Type 2 procedures then: 2A for 25 µs, 2B for 16 µs, 2C up to 16 µs. -/
@[req "REQ-37213-4.1.3-017" "REQ-37213-4.1.3-018"]
def gnbTypesInGnbCot (gap : GapUs) : List Type2 := type2AfterUl .gNB gap

/-! ## Multiple channels (4.1.6) -/

/-- The multi channel procedure in use. -/
inductive MultiType | a1 | a2 | b1 | b2
  deriving DecidableEq, Repr

/-- Index of the largest window (the first one on ties). -/
def argmaxCw : List Nat → Nat
  | [] => 0
  | w :: ws => if ws.all (fun x => decide (x ≤ w)) then 0 else argmaxCw ws + 1

/-- Type A: each channel runs the Type 1 procedure; in A1 with its own counter,
in A2 all with the counter drawn for the channel of largest `CW_p`. `rands` are
the random draws per channel. -/
@[req "REQ-37213-4.1.6.1-001" "REQ-37213-4.1.6.1-002" "REQ-37213-4.1.6.1.1-001"]
def typeACounters (ty : MultiType) (cws rands : List Nat) : List Nat :=
  match ty with
  | .a2 =>
    let j := argmaxCw cws
    let n := drawCounter (cws.getD j 0) (rands.getD j 0)
    cws.map (fun _ => n)
  | _ => (cws.zip rands).map (fun (w, r) => drawCounter w r)

/-- In Type A2 every channel gets the counter of the channel with the largest
window. -/
@[req "REQ-37213-4.1.6.1.2-001" "REQ-37213-4.1.6.1.2-002"]
def typeA2Counter (cws rands : List Nat) : List Nat := typeACounters .a2 cws rands

theorem typeA2_uniform (cws rands : List Nat) (a b : Nat)
    (ha : a ∈ typeA2Counter cws rands) (hb : b ∈ typeA2Counter cws rands) : a = b := by
  simp only [typeA2Counter, typeACounters, List.mem_map] at ha hb
  obtain ⟨_, _, rfl⟩ := ha
  obtain ⟨_, _, rfl⟩ := hb
  rfl

/-- What a channel does after the node ceases transmission on another one. -/
inductive AfterCease
  /-- Resume decrementing after waiting `4 T_sl`. -/
  | waitThenResume (waitUs : Nat)
  | reinitialise
  /-- Continue unchanged. -/
  | unchanged
  deriving DecidableEq, Repr

/-- Type A1 without a guarantee of absence of other technologies: after waiting
`4 T_sl`, or after reinitialising `N`. -/
@[req "REQ-37213-4.1.6.1.1-002"]
def typeA1AfterCease (noOtherTech : Bool) : List AfterCease :=
  if noOtherTech then [.unchanged] else [.waitThenResume (4 * tsl), .reinitialise]

/-- Type A2: ceasing on a channel that determined `N` reinitialises all. -/
@[req "REQ-37213-4.1.6.1.2-003"]
def typeA2AfterCease : AfterCease := .reinitialise

/-- Every PDSCH that overlaps a channel counts for the window of that channel.
Channels and PDSCH allocations are `[first, stop)` resource block ranges. -/
@[req "REQ-37213-4.1.6.1.1-003" "REQ-37213-4.1.6.1.2-004" "REQ-37213-4.1.6.2.2-002"]
def overlapsChannel (ch pdsch : Nat × Nat) : Bool :=
  decide (pdsch.1 < ch.2) && decide (ch.1 < pdsch.2)

/-- For the whole set of channels (B1). -/
@[req "REQ-37213-4.1.6.2.1-004"]
def overlapsAny (chs : List (Nat × Nat)) (pdsch : Nat × Nat) : Bool :=
  chs.any (fun c => overlapsChannel c pdsch)

/-- Without intra-cell guard bands the gNB may not transmit on any channel of
the carrier bandwidth if one of them fails. `ok` lists the outcome per channel
of the carrier. -/
@[req "REQ-37213-4.1.6.1-003" "REQ-37213-4.1.6.2-012"]
def carrierTransmittable (intraCellGuard : Bool) (ok : List Bool) : List Bool :=
  if intraCellGuard then ok else
    if ok.all id then ok else ok.map (fun _ => false)

theorem noGuard_all_or_nothing (ok : List Bool) (h : ok.all id = false) :
    carrierTransmittable false ok = ok.map (fun _ => false) := by
  simp [carrierTransmittable, h]

/-- How the reference channel of Type B is chosen: per transmission, or at most
once every second. -/
@[req "REQ-37213-4.1.6.2-001" "REQ-37213-4.1.6.2-002" "REQ-37213-4.1.6.2-003"]
def mayReselect (perTransmission : Bool) (sinceLastMs : Nat) : Bool :=
  perTransmission || decide (1000 ≤ sinceLastMs)

/-- The channel chosen uniformly: the random draw reduced to the set. -/
@[req "REQ-37213-4.1.6.2-004"]
def selectChannel (channels : List Nat) (random : Nat) : Option Nat :=
  channels[random % channels.length]?

theorem selectChannel_mem (channels : List Nat) (r c : Nat)
    (h : selectChannel channels r = some c) : c ∈ channels :=
  List.mem_of_getElem? h

/-- Sensing interval of the other channels in Type B, `T_mc = 25 µs`. -/
def tmcUs : Nat := 25

/-- Another channel `c_i` is idle for `T_mc` if it is idle during all the times
in `T_mc` at which the node does idle sensing on `c_j`; then it may transmit on
it. `samples` pairs "idle sensing on `c_j`" with "idle on `c_i`". -/
@[req "REQ-37213-4.1.6.2-005" "REQ-37213-4.1.6.2-007" "REQ-37213-4.1.6.2-008"
  "REQ-37213-4.1.6.2-009"]
def otherChannelIdle (samples : List (Bool × Bool)) : Bool :=
  samples.all (fun (onJ, idleI) => !onJ || idleI)

/-- On `c_i` a transmission does not exceed the maximum occupancy time
determined with the access parameters of `c_j`. -/
@[req "REQ-37213-4.1.6.2-010"]
def typeBWithinMcot (classOfJ : Capc) (noOtherTech : Bool) (durationUs : Nat) : Bool :=
  withinMcot (dlMcotMs classOfJ noOtherTech) durationUs

/-- The set of channels selected by the gNB is a subset of one of the sets of
channel frequencies of TS 38.104 (given as input). -/
@[req "REQ-37213-4.1.6.2-011" "REQ-37213-4.1.6.2-006"]
def validChannelSet (rasterSets : List (List Nat)) (c : List Nat) : Bool :=
  rasterSets.any (fun s => c.all s.contains)

/-- Type B1 keeps one window for the set; step 2 uses the HARQ-ACK values of all
channels in the reference subframe. -/
@[req "REQ-37213-4.1.6.2.1-001" "REQ-37213-4.1.6.2.1-002" "REQ-37213-4.1.6.2.1-003"]
def typeB1Decision (valuesPerChannel : List (List Bool)) : CwDecision :=
  enbHarqDecision valuesPerChannel.flatten

/-- Type B2 keeps a window per channel and draws `N_init` for `c_j` with the
largest window of the set. -/
@[req "REQ-37213-4.1.6.2.2-001" "REQ-37213-4.1.6.2.2-003"]
def typeB2Counter (cws : List Nat) (random : Nat) : Nat :=
  drawCounter (cws.getD (argmaxCw cws) 0) random

end FiveGLean.TS37213
