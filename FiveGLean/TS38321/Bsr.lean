/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.BsrTables
import FiveGLean.TS38321.Lcp

/-!
# TS 38.321 clause 5.4.5: buffer status reporting

In plain words: the gNB can only schedule uplink resources if it knows how much
data the UE has. The UE reports its buffers per logical channel group (LCG) in a
BSR MAC control element. A BSR is triggered when data arrives for a channel of
higher priority than everything buffered ("regular"), when the retransmission
timer expires while data is waiting ("regular"), when the periodic timer
expires ("periodic"), or when a grant has spare room that padding bits would
waste ("padding"). A regular BSR that cannot be sent in an available grant
makes the UE send a scheduling request. The format (short, long, refined long,
truncated, and the extended IAB variants) depends on how many groups have data
and on how much room there is.

This module has:

* the buffer size index functions over the tables of 6.1.3.1 (`bsIndex5`,
  `bsIndex8`, `bsIndexRefined`) with proofs that the index is an upper bound
  and is monotone (`bsIndex5_bound`, `bsIndex5_mono`);
* the trigger rule for a regular BSR (`regularTrigger`);
* the BSR format choice for regular/periodic and padding BSRs
  (`chooseRegular`, `choosePadding`), the order of the LCGs in a truncated
  BSR (`truncatedOrder`) and what a padding BSR reports (`paddingReport`);
* a timed machine `BsrMachine` with `periodicBSR-Timer`, `retxBSR-Timer` and
  `logicalChannelSR-DelayTimer`.

Theorems: `bsIndex5_bound`, `bsIndex5_mono`, `regular_when_higher_priority`,
`regular_when_nothing_buffered`, `evaluate_at_most_one_bsr`,
`evaluate_regular_over_padding`, `pduWithBsr_cancels`.

Sizes of the BSR MAC CEs and their subheaders (needed for the padding
decisions) are a parameter `BsrSizes`; `BsrSizes.default` follows the figures
of 6.1.3.1 and the subheader formats of 6.1.2 for the non-IAB formats (AMB-9703).
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-! ## Buffer size levels -/

/-- Index of the first level whose upper bound is at least `x`; the length of
the list if there is none. -/
def levelIdx : List Nat → Nat → Nat
  | [], _ => 0
  | b :: t, x => if x ≤ b then 0 else 1 + levelIdx t x

theorem levelIdx_le_length : ∀ (l : List Nat) (x : Nat), levelIdx l x ≤ l.length
  | [], _ => by simp [levelIdx]
  | b :: t, x => by
    unfold levelIdx; split
    · simp
    · have := levelIdx_le_length t x; simp; omega

/-- A level inside the list is an upper bound of the value. -/
theorem levelIdx_bound : ∀ (l : List Nat) (x b : Nat), l[levelIdx l x]? = some b → x ≤ b
  | [], _, _, h => by simp [levelIdx] at h
  | c :: t, x, b, h => by
    unfold levelIdx at h
    by_cases hx : x ≤ c
    · simp only [hx, ite_true] at h
      simp at h
      omega
    · simp only [hx, ite_false] at h
      have h' : t[levelIdx t x]? = some b := by
        rw [Nat.add_comm] at h; simpa using h
      exact levelIdx_bound t x b h'

/-- A larger value never gets a smaller level. -/
theorem levelIdx_mono (l : List Nat) :
    ∀ {x y : Nat}, x ≤ y → levelIdx l x ≤ levelIdx l y := by
  induction l with
  | nil => intro x y _; simp [levelIdx]
  | cons b t ih =>
    intro x y hxy
    unfold levelIdx
    by_cases hx : x ≤ b
    · simp [hx]
    · have hy : ¬ y ≤ b := by omega
      simp only [hx, hy, ite_false]
      have := ih hxy
      omega

/-- 5-bit Buffer Size field (Table 6.1.3.1-1): index 31 is `> 150000`. -/
def bsIndex5 (bytes : Nat) : Nat := levelIdx bsTable5 bytes

/-- 8-bit Buffer Size field (Table 6.1.3.1-2): index 254 is `> 81338368`. -/
def bsIndex8 (bytes : Nat) : Nat := levelIdx bsTable8 bytes

/-- The refined table 3 applies to a volume above 4751 and up to 750000 bytes
(Refined Long BSR, LCG with `additionalBS-TableAllowed`). -/
def inRefinedRange (bytes : Nat) : Bool := decide (4751 < bytes ∧ bytes ≤ 750000)

/-- Level in Table 6.1.3.1-3 (index 0 is `> 4751 and ≤ 5000`). -/
def bsIndexRefined (bytes : Nat) : Nat := levelIdx bsTable8Refined bytes

/-- The reported level is an upper bound of the buffer size: the gNB never
underestimates (Table 6.1.3.1-1, below the open-ended last level 31). -/
theorem bsIndex5_bound (bytes : Nat) (b : Nat) (h : bsTable5[bsIndex5 bytes]? = some b) :
    bytes ≤ b := levelIdx_bound bsTable5 bytes b h

theorem bsIndex8_bound (bytes : Nat) (b : Nat) (h : bsTable8[bsIndex8 bytes]? = some b) :
    bytes ≤ b := levelIdx_bound bsTable8 bytes b h

/-- More data never lowers the reported level. -/
theorem bsIndex5_mono {x y : Nat} (h : x ≤ y) : bsIndex5 x ≤ bsIndex5 y :=
  levelIdx_mono bsTable5 h

theorem bsIndex8_mono {x y : Nat} (h : x ≤ y) : bsIndex8 x ≤ bsIndex8 y :=
  levelIdx_mono bsTable8 h

/-! ## Logical channels and groups -/

/-- A logical channel as seen by the BSR procedure. -/
structure BsrLch where
  id : Nat
  /-- Priority value (lower is higher priority). -/
  priority : Nat
  /-- Logical channel group, if the channel belongs to one. -/
  lcg : Option Nat := none
  /-- Data available for transmission (data volume calculation of 38.322/38.323). -/
  data : Nat := 0
  logicalChannelSrDelayTimerApplied : Bool := false
  logicalChannelSrMask : Bool := false
  deriving Repr, DecidableEq

/-- Channels of an LCG that hold data: a logical channel is allocated to an LCG
using `logicalChannelGroup` (the field `lcg`), and only channels of an LCG count in
the buffer status. -/
def BsrLch.buffered (c : BsrLch) : Bool := c.lcg.isSome && decide (0 < c.data)

/-- The trigger condition of a regular BSR when UL data becomes available for
channel `j` (`chs` is the state before the arrival, `j` included with no
data): `j` belongs to an LCG and either has a higher priority than every
channel (of an LCG) that has data, or no channel of an LCG has data (AMB-9704
on "any logical channel"). -/
@[req "REQ-38321-5.4.5-003" "REQ-38321-5.4.5-004" "REQ-38321-5.4.5-005"]
def regularTrigger (chs : List BsrLch) (j : BsrLch) : Bool :=
  j.lcg.isSome &&
    (chs.all fun c => !c.buffered || decide (j.priority < c.priority))

theorem regular_when_higher_priority (chs : List BsrLch) (j : BsrLch) (hj : j.lcg.isSome)
    (h : ∀ c ∈ chs, c.buffered → j.priority < c.priority) : regularTrigger chs j = true := by
  unfold regularTrigger
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨hj, fun c hc => ?_⟩
  by_cases hb : c.buffered
  · simp [hb, h c hc hb]
  · simp [hb]

/-- If no channel of an LCG has data, new data in an LCG triggers a regular BSR. -/
theorem regular_when_nothing_buffered (chs : List BsrLch) (j : BsrLch) (hj : j.lcg.isSome)
    (h : ∀ c ∈ chs, c.buffered = false) : regularTrigger chs j = true :=
  regular_when_higher_priority chs j hj (fun c hc hb => by rw [h c hc] at hb; simp at hb)

/-! ## BSR formats -/

/-- The BSR MAC CE formats chosen by the procedure (6.1.3.1). -/
inductive BsrFormat where
  | short
  | long
  | refinedLong
  | shortTruncated
  | longTruncated
  | extendedShort
  | extendedLong
  | extendedShortTruncated
  | extendedLongTruncated
  deriving Repr, DecidableEq

/-- Whether the format is a truncated one (periodicBSR-Timer is not started
when all generated BSRs are truncated). -/
def BsrFormat.isTruncated : BsrFormat → Bool
  | .shortTruncated | .longTruncated | .extendedShortTruncated | .extendedLongTruncated => true
  | _ => false

/-- An LCG with data: id, total bytes, `additionalBS-TableAllowed`. -/
structure LcgData where
  id : Nat
  bytes : Nat
  additionalTable : Bool := false
  deriving Repr, DecidableEq

/-- Sizes in bits of a BSR MAC CE plus its subheader, for `n` buffer size
fields. A parameter of the padding decisions. -/
abbrev BsrSizes := BsrFormat → Nat → Nat

/-- Default sizes: Short (and truncated, extended short) 1 octet CE and 1 octet
subheader; Long family 1 octet LCG bitmap and one octet per field behind a
2-octet subheader; refined long and extended formats behind a 3-octet
subheader (eLCID) with one more octet per field for the BT bitmap where
applicable (AMB-9703). -/
def BsrSizes.default : BsrSizes
  | .short, _ | .shortTruncated, _ => 16
  | .extendedShort, _ | .extendedShortTruncated, _ => 24 + 8
  | .long, n | .longTruncated, n => 16 + 8 + 8 * n
  | .refinedLong, n => 24 + 8 + 8 * n
  | .extendedLong, n | .extendedLongTruncated, n => 24 + 8 + 8 * n

/-- Format of a regular or periodic BSR (5.4.5), for an entity without
`logicalChannelGroupIAB-Ext`. -/
@[req "REQ-38321-5.4.5-010" "REQ-38321-5.4.5-011" "REQ-38321-5.4.5-012" "REQ-38321-5.4.5-013"]
def chooseRegular (lcgs : List LcgData) : BsrFormat :=
  if lcgs.any (fun l => l.additionalTable && inRefinedRange l.bytes) then .refinedLong
  else if 1 < lcgs.length then .long
  else match lcgs with
    | [l] => if l.additionalTable && decide (750000 < l.bytes) then .long else .short
    | _ => .short

/-- Format of a regular or periodic BSR for an entity with
`logicalChannelGroupIAB-Ext`; `maxLcgId` is the highest configured LCG id. -/
@[req "REQ-38321-5.4.5-015" "REQ-38321-5.4.5-016" "REQ-38321-5.4.5-017"]
def chooseRegularIab (lcgs : List LcgData) (maxLcgId : Nat) : BsrFormat :=
  if 1 < lcgs.length then (if maxLcgId ≤ 7 then .long else .extendedLong) else .extendedShort

/-- Format of a padding BSR (non-IAB entity); `none` if the padding does not
fit any BSR. -/
@[req "REQ-38321-5.4.5-021" "REQ-38321-5.4.5-022" "REQ-38321-5.4.5-023"]
def choosePadding (sz : BsrSizes) (padBits : Nat) (lcgs : List LcgData) : Option BsrFormat :=
  let n := lcgs.length
  if sz .short 0 ≤ padBits ∧ padBits < sz .long n then
    if 1 < n then
      (if padBits = sz .short 0 then some .shortTruncated else some .longTruncated)
    else some .short
  else if lcgs.any (fun l => l.additionalTable && inRefinedRange l.bytes)
      && decide (sz .refinedLong n ≤ padBits) then some .refinedLong
  else if sz .long n ≤ padBits then some .long
  else none

/-- Format of a padding BSR (entity with `logicalChannelGroupIAB-Ext`). -/
@[req "REQ-38321-5.4.5-027" "REQ-38321-5.4.5-028"]
def choosePaddingIab (sz : BsrSizes) (padBits : Nat) (lcgs : List LcgData) : Option BsrFormat :=
  let n := lcgs.length
  if sz .extendedShort 0 ≤ padBits ∧ padBits < sz .extendedLong n then
    if 1 < n then
      (if padBits < sz .extendedLongTruncated 0 then some .extendedShortTruncated
       else some .extendedLongTruncated)
    else some .extendedShort
  else if sz .extendedLong n ≤ padBits then some .extendedLong
  else none

/-- LCGs reported by a Long Truncated BSR: those with data, in decreasing
order of the highest priority logical channel in the group (lowest priority
value first), ties in increasing LCG id. Input: LCG id and the best priority
value among its channels. -/
def truncatedOrder (lcgs : List (Nat × Nat)) : List (Nat × Nat) :=
  lcgs.mergeSort (fun a b => decide (a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1)))

/-- The LCG of a Short Truncated BSR: the one with the highest priority
logical channel that has data. -/
def shortTruncatedLcg (chs : List BsrLch) : Option Nat :=
  let withData := chs.filter (·.buffered)
  (withData.mergeSort (fun a b => decide (a.priority ≤ b.priority))).head?.bind (·.lcg)

/-! ## The procedure -/

/-- RRC parameters of the BSR procedure. Timer values are in ticks (ms);
`none` means infinity / not configured. -/
structure BsrConfig where
  periodicTicks : Option Nat := none
  retxTicks : Nat := 1
  srDelayTicks : Option Nat := none
  sdtSrDelayTicks : Option Nat := none
  iabExt : Bool := false
  maxLcgId : Nat := 7
  sizes : BsrSizes := BsrSizes.default

/-- The three BSR timers. -/
inductive BsrTimer where
  | periodic
  | retx
  | srDelay
  deriving Repr, DecidableEq, Inhabited

instance : Enum BsrTimer where
  all := [.periodic, .retx, .srDelay]
  complete t := by cases t <;> simp
  nodup := by decide

/-- State of the BSR procedure. -/
structure BsrState where
  chs : List BsrLch := []
  regular : Bool := false
  periodic : Bool := false
  padding : Bool := false
  /-- Logical channel that triggered the pending regular BSR. -/
  trigger : Option Nat := none
  /-- Number of padding bits of the MAC PDU that triggered the Padding BSR. -/
  padBits : Nat := 0
  sdt : Bool := false
  deriving Repr

/-- Inputs of the procedure. -/
inductive BsrInput where
  /-- The data volume of a logical channel changes. -/
  | setData (id n : Nat)
  /-- An SDT procedure starts or ends (5.27). -/
  | setSdt (b : Bool)
  /-- Evaluate the pending BSRs against the UL-SCH resources: resources
  available for a new transmission, whether they accommodate the BSR MAC CE
  plus subheader after LCP, whether a configured grant is configured, whether
  the resources meet the LCP mapping restrictions of the triggering channel. -/
  | evaluate (available accommodates cgConfigured mappingOk : Bool)
  /-- Padding bits left in a MAC PDU being built (padding BSR trigger). -/
  | padding (padBits : Nat)
  /-- A grant for new data on any UL-SCH is received. -/
  | newDataGrant
  /-- A MAC PDU with a BSR MAC CE of this format is transmitted; `covers`: it contains
  the buffer status up to and including the last event that triggered a BSR before
  the assembly of the PDU; `since`: the triggers raised after that assembly. -/
  | pduWithBsr (format : BsrFormat := .short) (covers : Bool := true) (since : BsrState := {})
  /-- The grant can accommodate all pending data but not the BSR CE; the MAC
  entity may cancel all triggered BSRs (`true`) or keep them (`false`). -/
  | grantFitsAllData (cancel : Bool)
  deriving Repr

/-- Outputs: the BSR to generate, the SR trigger, the SR cancellation. -/
inductive BsrOutput where
  | generate (f : BsrFormat)
  | triggerSr
  | cancelSr
  deriving Repr, DecidableEq

/-- The LCGs with data, summed over their channels. -/
def lcgData (chs : List BsrLch) : List LcgData :=
  let ids := (chs.filterMap fun c => if 0 < c.data then c.lcg else none).eraseDups
  ids.map fun g =>
    { id := g, bytes := (chs.filter (·.lcg = some g)).foldl (· + ·.data) 0 }

/-- Priority of an LCG for a truncated BSR: the highest priority (lowest value) of its
logical channels, with or without data available. -/
def lcgPrio (chs : List BsrLch) (g : Nat) : Nat :=
  ((chs.filter (·.lcg = some g)).map (·.priority)).min?.getD 0

/-- What a padding BSR reports: the format and the LCGs, in order. A Short Truncated
BSR reports the LCG of the highest priority logical channel with data; a Long Truncated
BSR reports the LCGs with data in decreasing order of the highest priority logical
channel (with or without data) of each LCG, equal priorities in increasing LCG id. -/
@[req "REQ-38321-5.4.5-019" "REQ-38321-5.4.5-020" "REQ-38321-5.4.5-025" "REQ-38321-5.4.5-026"]
def paddingReport (sz : BsrSizes) (iab : Bool) (padBits : Nat) (chs : List BsrLch) :
    Option (BsrFormat × List Nat) :=
  let l := lcgData chs
  (if iab then choosePaddingIab sz padBits l else choosePadding sz padBits l).map fun f =>
    (f, match f with
      | .shortTruncated | .extendedShortTruncated => (shortTruncatedLcg chs).toList
      | .longTruncated | .extendedLongTruncated =>
        (truncatedOrder (l.map fun g => (g.id, lcgPrio chs g.id))).map (·.1)
      | _ => l.map (·.id))

/-- Which BSR the pending triggers ask for: regular and periodic BSRs have
precedence over the padding BSR. -/
def bsrFormat (cfg : BsrConfig) (s : BsrState) (padBits : Nat) : Option BsrFormat :=
  let l := lcgData s.chs
  if s.regular || s.periodic then
    some (if cfg.iabExt then chooseRegularIab l cfg.maxLcgId else chooseRegular l)
  else if s.padding then
    (if cfg.iabExt then choosePaddingIab cfg.sizes padBits l else choosePadding cfg.sizes padBits l)
  else none

/-- Start the `logicalChannelSR-DelayTimer` for a regular BSR, or stop it. -/
@[req "REQ-38321-5.4.5-007" "REQ-38321-5.4.5-008"]
def srDelayCmds (cfg : BsrConfig) (sdt : Bool) (c : BsrLch) : List (TimerCmd BsrTimer) :=
  if c.logicalChannelSrDelayTimerApplied then
    (if sdt then (match cfg.sdtSrDelayTicks with | some v => [.start .srDelay v] | none => [])
     else (match cfg.srDelayTicks with | some v => [.start .srDelay v] | none => []))
  else [.stop .srDelay]

def anyTriggered (s : BsrState) : Bool := s.regular || s.periodic || s.padding

/-- The BSR to generate when resources are available and accommodate the CE.
A Padding BSR (no regular or periodic trigger) is carried in the padding bits
themselves, so it needs no room from the logical channel prioritization; its
format is chosen from the number of padding bits of the PDU. -/
@[req "REQ-38321-5.4.5-030"]
def bsrGen (cfg : BsrConfig) (s : BsrState) (available accommodates : Bool) : Option BsrFormat :=
  let padOnly := s.padding && !s.regular && !s.periodic
  if anyTriggered s && available && (accommodates || padOnly) then bsrFormat cfg s s.padBits
  else none

/-- Timers to start after generating a BSR: `periodicBSR-Timer` unless every
generated BSR is truncated, and `retxBSR-Timer`. -/
@[req "REQ-38321-5.4.5-031" "REQ-38321-5.4.5-032"]
def bsrGenCmds (cfg : BsrConfig) : Option BsrFormat → List (TimerCmd BsrTimer)
  | some f =>
    (match cfg.periodicTicks with
     | some v => if f.isTruncated then [] else [.start .periodic v]
     | none => [])
    ++ [.start .retx cfg.retxTicks]
  | none => []

/-- A regular BSR triggers a scheduling request when no resource is available
for a new transmission, or a configured grant exists and the triggering
channel has `logicalChannelSR-Mask` false, or the resources do not meet the
mapping restrictions of the triggering channel (and `logicalChannelSR-DelayTimer`
is not running). -/
@[req "REQ-38321-5.4.5-033"]
def srNeeded (s : BsrState) (delayRunning available cgConfigured mappingOk : Bool) : Bool :=
  let maskFalse := match s.trigger.bind (fun id => s.chs.find? (·.id = id)) with
    | some c => !c.logicalChannelSrMask
    | none => false
  s.regular && !delayRunning && (!available || (cgConfigured && maskFalse) || !mappingOk)

/-- No BSR is triggered any more. -/
def BsrState.clearTriggers (s : BsrState) : BsrState :=
  { s with regular := false, periodic := false, padding := false, padBits := 0,
           trigger := none }

/-- All triggered BSRs may be cancelled when the uplink grants can accommodate all
pending data but not additionally the BSR MAC CE plus its subheader. `choose`: the UE
uses this permission. -/
@[req "REQ-38321-5.4.5-037"]
def cancelIfDataFits (s : BsrState) (fitsData fitsCe choose : Bool) :
    BsrState × List BsrOutput :=
  if fitsData && !fitsCe && choose then (s.clearTriggers, [.cancelSr]) else (s, [])

/-- All BSRs triggered before the assembly of a MAC PDU are cancelled when the PDU is
transmitted and includes a Long, Refined Long, Extended Long, Short or Extended Short
BSR MAC CE (not a truncated one) with the buffer status up to the last triggering
event before the assembly. The triggers raised after the assembly (`since`) stay
pending. -/
@[req "REQ-38321-5.4.5-038"]
def cancelOnTransmission (s : BsrState) (format : BsrFormat) (covers : Bool)
    (since : BsrState) : BsrState × List BsrOutput :=
  if !format.isTruncated && covers then
    ({ s with regular := since.regular, periodic := since.periodic, padding := since.padding,
              padBits := since.padBits, trigger := since.trigger }, [.cancelSr])
  else (s, [])

/-- The handler of the BSR procedure. -/
@[req "REQ-38321-5.4.5-036"]
def bsrHandle (cfg : BsrConfig) (ctx : TCtx BsrTimer) (s : BsrState) :
    TEvent BsrInput BsrTimer → BsrState × List (TimerCmd BsrTimer) × List BsrOutput
  | .input (.setData id n) =>
    match s.chs.find? (·.id = id) with
    | none => (s, [], [])
    | some c =>
      let s' := { s with chs := s.chs.map fun x => if x.id = id then { x with data := n } else x }
      if c.data = 0 && 0 < n && regularTrigger s.chs c then
        ({ s' with regular := true, trigger := some id }, srDelayCmds cfg s.sdt c, [])
      else (s', [], [])
  | .input (.setSdt b) => ({ s with sdt := b }, [], [])
  | .input (.padding padBits) =>
    if cfg.sizes .short 0 ≤ padBits then ({ s with padding := true, padBits := padBits }, [], [])
    else (s, [], [])
  | .input (.evaluate available accommodates cgConfigured mappingOk) =>
    let gen := bsrGen cfg s available accommodates
    let sr := srNeeded s (ctx.timers.isRunning .srDelay) available cgConfigured mappingOk
    (s, bsrGenCmds cfg gen, gen.toList.map BsrOutput.generate ++ (if sr then [.triggerSr] else []))
  | .input .newDataGrant => (s, [.start .retx cfg.retxTicks], [])
  | .input (.pduWithBsr f covers since) =>
    let (s', out) := cancelOnTransmission s f covers since
    (s', [], out)
  | .input (.grantFitsAllData cancel) =>
    let (s', out) := cancelIfDataFits s true false cancel
    (s', [], out)
  | .expiry .retx =>
    if s.chs.any (·.buffered) then
      let top := (s.chs.filter (·.buffered)).mergeSort (fun a b => decide (a.priority ≤ b.priority))
      ({ s with regular := true, trigger := top.head?.map (·.id) },
        (match top.head? with | some c => srDelayCmds cfg s.sdt c | none => []), [])
    else (s, [], [])
  | .expiry .periodic => ({ s with periodic := true }, [], [])
  | .expiry .srDelay => (s, [], [])

/-- The BSR procedure as a timed machine. -/
def BsrMachine (cfg : BsrConfig) (chs : List BsrLch) :
    TimedMachine BsrState BsrInput BsrOutput BsrTimer where
  init := { chs := chs }
  handle := bsrHandle cfg

/-- At most one BSR MAC CE is generated per evaluation (a MAC PDU contains at
most one BSR MAC CE even when several events triggered one). -/
@[req "REQ-38321-5.4.5-034"]
theorem evaluate_at_most_one_bsr (cfg : BsrConfig) (ctx : TCtx BsrTimer) (s : BsrState)
    (a b c d : Bool) :
    ((bsrHandle cfg ctx s (.input (.evaluate a b c d))).2.2.filter
      fun o => match o with | .generate _ => true | _ => false).length ≤ 1 := by
  simp only [bsrHandle]
  cases bsrGen cfg s a b <;> split <;> simp

/-- A regular or periodic BSR takes precedence over a padding BSR: when one is
triggered, the generated format is the regular/periodic one. -/
@[req "REQ-38321-5.4.5-035"]
theorem evaluate_regular_over_padding (cfg : BsrConfig) (s : BsrState) (p : Nat)
    (h : s.regular = true ∨ s.periodic = true) :
    bsrFormat cfg s p = some (if cfg.iabExt then chooseRegularIab (lcgData s.chs) cfg.maxLcgId
      else chooseRegular (lcgData s.chs)) := by
  unfold bsrFormat
  rcases h with h | h <;> simp [h]

/-- After the transmission of a MAC PDU with a non-truncated BSR covering the last
triggering event, with nothing triggered since the assembly, no BSR is triggered
any more. -/
theorem pduWithBsr_cancels (cfg : BsrConfig) (ctx : TCtx BsrTimer) (s : BsrState)
    (f : BsrFormat) (h : f.isTruncated = false) :
    anyTriggered (bsrHandle cfg ctx s (.input (.pduWithBsr f true))).1 = false := by
  simp [bsrHandle, cancelOnTransmission, h, anyTriggered]

/-- A grant for new data restarts `retxBSR-Timer`. -/
theorem newDataGrant_restarts_retx (cfg : BsrConfig) (ctx : TCtx BsrTimer) (s : BsrState) :
    (bsrHandle cfg ctx s (.input .newDataGrant)).2.1 = [.start .retx cfg.retxTicks] := rfl

/-- Expiry of `periodicBSR-Timer` triggers a periodic BSR. -/
theorem periodic_expiry_triggers (cfg : BsrConfig) (ctx : TCtx BsrTimer) (s : BsrState) :
    (bsrHandle cfg ctx s (.expiry .periodic)).1.periodic = true := rfl

/-- A data arrival for a channel that satisfies the trigger condition sets the
regular BSR trigger. -/
@[req "REQ-38321-5.4.5-003" "REQ-38321-5.4.5-004"]
theorem setData_triggers_regular (cfg : BsrConfig) (ctx : TCtx BsrTimer) (s : BsrState)
    (c : BsrLch) (n : Nat) (hf : s.chs.find? (·.id = c.id) = some c) (h0 : c.data = 0)
    (hn : 0 < n) (ht : regularTrigger s.chs c = true) :
    (bsrHandle cfg ctx s (.input (.setData c.id n))).1.regular = true := by
  simp [bsrHandle, hf, h0, hn, ht]

end FiveGLean.TS38321
