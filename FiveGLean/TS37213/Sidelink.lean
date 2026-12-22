/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37213.SemiStatic

/-!
# TS 37.213 clause 4.5: sidelink channel access

The priority class of an SL transmission, consecutive transmissions, the Type 2
cases, sharing a channel occupancy between UEs (COT sharing information and
identifier matching) and access on several channels. The contention window and
threshold rules are in `Contention` and `Energy`.
-/

namespace FiveGLean.TS37213.Sl

open FiveGLean.TS37213

/-! ## General (4.5) -/

/-- UEs in resource allocation mode 1 or 2 use these procedures, and each SL
transmission is separate. -/
@[req "REQ-37213-4.5-001" "REQ-37213-4.5-002"]
def usesSlProcedures (mode : Nat) : Bool := mode == 1 || mode == 2

/-- The kinds of SL transmission. -/
inductive SlKind | psschPscch | psfch | ssSsb
  deriving DecidableEq, Repr

/-- The priority class of Type 1: determined by TS 38.300 clause 16.9.9.2 (given)
for PSSCH with user data, class 1 for PSFCH and S-SSB. -/
@[req "REQ-37213-4.5-004" "REQ-37213-4.5-005" "REQ-37213-4.5-006"]
def slClass (kind : SlKind) (userDataClass : Capc) : Capc :=
  match kind with
  | .psschPscch => userDataClass
  | _ => .p1

/-- Access types of SL. -/
@[req "REQ-37213-4.5-003"]
def slTypes : List UlType := [.type1, .type2a, .type2b, .type2c]

/-- For several transmissions of one occupancy the highest CAPC value is used. -/
@[req "REQ-37213-4.5-008"]
def highestCapc : List Capc → Capc
  | [] => .p1
  | p :: ps => ps.foldl (fun a b => if a.val < b.val then b else a) p

/-- After a failed access before the last transmission, the next one is tried
with Type 1 or 2A, and after 2B with 2A. -/
@[req "REQ-37213-4.5-022" "REQ-37213-4.5-023" "REQ-37213-4.5-024" "REQ-37213-4.5-025"]
def nextAttemptTypes (failed : UlType) : List UlType :=
  match failed with
  | .type2b => [.type2a]
  | _ => [.type1, .type2a]

/-- With two starting symbols in a slot, after failing at the first one the UE
tries the second; with Type 1 without a limit of attempts, with Type 2 using
Type 2A. -/
@[req "REQ-37213-4.5-026" "REQ-37213-4.5-027" "REQ-37213-4.5-028" "REQ-37213-4.5-029"]
def secondStartAttempt (firstUsedType : UlType) : UlType :=
  match firstUsedType with
  | .type1 => .type1
  | _ => .type2a

/-! ## Type 1 and Type 2 (4.5.1, 4.5.2) -/

/-- Type 1 applies to PSSCH/PSCCH, PSFCH and S-SSB transmissions. -/
@[req "REQ-37213-4.5.1-001" "REQ-37213-4.5.1-002"]
def type1Applies (_ : SlKind) : List SlKind := [.psschPscch, .psfch, .ssSsb]

/-- Steps 3, 5 and 6 of the SL procedure are those of the common machine with
the SL defer duration. -/
@[req "REQ-37213-4.5.1-007" "REQ-37213-4.5.1-009" "REQ-37213-4.5.1-010"]
def slStep (p : Capc) (s : LbtState) (o : Obs) : LbtState := lbtStep (deferSlots (slRow p).mp) s o

/-- The counter is not decremented during the UE's own S-SSB. -/
@[req "REQ-37213-4.5.1-017"]
def ssbObs (idle : Bool) (ownSsb : Bool) : Obs := { idle := idle, ownDiscovery := ownSsb }

/-- `CW_p` adjustment before step 1 (clause 4.5.4), bounds from the class table. -/
@[req "REQ-37213-4.5.1-014" "REQ-37213-4.5.1-015"]
def slBounds (p : Capc) : Nat × Nat := cwBounds (slRow p)

/-- Why a UE may use Type 2A: it resumes or follows at least 25 µs later in a
shared occupancy, sends only S-SSB of at most 1 ms with duty cycle at most 1/20,
or resumes its own occupancy after continuously sensing the channel idle. -/
structure Type2aCase where
  gapAfterOtherUs : Option Nat := none
  onlySsb : Bool := false
  durationUs : Nat := 0
  dutyAtMost20th : Bool := false
  resumingOwnCot : Bool := false
  continuouslyIdle : Bool := false
  deriving Repr

/-- The Type 2A cases. -/
@[req "REQ-37213-4.5.2-002" "REQ-37213-4.5.2-003" "REQ-37213-4.5.2-004" "REQ-37213-4.5.2-005"]
def type2aApplies (c : Type2aCase) : Bool :=
  (match c.gapAfterOtherUs with | some g => decide (25 ≤ g) | none => false) ||
  (c.onlySsb && decide (c.durationUs ≤ 1000) && c.dutyAtMost20th) ||
  (c.resumingOwnCot && c.continuouslyIdle)

/-- Type 2B after a 16 µs gap, Type 2C after a gap up to 16 µs. -/
@[req "REQ-37213-4.5.2-006"]
def type2bcAfter (gap : Nat) : List UlType :=
  (if gap = 16 then [.type2b] else []) ++ (if gap ≤ 16 then [.type2c] else [])

/-- The SL threshold conditions: the configured value when present, else the
default, with the configured offset when present. -/
@[req "REQ-37213-4.5.5-003" "REQ-37213-4.5.5-005" "REQ-37213-4.5.5-007" "REQ-37213-4.5.5-009"]
def slThresholdMax (configured offset : Option MilliDb) (default' : MilliDb) : MilliDb :=
  slMax configured offset default'

/-! ## Sharing a UE initiated occupancy (4.5.3) -/

/-- Cast type of the COT sharing information: `'00'` broadcast, `'01'`
groupcast, `'10'` unicast. -/
inductive Cast | broadcast | groupcast | unicast
  deriving DecidableEq, Repr

/-- The two bit value of a cast type. -/
def Cast.bits : Cast → Nat
  | .broadcast => 0 | .groupcast => 1 | .unicast => 2

/-- Layer 1 source and destination IDs of a transmission. -/
structure Ids where
  src : Nat
  dst : Nat
  deriving DecidableEq, Repr

/-- An additional ID entry with its cast type. -/
structure Extra where
  ids : Ids
  cast : Cast
  deriving Repr

/-- COT sharing information of SCI. -/
structure CotInfo where
  ids : Ids
  /-- Cast type of the carrying PSCCH/PSSCH. -/
  cast : Cast
  capc : Capc
  /-- Remaining duration `K`, in physical slots. -/
  k : Nat
  rbSets : List Nat
  extra : List Extra := []
  deriving Repr

/-- The additional IDs include one pair of source and destination IDs for all
cast types; for unicast the source is that of the initiator, for groupcast and
broadcast it is the reserved value. -/
@[req "REQ-37213-4.5.3-002" "REQ-37213-4.5.3-003"]
def extraSourceOk (initiator reserved : Nat) (e : Extra) : Bool :=
  match e.cast with
  | .unicast => e.ids.src == initiator
  | _ => e.ids.src == reserved

/-- Sharing for other UEs is possible only if `K ≠ 0`, within slots from
`T_proc,0` after the end of slot `n` until slot `n + K`. -/
@[req "REQ-37213-4.5.3-004" "REQ-37213-4.5.3-005" "REQ-37213-4.5.3-006" "REQ-37213-4.5.3-008"]
def shareWindow (info : CotInfo) (n tProc : Nat) : Option (Nat × Nat) :=
  if info.k = 0 then none else some (n + 1 + tProc, n + info.k)

/-- The class of a shared transmission is at most the class of the sharing
information. -/
@[req "REQ-37213-4.5.3-007"]
def sharedClassOk (info : CotInfo) (used : Capc) : Bool := decide (used.val ≤ info.capc.val)

/-- The sharing information carries at least the L1 IDs, the class, the remaining
duration and the RB sets. -/
@[req "REQ-37213-4.5.3-001"]
def mkCotInfo (ids : Ids) (cast : Cast) (p : Capc) (k : Nat) (rbSets : List Nat) : CotInfo :=
  { ids, cast, capc := p, k, rbSets }

/-- A unicast PSCCH/PSSCH answering a unicast sharing transmission: its
destination and source are the source and destination of that transmission, or
match an additional pair with cast type `'10'`. -/
@[req "REQ-37213-4.5.3-009"]
def unicastAfterUnicast (info : CotInfo) (tx : Ids) : Bool :=
  (tx.dst == info.ids.src && tx.src == info.ids.dst) ||
  info.extra.any (fun e => e.cast == .unicast && tx.dst == e.ids.src && tx.src == e.ids.dst)

/-- A groupcast or broadcast transmission after unicast sharing needs an
additional destination with cast type `'01'` or `'00'`. -/
@[req "REQ-37213-4.5.3-010"]
def groupAfterUnicast (info : CotInfo) (dst : Nat) (cast : Cast) : Bool :=
  cast != .unicast && info.extra.any (fun e => e.cast == cast && dst == e.ids.dst)

/-- After groupcast or broadcast sharing, groupcast or broadcast with the same
destination, or an additional one with its cast type. -/
@[req "REQ-37213-4.5.3-011"]
def groupAfterGroup (info : CotInfo) (dst : Nat) (cast : Cast) : Bool :=
  cast != .unicast &&
  (dst == info.ids.dst || info.extra.any (fun e => e.cast == cast && dst == e.ids.dst))

/-- Unicast after groupcast or broadcast sharing needs an additional unicast
pair. -/
@[req "REQ-37213-4.5.3-012"]
def unicastAfterGroup (info : CotInfo) (tx : Ids) : Bool :=
  info.extra.any (fun e => e.cast == .unicast && tx.dst == e.ids.src && tx.src == e.ids.dst)

/-- S-SSB may share after any sharing PSCCH/PSSCH. -/
@[req "REQ-37213-4.5.3-013"]
def ssbMayShare (info : CotInfo) : Bool := info.k != 0

/-- PSFCH after unicast sharing: at least one PSFCH of the occasion answers a
unicast PSSCH whose IDs match. -/
@[req "REQ-37213-4.5.3-014"]
def psfchAfterUnicast (info : CotInfo) (occasion : List Ids) : Bool :=
  occasion.any (fun i => i == info.ids ||
    info.extra.any (fun e => e.cast == .unicast && i == e.ids))

/-- PSFCH after groupcast sharing: a PSFCH answering a groupcast PSSCH with the
same IDs, or a unicast one matching an additional unicast pair. -/
@[req "REQ-37213-4.5.3-015" "REQ-37213-4.5.3-016"]
def psfchAfterGroupcast (info : CotInfo) (groupOccasion unicastOccasion : List Ids) : Bool :=
  groupOccasion.any (fun i => i == info.ids) ||
  unicastOccasion.any (fun i => info.extra.any (fun e => e.cast == .unicast && i == e.ids))

/-- The Type 2 procedure after a gap: 2A from 25 µs, 2B for 16 µs, 2C up to
16 µs. -/
@[req "REQ-37213-4.5.3-017" "REQ-37213-4.5.3-018" "REQ-37213-4.5.3-019" "REQ-37213-4.5.3-020"]
def followerTypes (gap : Nat) : List UlType := indicableType2 gap

/-- The initiator resuming after another UE: the same rules when a gap is
determined, else Type 2A. -/
@[req "REQ-37213-4.5.3-021" "REQ-37213-4.5.3-022" "REQ-37213-4.5.3-023" "REQ-37213-4.5.3-024"]
def initiatorResume (gap : Option Nat) : List UlType :=
  match gap with
  | some g => followerTypes g
  | none => [.type2a]

/-- The cases with a determined gap, and the fallback. -/
@[req "REQ-37213-4.5.3-025" "REQ-37213-4.5.3-026"]
def initiatorResumeFallback : List UlType := initiatorResume none

/-- A multi channel occupancy is shared only if the initiator transmits
PSCCH/PSSCH, with the same occupancy time on each channel. -/
@[req "REQ-37213-4.5.3-027"]
def multiSharable (sendsPsschPscch : Bool) (cotPerChannel : List Nat) : Bool :=
  sendsPsschPscch && match cotPerChannel with
    | [] => true
    | a :: rest => rest.all (· == a)

/-! ## Several channels (4.5.6) -/

/-- The multi channel case: scheduled, configured or selected transmissions that
start together. -/
@[req "REQ-37213-4.5.6-001" "REQ-37213-4.5.6-002" "REQ-37213-4.5.6-003" "REQ-37213-4.5.6-004"]
def startsTogetherSl (starts : List Nat) : Bool := startsTogether starts

/-- Type A and B only for PSFCH and S-SSB; the procedures of 4.5.6.3 for all. -/
@[req "REQ-37213-4.5.6-005" "REQ-37213-4.5.6-006" "REQ-37213-4.5.6-007"]
def typeAorBAllowed : SlKind → Bool
  | .psschPscch => false
  | _ => true

/-- With Type A or B for PSFCH, the UE transmits on the channels it accessed. -/
@[req "REQ-37213-4.5.6-008"]
def psfchOnSuccessful (channels : List (Nat × Bool)) : List Nat :=
  (channels.filter (·.2)).map (·.1)

/-- Type A: each channel runs Type 1 (A1 own counter, A2 common counter). -/
@[req "REQ-37213-4.5.6.1-001" "REQ-37213-4.5.6.1-002" "REQ-37213-4.5.6.1-003"
  "REQ-37213-4.5.6.1.1-001"]
def typeACountersSl (ty : MultiType) (cws rands : List Nat) : List Nat := typeACounters ty cws rands

/-- A1 without a guarantee of absence of other technologies: the other channels
wait `4 T_sl` or reinitialise. -/
@[req "REQ-37213-4.5.6.1.1-002"]
def a1AfterCease (noOtherTech : Bool) : List AfterCease := typeA1AfterCease noOtherTech

/-- A2: all channels get the counter of the channel with the largest window, and
all are reinitialised when PSFCH or S-SSB cease on a channel. -/
@[req "REQ-37213-4.5.6.1.2-001" "REQ-37213-4.5.6.1.2-002" "REQ-37213-4.5.6.1.2-003"]
def a2AfterCease : AfterCease := typeA2AfterCease

/-- Type B reference channel: chosen per transmission, or at most once a
second. -/
@[req "REQ-37213-4.5.6.2-001" "REQ-37213-4.5.6.2-002" "REQ-37213-4.5.6.2-003"
  "REQ-37213-4.5.6.2-004"]
def reselectAllowed (perTransmission : Bool) (sinceLastMs : Nat) : Bool :=
  mayReselect perTransmission sinceLastMs

/-- The chosen channel `c_j` is one of the set. -/
@[req "REQ-37213-4.5.6.2-005" "REQ-37213-4.5.6.2-006" "REQ-37213-4.5.6.2-007"]
def chooseJ (channels : List Nat) (random : Nat) : Option Nat := selectChannel channels random

/-- The other channels are sensed `T_mc = 25 µs` before the transmission on
`c_j`. -/
@[req "REQ-37213-4.5.6.2-008" "REQ-37213-4.5.6.2-009" "REQ-37213-4.5.6.2-010"]
def otherIdle (samples : List (Bool × Bool)) : Bool := otherChannelIdle samples

/-- On another channel at most the MCOT of the class used for `c_j`. -/
@[req "REQ-37213-4.5.6.2-011"]
def typeBWithinSlMcot (classOfJ : Capc) (noOtherTech : Bool) (us : Nat) : Bool :=
  withinMcot (slMcotMs classOfJ noOtherTech) us

/-- The PSFCH channels are RB sets of the resource pool, the S-SSB channels
those with S-SSB resources. -/
@[req "REQ-37213-4.5.6.2-012" "REQ-37213-4.5.6.2-013"]
def channelsIn (allowedRbSets chosen : List Nat) : Bool := chosen.all allowedRbSets.contains

/-- Type B1 keeps one window. -/
@[req "REQ-37213-4.5.6.2.1-001"]
def b1Window (w : Nat) (channels : List Nat) : List Nat := channels.map (fun _ => w)

/-- Type B2 keeps a window per channel and draws with the largest. -/
@[req "REQ-37213-4.5.6.2.2-001" "REQ-37213-4.5.6.2.2-002"]
def b2Counter (cws : List Nat) (random : Nat) : Nat := typeB2Counter cws random

/-! ### The procedure of 4.5.6.3 -/

/-- Which access a channel of the set may use: Type 2A immediately before the
transmission on the randomly chosen channel accessed with Type 1, or Type 1. -/
@[req "REQ-37213-4.5.6.3-004" "REQ-37213-4.5.6.3-005" "REQ-37213-4.5.6.3-006"
  "REQ-37213-4.5.6.3-009"]
def channelAccessSl (c j : Nat) (jAccessedType1 : Bool) : List UlType :=
  if c ≠ j ∧ jAccessedType1 then [.type2a, .type1] else [.type1]

/-- The channel `c_j` is chosen uniformly before any Type 1 procedure. -/
@[req "REQ-37213-4.5.6.3-007" "REQ-37213-4.5.6.3-008"]
def choosePrimarySl (channels : List Nat) (random : Nat) : Option Nat :=
  choosePrimary channels random

/-- The procedure of 4.5.6.3 is applied to PSCCH/PSSCH and S-SSB; for PSFCH it
is optional. -/
@[req "REQ-37213-4.5.6.3-001" "REQ-37213-4.5.6.3-002" "REQ-37213-4.5.6.3-003"]
def procedureRequired : SlKind → Bool
  | .psfch => false
  | _ => true

/-- Without all channels of the carrier bandwidth (or of the bandwidth part without
intra-cell guard bands) nothing is transmitted. -/
@[req "REQ-37213-4.5.6.3-010" "REQ-37213-4.5.6.3-011"]
def slCarrierTransmit (ok : List Bool) : Bool := ulCarrierTransmit ok

/-- A window per channel, with any overlapping PSSCH counted. -/
@[req "REQ-37213-4.5.6.3-012" "REQ-37213-4.5.6.3-013"]
def psschCounts (ch pssch : Nat × Nat) : Bool := overlapsChannel ch pssch

/-- A successful access initiates an occupancy on the whole set, usable for the
UE's own subsequent transmissions. -/
@[req "REQ-37213-4.5.6.3-014"]
def initiatedChannels (channels : List (Nat × Bool)) : List Nat :=
  if channels.all (·.2) then channels.map (·.1) else []

/-- On each channel at most the MCOT of the class used for `c_j`. -/
@[req "REQ-37213-4.5.6.3-015"]
def withinSlMcotAll (classOfJ : Capc) (noOtherTech : Bool) (durations : List Nat) : Bool :=
  durations.all (typeBWithinSlMcot classOfJ noOtherTech)

end FiveGLean.TS37213.Sl
