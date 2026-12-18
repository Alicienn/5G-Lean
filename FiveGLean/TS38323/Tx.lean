/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38323.Rx
import FiveGLean.Core.LTS

/-!
# TS 38.323 clauses 5.1-5.6, 5.11, 5.13, 5.15-5.17: the transmitting PDCP entity

In plain words: the transmitter numbers each packet with the next COUNT
(TX_NEXT), compresses its header, protects it (integrity tag then
encryption, both keyed by COUNT), builds the PDU and hands it to RLC, on one
or several paths (duplication, split bearer, DAPS handover, multi-path
relay). It keeps each packet until it is acknowledged or its discard timer
runs out, so it can resend it after an RLC re-establishment or a handover,
and it tells MAC how much data is waiting.

The entity is an executable `Machine` (docs/LTS.md). Time is an input
(`tick`); each stored SDU carries the absolute expiry time of its own
`discardTimer` (or `discardTimerForLowImportance`), because there is one such
timer per SDU (clause 7.3), i.e. up to 2^32 timers, which a finite timer
index cannot hold.

Lower layers drive the actual submission: SDUs are numbered, compressed,
protected and turned into PDUs at reception (5.2.1), and the PDUs (and the
pending Control PDUs) are submitted when lower layers ask for data (`pull`),
as NOTE 2 of 5.2.1 recommends. Implementation choices (which path to use
above `ul-DataSplitThreshold`) are parameters.

Main theorem: `run_count_unique`. Every use of the security functions is an
output `secUse key count input`; over any input sequence in which every key
installed by upper layers is fresh, no (key, COUNT) pair is ever used with
two different inputs: there is no keystream reuse.
-/

namespace FiveGLean.TS38323

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-- A lower-layer path a PDCP PDU can be submitted to (5.2.1). -/
inductive LowerPath where
  /-- An associated RLC entity; 0 is the primary RLC entity. -/
  | rlc (i : Nat)
  /-- The associated SRAP entity (sidelink relay) or the N3C (multi-path). -/
  | srapOrN3c
  /-- The RLC entity associated with the source cell (DAPS). -/
  | sourceCell
  /-- The RLC entity associated with the target cell (DAPS). -/
  | targetCell
  deriving Repr, DecidableEq

/-- An SDU from upper layers with what PDCP needs to know about it. -/
structure SduIn where
  data : Bytes
  /-- SDU type code (6.3.12), sidelink only. -/
  sduType : Nat := 0
  /-- Belongs to a low importance PDU Set (5.2.1; identification is up to UE implementation). -/
  lowImportance : Bool := false
  /-- PDU Set the SDU belongs to, if any. -/
  pduSet : Option Nat := none
  /-- Upper layers indicate that this sidelink SRB SDU carries the Direct
  Security Mode Command, which is not ciphered (5.8). -/
  directSecurityModeCommand : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- A PDCP SDU kept by the transmitting entity. -/
structure TxEntry where
  count : Nat
  sdu : SduIn
  /-- The PDCP Data PDU built for it; `none` once PDUs are discarded (suspend). -/
  pdu : Option Bytes
  /-- The PDU has been submitted to lower layers. -/
  submitted : Bool := false
  /-- Successful delivery confirmed by lower layers (AM RLC). -/
  confirmed : Bool := false
  /-- Absolute time at which its discard timer expires. -/
  deadline : Option Nat := none
  /-- Lower-layer paths the PDU was last submitted to (5.5). -/
  paths : List LowerPath := []
  /-- The remaining-time conditions of 5.17 were already indicated. -/
  reTxIndicated : Bool := false
  pollIndicated : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Duplication and DAPS state (5.11.1, 5.13). -/
structure PathState where
  /-- PDCP duplication activated for the RB. -/
  dupActive : Bool := false
  /-- Associated RLC entities activated for PDCP duplication. -/
  dupRlc : List Nat := []
  /-- DAPS: uplink data switching requested. -/
  ulSwitched : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- State of a transmitting PDCP entity (7.1). -/
@[req "REQ-38323-7.1-001" "REQ-38323-7.1-002" "REQ-38323-7.3-001" "REQ-38323-7.3-002"]
structure TxState where
  txNext : Nat
  now : Nat := 0
  /-- Stored SDUs, ascending COUNT. -/
  buf : List TxEntry := []
<<<<<<< HEAD
  /-- SDUs received while the entity is suspended, not yet numbered. -/
  pending : List SduIn := []
=======
>>>>>>> origin/main
  /-- Control PDUs waiting for submission (a status report goes first,
  5.4.1), each with whether it is associated with the source cell (DAPS
  interspersed ROHC feedback, 5.2.1, 5.6). -/
  ctrl : List (ControlPdu × Bool) := []
  sec : SecurityConfig := {}
  /-- DAPS: the security configuration of the target cell (5.1.5). -/
  secTarget : Option SecurityConfig := none
  path : PathState := {}
  /-- PDU Sets discarded with `pdu-SetDiscard` (5.3 NOTE 1). -/
  discardedSets : List Nat := []
  suspended : Bool := false
  released : Bool := false
  deriving Repr, Inhabited

/-- Inputs of the transmitting entity. -/
inductive TxInput where
  | sdu (x : SduIn)
  /-- Lower layers request data: submit the waiting Control and Data PDUs.
  `volume` is the data volume the split rule compares with
  `ul-DataSplitThreshold` (PDCP plus RLC data volume pending for initial
  transmission, 5.2.1). -/
  | pull (volume : Nat)
  | tick
  /-- Successful delivery of the PDU with this COUNT confirmed by an AM RLC
  entity (`rlc`); 5.1.2, 5.5, 5.11.2. -/
  | deliveryConfirmed (count : Nat) (rlc : LowerPath)
  /-- A PDCP status report received from the peer (5.4.2). -/
  | statusReport (fmc : Nat) (bitmap : Bytes)
  /-- A Control PDU to send: a status report compiled by the receiving
  entity (first, 5.4.1), interspersed ROHC feedback (5.7.6.1), EHC feedback
  (5.12.6.1). -/
  | sendControl (c : ControlPdu) (toSource : Bool)
  | reestablish (sec : SecurityConfig)
  | suspend
  | release
  /-- PDCP data recovery (5.5), with the AM RLC entities that were
  re-established or released. -/
  | dataRecovery (rlcs : List LowerPath)
  /-- Upper layers request a PDCP SDU discard (SRBs, 5.3). -/
  | discardRequest
  /-- Security activated or changed without re-establishment (5.8, 5.9). -/
  | setSecurity (sec : SecurityConfig)
  /-- DAPS configured with the target cell's security (5.1.5). -/
  | configureDaps (sec : SecurityConfig)
  /-- DAPS uplink data switching (5.13). -/
  | ulDataSwitch
  /-- DAPS released (5.1.5): keep the target cell's functions. -/
  | releaseDaps
  /-- Duplication activation/deactivation (5.11.1): for the DRB (`some b`)
  and/or for associated RLC entities. -/
  | duplication (drb : Option Bool) (rlc : List (Nat × Bool))
  deriving Repr

/-- Outputs of the transmitting entity. -/
inductive TxOutput where
  /-- A PDCP PDU submitted to a lower-layer path. -/
  | submit (path : LowerPath) (pdu : Bytes)
  /-- The discard of an already submitted PDU indicated to lower layers (5.3). -/
  | discardIndication (count : Nat)
  /-- Indicate to the RLC entity `path` to discard the duplicate of this
  COUNT (`none`: all duplicates) (5.11.2). -/
  | discardDuplicate (path : LowerPath) (count : Option Nat)
  /-- Observation: the security functions were applied with this key and
  COUNT to this input (the octets that go through ciphering). -/
  | secUse (key : Bytes) (count : Nat) (input : Bytes)
  /-- No COUNT left (TX_NEXT = 2^32): the SDU is not transmitted (AMB-7301). -/
  | countExhausted
  /-- The condition for remaining-time-based RLC retransmission is met for
  the PDU with this COUNT (5.17). -/
  | remainingTimeReTx (count : Nat)
  /-- The condition for remaining-time-based RLC polling is met for the PDU
  with this COUNT (5.17). -/
  | remainingTimePolling (count : Nat)
  deriving Repr, DecidableEq

/-- Parameters of a transmitting entity. -/
structure TxParams where
  cfg : PdcpConfig
  init : InitialValues := {}
  dir : Direction := .uplink
  hc : HeaderCompression := {}
  /-- KNRP-sess ID put in sidelink unicast headers (6.3.13). -/
  knrp : Nat := 0
  /-- Implementation choice above `ul-DataSplitThreshold`: `true` sends the
  PDU with this COUNT on the split secondary RLC entity (or the SRAP/N3C
  path), `false` on the primary one. -/
  preferSecondary : Nat → Bool := fun _ => false

/-- The security uses recorded in a list of outputs. -/
def secUses : List TxOutput → List (Bytes × Nat × Bytes) :=
  List.filterMap fun o => match o with
    | .secUse k c m => some (k, c, m)
    | _ => none

theorem secUses_append (a b : List TxOutput) : secUses (a ++ b) = secUses a ++ secUses b := by
  simp [secUses]

/-! ## Routing (5.2.1) -/

/-- The paths a PDU is submitted to (5.2.1). `isData` tells a Data PDU from a
Control PDU, `toSource` says whether a Control PDU is associated with the
source cell (DAPS). -/
@[req "REQ-38323-5.2.1-006" "REQ-38323-5.2.1-007" "REQ-38323-5.2.1-008" "REQ-38323-5.2.1-009"
  "REQ-38323-5.2.1-010" "REQ-38323-5.2.1-011" "REQ-38323-5.2.1-012" "REQ-38323-5.2.1-013"
  "REQ-38323-5.2.1-014" "REQ-38323-5.2.1-015" "REQ-38323-5.2.1-016" "REQ-38323-5.2.1-017"
  "REQ-38323-5.2.1-018" "REQ-38323-5.2.1-019" "REQ-38323-5.2.1-020" "REQ-38323-5.2.1-021"
  "REQ-38323-5.2.1-022" "REQ-38323-5.2.3-001" "REQ-38323-5.2.3-004" "REQ-38323-5.2.3-005"]
def route (rc : RoutingConfig) (ps : PathState) (isData toSource secondary : Bool)
    (volume : Nat) : List LowerPath :=
  let aboveThreshold := match rc.ulDataSplitThreshold with
    | some t => decide (t ≤ volume)
    | none => false
  -- RLC entities activated for duplication other than the primary one; the
  -- primary RLC entity (0) always carries duplicates when it is on the
  -- primary path (see AMB-7310).
  let others := (ps.dupRlc.filter (· ≠ 0)).map LowerPath.rlc
  if rc.srapOrN3c && rc.rlcCount == 0 then [.srapOrN3c]
  else if !rc.srapOrN3c && rc.rlcCount == 1 then [.rlc 0]
  else if rc.srapOrN3c then
    if ps.dupActive then
      if isData then
        (if rc.mpPrimaryIndirect then .srapOrN3c :: others else .rlc 0 :: .srapOrN3c :: others)
      else if !rc.mpPrimaryIndirect then [.rlc 0] else [.srapOrN3c]
    else if aboveThreshold then
      let uu := if rc.mpPrimaryIndirect then (rc.splitSecondary.getD 0) else 0
      if secondary then [.srapOrN3c] else [.rlc uu]
    else if !rc.mpPrimaryIndirect then [.rlc 0] else [.srapOrN3c]
  else
    if ps.dupActive then
      if isData then .rlc 0 :: others else [.rlc 0]
<<<<<<< HEAD
    else match rc.splitSecondary with
      | some j =>
        if aboveThreshold then (if secondary then [.rlc j] else [.rlc 0])
        else [.rlc 0]
      | none =>
=======
    else
      -- DAPS and the primary RLC entity are the "else" of the split rule
      let dapsOrPrimary : List LowerPath :=
>>>>>>> origin/main
        if rc.daps then
          if !ps.ulSwitched then [.sourceCell]
          else if isData then [.targetCell]
          else if toSource then [.sourceCell] else [.targetCell]
        else [.rlc 0]
<<<<<<< HEAD
=======
      match rc.splitSecondary with
      | some j => if aboveThreshold then (if secondary then [.rlc j] else [.rlc 0]) else dapsOrPrimary
      | none => dapsOrPrimary
>>>>>>> origin/main

/-! ## Data volume (5.6, 5.15) -/

/-- PDCP data volume (5.6): SDUs without a PDU yet, PDUs not submitted, and
Control PDUs, in octets. Retransmissions of 5.1.2, 5.5 and 5.13 are PDUs
waiting for submission, so they are counted. -/
@[req "REQ-38323-5.6-001" "REQ-38323-5.6-002" "REQ-38323-5.6-003" "REQ-38323-5.6-004"]
def dataVolume (st : TxState) : Nat :=
<<<<<<< HEAD
  (st.pending.map fun x => x.data.length).sum +
=======
>>>>>>> origin/main
  (st.buf.map fun e => if e.submitted then 0 else match e.pdu with
    | some p => p.length
    | none => e.sdu.data.length).sum +
  (st.ctrl.map fun c => (encodeControl c.1).length).sum

/-- Control PDU part of the data volume. -/
def controlVolume (st : TxState) : Nat := (st.ctrl.map fun c => (encodeControl c.1).length).sum

/-- Volume of the interspersed ROHC feedback Control PDUs associated with the
source cell (DAPS, 5.6). -/
@[req "REQ-38323-5.6-014" "REQ-38323-5.6-015"]
def rohcSourceVolume (st : TxState) : Nat :=
  (st.ctrl.map fun c => if c.2 && c.1 matches .rohcFeedback _ then (encodeControl c.1).length
    else 0).sum

/-- Delay-critical PDCP data volume (5.15): the same, restricted to the SDUs
the (implementation-provided) predicate marks as delay-critical, plus the
Control PDUs. -/
@[req "REQ-38323-5.15-001" "REQ-38323-5.15-002" "REQ-38323-5.15-003" "REQ-38323-5.15-004"]
def delayCriticalVolume (critical : TxEntry → Bool) (st : TxState) : Nat :=
  (st.buf.map fun e => if !e.submitted && critical e then match e.pdu with
    | some p => p.length
    | none => e.sdu.data.length else 0).sum + controlVolume st

/-- The data volume indicated to the MAC entity of each path (5.6, and 5.15
for delay-critical volume with the same rule): `vol` is the volume, `ctl`
its Control PDU part, `rohcSrc` the part made of interspersed ROHC feedback
for the source cell (DAPS). `totalSplit` is the total PDCP plus RLC data
volume pending for initial transmission in the primary and split secondary
RLC entities, `totalMp` the total of the multi-path condition (Uu RLC entity
on the direct path, N3C or SL RLC entity of the SRAP entity); both are
compared with `ul-DataSplitThreshold`. The branches follow the order of
5.6. -/
@[req "REQ-38323-5.6-005" "REQ-38323-5.6-006" "REQ-38323-5.6-007" "REQ-38323-5.6-008"
  "REQ-38323-5.6-009" "REQ-38323-5.6-010" "REQ-38323-5.6-011" "REQ-38323-5.6-012"
  "REQ-38323-5.6-013" "REQ-38323-5.6-014" "REQ-38323-5.6-015" "REQ-38323-5.6-016"
  "REQ-38323-5.6-017" "REQ-38323-5.6-018" "REQ-38323-5.6-019" "REQ-38323-5.15-010"
  "REQ-38323-5.15-011" "REQ-38323-5.15-012" "REQ-38323-5.15-013" "REQ-38323-5.15-014"
  "REQ-38323-5.15-015" "REQ-38323-5.15-016" "REQ-38323-5.15-017"]
def volumeIndication (rc : RoutingConfig) (ps : PathState) (vol ctl rohcSrc totalSplit totalMp : Nat) :
    List (LowerPath × Nat) :=
  let above (t : Nat) := match rc.ulDataSplitThreshold with
    | some th => decide (th ≤ t)
    | none => false
  let rlcs := List.range rc.rlcCount
  -- the Uu RLC entity of the multi-path condition: the primary one when the
  -- MP primary path is the direct path, else the split secondary one
  let uu := if rc.mpPrimaryIndirect then rc.splitSecondary.getD 0 else 0
  if ps.dupActive then
    let primary : LowerPath := if rc.srapOrN3c && rc.mpPrimaryIndirect then .srapOrN3c else .rlc 0
    let uuOthers := if rc.srapOrN3c && rc.mpPrimaryIndirect then rlcs else rlcs.filter (· ≠ 0)
    let srapEntry := if rc.srapOrN3c && !rc.mpPrimaryIndirect then [(LowerPath.srapOrN3c, vol - ctl)]
      else []
    (primary, vol) :: srapEntry ++ uuOthers.map fun i =>
      (.rlc i, if i ∈ ps.dupRlc then vol - ctl else 0)
  else if rc.splitSecondary.isSome && above totalSplit then
    let j := rc.splitSecondary.getD 0
    rlcs.map fun i => (.rlc i, if i = 0 || i = j then vol else 0)
  else if rc.srapOrN3c && above totalMp then
    (.srapOrN3c, vol) :: rlcs.map fun i => (.rlc i, if i = uu then vol else 0)
  else if rc.daps then
    if ps.ulSwitched then [(.targetCell, vol - rohcSrc), (.sourceCell, rohcSrc)]
    else [(.sourceCell, vol)]
  else if rc.srapOrN3c && rc.mpPrimaryIndirect then
    (.srapOrN3c, vol) :: rlcs.map fun i => (.rlc i, 0)
  else rlcs.map fun i => (.rlc i, if i = 0 then vol else 0)

/-! ## Building PDUs -/

<<<<<<< HEAD
/-- Header compression of an SDU: on sidelink, ROHC applies only to IP SDUs
(5.2.3, 6.3.12). -/
@[req "REQ-38323-5.2.3-002" "REQ-38323-6.3.12-001"]
def compressSdu (p : TxParams) (x : SduIn) : Bytes :=
  if p.cfg.kind.isSidelink && x.sduType != 0 then x.data else p.hc.compress x.data
=======
/-- Header compression of an SDU: only for bearers carrying user plane data
(5.7.2, 5.12.2); on sidelink, ROHC applies only to IP SDUs (5.2.3, 6.3.12). -/
@[req "REQ-38323-5.2.3-002" "REQ-38323-6.3.12-001"]
def compressSdu (p : TxParams) (x : SduIn) : Bytes :=
  if !p.cfg.kind.isUserPlane || (p.cfg.kind.isSidelink && x.sduType != 0) then x.data
  else p.hc.compress x.data
>>>>>>> origin/main

/-- The KNRP-sess ID of a sidelink unicast header (6.3.13): 0 for an SLRB
that needs neither integrity nor ciphering protection, else the configured
identity; Uu headers have no such field. -/
@[req "REQ-38323-6.3.13-001"]
def knrpFor (p : TxParams) (sec : SecurityConfig) : Nat :=
  if p.cfg.kind.isSidelink && (sec.cipher.isSome || (p.cfg.integrityOn && sec.integrity.isSome))
  then p.knrp else 0

/-- Protect an SDU with COUNT `c` under `sec`: the Data PDU octets and the
security use. -/
def buildPdu (p : TxParams) (sec : SecurityConfig) (c : Nat) (x : SduIn) : Bytes × TxOutput :=
  let f := DataFormat.ofKind p.cfg.kind p.cfg.snLength
  let pr := protect p.cfg sec p.dir c x.sduType (knrpFor p sec) (compressSdu p x)
    (p.cfg.kind.isSrb && p.cfg.kind.isSidelink && x.directSecurityModeCommand)
  (encodeData f pr.pdu, .secUse sec.cipherKey c pr.plaintext)

/-- Deadline of the discard timer started at reception of an SDU (5.2.1). -/
@[req "REQ-38323-5.2.1-001" "REQ-38323-5.2.1-002" "REQ-38323-5.2.1-003"]
def discardDeadline (cfg : PdcpConfig) (now : Nat) (x : SduIn) : Option Nat :=
  let d := cfg.discard
  match d.discardTimerForLowImportance with
  | some v => if d.psiDiscardActive && x.lowImportance then some (now + v)
              else d.discardTimer.map (now + ·)
  | none => d.discardTimer.map (now + ·)

/-- Number, protect and store one SDU (5.2.1): COUNT = TX_NEXT, SN = TX_NEXT
mod 2^n, TX_NEXT incremented. `deadline` is the discard timer expiry (not
restarted for SDUs processed again after re-establishment). -/
@[req "REQ-38323-5.2.1-004" "REQ-38323-5.2.1-005" "REQ-38323-5.2.3-003" "REQ-38323-5.12.7-002"]
def newSdu (p : TxParams) (st : TxState) (x : SduIn) (deadline : Option Nat) :
    TxState × List TxOutput :=
  if countBound ≤ st.txNext then (st, [.countExhausted])
  else
    let r := buildPdu p st.sec st.txNext x
    ({ st with txNext := st.txNext + 1,
               buf := st.buf ++ [{ count := st.txNext, sdu := x, pdu := some r.1, deadline := deadline }] },
     [r.2])

/-- Process a list of SDUs as received from upper layers, in order. -/
def newSdus (p : TxParams) : TxState → List (SduIn × Option Nat) → TxState × List TxOutput
  | st, [] => (st, [])
  | st, (x, d) :: xs =>
    let r1 := newSdu p st x d
    let r2 := newSdus p r1.1 xs
    (r2.1, r1.2 ++ r2.2)

/-- Protect again stored SDUs with their own COUNT under the current
security configuration (5.1.2 for AM DRBs not suspended, 5.13). -/
@[req "REQ-38323-5.1.2-008" "REQ-38323-5.1.2-011"
  "REQ-38323-5.1.2-012" "REQ-38323-5.13-002" "REQ-38323-5.13-003" "REQ-38323-5.13-004"
  "REQ-38323-5.13-005" "REQ-38323-5.13-006" "REQ-38323-5.13-007"]
def reprotect (p : TxParams) (sec : SecurityConfig) (es : List TxEntry) :
    List TxEntry × List TxOutput :=
  let rs := es.map fun e => (e, buildPdu p sec e.count e.sdu)
  (rs.map fun (e, r) => { e with pdu := some r.1, submitted := false }, rs.map fun (_, r) => r.2)

/-- Entries from the first one whose delivery is not confirmed (5.1.2, 5.13). -/
def fromFirstUnconfirmed (es : List TxEntry) : List TxEntry := es.dropWhile (·.confirmed)

/-! ## Discard (5.3) and SN gap report (5.16.1) -/

/-- Discard the entries whose COUNT satisfies `p`; returns the remaining
entries, the discard indications for those already submitted (5.3), and the
discarded entries. -/
@[req "REQ-38323-5.3-001"]
def discardWhere (buf : List TxEntry) (pr : TxEntry → Bool) :
    List TxEntry × List TxOutput × List TxEntry :=
  let gone := buf.filter pr
  (buf.filter (fun e => !pr e),
   (gone.filter (·.submitted)).map fun e => .discardIndication e.count, gone)

/-- The PDCP SN gap report for discarded SDUs (5.16.1), if triggered: the
SDUs were discarded by 5.3, at least one stored SDU has a larger COUNT, and
the discarded SDUs were not submitted to lower layers (approximation of "not
submitted by any RLC entity to lower layers", see AMB-7304). -/
@[req "REQ-38323-5.16.1-001" "REQ-38323-5.16.1-002" "REQ-38323-5.16.1-003" "REQ-38323-5.16.1-004"
  "REQ-38323-5.16.1-005" "REQ-38323-5.16.1-006" "REQ-38323-5.16.1-007" "REQ-38323-5.16.1-008"
  "REQ-38323-5.16.1-009" "REQ-38323-5.16.1-010"]
def gapReport (cfg : PdcpConfig) (remaining gone : List TxEntry) : Option ControlPdu :=
  let isDrb := match cfg.kind with
    | .drb _ => true
    | _ => false
  let cs := gone.map (·.count)
  match cs with
  | [] => none
  | c0 :: _ =>
    let fdc := cs.foldl min c0
    let last := cs.foldl max c0
    if cfg.snGapReport && isDrb && gone.all (!·.submitted) && remaining.any (·.count > fdc) then
      let nbits := min (last - fdc) (8 * (maxStatusPduSize - 5))
      let bits := (List.range nbits).map fun i => cs.contains (fdc + i + 1)
      some (.snGapReport (fdc % 2 ^ 32) (bitsToBytes bits))
    else none

/-- The remaining-time conditions of 5.17 for one stored SDU at time `now`:
its PDU was submitted, its delivery is not confirmed, and the time left
before its discardTimer expires has become less than
`remainingTimeThresholdRLC-ReTx` (resp. `-Polling`); each condition is
indicated once, when it becomes true. -/
@[req "REQ-38323-5.17-001" "REQ-38323-5.17-002" "REQ-38323-5.17-003" "REQ-38323-5.17-004"]
def remainingTimeCheck (cfg : PdcpConfig) (now : Nat) (e : TxEntry) : TxEntry × List TxOutput :=
  match e.deadline with
  | none => (e, [])
  | some d =>
    let live := e.submitted && !e.confirmed
    let below (th : Option Nat) := match th with
      | some t => decide (d - now < t)
      | none => false
    let re := live && !e.reTxIndicated && below cfg.discard.remainingTimeThresholdReTx
    let po := live && !e.pollIndicated && below cfg.discard.remainingTimeThresholdPolling
    ({ e with reTxIndicated := e.reTxIndicated || re, pollIndicated := e.pollIndicated || po },
     (if re then [.remainingTimeReTx e.count] else []) ++
     (if po then [.remainingTimePolling e.count] else []))

theorem remainingTimeCheck_count (cfg : PdcpConfig) (now : Nat) (e : TxEntry) :
    (remainingTimeCheck cfg now e).1.count = e.count := by
  unfold remainingTimeCheck; split <;> rfl

/-- Discard timer expiry (5.3): the SDUs whose timer expired, with all SDUs
of their PDU Set when `pdu-SetDiscard` is configured. -/
@[req "REQ-38323-5.3-002" "REQ-38323-5.3-003" "REQ-38323-7.3-002"]
def onTick (cfg : PdcpConfig) (st : TxState) : TxState × List TxOutput :=
  let now := st.now + 1
  let expired := st.buf.filter fun e => match e.deadline with
    | some d => d ≤ now
    | none => false
  let sets := if cfg.discard.pduSetDiscard then expired.filterMap (·.sdu.pduSet) else []
  let r := discardWhere st.buf fun e => expired.any (·.count == e.count) ||
    (match e.sdu.pduSet with
     | some k => sets.contains k
     | none => false)
  let gap := (gapReport cfg r.1 r.2.2).toList.map fun c => (c, false)
  let rt := r.1.map (remainingTimeCheck cfg now)
  ({ st with now := now, buf := rt.map (·.1), ctrl := st.ctrl ++ gap,
             discardedSets := st.discardedSets ++ sets }, r.2.1 ++ rt.flatMap (·.2))

/-- PDCP status report received (5.4.2, AM DRBs): SDUs with COUNT below FMC or
with their bit set are delivered and discarded (5.3). -/
@[req "REQ-38323-5.4.2-001" "REQ-38323-5.4.2-002" "REQ-38323-5.3-001"]
def onStatusReport (cfg : PdcpConfig) (st : TxState) (fmc : Nat) (bm : Bytes) :
    TxState × List TxOutput :=
<<<<<<< HEAD
  if cfg.kind.isAm && cfg.kind.isUserPlane then
=======
  if cfg.kind.isAm && cfg.kind.isUserPlane && !cfg.kind.isMrb then
>>>>>>> origin/main
    let acked := bitmapCounts fmc bm
    let r := discardWhere st.buf fun e => e.count < fmc || acked.contains e.count
    ({ st with buf := r.1 }, r.2.1)
  else (st, [])

/-- Delivery confirmed by an AM RLC entity (5.11.2): mark it, and with
duplication tell the other RLC entities to discard the duplicate. -/
@[req "REQ-38323-5.11.2-001" "REQ-38323-5.11.2-002"]
def onConfirmed (p : TxParams) (st : TxState) (c : Nat) (from_ : LowerPath) :
    TxState × List TxOutput :=
  let buf := st.buf.map fun e => if e.count == c then { e with confirmed := true } else e
  -- only a confirmation by an AM RLC entity not associated with an SRAP
  -- entity triggers the indication (5.11.2)
  let others := if from_ != .srapOrN3c && ((p.cfg.routing.duplicationConfigured && st.path.dupActive) ||
      (p.cfg.kind.isSidelink && p.cfg.routing.rlcCount == 2)) then
      (st.path.dupRlc.map LowerPath.rlc).filter (· ≠ from_)
    else []
  ({ st with buf := buf }, others.map fun q => .discardDuplicate q (some c))

/-- Duplication activation and deactivation (5.11.1, 5.11.2). SRBs with
`pdcp-Duplication` always have it activated. -/
@[req "REQ-38323-5.11.1-001" "REQ-38323-5.11.1-002" "REQ-38323-5.11.1-003" "REQ-38323-5.11.1-004"
  "REQ-38323-5.11.1-005" "REQ-38323-5.11.1-006" "REQ-38323-5.11.1-007" "REQ-38323-5.11.1-008"
  "REQ-38323-5.11.2-003" "REQ-38323-5.11.2-004" "REQ-38323-5.11.2-005"]
def onDuplication (p : TxParams) (st : TxState) (drb : Option Bool) (rlc : List (Nat × Bool)) :
    TxState × List TxOutput :=
  if !p.cfg.routing.duplicationConfigured then (st, [])
  else if p.cfg.kind.isSrb then
    ({ st with path := { st.path with dupActive := true,
                                      dupRlc := List.range p.cfg.routing.rlcCount } }, [])
  else
    let act := (rlc.filter (·.2)).map (·.1)
    let deact := (rlc.filter (!·.2)).map (·.1)
    let dupRlc0 := (st.path.dupRlc.filter (· ∉ deact)) ++ act.filter (· ∉ st.path.dupRlc)
    -- activation for the DRB alone, with no RLC entity activated yet: all
    -- associated RLC entities carry duplicates (see AMB-7310)
    let dupRlc := if drb == some true && !dupRlc0.any (· ≠ 0) then
        List.range p.cfg.routing.rlcCount else dupRlc0
    let active0 := match drb with
      | some b => b
      | none => st.path.dupActive
    let active1 := active0 || !act.isEmpty
    let active := active1 && (dupRlc.any (· ≠ 0) || drb == some true)
    let o1 : List Nat := if drb == some false then
        (if p.cfg.routing.srapOrN3c && p.cfg.routing.mpPrimaryIndirect then st.path.dupRlc
         else st.path.dupRlc.filter (· ≠ 0))
      else []
    ({ st with path := { st.path with dupActive := active, dupRlc := dupRlc } },
     (o1 ++ deact).map fun i => .discardDuplicate (.rlc i) none)

/-- The paths a Data PDU is submitted to (5.2.1). -/
def dataPaths (p : TxParams) (st : TxState) (volume : Nat) (e : TxEntry) : List LowerPath :=
  route p.cfg.routing st.path true false (p.preferSecondary e.count) volume

/-- An entry after a submission round: its PDU, if any, is submitted, and
the paths are recorded when it is submitted now. -/
def markSubmitted (p : TxParams) (st : TxState) (volume : Nat) (e : TxEntry) : TxEntry :=
  if e.pdu.isSome then
    { e with submitted := true, paths := if e.submitted then e.paths else dataPaths p st volume e }
  else e

theorem markSubmitted_count (p : TxParams) (st : TxState) (volume : Nat) (e : TxEntry) :
    (markSubmitted p st volume e).count = e.count := by
  unfold markSubmitted; split <;> rfl

/-- Submission to lower layers on their request (5.2.1): Control PDUs first
(the status report is the first PDU, 5.4.1; Control PDUs are neither
numbered nor ciphered, 5.7.6.1, 5.12.6.1), then Data PDUs not yet submitted,
in ascending COUNT order. -/
@[req "REQ-38323-5.4.1-018" "REQ-38323-5.7.6.1-001" "REQ-38323-5.7.6.1-002"
  "REQ-38323-5.12.6.1-001" "REQ-38323-5.12.6.1-002"]
def onPull (p : TxParams) (st : TxState) (volume : Nat) : TxState × List TxOutput :=
  let rc := p.cfg.routing
  let oc : List (LowerPath × Bytes) := st.ctrl.flatMap fun c =>
    (route rc st.path false c.2 false volume).map fun q => (q, encodeControl c.1)
  let od : List (LowerPath × Bytes) := st.buf.flatMap fun e =>
    if e.submitted then [] else match e.pdu with
      | some pdu => (dataPaths p st volume e).map fun q => (q, pdu)
      | none => []
  ({ st with ctrl := [], buf := st.buf.map (markSubmitted p st volume) },
   (oc ++ od).map fun qb => .submit qb.1 qb.2)

/-- PDCP entity re-establishment, transmitting side (5.1.2). The header
compression protocol resets are part of the abstract compressor. -/
@[req "REQ-38323-5.1.2-001" "REQ-38323-5.1.2-002" "REQ-38323-5.1.2-003" "REQ-38323-5.1.2-004"
  "REQ-38323-5.1.2-005" "REQ-38323-5.1.2-006" "REQ-38323-5.1.2-007" "REQ-38323-5.1.2-008"
  "REQ-38323-5.1.2-011" "REQ-38323-5.1.2-012"]
def txReestablish (p : TxParams) (st : TxState) (sec : SecurityConfig) : TxState × List TxOutput :=
  let k := p.cfg.kind
  let st0 := { st with sec := sec, suspended := false }
  if k.isSrb then
    -- set TX_NEXT to the initial value; discard all stored SDUs and PDUs
<<<<<<< HEAD
    ({ st0 with txNext := p.init.txNext, buf := [], pending := [] }, [])
  else if !k.isAm then
    -- UM: SDUs associated with an SN but not submitted are processed again
    let again := (st.buf.filter (!·.submitted)).map fun e => (e.sdu, e.deadline)
    let pend := st.pending.map fun x => (x, discardDeadline p.cfg st.now x)
    newSdus p { st0 with txNext := p.init.txNext, buf := [], pending := [] } (again ++ pend)
  else if st.suspended then
    -- AM, suspended: from the first unconfirmed SDU, processed as received
    let again := (fromFirstUnconfirmed st.buf).map fun e => (e.sdu, e.deadline)
    let pend := st.pending.map fun x => (x, discardDeadline p.cfg st.now x)
    newSdus p { st0 with buf := [], pending := [] } (again ++ pend)
=======
    ({ st0 with txNext := p.init.txNext, buf := [] }, [])
  else if !k.isAm then
    -- UM: SDUs associated with an SN but not submitted are processed again
    let again := (st.buf.filter (!·.submitted)).map fun e => (e.sdu, e.deadline)
    newSdus p { st0 with txNext := p.init.txNext, buf := [] } again
  else if st.suspended then
    -- AM, suspended: from the first unconfirmed SDU, processed as received
    let again := (fromFirstUnconfirmed st.buf).map fun e => (e.sdu, e.deadline)
    newSdus p { st0 with buf := [] } again
>>>>>>> origin/main
  else
    -- AM, not suspended: from the first unconfirmed SDU, protected again with its COUNT
    let keep := st.buf.takeWhile (·.confirmed)
    let r := reprotect p sec (fromFirstUnconfirmed st.buf)
    ({ st0 with buf := keep ++ r.1 }, r.2)

<<<<<<< HEAD
/-- PDCP entity suspend, transmitting side (5.1.4). -/
@[req "REQ-38323-5.1.4-001" "REQ-38323-5.1.4-002" "REQ-38323-5.1.4-003"]
def txSuspend (p : TxParams) (st : TxState) : TxState × List TxOutput :=
  ({ st with txNext := p.init.txNext, suspended := true,
             buf := st.buf.map fun e => { e with pdu := none, submitted := false } }, [])
=======
/-- PDCP entity suspend, transmitting side (5.1.4): TX_NEXT back to its
initial value and the stored PDCP PDUs discarded. The SDUs stay, with whether
their PDU had been submitted (5.1.2 for UM DRBs only takes again the SDUs
whose PDU was not submitted before). -/
@[req "REQ-38323-5.1.4-001" "REQ-38323-5.1.4-002" "REQ-38323-5.1.4-003"]
def txSuspend (p : TxParams) (st : TxState) : TxState × List TxOutput :=
  ({ st with txNext := p.init.txNext, suspended := true,
             buf := st.buf.map fun e => { e with pdu := none } }, [])
>>>>>>> origin/main

/-- An entry to retransmit at PDCP data recovery (5.5): its PDU was submitted
to one of the re-established or released AM RLC entities `rlcs` and its
delivery is not confirmed. -/
def recoverEntry (rlcs : List LowerPath) (e : TxEntry) : TxEntry :=
  if e.submitted && !e.confirmed && e.paths.any (· ∈ rlcs) then { e with submitted := false }
  else e

/-- PDCP data recovery (5.5, AM DRBs): the PDUs previously submitted to the
re-established or released AM RLC entities and not confirmed are submitted
again, in ascending COUNT order, at the next submission. -/
@[req "REQ-38323-5.5-001" "REQ-38323-5.5-002" "REQ-38323-5.5-003"]
def onDataRecovery (p : TxParams) (st : TxState) (rlcs : List LowerPath) :
    TxState × List TxOutput :=
  if p.cfg.kind == .drb true then ({ st with buf := st.buf.map (recoverEntry rlcs) }, [])
  else (st, [])

/-- DAPS uplink data switching (5.13): from the first SDU not confirmed by the
source cell's RLC entity (AM), or the SDUs processed but not submitted (UM),
protected again with the target cell's security and sent to the target cell. -/
@[req "REQ-38323-5.13-001"]
def onUlDataSwitch (p : TxParams) (st : TxState) : TxState × List TxOutput :=
  match st.secTarget with
  | none => (st, [])
  | some t =>
    let st0 := { st with sec := t, secTarget := none, path := { st.path with ulSwitched := true } }
    if p.cfg.kind.isAm then
      let keep := st.buf.takeWhile (·.confirmed)
      let r := reprotect p t (fromFirstUnconfirmed st.buf)
      ({ st0 with buf := keep ++ r.1 }, r.2)
    else
      let r := reprotect p t (st.buf.filter (!·.submitted))
      ({ st0 with buf := st.buf.map fun e =>
          if e.submitted then e else { e with pdu := some (buildPdu p t e.count e.sdu).1 } }, r.2)

/-- The transmitting entity's step. A released entity ignores everything. -/
@[req "REQ-38323-5.1.1-001" "REQ-38323-5.1.3-001" "REQ-38323-5.1.3-002" "REQ-38323-5.1.3-003"
  "REQ-38323-5.1.5-001" "REQ-38323-5.1.5-005" "REQ-38323-5.1.5-006" "REQ-38323-5.1.5-007" "REQ-38323-5.1.5-008"
  "REQ-38323-5.3-004" "REQ-38323-5.8-002" "REQ-38323-5.9-002"]
def txStep (p : TxParams) (st : TxState) (i : TxInput) : TxState × List TxOutput :=
  if st.released then (st, [])
  else match i with
    | .sdu x =>
      let inDiscardedSet := match x.pduSet with
        | some k => st.discardedSets.contains k
        | none => false
<<<<<<< HEAD
      if inDiscardedSet then (st, [])
      else if st.suspended then ({ st with pending := st.pending ++ [x] }, [])
=======
      -- also while suspended: 5.2.1 applies at reception (see AMB-7306)
      if inDiscardedSet then (st, [])
>>>>>>> origin/main
      else newSdu p st x (discardDeadline p.cfg st.now x)
    | .pull v => onPull p st v
    | .tick => onTick p.cfg st
    | .deliveryConfirmed c q => onConfirmed p st c q
    | .statusReport fmc bm => onStatusReport p.cfg st fmc bm
    | .sendControl c src => if c matches .statusReport .. then
          ({ st with ctrl := (c, src) :: st.ctrl }, [])
        else ({ st with ctrl := st.ctrl ++ [(c, src)] }, [])
    | .reestablish sec => txReestablish p st sec
    | .suspend => txSuspend p st
<<<<<<< HEAD
    | .release => ({ st with buf := [], pending := [], ctrl := [], released := true }, [])
    | .dataRecovery rlcs => onDataRecovery p st rlcs
    | .discardRequest =>
      if p.cfg.kind.isSrb then ({ st with buf := [], pending := [] }, []) else (st, [])
=======
    | .release => ({ st with buf := [], ctrl := [], released := true }, [])
    | .dataRecovery rlcs => onDataRecovery p st rlcs
    | .discardRequest =>
      if p.cfg.kind.isSrb then ({ st with buf := [] }, []) else (st, [])
>>>>>>> origin/main
    | .setSecurity sec => ({ st with sec := sec }, [])
    | .configureDaps sec => ({ st with secTarget := some sec }, [])
    | .ulDataSwitch => onUlDataSwitch p st
    | .releaseDaps => ({ st with secTarget := none }, [])
    | .duplication drb rlc => onDuplication p st drb rlc

/-- Duplication is activated from the start for SRBs configured with
`pdcp-Duplication` (5.11.1) and for a sidelink bearer associated with two RLC
entities (5.2.3), on all associated RLC entities. -/
@[req "REQ-38323-5.11.1-002" "REQ-38323-5.2.3-004"]
def initialPath (cfg : PdcpConfig) : PathState :=
  if (cfg.kind.isSrb && cfg.routing.duplicationConfigured) ||
     (cfg.kind.isSidelink && cfg.routing.rlcCount == 2) then
    { dupActive := true, dupRlc := List.range cfg.routing.rlcCount }
  else {}

/-- Initial state (5.1.1). -/
@[req "REQ-38323-5.1.1-002" "REQ-38323-5.1.1-003"]
def txInit (p : TxParams) (sec : SecurityConfig) : TxState :=
  { txNext := p.init.txNext, sec := sec, path := initialPath p.cfg }

/-- The transmitting PDCP entity as a machine. -/
def txMachine (p : TxParams) (sec : SecurityConfig) : Machine TxState TxInput TxOutput where
  init := txInit p sec
  step := txStep p

end FiveGLean.TS38323
