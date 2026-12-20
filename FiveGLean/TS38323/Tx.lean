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
  /-- DAPS: the header compression protocol established for the target cell with the
  configuration given by upper layers (5.1.5). -/
  hcTarget : Option HeaderCompression := none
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
  /-- DAPS configured (5.1.5): the target cell's ciphering and integrity protection (`sec`)
  and its header compression protocol with the configuration provided by upper layers (`hc`). -/
  | configureDaps (sec : SecurityConfig) (hc : HeaderCompression)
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

/-- The parameters with the target cell's header compression protocol, the one established by
the DAPS configuration (5.1.5, 5.7.4); the source cell's `hc` if none was configured. -/
def TxParams.target (p : TxParams) (st : TxState) : TxParams :=
  { p with hc := st.hcTarget.getD p.hc }

/-- The parameters in force for the next SDU: for a DAPS bearer, the source cell's header
compression before uplink data switching and the target cell's after it (5.7.4: "either
configured for the source cell or configured for the target cell, based on to which cell the
PDCP SDU is transmitted"); the security configuration follows the same switch (5.8, 5.9:
`onUlDataSwitch` installs the target cell's algorithms and keys). -/
@[req "REQ-38323-5.7.4-001" "REQ-38323-5.8-003" "REQ-38323-5.9-003"]
def TxParams.forCell (p : TxParams) (st : TxState) : TxParams :=
  if p.cfg.routing.daps && st.path.ulSwitched then p.target st else p

/-- For a DAPS bearer, `forCell` selects the target cell's header compression after uplink data
switching and the source cell's before it (5.7.4). -/
theorem forCell_selects_hc (p : TxParams) (st : TxState) (hdaps : p.cfg.routing.daps = true) :
    (p.forCell st).hc = if st.path.ulSwitched then st.hcTarget.getD p.hc else p.hc := by
  cases h : st.path.ulSwitched <;> simp [TxParams.forCell, TxParams.target, hdaps, h]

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
@[req "REQ-38323-5.2.1-006" "REQ-38323-5.2.3-001"]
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
    else
      -- DAPS and the primary RLC entity are the "else" of the split rule
      let dapsOrPrimary : List LowerPath :=
        if rc.daps then
          if !ps.ulSwitched then [.sourceCell]
          else if isData then [.targetCell]
          else if toSource then [.sourceCell] else [.targetCell]
        else [.rlc 0]
      match rc.splitSecondary with
      | some j => if aboveThreshold then (if secondary then [.rlc j] else [.rlc 0]) else dapsOrPrimary
      | none => dapsOrPrimary

/-- When only an SRAP/N3C entity (no RLC) is associated, PDUs go to SRAP/N3C; when only one RLC
entity is associated, PDUs go to `.rlc 0` (5.2.1). -/
@[req "REQ-38323-5.2.1-007" "REQ-38323-5.2.1-008"]
theorem route_single_entity (rc : RoutingConfig) (ps : PathState) (isData toSource sec : Bool)
    (vol : Nat) :
    (rc.srapOrN3c = true → rc.rlcCount = 0 →
      route rc ps isData toSource sec vol = [.srapOrN3c]) ∧
    (rc.srapOrN3c = false → rc.rlcCount = 1 →
      route rc ps isData toSource sec vol = [.rlc 0]) := by
  constructor <;> intro h1 h2 <;> simp [route, h1, h2]

/-- With multi-path PDCP duplication active, Data PDUs go to the MP primary path, MP secondary
path, and activated Uu RLC entities; Control PDUs go to the MP primary path (5.2.1). -/
@[req "REQ-38323-5.2.1-009" "REQ-38323-5.2.1-010" "REQ-38323-5.2.1-011"]
theorem route_mp_duplication (rc : RoutingConfig) (ps : PathState) (toSource sec : Bool) (vol : Nat)
    (hsr : rc.srapOrN3c = true) (hrc : rc.rlcCount ≠ 0) (hdup : ps.dupActive = true) :
    let others := (ps.dupRlc.filter (· ≠ 0)).map LowerPath.rlc
    route rc ps true toSource sec vol =
      (if rc.mpPrimaryIndirect then .srapOrN3c :: others else .rlc 0 :: .srapOrN3c :: others) ∧
    route rc ps false toSource sec vol =
      (if !rc.mpPrimaryIndirect then [.rlc 0] else [.srapOrN3c]) := by
  cases hmp : rc.mpPrimaryIndirect <;> simp [route, hsr, hrc, hdup, hmp]

/-- Without multi-path duplication, above `ul-DataSplitThreshold` the PDU goes to either the Uu
RLC entity or SRAP/N3C; below it goes to the MP primary path (5.2.1). -/
@[req "REQ-38323-5.2.1-012" "REQ-38323-5.2.1-013" "REQ-38323-5.2.1-014"]
theorem route_mp_split_or_primary (rc : RoutingConfig) (ps : PathState) (isData toSource sec : Bool)
    (vol th : Nat) (hsr : rc.srapOrN3c = true) (hrc : rc.rlcCount ≠ 0) (hdup : ps.dupActive = false)
    (hth : rc.ulDataSplitThreshold = some th) :
    (th ≤ vol → route rc ps isData toSource sec vol =
      (if sec then [.srapOrN3c]
       else [.rlc (if rc.mpPrimaryIndirect then rc.splitSecondary.getD 0 else 0)])) ∧
    (vol < th → route rc ps isData toSource sec vol =
      (if !rc.mpPrimaryIndirect then [.rlc 0] else [.srapOrN3c])) := by
  constructor
  · intro hge; simp [route, hsr, hrc, hdup, hth, hge]
  · intro hlt; have hn : ¬ th ≤ vol := by omega
    simp [route, hsr, hrc, hdup, hth, hn]

/-- With RLC-only PDCP duplication active, Data PDUs are duplicated across the primary and
activated RLC entities, while Control PDUs go to the primary RLC entity (5.2.1, 5.2.3). -/
@[req "REQ-38323-5.2.1-015" "REQ-38323-5.2.1-016" "REQ-38323-5.2.3-004" "REQ-38323-5.2.3-005"]
theorem route_rlc_duplication (rc : RoutingConfig) (ps : PathState) (toSource sec : Bool) (vol : Nat)
    (hsr : rc.srapOrN3c = false) (hrc : rc.rlcCount ≠ 1) (hdup : ps.dupActive = true) :
    route rc ps true toSource sec vol = .rlc 0 :: (ps.dupRlc.filter (· ≠ 0)).map LowerPath.rlc ∧
    route rc ps false toSource sec vol = [.rlc 0] := by
  simp [route, hsr, hrc, hdup]

/-- For a split bearer with volume at or above `ul-DataSplitThreshold`, a PDU goes to either
the split secondary RLC entity or the primary RLC entity (5.2.1). -/
@[req "REQ-38323-5.2.1-017"]
theorem route_split_above_threshold (rc : RoutingConfig) (ps : PathState)
    (isData toSource sec : Bool) (vol j th : Nat)
    (hsr : rc.srapOrN3c = false) (hrc : rc.rlcCount ≠ 1) (hdup : ps.dupActive = false)
    (hsp : rc.splitSecondary = some j) (hth : rc.ulDataSplitThreshold = some th) (hge : th ≤ vol) :
    route rc ps isData toSource sec vol = (if sec then [.rlc j] else [.rlc 0]) := by
  simp [route, hsr, hrc, hdup, hsp, hth, hge]

/-- For a DAPS bearer (no duplication, no split), before uplink data switching PDUs go to the
source cell; after switching Data PDUs go to the target cell and Control PDUs follow `toSource`
(5.2.1). -/
@[req "REQ-38323-5.2.1-018" "REQ-38323-5.2.1-019" "REQ-38323-5.2.1-020" "REQ-38323-5.2.1-021"]
theorem route_daps_cells (rc : RoutingConfig) (ps : PathState) (isData toSource sec : Bool) (vol : Nat)
    (hsr : rc.srapOrN3c = false) (hrc : rc.rlcCount ≠ 1) (hdup : ps.dupActive = false)
    (hsp : rc.splitSecondary = none) (hdaps : rc.daps = true) :
    route rc ps isData toSource sec vol =
      (if !ps.ulSwitched then [.sourceCell]
       else if isData then [.targetCell]
       else if toSource then [.sourceCell] else [.targetCell]) := by
  simp [route, hsr, hrc, hdup, hsp, hdaps]

/-- Without multi-path, duplication, split, or DAPS, all PDUs go to the primary RLC entity
(5.2.1). -/
@[req "REQ-38323-5.2.1-022"]
theorem route_default_primary (rc : RoutingConfig) (ps : PathState) (isData toSource sec : Bool)
    (vol : Nat) (hsr : rc.srapOrN3c = false) (hrc : rc.rlcCount ≠ 1) (hdup : ps.dupActive = false)
    (hsp : rc.splitSecondary = none) (hdaps : rc.daps = false) :
    route rc ps isData toSource sec vol = [.rlc 0] := by
  simp [route, hsr, hrc, hdup, hsp, hdaps]

/-! ## Data volume (5.6, 5.15) -/

/-- PDCP data volume (5.6): SDUs without a PDU yet, PDUs not submitted, and
Control PDUs, in octets. Retransmissions of 5.1.2, 5.5 and 5.13 are PDUs
waiting for submission, so they are counted. -/
@[req "REQ-38323-5.6-001" "REQ-38323-5.6-002" "REQ-38323-5.6-003" "REQ-38323-5.6-004"]
def dataVolume (st : TxState) : Nat :=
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
@[req "REQ-38323-5.6-005" "REQ-38323-5.15-010"]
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

/-- With PDCP duplication active, the primary path gets `vol`, other activated entities get
`vol - ctl`, and deactivated RLC entities get `0` (5.6). -/
@[req "REQ-38323-5.6-006" "REQ-38323-5.6-007" "REQ-38323-5.6-008"]
theorem volumeIndication_dup (rc : RoutingConfig) (ps : PathState) (vol ctl rohcSrc ts tm : Nat)
    (hdup : ps.dupActive = true) :
    let primary : LowerPath := if rc.srapOrN3c && rc.mpPrimaryIndirect then .srapOrN3c else .rlc 0
    let uuOthers := if rc.srapOrN3c && rc.mpPrimaryIndirect then List.range rc.rlcCount
                    else (List.range rc.rlcCount).filter (· ≠ 0)
    let srapEntry := if rc.srapOrN3c && !rc.mpPrimaryIndirect then [(LowerPath.srapOrN3c, vol - ctl)]
                     else []
    volumeIndication rc ps vol ctl rohcSrc ts tm =
      (primary, vol) :: srapEntry ++ uuOthers.map fun i =>
        (.rlc i, if i ∈ ps.dupRlc then vol - ctl else 0) := by
  simp [volumeIndication, hdup]

/-- For DSR volume reporting with RLC duplication active, the primary RLC entity gets `vol`,
other activated RLC entities get `vol - ctl`, and deactivated ones get `0` (5.15). -/
@[req "REQ-38323-5.15-011" "REQ-38323-5.15-012" "REQ-38323-5.15-013"]
theorem volumeIndication_dup_dsr (rc : RoutingConfig) (ps : PathState) (vol ctl rohcSrc ts tm : Nat)
    (hdup : ps.dupActive = true) (hsr : rc.srapOrN3c = false) :
    volumeIndication rc ps vol ctl rohcSrc ts tm =
      (.rlc 0, vol) :: ((List.range rc.rlcCount).filter (· ≠ 0)).map fun i =>
        (.rlc i, if i ∈ ps.dupRlc then vol - ctl else 0) := by
  simp [volumeIndication, hdup, hsr]

/-- For a split bearer at or above `ul-DataSplitThreshold`, primary and split secondary RLC
entities get `vol` and all other RLC entities get `0` (5.6, 5.15). -/
@[req "REQ-38323-5.6-009" "REQ-38323-5.6-010" "REQ-38323-5.15-014" "REQ-38323-5.15-015"]
theorem volumeIndication_split (rc : RoutingConfig) (ps : PathState)
    (vol ctl rohcSrc ts tm j th : Nat)
    (hdup : ps.dupActive = false) (hsp : rc.splitSecondary = some j)
    (hth : rc.ulDataSplitThreshold = some th) (hge : th ≤ ts) :
    volumeIndication rc ps vol ctl rohcSrc ts tm =
      (List.range rc.rlcCount).map fun i => (.rlc i, if i = 0 || i = j then vol else 0) := by
  simp [volumeIndication, hdup, hsp, hth, hge]

/-- For a multi-path bearer at or above `ul-DataSplitThreshold`, SRAP and the selected Uu RLC
entity get `vol` and all other Uu RLC entities get `0` (5.6). -/
@[req "REQ-38323-5.6-011" "REQ-38323-5.6-012"]
theorem volumeIndication_multipath (rc : RoutingConfig) (ps : PathState)
    (vol ctl rohcSrc ts tm th : Nat)
    (hdup : ps.dupActive = false) (hsp : rc.splitSecondary = none)
    (hsr : rc.srapOrN3c = true) (hth : rc.ulDataSplitThreshold = some th) (hge : th ≤ tm) :
    volumeIndication rc ps vol ctl rohcSrc ts tm =
      (.srapOrN3c, vol) :: (List.range rc.rlcCount).map fun i => (.rlc i, if i = 0 then vol else 0) := by
  simp [volumeIndication, hdup, hsp, hsr, hth, hge]

/-- For a DAPS bearer (no dup, no split, no multi-path), before UL switching source gets `vol`;
after UL switching target gets `vol - rohcSrc` and source gets `rohcSrc` (5.6). -/
@[req "REQ-38323-5.6-013" "REQ-38323-5.6-014" "REQ-38323-5.6-015"]
theorem volumeIndication_daps (rc : RoutingConfig) (ps : PathState) (vol ctl rohcSrc ts tm : Nat)
    (hdup : ps.dupActive = false) (hsp : rc.splitSecondary = none) (hsr : rc.srapOrN3c = false)
    (hdaps : rc.daps = true) :
    volumeIndication rc ps vol ctl rohcSrc ts tm =
      if ps.ulSwitched then [(.targetCell, vol - rohcSrc), (.sourceCell, rohcSrc)]
      else [(.sourceCell, vol)] := by
  simp [volumeIndication, hdup, hsp, hsr, hdaps]

/-- For a multi-path bearer with indirect primary path below threshold, SRAP gets `vol` and all
Uu RLC entities get `0` (5.6). -/
@[req "REQ-38323-5.6-016" "REQ-38323-5.6-017"]
theorem volumeIndication_mp_indirect (rc : RoutingConfig) (ps : PathState)
    (vol ctl rohcSrc ts tm : Nat)
    (hdup : ps.dupActive = false) (hsp : rc.splitSecondary = none)
    (hsr : rc.srapOrN3c = true) (hmp : rc.mpPrimaryIndirect = true)
    (hth : rc.ulDataSplitThreshold = none) (hdaps : rc.daps = false) :
    volumeIndication rc ps vol ctl rohcSrc ts tm =
      (.srapOrN3c, vol) :: (List.range rc.rlcCount).map fun i => (.rlc i, 0) := by
  simp [volumeIndication, hdup, hsp, hsr, hmp, hth, hdaps]

/-- Otherwise, only the primary RLC entity gets `vol` and all other RLC entities get `0`
(5.6, 5.15). -/
@[req "REQ-38323-5.6-018" "REQ-38323-5.6-019" "REQ-38323-5.15-016" "REQ-38323-5.15-017"]
theorem volumeIndication_default_primary (rc : RoutingConfig) (ps : PathState)
    (vol ctl rohcSrc ts tm : Nat)
    (hdup : ps.dupActive = false) (hsp : rc.splitSecondary = none)
    (hsr : rc.srapOrN3c = false) (hdaps : rc.daps = false) :
    volumeIndication rc ps vol ctl rohcSrc ts tm =
      (List.range rc.rlcCount).map fun i => (.rlc i, if i = 0 then vol else 0) := by
  simp [volumeIndication, hdup, hsp, hsr, hdaps]

/-! ## Building PDUs -/

/-- Header compression of an SDU: only for bearers carrying user plane data
(5.7.2, 5.12.2); on sidelink, ROHC applies only to IP SDUs (5.2.3, 6.3.12). -/
@[req "REQ-38323-5.2.3-002" "REQ-38323-6.3.12-001"]
def compressSdu (p : TxParams) (x : SduIn) : Bytes :=
  if !p.cfg.kind.isUserPlane || (p.cfg.kind.isSidelink && x.sduType != 0) then x.data
  else p.hc.compress x.data

/-- The KNRP-sess ID of a sidelink unicast header (6.3.13): 0 for an SLRB
that needs neither integrity nor ciphering protection, else the configured
identity; Uu headers have no such field. -/
@[req "REQ-38323-6.3.13-001"]
def knrpFor (p : TxParams) (sec : SecurityConfig) : Nat :=
  if p.cfg.kind.isSidelink && (sec.cipher.isSome || (p.cfg.integrityOn && sec.integrity.isSome))
  then p.knrp else 0

/-- An SLRB with neither ciphering nor integrity protection sets KNRP-sess ID to `0` (6.3.13). -/
theorem knrpFor_unprotected_zero (p : TxParams) (sec : SecurityConfig)
    (hc : sec.cipher = none) (hi : sec.integrity = none) :
    knrpFor p sec = 0 := by
  simp [knrpFor, hc, hi]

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
@[req "REQ-38323-5.2.1-004" "REQ-38323-5.2.1-005" "REQ-38323-5.2.3-003"]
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
@[req "REQ-38323-5.1.2-008" "REQ-38323-5.1.2-011" "REQ-38323-5.1.2-012"]
def reprotect (p : TxParams) (sec : SecurityConfig) (es : List TxEntry) :
    List TxEntry × List TxOutput :=
  let rs := es.map fun e => (e, buildPdu p sec e.count e.sdu)
  (rs.map fun (e, r) => { e with pdu := some r.1, submitted := false }, rs.map fun (_, r) => r.2)

/-- `reprotect` preserves each entry's COUNT and clears `submitted` so it will be resubmitted. -/
theorem reprotect_preserves_count (p : TxParams) (sec : SecurityConfig) (es : List TxEntry) :
    (reprotect p sec es).1.map (·.count) = es.map (·.count) ∧
    (reprotect p sec es).1.all (!·.submitted) = true := by
  simp [reprotect, List.map_map, Function.comp_def]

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
@[req "REQ-38323-5.16.1-001" "REQ-38323-5.16.1-002" "REQ-38323-5.16.1-003" "REQ-38323-5.16.1-004"]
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

/-- When triggered, `gapReport` sets FDC to the minimum discarded COUNT (mod 2^32) and bounds
the Discard Bitmap to `maxStatusPduSize - 5` octets (5.16.1). -/
@[req "REQ-38323-5.16.1-005" "REQ-38323-5.16.1-006" "REQ-38323-5.16.1-007"]
theorem gapReport_fdc_and_size (cfg : PdcpConfig) (remaining gone : List TxEntry) (fdc : Nat)
    (bm : Bytes) (h : gapReport cfg remaining gone = some (.snGapReport fdc bm)) :
    bm.length ≤ maxStatusPduSize - 5 ∧
    ∃ c0 cs, gone.map (·.count) = c0 :: cs ∧ fdc = (c0 :: cs).foldl min c0 % 2 ^ 32 := by
  unfold gapReport at h
  cases hc : gone.map (·.count) with
  | nil => simp [hc] at h
  | cons c0 cs =>
    simp only [hc] at h
    by_cases hcond : (cfg.snGapReport && (match cfg.kind with | .drb _ => true | _ => false) &&
        gone.all (!·.submitted) && remaining.any (·.count > (c0 :: cs).foldl min c0)) = true
    · simp only [hcond, ↓reduceIte, Option.some.injEq, ControlPdu.snGapReport.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, c0, cs, rfl, rfl⟩
      have hlen := bitsToBytes_len_le ((List.range
          (min ((c0 :: cs).foldl max c0 - (c0 :: cs).foldl min c0)
            (8 * (maxStatusPduSize - 5)))).map fun i =>
          (c0 :: cs).contains ((c0 :: cs).foldl min c0 + i + 1))
      simp only [List.length_map, List.length_range] at hlen
      have hmin : min ((c0 :: cs).foldl max c0 - (c0 :: cs).foldl min c0)
          (8 * (maxStatusPduSize - 5)) ≤ 8 * (maxStatusPduSize - 5) := Nat.min_le_right _ _
      unfold maxStatusPduSize at hmin hlen ⊢
      omega
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      cases h

/-- When triggered, `gapReport` sets bitmap bit `i` to `1` iff `FDC + i + 1` is among the
discarded COUNTs (5.16.1). -/
@[req "REQ-38323-5.16.1-008" "REQ-38323-5.16.1-009"]
theorem gapReport_bitmap_spec (cfg : PdcpConfig) (remaining : List TxEntry) (e0 : TxEntry)
    (es : List TxEntry) (i : Nat)
    (hen : cfg.snGapReport = true)
    (hdrb : (match cfg.kind with | .drb _ => true | _ => false) = true)
    (huns : (e0 :: es).all (!·.submitted) = true)
    (hrem : remaining.any (·.count > ((e0 :: es).map (·.count)).foldl min e0.count) = true)
    (hi : i < min (((e0 :: es).map (·.count)).foldl max e0.count -
        ((e0 :: es).map (·.count)).foldl min e0.count) (8 * (maxStatusPduSize - 5))) :
    let cs := (e0 :: es).map (·.count)
    let fdc := cs.foldl min e0.count
    let bits := (List.range (min (cs.foldl max e0.count - fdc) (8 * (maxStatusPduSize - 5)))).map
      fun j => cs.contains (fdc + j + 1)
    gapReport cfg remaining (e0 :: es) = some (.snGapReport (fdc % 2 ^ 32) (bitsToBytes bits)) ∧
    bits[i]! = cs.contains (fdc + i + 1) := by
  have hdrb' : ∃ am, cfg.kind = .drb am := by
    cases hk : cfg.kind <;> simp [hk] at hdrb; exact ⟨_, rfl⟩
  obtain ⟨am, ham⟩ := hdrb'
  constructor
  · simp [gapReport, hen, ham, huns]
    simpa [List.foldl_cons] using hrem
  · simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]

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

/-- Remaining-time indications fire at most once per SDU and set the indication flags (5.17). -/
theorem remainingTimeCheck_once (cfg : PdcpConfig) (now : Nat) (e : TxEntry)
    (hre : e.reTxIndicated = true) (hpo : e.pollIndicated = true) :
    remainingTimeCheck cfg now e = (e, []) := by
  unfold remainingTimeCheck
  cases h : e.deadline with
  | none => rfl
  | some d =>
    cases e; simp_all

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

/-- On tick, any triggered PDCP SN gap report is queued in `ctrl` for submission to lower layers
(5.16.1). -/
@[req "REQ-38323-5.16.1-010"]
theorem onTick_queues_gapReport (cfg : PdcpConfig) (st : TxState) :
    ∃ gap : Option ControlPdu,
      (onTick cfg st).1.ctrl = st.ctrl ++ gap.toList.map (fun c => (c, false)) := by
  exact ⟨_, rfl⟩

/-- PDCP status report received (5.4.2, AM DRBs): SDUs with COUNT below FMC or
with their bit set are delivered and discarded (5.3). -/
@[req "REQ-38323-5.4.2-001" "REQ-38323-5.4.2-002" "REQ-38323-5.3-001"]
def onStatusReport (cfg : PdcpConfig) (st : TxState) (fmc : Nat) (bm : Bytes) :
    TxState × List TxOutput :=
  if cfg.kind.isAm && cfg.kind.isUserPlane && !cfg.kind.isMrb then
    let acked := bitmapCounts fmc bm
    let r := discardWhere st.buf fun e => e.count < fmc || acked.contains e.count
    ({ st with buf := r.1 }, r.2.1)
  else (st, [])

/-- A status report on a non-AM or MRB bearer leaves the transmitting state unchanged (5.4.2). -/
theorem onStatusReport_ignores_nonAmDrb (cfg : PdcpConfig) (st : TxState) (fmc : Nat) (bm : Bytes)
    (h : (cfg.kind.isAm && cfg.kind.isUserPlane && !cfg.kind.isMrb) = false) :
    onStatusReport cfg st fmc bm = (st, []) := by
  simp [onStatusReport, h]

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
@[req "REQ-38323-5.11.1-001" "REQ-38323-5.11.1-002"]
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

/-- Activating duplication for a DRB (or for an indicated RLC entity) sets `dupActive` (5.11.1). -/
@[req "REQ-38323-5.11.1-003" "REQ-38323-5.11.1-004" "REQ-38323-5.11.1-005"]
theorem onDuplication_activate (p : TxParams) (st : TxState) (rlc : List (Nat × Bool))
    (hcfg : p.cfg.routing.duplicationConfigured = true) (hns : p.cfg.kind.isSrb = false) :
    (onDuplication p st (some true) rlc).1.path.dupActive = true := by
  simp [onDuplication, hcfg, hns]

/-- Deactivating duplication for a DRB clears `dupActive` when no RLC entity is being activated,
and removes deactivated RLC entities (5.11.1). -/
@[req "REQ-38323-5.11.1-006" "REQ-38323-5.11.1-007" "REQ-38323-5.11.1-008"]
theorem onDuplication_deactivate (p : TxParams) (st : TxState) (deact : List Nat)
    (hcfg : p.cfg.routing.duplicationConfigured = true) (hns : p.cfg.kind.isSrb = false) :
    let r := onDuplication p st (some false) (deact.map fun i => (i, false))
    r.1.path.dupActive = false ∧
    ∀ i ∈ deact, i ∉ r.1.path.dupRlc := by
  have hf1 : (deact.map fun i => (i, false)).filter (·.2) = [] := by
    induction deact <;> simp [*]
  have hf2 : ((deact.map fun i => (i, false)).filter (!·.2)).map (·.1) = deact := by
    induction deact <;> simp [*]
  refine ⟨?_, ?_⟩
  · simp [onDuplication, hcfg, hns, hf1]
  · intro i hi
    simp [onDuplication, hcfg, hns, hf1, hf2, hi]

/-- Deactivating duplication emits `.discardDuplicate _ none` for all `dupRlc` when the MP
primary path is indirect, for non-primary RLC entities otherwise, and for each deactivated RLC
entity (5.11.2). -/
@[req "REQ-38323-5.11.2-003" "REQ-38323-5.11.2-004" "REQ-38323-5.11.2-005"]
theorem onDuplication_discard_on_deactivate (p : TxParams) (st : TxState) (rlc : List (Nat × Bool))
    (hcfg : p.cfg.routing.duplicationConfigured = true) (hns : p.cfg.kind.isSrb = false) :
    let o1 : List Nat :=
      if p.cfg.routing.srapOrN3c && p.cfg.routing.mpPrimaryIndirect then st.path.dupRlc
      else st.path.dupRlc.filter (· ≠ 0)
    let deact := (rlc.filter (!·.2)).map (·.1)
    (onDuplication p st (some false) rlc).2 =
      (o1 ++ deact).map fun i => .discardDuplicate (.rlc i) none := by
  simp [onDuplication, hcfg, hns]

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
@[req "REQ-38323-5.4.1-018"]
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

/-- Interspersed ROHC feedback is submitted as an unnumbered, unciphered Control PDU and does
not advance TX_NEXT or emit any `secUse` (5.7.6.1). -/
@[req "REQ-38323-5.7.6.1-001" "REQ-38323-5.7.6.1-002"]
theorem onPull_rohcFeedback_plain (p : TxParams) (st : TxState) (fb : Bytes) (src : Bool)
    (volume : Nat) (hc : st.ctrl = [(.rohcFeedback fb, src)]) :
    (onPull p st volume).1.txNext = st.txNext ∧
    secUses (onPull p st volume).2 = [] ∧
    ∀ q ∈ route p.cfg.routing st.path false src false volume,
      TxOutput.submit q (encodeControl (.rohcFeedback fb)) ∈ (onPull p st volume).2 := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [onPull, secUses]
  · intro q hq
    simp only [onPull, hc, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      List.map_map, List.mem_append, List.mem_map, Function.comp_def]
    exact Or.inl ⟨q, hq, rfl⟩

/-- EHC feedback is submitted as an unnumbered, unciphered, unprotected Control PDU and does not
advance TX_NEXT or emit any `secUse` (5.12.6.1). -/
@[req "REQ-38323-5.12.6.1-001" "REQ-38323-5.12.6.1-002"]
theorem onPull_ehcFeedback_plain (p : TxParams) (st : TxState) (fb : Bytes) (src : Bool)
    (volume : Nat) (hc : st.ctrl = [(.ehcFeedback fb, src)]) :
    (onPull p st volume).1.txNext = st.txNext ∧
    secUses (onPull p st volume).2 = [] ∧
    ∀ q ∈ route p.cfg.routing st.path false src false volume,
      TxOutput.submit q (encodeControl (.ehcFeedback fb)) ∈ (onPull p st volume).2 := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [onPull, secUses]
  · intro q hq
    simp only [onPull, hc, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      List.map_map, List.mem_append, List.mem_map, Function.comp_def]
    exact Or.inl ⟨q, hq, rfl⟩

/-- PDCP entity re-establishment, transmitting side (5.1.2). The header
compression protocol resets are part of the abstract compressor. -/
@[req "REQ-38323-5.1.2-001" "REQ-38323-5.1.2-002" "REQ-38323-5.1.2-003"]
def txReestablish (p : TxParams) (st : TxState) (sec : SecurityConfig) : TxState × List TxOutput :=
  let k := p.cfg.kind
  let st0 := { st with sec := sec, suspended := false }
  if k.isSrb then
    -- set TX_NEXT to the initial value; discard all stored SDUs and PDUs
    ({ st0 with txNext := p.init.txNext, buf := [] }, [])
  else if !k.isAm then
    -- UM: SDUs associated with an SN but not submitted are processed again
    let again := (st.buf.filter (!·.submitted)).map fun e => (e.sdu, e.deadline)
    newSdus p { st0 with txNext := p.init.txNext, buf := [] } again
  else if st.suspended then
    -- AM, suspended: from the first unconfirmed SDU, processed as received
    let again := (fromFirstUnconfirmed st.buf).map fun e => (e.sdu, e.deadline)
    newSdus p { st0 with buf := [] } again
  else
    -- AM, not suspended: from the first unconfirmed SDU, protected again with its COUNT
    let keep := st.buf.takeWhile (·.confirmed)
    let r := reprotect p sec (fromFirstUnconfirmed st.buf)
    ({ st0 with buf := keep ++ r.1 }, r.2)

/-- Re-establishment installs the ciphering and integrity protection algorithms and keys provided
by upper layers (5.1.2). -/
@[req "REQ-38323-5.1.2-004" "REQ-38323-5.1.2-005"]
theorem txReestablish_applies_security (p : TxParams) (st : TxState) (sec : SecurityConfig) :
    (txReestablish p st sec).1.sec = sec := by
  have hns : ∀ (xs : List (SduIn × Option Nat)) (s : TxState),
      (newSdus p s xs).1.sec = s.sec := by
    intro xs
    induction xs with
    | nil => intro s; rfl
    | cons x xs ih =>
      intro s; simp only [newSdus, ih]
      unfold newSdu; split <;> rfl
  unfold txReestablish
  by_cases h1 : p.cfg.kind.isSrb = true
  · simp [h1]
  · by_cases h2 : (!p.cfg.kind.isAm) = true
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]; exact hns _ _
    · by_cases h3 : st.suspended = true
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]; exact hns _ _
      · simp [h1, h2, h3]

/-- On re-establishment of a non-suspended AM DRB, unconfirmed SDUs keep their original COUNTs
and discard timer deadlines (5.1.2). -/
@[req "REQ-38323-5.1.2-006" "REQ-38323-5.1.2-007"]
theorem txReestablish_am_keeps_counts_and_deadlines (p : TxParams) (st : TxState)
    (sec : SecurityConfig) (hns : p.cfg.kind.isSrb = false) (ham : p.cfg.kind.isAm = true)
    (hsusp : st.suspended = false) :
    (txReestablish p st sec).1.buf.map (·.count) = st.buf.map (·.count) ∧
    (txReestablish p st sec).1.buf.map (·.deadline) = st.buf.map (·.deadline) := by
  have hsplit : st.buf.takeWhile (·.confirmed) ++ fromFirstUnconfirmed st.buf = st.buf :=
    List.takeWhile_append_dropWhile
  have hcnt : (reprotect p sec (fromFirstUnconfirmed st.buf)).1.map (·.count) =
      (fromFirstUnconfirmed st.buf).map (·.count) := (reprotect_preserves_count p sec _).1
  have hdead : (reprotect p sec (fromFirstUnconfirmed st.buf)).1.map (·.deadline) =
      (fromFirstUnconfirmed st.buf).map (·.deadline) := by
    simp [reprotect, List.map_map, Function.comp_def]
  constructor
  · simp only [txReestablish, hns, ham, hsusp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [List.map_append, hcnt, ← List.map_append, hsplit]
  · simp only [txReestablish, hns, ham, hsusp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [List.map_append, hdead, ← List.map_append, hsplit]

/-- PDCP entity suspend, transmitting side (5.1.4): TX_NEXT back to its
initial value and the stored PDCP PDUs discarded. The SDUs stay, with whether
their PDU had been submitted (5.1.2 for UM DRBs only takes again the SDUs
whose PDU was not submitted before). -/
@[req "REQ-38323-5.1.4-001" "REQ-38323-5.1.4-002" "REQ-38323-5.1.4-003"]
def txSuspend (p : TxParams) (st : TxState) : TxState × List TxOutput :=
  ({ st with txNext := p.init.txNext, suspended := true,
             buf := st.buf.map fun e => { e with pdu := none } }, [])

/-- Suspend resets TX_NEXT to its initial value and clears all stored PDCP PDUs (5.1.4). -/
theorem txSuspend_resets_and_clears (p : TxParams) (st : TxState) :
    (txSuspend p st).1.txNext = p.init.txNext ∧
    (txSuspend p st).1.buf.all (fun e => e.pdu.isNone) = true := by
  simp [txSuspend]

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

/-- Data recovery preserves COUNT order (5.5). -/
theorem onDataRecovery_preserves_counts (p : TxParams) (st : TxState) (rlcs : List LowerPath) :
    (onDataRecovery p st rlcs).1.buf.map (·.count) = st.buf.map (·.count) := by
  unfold onDataRecovery
  split
  · simp only [List.map_map]
    congr 1; funext e; simp only [Function.comp_apply]; unfold recoverEntry; split <;> rfl
  · rfl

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
      let r := reprotect (p.target st) t (fromFirstUnconfirmed st.buf)
      ({ st0 with buf := keep ++ r.1 }, r.2)
    else
      let r := reprotect (p.target st) t (st.buf.filter (!·.submitted))
      ({ st0 with buf := st.buf.map fun e =>
          if e.submitted then e else { e with pdu := some (buildPdu (p.target st) t e.count e.sdu).1 } }, r.2)

/-- For an AM DAPS bearer, uplink data switching re-protects unconfirmed SDUs under the target
cell's security and header compression, keeping COUNTs and clearing `submitted` (5.13). -/
@[req "REQ-38323-5.13-002" "REQ-38323-5.13-003" "REQ-38323-5.13-004"]
theorem onUlDataSwitch_am_reprotects (p : TxParams) (st : TxState) (t : SecurityConfig)
    (ht : st.secTarget = some t) (ham : p.cfg.kind.isAm = true) :
    let r := onUlDataSwitch p st
    r.1.sec = t ∧ r.1.path.ulSwitched = true ∧
    r.1.buf.map (·.count) = st.buf.map (·.count) := by
  have hsplit : st.buf.takeWhile (·.confirmed) ++ fromFirstUnconfirmed st.buf = st.buf :=
    List.takeWhile_append_dropWhile
  have hcnt : (reprotect (p.target st) t (fromFirstUnconfirmed st.buf)).1.map (·.count) =
      (fromFirstUnconfirmed st.buf).map (·.count) :=
    (reprotect_preserves_count (p.target st) t _).1
  refine ⟨by simp [onUlDataSwitch, ht, ham], by simp [onUlDataSwitch, ht, ham], ?_⟩
  simp only [onUlDataSwitch, ht, ham, ↓reduceIte]
  rw [List.map_append, hcnt, ← List.map_append, hsplit]

/-- For a UM DAPS bearer, uplink data switching re-protects unsubmitted SDUs under the target
cell's security and header compression, keeping COUNTs (5.13). -/
@[req "REQ-38323-5.13-005" "REQ-38323-5.13-006" "REQ-38323-5.13-007"]
theorem onUlDataSwitch_um_reprotects (p : TxParams) (st : TxState) (t : SecurityConfig)
    (ht : st.secTarget = some t) (ham : p.cfg.kind.isAm = false) :
    let r := onUlDataSwitch p st
    r.1.sec = t ∧ r.1.path.ulSwitched = true ∧
    r.1.buf.map (·.count) = st.buf.map (·.count) := by
  refine ⟨by simp [onUlDataSwitch, ht, ham], by simp [onUlDataSwitch, ht, ham], ?_⟩
  simp only [onUlDataSwitch, ht, ham, Bool.false_eq_true, ↓reduceIte, List.map_map]
  congr 1; funext e; simp only [Function.comp_apply]; split <;> rfl

/-- The transmitting entity's step. A released entity ignores everything. -/
@[req "REQ-38323-5.1.1-001"]
def txStep (p : TxParams) (st : TxState) (i : TxInput) : TxState × List TxOutput :=
  if st.released then (st, [])
  else match i with
    | .sdu x =>
      let inDiscardedSet := match x.pduSet with
        | some k => st.discardedSets.contains k
        | none => false
      -- also while suspended: 5.2.1 applies at reception (see AMB-7306)
      if inDiscardedSet then (st, [])
      else newSdu (p.forCell st) st x (discardDeadline p.cfg st.now x)
    | .pull v => onPull p st v
    | .tick => onTick p.cfg st
    | .deliveryConfirmed c q => onConfirmed p st c q
    | .statusReport fmc bm => onStatusReport p.cfg st fmc bm
    | .sendControl c src => if c matches .statusReport .. then
          ({ st with ctrl := (c, src) :: st.ctrl }, [])
        else ({ st with ctrl := st.ctrl ++ [(c, src)] }, [])
    | .reestablish sec => txReestablish p st sec
    | .suspend => txSuspend p st
    | .release => ({ st with buf := [], ctrl := [], released := true }, [])
    | .dataRecovery rlcs => onDataRecovery p st rlcs
    | .discardRequest =>
      if p.cfg.kind.isSrb then ({ st with buf := [] }, []) else (st, [])
    | .setSecurity sec => ({ st with sec := sec }, [])
    | .configureDaps sec hc => ({ st with secTarget := some sec, hcTarget := some hc }, [])
    | .ulDataSwitch => onUlDataSwitch p st
    | .releaseDaps => ({ st with secTarget := none, hcTarget := none }, [])
    | .duplication drb rlc => onDuplication p st drb rlc

/-- Releasing the transmitting entity discards all stored SDUs and PDUs, clears pending control
PDUs, and sets `released := true` so subsequent inputs are ignored (5.1.3). -/
@[req "REQ-38323-5.1.3-001" "REQ-38323-5.1.3-002" "REQ-38323-5.1.3-003"]
theorem txStep_release_discards_and_stops (p : TxParams) (st : TxState) (i : TxInput)
    (hrel : st.released = false) :
    let st' := (txStep p st .release).1
    st'.buf = [] ∧ st'.ctrl = [] ∧ st'.released = true ∧ txStep p st' i = (st', []) := by
  simp [txStep, hrel]

/-- Configuring DAPS installs the target cell's ciphering, integrity protection, and header
compression configuration (5.1.5). -/
@[req "REQ-38323-5.1.5-001" "REQ-38323-5.1.5-002" "REQ-38323-5.1.5-003" "REQ-38323-5.1.5-004"]
theorem txStep_configureDaps (p : TxParams) (st : TxState) (sec : SecurityConfig)
    (hc : HeaderCompression) (hrel : st.released = false) :
    (txStep p st (.configureDaps sec hc)).1.secTarget = some sec ∧
    (txStep p st (.configureDaps sec hc)).1.hcTarget = some hc := by
  simp [txStep, hrel]

/-- Releasing DAPS clears the target cell's ciphering, integrity protection, and header
compression configuration (5.1.5). -/
@[req "REQ-38323-5.1.5-005" "REQ-38323-5.1.5-006" "REQ-38323-5.1.5-007" "REQ-38323-5.1.5-008"]
theorem txStep_releaseDaps (p : TxParams) (st : TxState) (hrel : st.released = false) :
    (txStep p st .releaseDaps).1.secTarget = none ∧
    (txStep p st .releaseDaps).1.hcTarget = none := by
  simp [txStep, hrel]

/-- For SRBs, an upper-layer discard request discards all stored PDCP SDUs and PDUs (5.3). -/
@[req "REQ-38323-5.3-004"]
theorem txStep_srb_discardRequest (p : TxParams) (st : TxState) (hrel : st.released = false)
    (hsrb : p.cfg.kind.isSrb = true) :
    (txStep p st .discardRequest).1.buf = [] := by
  simp [txStep, hrel, hsrb]

/-- Activating or updating security without re-establishment installs the ciphering and
integrity protection configuration (5.8, 5.9). -/
@[req "REQ-38323-5.8-002" "REQ-38323-5.9-002"]
theorem txStep_setSecurity (p : TxParams) (st : TxState) (sec : SecurityConfig)
    (hrel : st.released = false) :
    (txStep p st (.setSecurity sec)).1.sec = sec := by
  simp [txStep, hrel]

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

/-- `txInit` sets TX_NEXT to its configured initial value (5.1.1). -/
theorem txInit_sets_txNext (p : TxParams) (sec : SecurityConfig) :
    (txInit p sec).txNext = p.init.txNext := rfl

/-- The transmitting PDCP entity as a machine. -/
def txMachine (p : TxParams) (sec : SecurityConfig) : Machine TxState TxInput TxOutput where
  init := txInit p sec
  step := txStep p

end FiveGLean.TS38323
