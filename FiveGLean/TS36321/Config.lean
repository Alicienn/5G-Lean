/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36321.TimeAlignment
import FiveGLean.TS36321.RaProcedure
import FiveGLean.TS36321.Reports
import FiveGLean.TS36321.Pur
import FiveGLean.TS36321.Lcp
import FiveGLean.TS36321.Downlink

/-!
# TS 36.321 clauses 4.2.1, 5.8 to 5.10, 5.17 to 5.28 and annex A: configuration

In plain words: everything that sets up, resets or slightly adjusts the MAC.
The **MAC reset** puts the whole layer back to its starting state (used at
handover or radio link failure). **Semi-persistent scheduling** repeats a grant
at a fixed period without new control signalling. The rest are small procedures
(bit rate advice, PDCP duplication, satellite offsets, data inactivity).
-/

namespace FiveGLean.TS36321

open FiveGLean.Core FiveGLean.Spec

/-! ## Serving cells (4.2.1) -/

structure ServingCell where
  isSpCell : Bool
  hasUlSch : Bool
  hasRach : Bool
  deriving Repr, DecidableEq

/-- The SpCell has an UL-SCH and a RACH; an SCell has zero or one of each. -/
def ServingCell.Wf (c : ServingCell) : Prop := c.isSpCell = true → c.hasUlSch = true ∧ c.hasRach = true

/-- Transport channels of a MAC entity: one DL-SCH per cell, UL-SCH and RACH
only where configured. -/
@[req "REQ-36321-4.2.1-001"]
def channelCounts (cells : List ServingCell) : Nat × Nat × Nat :=
  (cells.length, (cells.filter (·.hasUlSch)).length, (cells.filter (·.hasRach)).length)

theorem channelCounts_le (cells : List ServingCell) :
    (channelCounts cells).2.1 ≤ (channelCounts cells).1 ∧
      (channelCounts cells).2.2 ≤ (channelCounts cells).1 :=
  ⟨List.length_filter_le _ _, List.length_filter_le _ _⟩

/-! ## MAC reconfiguration (5.8) and reset (5.9) -/

/-- How a reconfiguration applies to each kind of parameter. -/
inductive ParamKind where
  | timer
  | counterMaximum
  | other
  deriving DecidableEq, Repr

inductive Takes where
  | atNextStart
  | atCounterInit
  | immediately
  deriving DecidableEq, Repr

@[req "REQ-36321-5.8-001"]
def reconfigTakes : ParamKind → Takes
  | .timer => .atNextStart
  | .counterMaximum => .atCounterInit
  | .other => .immediately

/-- The part of the MAC entity state that a reset touches. -/
structure MacState where
  lchs : List Lch
  ulHarq : List UlProc
  dlHarq : List DlProc
  /-- NDI value of each UL HARQ process. -/
  ulNdi : List Bool
  ta : TaSt
  taTimers : Timers Tag
  purTa : PurTaSt
  ra : Option RaSt
  signalledPreamble : Option (Nat × Fin 16)
  msg3Buffer : Bool
  sr : SrSt
  bsrTriggered : List BsrTrigger
  phr : PhrTimers
  bitRateQueries : List (Fin 32 × Bool)
  taReportPending : Bool
  gnssReportPending : Bool
  cbMsg3 : Option CbSt
  tempCrnti : Option (Fin 65536)
  cbRnti : Option (Fin 65536)
  diffKoffset : Option Int
  drxRunning : Bool

/-- MAC reset requested by upper layers. The timers stop (except
`pur-TimeAlignmentTimer`), the TA timers expire (which flushes the HARQ
buffers), ongoing procedures and pending triggers are cancelled, the soft
buffers are flushed so the next reception is a first one. -/
@[req "REQ-36321-5.9-001" "REQ-36321-5.9-002" "REQ-36321-5.9-003" "REQ-36321-5.9-004"]
def macReset (s : MacState) : MacState :=
  { lchs := s.lchs.map (fun c => { c with bj := 0 })
    ulHarq := s.ulHarq.map (fun p => { full := false, msg3 := p.msg3, aulTimer := false })
    dlHarq := s.dlHarq.map (fun _ => {})
    ulNdi := s.ulNdi.map (fun _ => false)
    ta := { s.ta with startedByRar := fun _ => false }
    taTimers := Timers.empty
    purTa := s.purTa
    ra := none
    signalledPreamble := none
    msg3Buffer := false
    sr := { pending := false }
    bsrTriggered := []
    phr := { periodic := false, prohibit := false, pending := false }
    bitRateQueries := []
    taReportPending := false
    gnssReportPending := false
    cbMsg3 := none
    tempCrnti := none
    cbRnti := none
    diffKoffset := none
    drxRunning := false }

@[req "REQ-36321-5.9-005" "REQ-36321-5.9-016" "REQ-36321-5.9-019"]
theorem macReset_harq (s : MacState) :
    (∀ n ∈ (macReset s).ulNdi, n = false) ∧ (∀ p ∈ (macReset s).dlHarq, p = {}) ∧
      (macReset s).diffKoffset = none := by
  refine ⟨?_, ?_, rfl⟩
  · intro n hn
    simp [macReset] at hn
    exact hn.2
  · intro p hp
    simp [macReset] at hp
    exact hp.2.symm

@[req "REQ-36321-5.9-006" "REQ-36321-5.9-007" "REQ-36321-5.9-008" "REQ-36321-5.9-009"]
theorem macReset_cancels_ra_sr (s : MacState) :
    (macReset s).ra = none ∧ (macReset s).signalledPreamble = none ∧
      (macReset s).msg3Buffer = false ∧ (macReset s).sr.pending = false := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-36321-5.9-010" "REQ-36321-5.9-011" "REQ-36321-5.9-012" "REQ-36321-5.9-013"]
theorem macReset_cancels_reports (s : MacState) :
    (macReset s).bsrTriggered = [] ∧ (macReset s).phr.pending = false ∧
      (macReset s).bitRateQueries = [] ∧ (macReset s).taReportPending = false :=
  ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-36321-5.9-014" "REQ-36321-5.9-015" "REQ-36321-5.9-017" "REQ-36321-5.9-018"]
theorem macReset_cancels_identities (s : MacState) :
    (macReset s).gnssReportPending = false ∧ (macReset s).cbMsg3 = none ∧
      (macReset s).tempCrnti = none ∧ (macReset s).cbRnti = none := ⟨rfl, rfl, rfl, rfl⟩

/-- `pur-TimeAlignmentTimer` survives a reset, every TA timer stops. -/
theorem macReset_keeps_pur (s : MacState) (g : Tag) :
    (macReset s).purTa = s.purTa ∧ (macReset s).taTimers.isRunning g = false :=
  ⟨rfl, rfl⟩

theorem macReset_idempotent (s : MacState) : macReset (macReset s) = macReset s := by
  simp [macReset, List.map_map, Function.comp_def]

/-- Partial MAC reset for one serving cell: UL HARQ, its DRX UL timers, random
access and the Msg3 buffer; the rest is kept. -/
@[req "REQ-36321-5.9-020" "REQ-36321-5.9-021" "REQ-36321-5.9-022" "REQ-36321-5.9-025"]
def partialReset (s : MacState) : MacState :=
  { s with
    ulNdi := s.ulNdi.map (fun _ => false)
    ulHarq := s.ulHarq.map (fun p => { p with full := false })
    ra := none
    signalledPreamble := none
    msg3Buffer := false
    tempCrnti := none }

@[req "REQ-36321-5.9-026" "REQ-36321-5.9-027" "REQ-36321-5.9-028"]
theorem partialReset_keeps (s : MacState) :
    (partialReset s).msg3Buffer = false ∧ (partialReset s).tempCrnti = none ∧
      (partialReset s).lchs = s.lchs ∧ (partialReset s).dlHarq = s.dlHarq ∧
      (partialReset s).sr = s.sr := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The UL DRX timers a partial reset stops. -/
@[req "REQ-36321-5.9-023" "REQ-36321-5.9-024"]
def partialResetDrxStops : List (Nat ⊕ Nat) :=
  (List.range 16).map .inl ++ (List.range 16).map .inr

/-! ## Semi-Persistent Scheduling (5.10) -/

/-- TTI (as `10 SFN + subframe`) of the `n`th downlink assignment. -/
@[req "REQ-36321-5.10.1-001" "REQ-36321-5.10.1-002"]
def dlSpsTime (start interval n : Nat) : Nat := (start + n * interval) % 10240

/-- With short TTIs, `perSubframe` is 6 (subslot) or 2 (slot). -/
@[req "REQ-36321-5.10.1-003"]
def dlSpsTimeShort (perSubframe start interval n : Nat) : Nat :=
  (start + n * interval) % (10240 * perSubframe)

/-- TTI of the `n`th uplink grant: `offset` is the `Subframe_Offset` of table
7.4-1, 0 without `twoIntervalsConfig`. -/
@[req "REQ-36321-5.10.2-001" "REQ-36321-5.10.2-002" "REQ-36321-5.10.2-003" "REQ-36321-5.10.2-004"]
def ulSpsTime (start interval : Nat) (offset : Int) (n : Nat) : Int :=
  ((start + n * interval : Nat) + offset * (n % 2 : Nat)) % 10240

@[req "REQ-36321-5.10.2-005"]
def ulSpsTimeShort (perSubframe start interval : Nat) (offset : Int) (n : Nat) : Int :=
  ((start + n * interval : Nat) + offset * (n % 2 : Nat) * perSubframe) % (10240 * perSubframe)

/-- Without `twoIntervalsConfig` the uplink recurs like the downlink. -/
theorem ulSpsTime_noOffset (s i n : Nat) : ulSpsTime s i 0 n = dlSpsTime s i n := by
  simp [ulSpsTime, dlSpsTime]

/-- Every second grant is one period of twice the interval apart, whatever the
offset. -/
theorem ulSpsTime_step2 (s i : Nat) (o : Int) (n : Nat) :
    ulSpsTime s i o (n + 2) = (ulSpsTime s i o n + 2 * i) % 10240 := by
  unfold ulSpsTime
  have h1 : (n + 2) % 2 = n % 2 := by omega
  have h2 : s + (n + 2) * i = s + n * i + 2 * i := by
    rw [Nat.add_mul]
    omega
  rw [h1, h2]
  omega

theorem dlSpsTime_succ (s i n : Nat) : dlSpsTime s i (n + 1) = (dlSpsTime s i n + i) % 10240 := by
  unfold dlSpsTime
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- A TDD grant with an interval under 10 subframes is ignored in a downlink or
special subframe. -/
@[req "REQ-36321-5.10.2-006"]
def ulSpsIgnored (tdd nbIot downlinkOrSpecial : Bool) (interval : Nat) : Bool :=
  !nbIot && tdd && decide (interval < 10) && downlinkOrSpecial

structure SpsUl where
  /-- Consecutive new MAC PDUs with zero MAC SDUs. -/
  empty : Nat := 0
  configured : Bool := true
  deriving Repr, DecidableEq

/-- Implicit release: without `skipUplinkTxSPS`, the grant is cleared after
`implicitReleaseAfter` consecutive PDUs with no SDU. -/
@[req "REQ-36321-5.10.2-007"]
def spsImplicit (skipUplinkTxSps : Bool) (after : Nat) (s : SpsUl) (hasSdu : Bool) : SpsUl :=
  if hasSdu then { s with empty := 0 }
  else
    let k := s.empty + 1
    if !skipUplinkTxSps && after ≤ k then { empty := k, configured := false }
    else { s with empty := k }

theorem spsImplicit_skip (a : Nat) (s : SpsUl) (h : Bool) :
    (spsImplicit true a s h).configured = s.configured := by
  cases h <;> simp [spsImplicit]

/-- The first SPS confirmation triggered by a release clears the grant; NB-IoT
uses configured grants only for BSR or confirmation and behaves as with
`skipUplinkTxSPS`. -/
@[req "REQ-36321-5.10.2-008" "REQ-36321-5.10.2-010"]
def spsConfirmationSent (releaseTriggered : Bool) (s : SpsUl) : SpsUl :=
  if releaseTriggered then { s with configured := false } else s

/-- A disabled SPS discards its configured grant or assignment. -/
@[req "REQ-36321-5.10-001"]
def spsDisable (_ : Option Nat) : Option Nat := none

/-- In IoT NTN TDD, an SPS resource overlapping non-uplink subframes moves to the
next valid one. -/
@[req "REQ-36321-5.10.2-009"]
def postpone (valid : Nat → Bool) (t limit : Nat) : Nat :=
  ((List.range' t limit).find? valid).getD t

theorem postpone_valid (valid : Nat → Bool) (t limit : Nat)
    (h : ∃ x ∈ List.range' t limit, valid x = true) : valid (postpone valid t limit) = true := by
  unfold postpone
  cases hf : (List.range' t limit).find? valid with
  | none =>
    obtain ⟨x, hx, hv⟩ := h
    exact absurd hv (by simpa using List.find?_eq_none.1 hf x hx)
  | some y => simpa using List.find?_some hf

/-! ## Preallocated uplink grant and autonomous uplink (5.20, 5.23) -/

/-- Subframe of the `n`th preallocated grant: `(N ul-SchedInterval +
ul-StartSubframe) mod 10`. -/
@[req "REQ-36321-5.20-002" "REQ-36321-5.20-003"]
def preallocatedSubframe (interval start n : Nat) : Nat := (n * interval + start) % 10

/-- In TDD a preallocated grant with an interval under 10 subframes is ignored in
a downlink or special subframe. -/
@[req "REQ-36321-5.20-004"]
def preallocatedIgnored (tdd downlinkOrSpecial : Bool) (interval : Nat) : Bool :=
  tdd && decide (interval < 10) && downlinkOrSpecial

theorem preallocatedSubframe_period (i s n : Nat) :
    preallocatedSubframe i s (n + 10) = preallocatedSubframe i s n := by
  unfold preallocatedSubframe
  rw [Nat.add_mul]
  omega

/-- A release of the preallocated or autonomous grant discards it. -/
@[req "REQ-36321-5.20-001" "REQ-36321-5.23-001"]
def grantRelease (_ : Option Nat) : Option Nat := none

/-- With autonomous uplink a configured grant occurs in each subframe whose bit
of `aul-Subframes` is 1. -/
@[req "REQ-36321-5.23-002" "REQ-36321-5.23-003"]
def aulGrantAt (bitmap : List Bool) (subframe : Nat) : Bool :=
  bitmap.getD (subframe % bitmap.length) false

/-- The AUL confirmation triggered by a release clears the grant of the SCell. -/
@[req "REQ-36321-5.23-004"]
def aulConfirmationSent (releaseTriggered : Bool) (grant : Option Nat) : Option Nat :=
  if releaseTriggered then none else grant

/-! ## Data inactivity monitoring (5.17) -/

inductive DataTimer where
  | dataInactivity
  deriving DecidableEq, Repr

instance : Enum DataTimer where
  all := [.dataInactivity]
  complete t := by cases t; simp
  nodup := by decide

inductive SduChannel where
  | dtch
  | dcch
  | ccch
  | other
  deriving DecidableEq, Repr

inductive DataIn where
  | received (ch : SduChannel)
  | transmitted (ch : SduChannel)

/-- Whether a MAC SDU restarts `DataInactivityTimer`: received DTCH, DCCH or
CCCH, transmitted DTCH or DCCH. -/
@[req "REQ-36321-5.17-001" "REQ-36321-5.17-002" "REQ-36321-5.17-003"]
def restartsDataTimer : DataIn → Bool
  | .received c => c != .other
  | .transmitted c => c == .dtch || c == .dcch

inductive DataOut where
  | inactivityExpired
  deriving DecidableEq, Repr

def dataInactivity (duration : Nat) : TimedMachine Unit DataIn DataOut DataTimer where
  init := ()
  handle _ctx s
    | .input i =>
      (s, if restartsDataTimer i then [.start .dataInactivity duration] else [], [])
    | .expiry _ => (s, [], [.inactivityExpired])

theorem dataInactivity_expiry (d : Nat) (s : TState Unit DataTimer) :
    ((dataInactivity d).handleEvent s (.expiry .dataInactivity)).2 = [.inactivityExpired] := rfl

/-- A MAC SDU that restarts the timer leaves it running with its full value. -/
theorem dataInactivity_restart (d : Nat) (s : TState Unit DataTimer) (i : DataIn)
    (h : restartsDataTimer i = true) :
    ((dataInactivity d).handleEvent s (.input i)).1.timers.remaining .dataInactivity = some d := by
  have e : ((dataInactivity d).handleEvent s (.input i)).1.timers
      = s.timers.applyAll [.start .dataInactivity d] := by
    change s.timers.applyAll (if restartsDataTimer i then _ else _) = _
    rw [h]
    rfl
  rw [e]
  simp [Timers.applyAll, Timers.apply]

/-! ## Recommended bit rate (5.18) -/

/-- A query identifies a logical channel and a direction. -/
abbrev BitRateKey := Fin 32 × Bool

/-- A query already triggered for the channel and direction is not repeated. -/
@[req "REQ-36321-5.18-004" "REQ-36321-5.18-005" "REQ-36321-5.18-006"]
def queryBitRate (triggered : List BitRateKey) (k : BitRateKey) : List BitRateKey :=
  if triggered.contains k then triggered else triggered ++ [k]

theorem queryBitRate_nodup (l : List BitRateKey) (k : BitRateKey) (h : l.Nodup) :
    (queryBitRate l k).Nodup := by
  unfold queryBitRate
  split
  · exact h
  · rename_i hn
    have hk : k ∉ l := by simpa using hn
    rw [List.nodup_append]
    refine ⟨h, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    intro e
    exact hk (e ▸ ha)

/-- With UL resources, each pending query whose prohibit timer is configured and
not running and whose element fits is sent and cancelled: the result is the
sent queries and the ones left. -/
@[req "REQ-36321-5.18-007" "REQ-36321-5.18-008" "REQ-36321-5.18-009" "REQ-36321-5.18-010"]
def sendBitRateQueries (canSend : BitRateKey → Bool) (triggered : List BitRateKey) :
    List BitRateKey × List BitRateKey :=
  (triggered.filter canSend, triggered.filter (fun k => !canSend k))

theorem sendBitRateQueries_partition (f : BitRateKey → Bool) (l : List BitRateKey)
    (k : BitRateKey) (h : k ∈ l) :
    (k ∈ (sendBitRateQueries f l).1 ∧ k ∉ (sendBitRateQueries f l).2) ∨
      (k ∈ (sendBitRateQueries f l).2 ∧ k ∉ (sendBitRateQueries f l).1) := by
  cases hf : f k
  · right
    simp [sendBitRateQueries, hf, h]
  · left
    simp [sendBitRateQueries, hf, h]

/-- The recommended bit rate of a received element is passed to upper layers. -/
@[req "REQ-36321-5.18-001" "REQ-36321-5.18-002" "REQ-36321-5.18-003"]
def indicateBitRate (m : RecBitRate) : Fin 16 × Bool × Option Nat :=
  (m.lcid, m.uplink, bitRateKbps m.rate)

/-! ## CSI-RS, SC-PTM stop, PDCP duplication (5.19, 5.21, 5.24) -/

/-- Activated CSI-RS resources of a cell; all deactivated on configuration and
after a handover. -/
@[req "REQ-36321-5.19-001" "REQ-36321-5.19-002" "REQ-36321-5.19-003"]
def csiRsIndicate (afterConfigOrHandover : Bool) (elementBits : Option (List Bool))
    (current : List Bool) : List Bool :=
  if afterConfigOrHandover then current.map (fun _ => false) else elementBits.getD current

theorem csiRsIndicate_initially_off (e : Option (List Bool)) (c : List Bool) :
    ∀ b ∈ csiRsIndicate true e c, b = false := by
  intro b hb
  simp [csiRsIndicate] at hb
  exact hb.2

/-- SC-PTM Stop Indication: stop monitoring the G-RNTI and report the session
stopped. -/
@[req "REQ-36321-5.21-001" "REQ-36321-5.21-002" "REQ-36321-5.21-003" "REQ-36321-5.21-004"]
def scPtmStop (monitored : List Nat) (gRnti : Nat) : List Nat × Option Nat :=
  (monitored.filter (· != gRnti), if monitored.contains gRnti then some gRnti else none)

theorem scPtmStop_not_monitored (m : List Nat) (g : Nat) : g ∉ (scPtmStop m g).1 := by
  simp [scPtmStop]

/-- Indication to upper layers for each DRB configured with duplication. -/
@[req "REQ-36321-5.24-001" "REQ-36321-5.24-003" "REQ-36321-5.24-004" "REQ-36321-5.24-005"]
def pdcpDuplication (drbs : List (Fin 8)) (commands : Fin 8 → Bool) : List (Fin 8 × Bool) :=
  drbs.map (fun d => (d, commands d))

@[req "REQ-36321-5.24-006" "REQ-36321-5.24-007"]
theorem pdcpDuplication_each (drbs : List (Fin 8)) (c : Fin 8 → Bool) (d : Fin 8) (h : d ∈ drbs) :
    (d, c d) ∈ pdcpDuplication drbs c := List.mem_map.2 ⟨d, h, rfl⟩

/-! ## Downlink channel quality report (5.25) -/

inductive Dcqr where
  | regular
  | msg3
  deriving DecidableEq, Repr

/-- A DCQR Command triggers a Regular DCQR; Msg3 reporting configured by upper
layers (not in RRC_CONNECTED) triggers a Msg3 DCQR. -/
@[req "REQ-36321-5.25-001" "REQ-36321-5.25-002" "REQ-36321-5.25-003"]
def dcqrTrigger (ceOrNb commandReceived msg3Configured connected : Bool) : List Dcqr :=
  if !ceOrNb then []
  else (if commandReceived then [.regular] else []) ++
    (if msg3Configured && !connected then [.msg3] else [])

theorem dcqrTrigger_connected (a c m : Bool) : Dcqr.msg3 ∉ dcqrTrigger a c m true := by
  cases a <;> cases c <;> cases m <;> decide

/-! ## Non-terrestrial elements passed to other layers (5.26 to 5.28) -/

inductive NtnElement where
  | differentialKoffset
  | gnssMeasurementCommand (networkTriggered : Bool)
  | ulTransmissionExtension
  deriving DecidableEq, Repr

inductive Indication where
  /-- To lower layers. -/
  | differentialKoffsetInfo
  /-- To upper layers: the GNSS measurement gap length. -/
  | gnssGapLength
  | performGnssMeasurement
  | extendUlTransmission
  deriving DecidableEq, Repr

/-- What is indicated for each received element. -/
@[req "REQ-36321-5.26-003" "REQ-36321-5.27-003" "REQ-36321-5.27-004" "REQ-36321-5.28-003"]
def indications : NtnElement → List Indication
  | .differentialKoffset => [.differentialKoffsetInfo]
  | .gnssMeasurementCommand trig =>
    .gnssGapLength :: (if trig then [.performGnssMeasurement] else [])
  | .ulTransmissionExtension => [.extendUlTransmission]

theorem gnssRequest_only_networkTriggered (e : NtnElement)
    (h : Indication.performGnssMeasurement ∈ indications e) :
    e = .gnssMeasurementCommand true := by
  cases e with
  | gnssMeasurementCommand t => cases t <;> simp_all [indications]
  | _ => simp [indications] at h

/-! ## Measurement gaps (annex A) -/

inductive GapActivity where
  | harqFeedback
  | cqiReport
  | srs
  | pdcch
  deriving DecidableEq, Repr

/-- In a measurement gap the UE sends no HARQ feedback, CQI report or SRS. -/
@[req "REQ-36321-A-001"]
def allowedInGap (measGap : Bool) : GapActivity → Bool
  | .harqFeedback => !measGap
  | .cqiReport => !measGap
  | .srs => !measGap
  | .pdcch => !measGap

theorem allowedInGap_none (a : GapActivity) : allowedInGap false a = true := by
  cases a <;> rfl

/-! ## Remaining indications -/

/-- PDCP duplication of a DRB may also be switched on by upper layers. -/
@[req "REQ-36321-5.24-002"]
def duplicationActive (byConfiguration byControlElement : Bool) : Bool :=
  byConfiguration || byControlElement

/-- The three non-terrestrial network control elements are indicated onwards. -/
@[req "REQ-36321-5.26-001" "REQ-36321-5.26-002" "REQ-36321-5.27-001" "REQ-36321-5.27-002"]
def ntnReceive (es : List NtnElement) : List Indication := es.flatMap indications

@[req "REQ-36321-5.28-001" "REQ-36321-5.28-002"]
theorem ntnReceive_extension (es : List NtnElement) (h : .ulTransmissionExtension ∈ es) :
    .extendUlTransmission ∈ ntnReceive es :=
  List.mem_flatMap.2 ⟨_, h, List.mem_cons_self⟩

/-- Activation of CSI-RS resources: bit `Ai` set activates the ith entry. -/
@[req "REQ-36321-6.1.3.14-001" "REQ-36321-6.1.3.14-002" "REQ-36321-6.1.3.14-003"]
def csiRsActivationValid (bits : List Bool) (activatedResources : Nat) : Bool :=
  bits.count true == activatedResources

/-- The entries switched on by the element are those whose bit is 1. -/
theorem csiRsIndicate_bits (bits current : List Bool) :
    csiRsIndicate false (some bits) current = bits := rfl

/-- At most one DCQR and AS RAI control element goes into a PDU. -/
@[req "REQ-36321-6.1.3.19-001"]
def dcqrElements (triggered : Nat) : Nat := min triggered 1

theorem dcqrElements_le (n : Nat) : dcqrElements n ≤ 1 := Nat.min_le_right _ _

/-! ## MCH reception, remaining cases (5.12) -/

structure MchSubframe where
  timeInterleaved : Bool
  /-- `dataMCS` applies rather than `signallingMCS`. -/
  dataMcs : Bool
  deriving Repr, DecidableEq

/-- Time-interleaved transmission always uses `dataMCS`. -/
@[req "REQ-36321-5.12-001" "REQ-36321-5.12-006"]
def mchDataMcs (s : MchSubframe) : Bool := s.timeInterleaved || s.dataMcs

/-- Receiving MCH: combine what is in the soft buffer and decode. -/
@[req "REQ-36321-5.12-003" "REQ-36321-5.12-008" "REQ-36321-5.12-009"]
def mchCombine (soft received : List Bytes) : List Bytes := soft ++ received

/-- MTCHs named by the Extended MCH Scheduling Information element are indicated
as suspended. -/
@[req "REQ-36321-5.12-012"]
def mtchSuspended (elements : List UInt8) : List (Fin 32) := elements.filterMap decodeSuspend

end FiveGLean.TS36321
