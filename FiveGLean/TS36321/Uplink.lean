/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.321 clauses 5.4.1 and 5.4.2: uplink grants and uplink HARQ

In plain words: the phone may send data on the uplink only with a **grant**.
Each grant is handed to one of the parallel **HARQ processes**, which keeps the
block in a buffer and sends it again (with another "redundancy version") until
the network has it, at most `maxHARQ-Tx` times.

This file has the grant reception rules (including what the New Data Indicator
means for each kind of grant), the HARQ process identifiers, the choice made by
the HARQ entity and the HARQ process itself.

The text evaluates the maximum number of transmissions only when a transmission
is generated (5.4.2.2), so a positive acknowledgement can let the counter jump
over the maximum: `harqExceedsMax` is such a run (AMB-3632102), and
`ulRun_sent_le` shows the bound holds without positive acknowledgements.
-/

namespace FiveGLean.TS36321

open FiveGLean.Spec

/-! ## Grant reception (5.4.1) -/

/-- The previous uplink grant delivered to the HARQ entity for a process. -/
inductive PrevGrant where
  | cRnti
  | spsOrVRnti
  /-- A configured grant for which the UL HARQ operation was not autonomous. -/
  | configured
  | configuredAutonomous
  | other
  deriving DecidableEq, Repr

/-- Whether the NDI of a grant for the C-RNTI counts as toggled: after an SPS
or non-autonomous configured grant it always does; a grant for the CB-RNTI
always does; otherwise the received value is used. -/
@[req "REQ-36321-5.4.1-003" "REQ-36321-5.4.1-004"]
def ndiToggledDynamic (cbRnti : Bool) (prev : Option PrevGrant) (receivedToggled : Bool) : Bool :=
  cbRnti || (prev == some .spsOrVRnti || prev == some .configured) || receivedToggled

theorem ndiToggledDynamic_after_sps (b r : Bool) :
    ndiToggledDynamic b (some .spsOrVRnti) r = true := by
  cases b <;> rfl

/-- What the contents of a PDCCH with NDI 0 for SPS or AUL indicate. -/
inductive SpsContent where
  | release
  | activation
  | other
  deriving DecidableEq, Repr

inductive UlAct where
  /-- Consider the NDI of the HARQ process toggled. -/
  | toggleNdi
  /-- Consider the NDI not to have been toggled. -/
  | ndiNotToggled
  | deliverGrant
  | deliverConfigured
  | triggerAulConfirmation
  | triggerSpsConfirmation
  | storeConfigured
  | initConfigured
  | clearConfigured
  deriving DecidableEq, Repr

/-- A grant for the Semi-Persistent Scheduling C-RNTI or V-RNTI with NDI 1. -/
@[req "REQ-36321-5.4.1-005" "REQ-36321-5.4.1-006"]
def spsRetransmission : List UlAct := [.ndiNotToggled, .deliverGrant]

/-- A grant for the SPS C-RNTI, the V-RNTI or the AUL C-RNTI with NDI 0. -/
@[req "REQ-36321-5.4.1-007" "REQ-36321-5.4.1-010" "REQ-36321-5.4.1-018" "REQ-36321-5.4.1-021"]
def ndiZeroActions (aul : Bool) (content : SpsContent) (skipUplinkTxSps hasConfigured : Bool) :
    List UlAct :=
  let deliver := [.toggleNdi, .deliverConfigured]
  let activate := [.storeConfigured, .initConfigured] ++ deliver
  if aul then
    match content with
    | .release => [.triggerAulConfirmation] ++ (if hasConfigured then deliver else [])
    | .activation => [.triggerAulConfirmation] ++ activate
    | .other => []
  else
    match content with
    | .release =>
      (if skipUplinkTxSps then [.triggerSpsConfirmation] else []) ++
        (if hasConfigured then deliver
          else if skipUplinkTxSps then [] else [.clearConfigured])
    | _ => (if skipUplinkTxSps then [.triggerSpsConfirmation] else []) ++ activate

/-- An activation (or re-activation) always stores the grant and delivers it. -/
@[req "REQ-36321-5.4.1-011" "REQ-36321-5.4.1-012" "REQ-36321-5.4.1-020" "REQ-36321-5.4.1-023"]
theorem activation_stores (aul skip has : Bool) :
    .storeConfigured ∈ ndiZeroActions aul .activation skip has ∧
      .deliverConfigured ∈ ndiZeroActions aul .activation skip has := by
  cases aul <;> cases skip <;> cases has <;> decide

/-- An AUL release always triggers an AUL confirmation. -/
theorem aulRelease_confirms (skip has : Bool) :
    .triggerAulConfirmation ∈ ndiZeroActions true .release skip has := by
  cases skip <;> cases has <;> decide

/-- Configured grant with autonomous UL HARQ: whether the NDI counts as toggled
and whether the grant is delivered. -/
@[req "REQ-36321-5.4.1-024" "REQ-36321-5.4.1-025"]
def autonomousGrant (feedbackAck : Bool) (prev : Option PrevGrant) (aulTimerRunning : Bool) :
    Bool × Bool :=
  let toggle := feedbackAck || prev.isNone
  let deliver := !aulTimerRunning &&
    (prev.isNone || (prev != some .cRnti) || feedbackAck)
  (toggle, deliver)

theorem autonomousGrant_blocked_by_timer (a : Bool) (p : Option PrevGrant) :
    (autonomousGrant a p true).2 = false := by
  simp [autonomousGrant]

/-- A configured grant of another kind, or a grant preallocated on the SpCell:
the NDI counts as toggled and the grant is delivered (not for a PUR grant). -/
@[req "REQ-36321-5.4.1-026" "REQ-36321-5.4.1-027"]
def configuredGrantUse (pur preallocatedOnSpCell configured : Bool) : List UlAct :=
  if preallocatedOnSpCell || (configured && !pur) then [.toggleNdi, .deliverConfigured] else []

/-! ### HARQ process identifiers (5.4.1) -/

/-- Process of a configured or preallocated grant under asynchronous UL HARQ:
`floor(CURRENT_TTI / interval) mod processes`, plus `harq-ProcID-offset`. -/
def confUlHarqId (currentTti interval processes offset : Nat) : Nat :=
  currentTti / interval % processes + offset

/-- Process of a UL grant under synchronous UL HARQ with short processing time
or short TTI: `(SFN x UL subframes per frame + index) mod processes`. -/
def syncUlHarqId (sfn ulPerFrame index processes : Nat) : Nat :=
  (sfn * ulPerFrame + index) % processes

theorem confUlHarqId_range (t i n o : Nat) (h : 0 < n) :
    o ≤ confUlHarqId t i n o ∧ confUlHarqId t i n o < n + o := by
  have := Nat.mod_lt (t / i) h
  unfold confUlHarqId
  omega

/-- The identifier only changes at multiples of the interval. -/
theorem confUlHarqId_interval (k i n o r : Nat) (hi : 0 < i) (hr : r < i) :
    confUlHarqId (k * i + r) i n o = k % n + o := by
  unfold confUlHarqId
  rw [Nat.add_comm (k * i) r, Nat.add_mul_div_right _ _ hi, Nat.div_eq_of_lt hr, Nat.zero_add]

/-! ## HARQ entity (5.4.2.1) -/

/-- Facts about the grant of a TTI, seen by the HARQ entity. -/
structure EntityFacts where
  /-- A grant was indicated for this process and TTI. -/
  granted : Bool
  bufferEmpty : Bool
  /-- The grant starts a new transmission: NDI toggled, C-RNTI grant with an
  empty buffer, PUR grant, Random Access Response or CB-Msg3. -/
  newData : Bool
  /-- Msg3 buffer has a PDU and the grant is from the RAR or CB-Msg3. -/
  useMsg3 : Bool
  /-- A repetition of another SPS bundle falls in this TTI. -/
  bundleCollision : Bool
  /-- Short-period configured or preallocated grant with a non empty buffer and
  feedback NACK. -/
  shortPeriodNack : Bool
  /-- Synchronous preallocated grant and a PDU already obtained in this
  handover attempt. -/
  alreadyObtained : Bool
  /-- A MAC PDU is available from the multiplexing entity. -/
  muxPdu : Bool
  /-- One of the conditions to ignore a grant that is not for new data: skipped
  SPS grant or autonomous configured grant with an empty buffer, or a size
  different from the previous autonomous grant. -/
  ignoreRetx : Bool
  /-- Autonomous HARQ and configured grant. -/
  autonomousConfigured : Bool

inductive EntityAct where
  | newTx (fromMsg3 : Bool)
  | adaptiveRetx
  | nonAdaptiveRetx
  | ignore
  | flush
  | idle
  deriving DecidableEq, Repr

/-- The HARQ entity's choice for one process in one TTI. -/
@[req "REQ-36321-5.4.2.1-005" "REQ-36321-5.4.2.1-012"
  "REQ-36321-5.4.2.1-013" "REQ-36321-5.4.2.1-018"]
def harqEntity (f : EntityFacts) : EntityAct :=
  if f.granted then
    if f.newData then
      if f.useMsg3 then .newTx true
      else if f.bundleCollision then .ignore
      else if f.shortPeriodNack then .nonAdaptiveRetx
      else if f.alreadyObtained then .ignore
      else if f.muxPdu then .newTx false
      else .flush
    else if f.ignoreRetx then .ignore
    else if f.autonomousConfigured then .nonAdaptiveRetx
    else .adaptiveRetx
  else if !f.bufferEmpty then .nonAdaptiveRetx
  else .idle

/-- Without a grant a filled buffer is retransmitted non adaptively and an
empty one stays idle. -/
theorem harqEntity_noGrant (f : EntityFacts) (h : f.granted = false) :
    harqEntity f = if f.bufferEmpty then .idle else .nonAdaptiveRetx := by
  cases hb : f.bufferEmpty <;> simp [harqEntity, h, hb]

/-- A new transmission needs a grant for new data. -/
@[req "REQ-36321-5.4.2.1-009" "REQ-36321-5.4.2.1-010"]
theorem harqEntity_newTx (f : EntityFacts) (m : Bool) (h : harqEntity f = .newTx m) :
    f.granted = true ∧ f.newData = true ∧ (m = false → f.muxPdu = true) := by
  unfold harqEntity at h
  repeat' split at h
  all_goals simp_all

/-! ## The HARQ entity, case by case -/

@[req "REQ-36321-5.4.2.1-006"]
theorem harqEntity_bundleCollision (f : EntityFacts) (hg : f.granted = true)
    (hn : f.newData = true) (hm : f.useMsg3 = false) (h : f.bundleCollision = true) :
    harqEntity f = .ignore := by
  simp [harqEntity, hg, hn, hm, h]

@[req "REQ-36321-5.4.2.1-007"]
theorem harqEntity_shortPeriodNack (f : EntityFacts) (hg : f.granted = true)
    (hn : f.newData = true) (hm : f.useMsg3 = false) (hb : f.bundleCollision = false)
    (h : f.shortPeriodNack = true) : harqEntity f = .nonAdaptiveRetx := by
  simp [harqEntity, hg, hn, hm, hb, h]

@[req "REQ-36321-5.4.2.1-008"]
theorem harqEntity_alreadyObtained (f : EntityFacts) (hg : f.granted = true)
    (hn : f.newData = true) (hm : f.useMsg3 = false) (hb : f.bundleCollision = false)
    (hs : f.shortPeriodNack = false) (h : f.alreadyObtained = true) : harqEntity f = .ignore := by
  simp [harqEntity, hg, hn, hm, hb, hs, h]

/-- A grant that is not for new data is delivered to the process, which
retransmits non adaptively on an autonomous configured grant and adaptively
otherwise. -/
@[req "REQ-36321-5.4.2.1-015" "REQ-36321-5.4.2.1-016" "REQ-36321-5.4.2.1-017"]
theorem harqEntity_retx (f : EntityFacts) (hg : f.granted = true) (hn : f.newData = false)
    (hi : f.ignoreRetx = false) :
    harqEntity f = if f.autonomousConfigured then .nonAdaptiveRetx else .adaptiveRetx := by
  simp [harqEntity, hg, hn, hi]

@[req "REQ-36321-5.4.2.1-014"]
theorem harqEntity_ignoreRetx (f : EntityFacts) (hg : f.granted = true) (hn : f.newData = false)
    (h : f.ignoreRetx = true) : harqEntity f = .ignore := by
  simp [harqEntity, hg, hn, h]

/-! ## HARQ process (5.4.2.2) -/

/-- Redundancy version of `CURRENT_IRV`: the sequence 0, 2, 3, 1. -/
def redundancyVersion (irv : Fin 4) : Nat := [0, 2, 3, 1].getD irv.val 0

theorem redundancyVersion_values :
    redundancyVersion 0 = 0 ∧ redundancyVersion 1 = 2 ∧ redundancyVersion 2 = 3 ∧
      redundancyVersion 3 = 1 := by decide

structure UlCfg where
  /-- `maxHARQ-Tx`. -/
  maxTx : Nat
  /-- `maxHARQ-Msg3Tx`. -/
  maxMsg3Tx : Nat
  /-- Synchronous UL HARQ. -/
  sync : Bool
  autonomous : Bool
  /-- `skipUplinkTxSPS` and `fixedRV-NonAdaptive`, initial transmission on a
  configured grant. -/
  fixedRv : Bool

structure UlProc where
  /-- The HARQ buffer holds a MAC PDU. -/
  full : Bool := false
  /-- The buffered PDU was obtained from the Msg3 buffer. -/
  msg3 : Bool := false
  /-- `CURRENT_TX_NB`. -/
  txNb : Nat := 0
  /-- `HARQ_FEEDBACK` is ACK. -/
  ack : Bool := false
  /-- `CURRENT_IRV`. -/
  irv : Fin 4 := 0
  aulTimer : Bool := false
  /-- Transmissions of the buffered PDU made so far (a ghost counter for the
  theorems). -/
  sent : Nat := 0
  deriving Repr, DecidableEq

/-- Events of one HARQ process. `gap` means no UL-SCH transmission is possible
(measurement gap or sidelink priority). -/
inductive UlEvent where
  | newTx (msg3 : Bool) (aulCRnti : Bool) (rvIdx : Fin 4) (gap : Bool)
  | adaptive (rvIdx : Fin 4) (gap : Bool)
  | nonAdaptive (preallocated : Bool) (ueRvIdx : Fin 4) (gap : Bool)
  | feedback (ack : Bool)
  /-- A grant for the C-RNTI received for this process. -/
  | cRntiGrant
  /-- PUSCH transmission on a configured grant of the AUL C-RNTI. -/
  | aulPusch

/-- Maximum number of transmissions of the buffered PDU. -/
@[req "REQ-36321-5.4.2.2-003" "REQ-36321-5.4.2.2-004"]
def maxTransmissions (c : UlCfg) (p : UlProc) : Nat :=
  if p.msg3 then c.maxMsg3Tx else c.maxTx

/-- Generate a transmission: the redundancy version of `CURRENT_IRV` (no
transmission in a gap, unless the PDU is from the Msg3 buffer), then flush the
buffer at the last transmission of synchronous HARQ. -/
@[req "REQ-36321-5.4.2.2-030" "REQ-36321-5.4.2.2-031"
  "REQ-36321-5.4.2.2-032" "REQ-36321-5.4.2.2-035"]
def generate (c : UlCfg) (p : UlProc) (gap : Bool) : UlProc × Option Nat :=
  let go := p.msg3 || !gap
  let p' :=
    if go then
      { p with irv := if c.autonomous then p.irv else p.irv + 1, sent := p.sent + 1 }
    else p
  let out := if go then some (redundancyVersion p.irv) else none
  (if c.sync && p.txNb = maxTransmissions c p - 1 then { p' with full := false } else p', out)

/-- One step of a UL HARQ process; the output is the redundancy version
transmitted. -/
@[req "REQ-36321-5.4.2.2-012" "REQ-36321-5.4.2.2-018"
  "REQ-36321-5.4.2.2-022" "REQ-36321-5.4.2.2-029"]
def ulStep (c : UlCfg) (p : UlProc) : UlEvent → UlProc × Option Nat
  | .newTx msg3 aulCrnti rvIdx gap =>
    let p' : UlProc :=
      { full := true, msg3 := msg3, txNb := 0, sent := 0, aulTimer := p.aulTimer
        ack := if c.sync || c.autonomous then false else p.ack
        irv := if c.sync || aulCrnti then 0 else rvIdx }
    generate c p' gap
  | .adaptive rvIdx gap =>
    if p.full then
      let p' := { p with txNb := if c.sync then p.txNb + 1 else p.txNb, irv := rvIdx,
                         ack := if c.sync || c.autonomous then false else p.ack }
      generate c p' gap
    else (p, none)
  | .nonAdaptive preallocated ueRvIdx gap =>
    if p.full then
      let p' := { p with txNb := if c.sync then p.txNb + 1 else p.txNb }
      if !c.sync || !p'.ack then
        let irv := if c.fixedRv || preallocated then 0
          else if c.autonomous then ueRvIdx else p'.irv
        generate c { p' with irv := irv } gap
      else (p', none)
    else (p, none)
  | .feedback a => ({ p with ack := a, aulTimer := false }, none)
  | .cRntiGrant => (if c.autonomous then { p with aulTimer := false } else p, none)
  | .aulPusch => ({ p with aulTimer := true }, none)

def ulRun (c : UlCfg) (p : UlProc) : List UlEvent → UlProc
  | [] => p
  | e :: es => ulRun c (ulStep c p e).1 es

/-- `HARQ_FEEDBACK` follows the received value and the feedback stops the
autonomous retransmission timer. -/
@[req "REQ-36321-5.4.2.2-006" "REQ-36321-5.4.2.2-007"
  "REQ-36321-5.4.2.2-008" "REQ-36321-5.4.2.2-010"]
theorem ulStep_feedback (c : UlCfg) (p : UlProc) (a : Bool) :
    (ulStep c p (.feedback a)).1.ack = a ∧ (ulStep c p (.feedback a)).1.aulTimer = false ∧
      (ulStep c p .aulPusch).1.aulTimer = true := ⟨rfl, rfl, rfl⟩

/-- A new synchronous transmission starts at `CURRENT_TX_NB` 0, feedback NACK
and redundancy version 0. -/
@[req "REQ-36321-5.4.2.2-002" "REQ-36321-5.4.2.2-011"
  "REQ-36321-5.4.2.2-013" "REQ-36321-5.4.2.2-014"]
theorem newTx_sync (c : UlCfg) (hs : c.sync = true) (p : UlProc) (m a : Bool) (r : Fin 4)
    (g : Bool) :
    (ulStep c p (.newTx m a r g)).1.txNb = 0 ∧ (ulStep c p (.newTx m a r g)).1.ack = false ∧
      (ulStep c p (.newTx m a r g)).2 = (if m || !g then some 0 else none) := by
  cases hm : (m || !g) <;>
    simp [ulStep, generate, hs, hm, redundancyVersion] <;>
    split <;> simp

/-! ### The number of transmissions -/

/-- The text's gap: with `maxHARQ-Tx` = 4, a positive acknowledgement at the
third transmission lets the counter pass 3 without a transmission, and two more
retransmission requests make five transmissions. -/
theorem harqExceedsMax :
    let c : UlCfg := { maxTx := 4, maxMsg3Tx := 4, sync := true, autonomous := false,
                       fixedRv := false }
    (ulRun c {} [.newTx false false 0 false, .nonAdaptive false 0 false,
      .nonAdaptive false 0 false, .feedback true, .nonAdaptive false 0 false, .adaptive 0 false,
      .nonAdaptive false 0 false]).sent = 5 := by decide

/-- The transmissions of the buffered PDU are bounded. -/
structure UlInv (c : UlCfg) (p : UlProc) : Prop where
  full : p.full = true → p.sent ≤ p.txNb + 1 ∧ p.txNb + 1 < maxTransmissions c p ∧
    p.ack = false
  bound : p.sent ≤ maxTransmissions c p

theorem ulInv_init (c : UlCfg) : UlInv c {} :=
  ⟨fun h => by simp at h, Nat.zero_le _⟩

/-- Generating a transmission from a state with room for it keeps the bound. -/
theorem generate_inv (c : UlCfg) (hs : c.sync = true) (p : UlProc) (g : Bool)
    (h1 : p.sent ≤ p.txNb) (h2 : p.txNb < maxTransmissions c p) (ha : p.ack = false) :
    UlInv c (generate c p g).1 := by
  have key : ∀ q : UlProc, q.msg3 = p.msg3 → q.txNb = p.txNb → q.ack = false →
      q.sent ≤ p.txNb + 1 →
      UlInv c (if c.sync && decide (p.txNb = maxTransmissions c p - 1) then
        { q with full := false } else q) := by
    intro q hm ht hq hs1
    have hmax : maxTransmissions c q = maxTransmissions c p := by
      simp [maxTransmissions, hm]
    simp only [hs, Bool.true_and, decide_eq_true_eq]
    split
    · refine ⟨fun h => by simp at h, ?_⟩
      have : maxTransmissions c { q with full := false } = maxTransmissions c p := by
        simp [maxTransmissions, hm]
      rw [this]
      simp only
      omega
    · refine ⟨fun _ => ⟨by omega, by rw [hmax]; omega, hq⟩, by rw [hmax]; omega⟩
  unfold generate
  simp only
  cases hgo : (p.msg3 || !g)
  · simp only [Bool.false_eq_true, ite_false]
    exact key p rfl rfl ha (by omega)
  · simp only [ite_true]
    exact key _ rfl rfl ha (by simp only; omega)

/-- Without positive acknowledgements, a synchronous process never sends its
PDU more than the maximum number of times. `c.maxTx` and `c.maxMsg3Tx` are at
least 1. -/
@[req "REQ-36321-5.4.2.2-001" "REQ-36321-5.4.2.2-021"]
theorem ulStep_inv (c : UlCfg) (hs : c.sync = true) (h1 : 1 ≤ c.maxTx) (h3 : 1 ≤ c.maxMsg3Tx)
    (p : UlProc) (e : UlEvent) (he : e ≠ .feedback true) (h : UlInv c p) :
    UlInv c (ulStep c p e).1 := by
  have hmaxpos : ∀ q : UlProc, 0 < maxTransmissions c q := by
    intro q
    unfold maxTransmissions
    split <;> omega
  cases e with
  | newTx m a r g =>
    simp only [ulStep, hs, Bool.true_or, ite_true]
    exact generate_inv c hs _ g (Nat.le_refl 0) (hmaxpos _) rfl
  | adaptive r g =>
    simp only [ulStep, hs, Bool.true_or, ite_true]
    split
    · rename_i hf
      obtain ⟨hsent, hroom, _⟩ := h.full hf
      refine generate_inv c hs _ g ?_ ?_ rfl
      · simp only
        omega
      · exact hroom
    · exact h
  | nonAdaptive pre ue g =>
    simp only [ulStep, hs, ite_true, Bool.not_true, Bool.false_or]
    split
    · rename_i hf
      obtain ⟨hsent, hroom, hack⟩ := h.full hf
      simp only [hack, Bool.not_false, ite_true]
      refine generate_inv c hs _ g ?_ ?_ rfl
      · simp only
        omega
      · exact hroom
    · exact h
  | feedback a =>
    have ha : a = false := by
      cases a
      · rfl
      · exact absurd rfl he
    subst ha
    refine ⟨fun hf => ?_, h.bound⟩
    obtain ⟨hsent, hroom, _⟩ := h.full hf
    exact ⟨hsent, hroom, rfl⟩
  | cRntiGrant =>
    simp only [ulStep]
    split
    · exact ⟨h.full, h.bound⟩
    · exact h
  | aulPusch => exact ⟨h.full, h.bound⟩

theorem ulRun_inv (c : UlCfg) (hs : c.sync = true) (h1 : 1 ≤ c.maxTx) (h3 : 1 ≤ c.maxMsg3Tx)
    (es : List UlEvent) (he : .feedback true ∉ es) (p : UlProc) (h : UlInv c p) :
    UlInv c (ulRun c p es) := by
  induction es generalizing p with
  | nil => exact h
  | cons e es ih =>
    have he1 : e ≠ .feedback true := fun x => he (x ▸ List.mem_cons_self)
    have he2 : UlEvent.feedback true ∉ es := fun x => he (List.mem_cons_of_mem _ x)
    exact ih he2 _ (ulStep_inv c hs h1 h3 p e he1 h)

/-- A synchronous process without positive acknowledgements sends each PDU at
most `maxHARQ-Tx` times (`maxHARQ-Msg3Tx` for Msg3). -/
theorem ulRun_sent_le (c : UlCfg) (hs : c.sync = true) (h1 : 1 ≤ c.maxTx) (h3 : 1 ≤ c.maxMsg3Tx)
    (es : List UlEvent) (he : .feedback true ∉ es) :
    (ulRun c {} es).sent ≤ maxTransmissions c (ulRun c {} es) :=
  (ulRun_inv c hs h1 h3 es he {} (ulInv_init c)).bound

/-! ## Which grants are processed (5.4.1) -/

@[req "REQ-36321-5.4.1-001"]
theorem newTx_needs_grant (f : EntityFacts) (m : Bool) (h : harqEntity f = .newTx m) :
    f.granted = true :=
  (harqEntity_newTx f m h).1

/-- Grants are processed for serving cells whose `timeAlignmentTimer` runs; PUR
and CB-RNTI grants do not need it. -/
@[req "REQ-36321-5.4.1-002"]
def ulGrantsProcessed (tatRunning exempt : Bool) (grants : List Nat) : List Nat :=
  if tatRunning || exempt then grants else []

theorem ulGrantsProcessed_stopped (g : List Nat) : ulGrantsProcessed false false g = [] := rfl

/-- An AUL release with a grant configured for the TTI still uses that grant. -/
@[req "REQ-36321-5.4.1-008" "REQ-36321-5.4.1-009"]
theorem aulRelease_delivers (skip : Bool) :
    ndiZeroActions true .release skip true
      = [.triggerAulConfirmation, .toggleNdi, .deliverConfigured] := rfl

@[req "REQ-36321-5.4.1-013" "REQ-36321-5.4.1-014"]
theorem aulActivation_delivers (skip has : Bool) :
    ndiZeroActions true .activation skip has
      = [.triggerAulConfirmation, .storeConfigured, .initConfigured, .toggleNdi,
          .deliverConfigured] := rfl

@[req "REQ-36321-5.4.1-015" "REQ-36321-5.4.1-016" "REQ-36321-5.4.1-017"]
theorem spsRelease_skip :
    ndiZeroActions false .release true true
      = [.triggerSpsConfirmation, .toggleNdi, .deliverConfigured] := rfl

@[req "REQ-36321-5.4.1-019" "REQ-36321-5.4.1-022"]
theorem spsActivation_skip (has : Bool) :
    ndiZeroActions false .activation true has
      = [.triggerSpsConfirmation, .storeConfigured, .initConfigured, .toggleNdi,
          .deliverConfigured] := rfl

/-! ## The HARQ entity per TTI (5.4.2.1) -/

/-- The entity decides for each process associated with the TTI. -/
@[req "REQ-36321-5.4.2.1-001" "REQ-36321-5.4.2.1-002"]
def harqEntityTti (procs : List EntityFacts) : List EntityAct := procs.map harqEntity

theorem harqEntityTti_length (l : List EntityFacts) : (harqEntityTti l).length = l.length := by
  simp [harqEntityTti]

inductive Msg3Update where
  | dataVolumeAndPhr
  | channelQuality
  deriving DecidableEq, Repr

/-- What is refreshed in the Msg3 buffer before it is sent again. -/
@[req "REQ-36321-5.4.2.1-003" "REQ-36321-5.4.2.1-004"]
def msg3Updates (hasDprCe nbIotCqiReporting : Bool) : List Msg3Update :=
  (if hasDprCe then [.dataVolumeAndPhr] else []) ++
    (if nbIotCqiReporting then [.channelQuality] else [])

/-- The transmit power of a CB-Msg3 grant is the CB-Msg3 target power. -/
@[req "REQ-36321-5.4.2.1-011"]
def cbGrantPower (cbMsg3 : Bool) (target : Int) : Option Int :=
  if cbMsg3 then some target else none

/-- A non adaptive retransmission that collides with a short processing time
transmission is acknowledged instead. -/
@[req "REQ-36321-5.4.2.1-019"]
def nonAdaptiveCollision (collides : Bool) : Option Bool := if collides then some true else none

/-- The NDI to compare with: the last one of the process, ignoring those of
grants for the Temporary C-RNTI and the PUR-RNTI. `(true, n)` marks such a
grant. -/
@[req "REQ-36321-5.4.2.1-020"]
def ndiReference (history : List (Bool × Bool)) : Option Bool :=
  (history.find? (fun x => !x.1)).map Prod.snd

theorem ndiReference_ignored (n : Bool) (h : List (Bool × Bool)) :
    ndiReference ((true, n) :: h) = ndiReference h := rfl

/-! ## The HARQ process, case by case (5.4.2.2) -/

/-- `aul-RetransmissionTimer` prohibits transmissions of the process on the
autonomous grant. -/
@[req "REQ-36321-5.4.2.2-005"]
def aulMayTransmit (p : UlProc) : Bool := !p.aulTimer

@[req "REQ-36321-5.4.2.2-009"]
theorem aulPusch_prohibits (c : UlCfg) (p : UlProc) :
    aulMayTransmit (ulStep c p .aulPusch).1 = false := rfl

@[req "REQ-36321-5.4.2.2-015" "REQ-36321-5.4.2.2-016" "REQ-36321-5.4.2.2-017"]
theorem newTx_async (c : UlCfg) (hs : c.sync = false) (ha : c.autonomous = true) (p : UlProc)
    (m a : Bool) (r : Fin 4) :
    (ulStep c p (.newTx m a r false)).1.ack = false ∧
      (ulStep c p (.newTx m a r false)).2 = some (redundancyVersion (if a then 0 else r)) := by
  cases a <;> simp [ulStep, generate, hs, ha]

@[req "REQ-36321-5.4.2.2-019" "REQ-36321-5.4.2.2-020"]
theorem newTx_full (c : UlCfg) (p : UlProc) (m a : Bool) (r : Fin 4) (g : Bool) (hs : c.sync = false) :
    (ulStep c p (.newTx m a r g)).1.full = true := by
  cases hm : (m || !g) <;> simp [ulStep, generate, hs, hm]

@[req "REQ-36321-5.4.2.2-024" "REQ-36321-5.4.2.2-025" "REQ-36321-5.4.2.2-026"]
theorem adaptive_rv (c : UlCfg) (p : UlProc) (r : Fin 4) (hf : p.full = true)
    (ha : c.autonomous = true) :
    (ulStep c p (.adaptive r false)).2 = some (redundancyVersion r) ∧
      (ulStep c p (.adaptive r false)).1.ack = false := by
  unfold ulStep generate
  simp only [hf, ha, ite_true, Bool.not_false, Bool.or_true]
  cases c.sync <;> simp <;> split <;> simp

@[req "REQ-36321-5.4.2.2-027"]
theorem nonAdaptive_preallocated (c : UlCfg) (p : UlProc) (u : Fin 4) (hf : p.full = true)
    (hs : c.sync = false) : (ulStep c p (.nonAdaptive true u false)).2 = some 0 := by
  simp [ulStep, generate, hf, hs, redundancyVersion]

@[req "REQ-36321-5.4.2.2-028"]
theorem nonAdaptive_autonomous (c : UlCfg) (p : UlProc) (u : Fin 4) (hf : p.full = true)
    (hs : c.sync = false) (ha : c.autonomous = true) (hr : c.fixedRv = false) :
    (ulStep c p (.nonAdaptive false u false)).2 = some (redundancyVersion u) := by
  simp [ulStep, generate, hf, hs, ha, hr]

/-- A synchronous process whose feedback falls in a measurement gap, for a PDU
not from Msg3, takes it as ACK. -/
@[req "REQ-36321-5.4.2.2-033"]
def feedbackInGap (p : UlProc) (sync gapAtFeedback : Bool) : UlProc :=
  if sync && gapAtFeedback && !p.msg3 then { p with ack := true } else p

/-- After the last transmission of synchronous HARQ the buffer is empty. -/
@[req "REQ-36321-5.4.2.2-034"]
theorem generate_flush (c : UlCfg) (p : UlProc) (g : Bool) (hs : c.sync = true)
    (h : p.txNb = maxTransmissions c p - 1) : (generate c p g).1.full = false := by
  simp [generate, hs, h]

end FiveGLean.TS36321
