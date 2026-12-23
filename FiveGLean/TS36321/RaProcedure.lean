import FiveGLean.TS36321.Ce
import FiveGLean.TS36321.PduOther
import FiveGLean.TS36321.RandomAccess

/-!
# TS 36.321 clauses 5.1.4 to 5.1.6: the Random Access procedure

`raStep` is the procedure as a deterministic function: the Random Access
Response, contention resolution, the preamble transmission counters, the
enhanced coverage ramp, the backoff and completion. Timers and the random draw
are events, so that traces can be replayed. The CB-Msg3-EDT procedure of 5.1.6
is at the end.
-/

namespace FiveGLean.TS36321

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-! ## Configuration and state -/

structure RaCfg where
  /-- NB-IoT UE, BL UE or UE in enhanced coverage. -/
  ceUe : Bool
  nbIot : Bool
  onSCell : Bool
  /-- The SCell is configured with `ul-Configuration-r14`. -/
  ulConfigured : Bool
  /-- `preambleTransMax`, or `preambleTransMax-CE` for `ceUe`. -/
  preambleTransMax : Nat
  /-- `maxNumPreambleAttemptCE` per enhanced coverage level. -/
  maxAttemptCe : Fin 4 → Nat
  /-- Highest enhanced coverage level supported by the Serving Cell and UE. -/
  maxCeLevel : Fin 4
  /-- The preamble is selected by MAC. -/
  selectedByMac : Bool
  /-- Initiated by a PDCCH order. -/
  byPdcchOrder : Bool
  /-- NB-IoT `ra-CFRA-Config` configured. -/
  cfraConfigured : Bool

/-- A preamble signalled and not 0, ending the procedure at the response. -/
def RaCfg.contentionFree (c : RaCfg) : Bool :=
  !c.selectedByMac && (!c.nbIot || c.cfraConfigured)

/-- What Msg3 carries. -/
structure Msg3 where
  crntiCe : Bool
  ccchSdu : Option Bytes
  deriving Repr, DecidableEq

inductive RaPhase where
  /-- Ready to select a resource and transmit a preamble; `delayMs` is the
  backoff to wait first. -/
  | ready (delayMs : Nat)
  /-- An SCell with `ul-Configuration-r14` waits for another PDCCH order. -/
  | awaitOrder
  | awaitRar (rapid : Fin 64)
  | awaitContention
  | done (success : Bool)
  deriving Repr, DecidableEq

structure RaSt where
  /-- `PREAMBLE_TRANSMISSION_COUNTER`. -/
  counter : Nat := 1
  /-- `PREAMBLE_TRANSMISSION_COUNTER_CE`. -/
  ceCounter : Nat := 1
  level : Fin 4 := 0
  backoffMs : Nat := 0
  phase : RaPhase := .ready 0
  /-- No Random Access Response was received yet in this procedure. -/
  firstRar : Bool := true
  tempCrnti : Option (Fin 65536) := none
  crnti : Option (Fin 65536) := none
  msg3 : Option Msg3 := none
  deriving Repr, DecidableEq

/-- What is received on the PDCCH while the contention resolution timer runs. -/
inductive CrReception where
  /-- PDCCH addressed to the C-RNTI, with an UL grant for a new transmission
  or not. -/
  | crnti (newTxGrant : Bool)
  /-- PDCCH addressed to the Temporary C-RNTI, with the decoded MAC PDU's UE
  Contention Resolution Identity if it has that control element. `none` for a
  PDU that is not decoded. -/
  | tempCrnti (pdu : Option (Option Bytes))

inductive RaEvent where
  | preambleSent (rapid : Fin 64)
  /-- A Random Access Response was received; `msg3` is the MAC PDU that the
  multiplexing entity would give. -/
  | rar (pdu : RarPdu) (msg3 : Msg3)
  | rarWindowExpired (suspendRamping : Bool) (draw : Nat)
  | reception (r : CrReception)
  /-- `mac-ContentionResolutionTimer` expired; `late` is the identity of a PDU
  decoded from a PDCCH received before expiry. -/
  | contentionExpired (late : Option Bytes) (suspendRamping : Bool) (draw : Nat)
  | pdcchOrder

inductive RaOut where
  | processTa (ta : Fin 2048)
  | processGrant (grant : Nat)
  | setTempCrnti (v : Fin 65536)
  | storeMsg3 (m : Msg3)
  | includeCrntiCe
  | flushMsg3Harq
  | discardSignalled
  | raProblem
  | completed (success : Bool)
  | powerRamping (steps : Nat)
  deriving Repr, DecidableEq

/-! ## Initialization and completion -/

/-- Procedure start: the Msg3 buffer is flushed, both counters are 1 and the
backoff is 0 ms. -/
@[req "REQ-36321-5.1.1-005" "REQ-36321-5.1.1-006" "REQ-36321-5.1.1-007" "REQ-36321-5.1.1-013"]
def raInit (level : Fin 4) (crnti : Option (Fin 65536)) : RaSt :=
  { level := level, crnti := crnti }

/-- Completion discards the signalled preamble and mask and flushes the Msg3
HARQ buffer. -/
@[req "REQ-36321-5.1.6-001" "REQ-36321-5.1.6-002" "REQ-36321-5.1.6-003"]
def complete (s : RaSt) (success : Bool) : RaSt × List RaOut :=
  ({ s with phase := .done success, msg3 := none, tempCrnti := none },
    [.discardSignalled, .flushMsg3Harq, .completed success])

/-! ## A failed attempt -/

/-- `PREAMBLE_TRANSMISSION_COUNTER_CE` and the level after a failed attempt. -/
@[req "REQ-36321-5.1.4-024" "REQ-36321-5.1.4-025" "REQ-36321-5.1.4-026"]
def ceRamp (c : RaCfg) (s : RaSt) : Nat × Fin 4 :=
  if s.ceCounter + 1 = c.maxAttemptCe s.level + 1 then
    (1, if h : s.level.val < c.maxCeLevel.val then ⟨s.level.val + 1, by omega⟩ else s.level)
  else (s.ceCounter + 1, s.level)

/-- The next attempt after a failed one: backoff for a preamble selected by
MAC, waiting for a PDCCH order for an SCell with `ul-Configuration-r14`, and
the enhanced coverage ramp. -/
@[req "REQ-36321-5.1.4-021" "REQ-36321-5.1.4-022" "REQ-36321-5.1.4-023" "REQ-36321-5.1.4-029"]
def nextAttempt (c : RaCfg) (s : RaSt) (draw : Nat) : RaSt :=
  let phase :=
    if c.selectedByMac then .ready (draw % (s.backoffMs + 1))
    else if c.onSCell && c.ulConfigured then .awaitOrder
    else .ready 0
  if c.ceUe then
    { s with phase := phase, ceCounter := (ceRamp c s).1, level := (ceRamp c s).2 }
  else { s with phase := phase }

/-- A failed attempt: the counter is incremented unless power ramping is
suspended; at the maximum plus one the problem is reported on the SpCell, and
the procedure ends for NB-IoT and on an SCell. -/
@[req "REQ-36321-5.1.4-016" "REQ-36321-5.1.4-017" "REQ-36321-5.1.4-018" "REQ-36321-5.1.4-019"]
def attemptFailed (c : RaCfg) (s : RaSt) (suspend : Bool) (draw : Nat) : RaSt × List RaOut :=
  let counter := if suspend then s.counter else s.counter + 1
  let s' := { s with counter := counter }
  if !suspend && counter = c.preambleTransMax + 1 then
    if c.onSCell then complete s' false
    else if c.nbIot then
      let r := complete s' false
      (r.1, .raProblem :: r.2)
    else (nextAttempt c s' draw, [.raProblem])
  else (nextAttempt c s' draw, [])

/-! ## Random Access Response -/

/-- The backoff parameter after a Random Access Response. -/
@[req "REQ-36321-5.1.4-004"]
def rarBackoff (c : RaCfg) (p : RarPdu) : Nat :=
  match p.backoff with
  | some bi => if c.nbIot then backoffMsNbIot bi else backoffMs bi
  | none => 0

/-- A Random Access Response whose preamble identifier matches. -/
def matching (p : RarPdu) (rapid : Fin 64) : Option MacRar :=
  (p.rars.find? (fun x => x.1 == rapid)).map Prod.snd

/-- Handling a matching Random Access Response. -/
@[req "REQ-36321-5.1.4-006" "REQ-36321-5.1.4-008" "REQ-36321-5.1.4-011" "REQ-36321-5.1.4-014"]
def rarSuccess (c : RaCfg) (s : RaSt) (m : MacRar) (msg3 : Msg3) : RaSt × List RaOut :=
  let base : List RaOut := [.processTa m.ta, .powerRamping (s.counter - 1), .processGrant m.grant]
  if c.contentionFree then
    let r := complete s true
    (r.1, base ++ r.2)
  else
    let stored := if s.firstRar then msg3 else s.msg3.getD msg3
    let first : List RaOut :=
      if s.firstRar then
        (if stored.ccchSdu.isNone then [.includeCrntiCe] else []) ++ [.storeMsg3 stored]
      else []
    let next : RaSt :=
      { s with phase := .awaitContention, firstRar := false,
               tempCrnti := some m.tcRnti, msg3 := some stored }
    (next, base ++ [.setTempCrnti m.tcRnti] ++ first)

/-! ## Contention Resolution -/

/-- A failed Contention Resolution: the Temporary C-RNTI is discarded and the
Msg3 HARQ buffer flushed, then the attempt counts as failed. -/
@[req "REQ-36321-5.1.5-031" "REQ-36321-5.1.5-032" "REQ-36321-5.1.5-033" "REQ-36321-5.1.5-038"]
def contentionFailed (c : RaCfg) (s : RaSt) (suspend : Bool) (draw : Nat) : RaSt × List RaOut :=
  let r := attemptFailed c { s with tempCrnti := none } suspend draw
  (r.1, .flushMsg3Harq :: r.2)

/-- A successful Contention Resolution on the Temporary C-RNTI. -/
@[req "REQ-36321-5.1.5-015" "REQ-36321-5.1.5-016" "REQ-36321-5.1.5-017" "REQ-36321-5.1.5-018"]
def resolveTemp (s : RaSt) : RaSt × List RaOut :=
  complete { s with crnti := s.tempCrnti } true

/-- The identity in the Temporary C-RNTI PDU resolves contention when Msg3
carried a CCCH SDU whose first 48 bits match it. -/
def identityMatches (m : Option Msg3) (id : Option Bytes) : Bool :=
  match m, id with
  | some ⟨_, some sdu⟩, some i => crMatches i sdu
  | _, _ => false

/-- A PDCCH addressed to the C-RNTI resolves contention when Msg3 carried the
C-RNTI control element and, unless the procedure was ordered by PDCCH, the
PDCCH has a grant for a new transmission. -/
@[req "REQ-36321-5.1.5-009" "REQ-36321-5.1.5-013"]
def crntiResolves (c : RaCfg) (m : Option Msg3) (newTxGrant : Bool) : Bool :=
  (m.map Msg3.crntiCe).getD false && (c.byPdcchOrder || newTxGrant)

def onReception (c : RaCfg) (s : RaSt) (r : CrReception) (draw : Nat) : RaSt × List RaOut :=
  match r with
  | .crnti g => if crntiResolves c s.msg3 g then complete s true else (s, [])
  | .tempCrnti none => (s, [])
  | .tempCrnti (some id) =>
    if (s.msg3.map (·.ccchSdu.isSome)).getD false then
      if identityMatches s.msg3 id then resolveTemp s else contentionFailed c s false draw
    else (s, [])

/-! ## The procedure -/

/-- One step of the Random Access procedure. A completed procedure ignores
events. -/
def raStep (c : RaCfg) (s : RaSt) : RaEvent → RaSt × List RaOut
  | .preambleSent rapid =>
    match s.phase with
    | .ready _ => ({ s with phase := .awaitRar rapid }, [])
    | _ => (s, [])
  | .rar p msg3 =>
    match s.phase with
    | .awaitRar rapid =>
      let s' := { s with backoffMs := rarBackoff c p }
      match matching p rapid with
      | some m => rarSuccess c s' m msg3
      | none => (s', [])
    | _ => (s, [])
  | .rarWindowExpired suspend draw =>
    match s.phase with
    | .awaitRar _ => attemptFailed c s suspend draw
    | _ => (s, [])
  | .reception r =>
    match s.phase with
    | .awaitContention => onReception c s r 0
    | _ => (s, [])
  | .contentionExpired late suspend draw =>
    match s.phase with
    | .awaitContention =>
      if c.ceUe && identityMatches s.msg3 late then resolveTemp s
      else contentionFailed c s suspend draw
    | _ => (s, [])
  | .pdcchOrder =>
    match s.phase with
    | .awaitOrder => ({ s with phase := .ready 0 }, [])
    | _ => (s, [])

def raRun (c : RaCfg) (s : RaSt) : List RaEvent → RaSt
  | [] => s
  | e :: es => raRun c (raStep c s e).1 es

theorem raStep_done (c : RaCfg) (s : RaSt) (b : Bool) (h : s.phase = .done b) (e : RaEvent) :
    raStep c s e = (s, []) := by
  cases e <;> simp [raStep, h]

/-- A completed procedure stays completed with the same outcome. -/
theorem raRun_done (c : RaCfg) (s : RaSt) (b : Bool) (h : s.phase = .done b)
    (es : List RaEvent) : raRun c s es = s := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [raRun, raStep_done c s b h, ih]

/-! ## Bounds -/

/-- The counters and level stay within their configured bounds while the
procedure runs on an SCell or for NB-IoT, where reaching the maximum ends it;
on the SpCell of other UEs the procedure goes on and only reports the
problem. -/
structure RaInv (c : RaCfg) (s : RaSt) : Prop where
  level : s.level.val ≤ c.maxCeLevel.val
  ceCounter : 1 ≤ s.ceCounter ∧ s.ceCounter ≤ c.maxAttemptCe s.level
  counter : (c.onSCell || c.nbIot) = true → (∀ b, s.phase ≠ .done b) →
    s.counter ≤ c.preambleTransMax

theorem raInit_inv (c : RaCfg) (l : Fin 4) (r : Option (Fin 65536))
    (hl : l.val ≤ c.maxCeLevel.val) (ha : ∀ k, 1 ≤ c.maxAttemptCe k)
    (hm : 1 ≤ c.preambleTransMax) : RaInv c (raInit l r) :=
  ⟨hl, ⟨Nat.le_refl 1, ha l⟩, fun _ _ => hm⟩

theorem ceRamp_bounds (c : RaCfg) (s : RaSt) (ha : ∀ k, 1 ≤ c.maxAttemptCe k)
    (hl : s.level.val ≤ c.maxCeLevel.val) (hc : s.ceCounter ≤ c.maxAttemptCe s.level) :
    (ceRamp c s).2.val ≤ c.maxCeLevel.val ∧ 1 ≤ (ceRamp c s).1 ∧
      (ceRamp c s).1 ≤ c.maxAttemptCe (ceRamp c s).2 := by
  unfold ceRamp
  split
  · refine ⟨?_, Nat.le_refl 1, ha _⟩
    simp only
    split
    · simp only
      omega
    · exact hl
  · simp only
    exact ⟨hl, by omega, by omega⟩

/-- A failed attempt keeps the invariant, given a counter within bounds. -/
theorem nextAttempt_inv (c : RaCfg) (s : RaSt) (draw : Nat) (ha : ∀ k, 1 ≤ c.maxAttemptCe k)
    (hl : s.level.val ≤ c.maxCeLevel.val) (h1 : 1 ≤ s.ceCounter)
    (hc : s.ceCounter ≤ c.maxAttemptCe s.level)
    (hn : (c.onSCell || c.nbIot) = true → s.counter ≤ c.preambleTransMax) :
    RaInv c (nextAttempt c s draw) := by
  have hr := ceRamp_bounds c s ha hl hc
  unfold nextAttempt
  by_cases hce : c.ceUe = true
  · simp only [hce, ite_true]
    exact ⟨hr.1, hr.2, fun h _ => hn h⟩
  · simp only [hce, Bool.false_eq_true, ite_false]
    exact ⟨hl, ⟨h1, hc⟩, fun h _ => hn h⟩

theorem complete_inv (c : RaCfg) (s : RaSt) (b : Bool) (hl : s.level.val ≤ c.maxCeLevel.val)
    (h1 : 1 ≤ s.ceCounter) (hc : s.ceCounter ≤ c.maxAttemptCe s.level) :
    RaInv c (complete s b).1 :=
  ⟨hl, ⟨h1, hc⟩, fun _ h => absurd rfl (h b)⟩

theorem attemptFailed_inv (c : RaCfg) (s : RaSt) (suspend : Bool) (draw : Nat)
    (ha : ∀ k, 1 ≤ c.maxAttemptCe k) (h : RaInv c s) (hd : ∀ b, s.phase ≠ .done b) :
    RaInv c (attemptFailed c s suspend draw).1 := by
  obtain ⟨hl, ⟨h1, hc⟩, hn⟩ := h
  unfold attemptFailed
  cases suspend
  · simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false, decide_eq_true_eq]
    by_cases hm : s.counter + 1 = c.preambleTransMax + 1
    · simp only [hm, ite_true]
      cases hs : c.onSCell
      · cases hb : c.nbIot
        · simp only [Bool.false_eq_true, ite_false]
          exact nextAttempt_inv c _ draw ha hl h1 hc (by simp [hs, hb])
        · simp only [Bool.false_eq_true, ite_false, ite_true]
          exact complete_inv c _ false hl h1 hc
      · simp only [ite_true]
        exact complete_inv c _ false hl h1 hc
    · simp only [hm, ite_false]
      refine nextAttempt_inv c _ draw ha hl h1 hc (fun h => ?_)
      have := hn h hd
      show s.counter + 1 ≤ c.preambleTransMax
      omega
  · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
    exact nextAttempt_inv c _ draw ha hl h1 hc (fun h => hn h hd)

theorem contentionFailed_inv (c : RaCfg) (s : RaSt) (suspend : Bool) (draw : Nat)
    (ha : ∀ k, 1 ≤ c.maxAttemptCe k) (h : RaInv c s) (hd : ∀ b, s.phase ≠ .done b) :
    RaInv c (contentionFailed c s suspend draw).1 :=
  attemptFailed_inv c _ suspend draw ha ⟨h.level, h.ceCounter, h.counter⟩ hd

theorem rarSuccess_inv (c : RaCfg) (s : RaSt) (m : MacRar) (msg3 : Msg3) (h : RaInv c s)
    (hd : ∀ b, s.phase ≠ .done b) : RaInv c (rarSuccess c s m msg3).1 := by
  obtain ⟨hl, ⟨h1, hc⟩, hn⟩ := h
  unfold rarSuccess
  split
  · exact complete_inv c s true hl h1 hc
  · exact ⟨hl, ⟨h1, hc⟩, fun h _ => hn h hd⟩

/-- The invariant is preserved by every event. -/
theorem raStep_inv (c : RaCfg) (s : RaSt) (e : RaEvent) (ha : ∀ k, 1 ≤ c.maxAttemptCe k)
    (h : RaInv c s) : RaInv c (raStep c s e).1 := by
  cases hp : s.phase with
  | done b => rw [raStep_done c s b hp]; exact h
  | ready d =>
    have hd : ∀ b, s.phase ≠ .done b := by simp [hp]
    cases e <;> simp only [raStep, hp] <;> first | exact h | skip
    exact ⟨h.level, h.ceCounter, fun x _ => h.counter x hd⟩
  | awaitOrder =>
    have hd : ∀ b, s.phase ≠ .done b := by simp [hp]
    cases e <;> simp only [raStep, hp] <;> first | exact h | skip
    exact ⟨h.level, h.ceCounter, fun x _ => h.counter x hd⟩
  | awaitRar rapid =>
    have hd : ∀ b, s.phase ≠ .done b := by simp [hp]
    cases e <;> simp only [raStep, hp] <;> first | exact h | skip
    · rename_i p msg3
      split
      · exact rarSuccess_inv c _ _ _ ⟨h.level, h.ceCounter, fun x _ => h.counter x hd⟩ (by simp)
      · exact ⟨h.level, h.ceCounter, fun x _ => h.counter x hd⟩
    · exact attemptFailed_inv c s _ _ ha h hd
  | awaitContention =>
    have hd : ∀ b, s.phase ≠ .done b := by simp [hp]
    have hres : RaInv c (resolveTemp s).1 :=
      complete_inv c _ true h.level h.ceCounter.1 h.ceCounter.2
    cases e <;> simp only [raStep, hp] <;> first | exact h | skip
    · rename_i r
      unfold onReception
      split
      · split
        · exact complete_inv c s true h.level h.ceCounter.1 h.ceCounter.2
        · exact h
      · exact h
      · split
        · split
          · exact hres
          · exact contentionFailed_inv c s _ _ ha h hd
        · exact h
    · split
      · exact hres
      · exact contentionFailed_inv c s _ _ ha h hd

theorem raRun_inv (c : RaCfg) (s : RaSt) (es : List RaEvent) (ha : ∀ k, 1 ≤ c.maxAttemptCe k)
    (h : RaInv c s) : RaInv c (raRun c s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (raStep_inv c s e ha h)

/-- On an SCell or for NB-IoT, a procedure that is still running has sent at
most `preambleTransMax` preambles. -/
theorem raRun_counter_le (c : RaCfg) (l : Fin 4) (r : Option (Fin 65536)) (es : List RaEvent)
    (hl : l.val ≤ c.maxCeLevel.val) (ha : ∀ k, 1 ≤ c.maxAttemptCe k)
    (hm : 1 ≤ c.preambleTransMax) (hs : (c.onSCell || c.nbIot) = true)
    (hrun : ∀ b, (raRun c (raInit l r) es).phase ≠ .done b) :
    (raRun c (raInit l r) es).counter ≤ c.preambleTransMax :=
  (raRun_inv c _ es ha (raInit_inv c l r hl ha hm)).counter hs hrun

/-- A successful contention resolution on the Temporary C-RNTI gives the UE the
Temporary C-RNTI as C-RNTI. -/
theorem resolveTemp_crnti (s : RaSt) :
    (resolveTemp s).1.crnti = s.tempCrnti ∧ (resolveTemp s).1.tempCrnti = none ∧
      (resolveTemp s).1.phase = .done true := by
  simp [resolveTemp, complete]

/-- A PDCCH for the Temporary C-RNTI only resolves contention with the identity
of the CCCH SDU of Msg3. -/
theorem identityMatches_iff (m : Option Msg3) (id : Option Bytes) :
    identityMatches m id = true ↔
      ∃ ce sdu, m = some ⟨ce, some sdu⟩ ∧ id = some (crIdentity sdu) := by
  cases m with
  | none => cases id <;> simp [identityMatches]
  | some m =>
    obtain ⟨ce, o⟩ := m
    cases o with
    | none => cases id <;> simp [identityMatches]
    | some sdu =>
      cases id with
      | none => simp [identityMatches]
      | some i =>
        simp only [identityMatches, crMatches, beq_iff_eq]
        constructor
        · rintro rfl
          exact ⟨ce, sdu, rfl, rfl⟩
        · rintro ⟨_, _, h1, h2⟩
          cases h1
          cases h2
          rfl

/-! ## CB-Msg3-EDT (5.1.6) -/

/-- Enhanced coverage level of CB-Msg3-EDT: level 2 exists only in NB-IoT. -/
@[req "REQ-36321-5.1.6-020" "REQ-36321-5.1.6-021" "REQ-36321-5.1.6-022"]
def cbMsg3Level (nbIot : Bool) (thr1 thr2 : Option Int) (rsrp : Int) : Fin 3 :=
  if nbIot && belowThr rsrp thr2 then 2 else if belowThr rsrp thr1 then 1 else 0

theorem cbMsg3Level_le_one_of_not_nbIot (t1 t2 : Option Int) (r : Int) :
    (cbMsg3Level false t1 t2 r).val ≤ 1 := by
  unfold cbMsg3Level
  cases belowThr r t1 <;> simp

/-- CB-RNTI of a BL UE or UE in CE mode A; `sfn` is the first SFN of the
transmission window and `wp` its periodicity in units of 10 ms. -/
def cbRnti (sfn wp : Nat) (level : Fin 2) : Nat := sfn / wp % 32 + 32 * level.val + 2401

/-- CB-RNTI of an NB-IoT UE, on UL carrier `carrier` (0 for the anchor). -/
def cbRntiNb (sfn wp : Nat) (level : Fin 3) (carrier : Fin 16) : Nat :=
  sfn / wp % 32 + 32 * level.val + 96 * carrier.val + 4097

theorem cbRnti_range (s w : Nat) (l : Fin 2) : 2401 ≤ cbRnti s w l ∧ cbRnti s w l ≤ 2464 := by
  unfold cbRnti
  have := l.isLt
  omega

theorem cbRntiNb_inj {s w s' w' : Nat} {l l' : Fin 3} {k k' : Fin 16}
    (h : cbRntiNb s w l k = cbRntiNb s' w' l' k') :
    s / w % 32 = s' / w' % 32 ∧ l = l' ∧ k = k' := by
  unfold cbRntiNb at h
  have := l.isLt
  have := l'.isLt
  exact ⟨by omega, Fin.ext (by omega), Fin.ext (by omega)⟩

/-- CB-Msg3 target power, in cdB. -/
@[req "REQ-36321-5.1.6-031"]
def cbMsg3TargetPower (initial step : Int) (counter : Nat) : Int :=
  initial + ((counter : Int) - 1) * step

structure CbSt where
  /-- `CB_MSG3_TRANSMISSION_COUNTER_CE`. -/
  counter : Nat := 1
  backoffMs : Nat := 0
  /-- `none` while running, then whether contention was resolved. -/
  outcome : Option Bool := none
  crnti : Option (Fin 65536) := none
  msg3 : Option Bytes := none
  nta : Nat := 0
  deriving Repr, DecidableEq

/-- Start of the CB-Msg3-EDT procedure: empty Msg3 buffer, counter 1, backoff
0 ms and `NTA` 0. -/
@[req "REQ-36321-5.1.6-018" "REQ-36321-5.1.6-019" "REQ-36321-5.1.6-023" "REQ-36321-5.1.6-024"]
def cbInit : CbSt := {}

structure CbMsg4 where
  /-- CB Backoff Indicator subheader and whether it marks the last CB-Msg4. -/
  backoff : Option (Fin 16 × Bool)
  cmrs : List MacCmr
  /-- An SDU for this UE is present. -/
  hasSdu : Bool

inductive CbEvent where
  | msg4 (m : CbMsg4) (ccchSdu : Bytes) (windowPeriodicityMs : Nat)
  | windowExpired (draw : Nat)

inductive CbOut where
  | discardCbRnti
  | stopTimer
  | flushHarq
  | processTa (ta : Fin 64)
  | startTat
  | setCrnti (r : Fin 65536)
  | successWithoutRrc
  | retransmit (delayMs : Nat)
  | failed
  | windowClosed
  deriving Repr, DecidableEq

/-- The CMR resolving contention: its identity matches the CCCH SDU. -/
def CbMsg4.match? (m : CbMsg4) (sdu : Bytes) : Option MacCmr :=
  m.cmrs.find? (fun r => crMatches r.crId sdu)

@[req "REQ-36321-5.1.6-040" "REQ-36321-5.1.6-044" "REQ-36321-5.1.6-046" "REQ-36321-5.1.6-049"]
def cbResolved (s : CbSt) (r : MacCmr) (hasSdu : Bool) : CbSt × List CbOut :=
  ({ s with outcome := some true, crnti := r.crnti.or s.crnti },
    [.discardCbRnti, .stopTimer, .flushHarq] ++
      (r.ta.map (fun t => [.processTa t, .startTat])).getD [] ++
      (r.crnti.map (fun c => [.setCrnti c])).getD [] ++
      (if r.crnti.isNone && !hasSdu then [.successWithoutRrc] else []))

/-- One step of the CB-Msg3-EDT procedure with `maxAttempt` attempts. -/
@[req "REQ-36321-5.1.6-038" "REQ-36321-5.1.6-039" "REQ-36321-5.1.6-050" "REQ-36321-5.1.6-054"]
def cbStep (maxAttempt : Nat) (s : CbSt) (e : CbEvent) : CbSt × List CbOut :=
  if s.outcome.isSome then (s, []) else
  match e with
  | .msg4 m sdu wp =>
    let s' := { s with backoffMs := (m.backoff.map (fun b => cbBackoffMs b.1 wp)).getD 0 }
    match m.match? sdu with
    | some r => cbResolved s' r m.hasSdu
    | none =>
      if (m.backoff.map Prod.snd).getD false then (s', [.stopTimer, .windowClosed]) else (s', [])
  | .windowExpired draw =>
    if s.counter + 1 = maxAttempt + 1 then
      ({ s with counter := s.counter + 1, outcome := some false },
        [.discardCbRnti, .flushHarq, .failed])
    else
      ({ s with counter := s.counter + 1 },
        [.discardCbRnti, .flushHarq, .retransmit (draw % (s.backoffMs + 1))])

def cbRun (maxAttempt : Nat) (s : CbSt) : List CbEvent → CbSt
  | [] => s
  | e :: es => cbRun maxAttempt (cbStep maxAttempt s e).1 es

/-- A CB-Msg3 procedure still running has made at most
`cb-Msg3-MaxAttemptNum` attempts, and a failed one exactly one more. -/
theorem cbRun_counter (m : Nat) (s : CbSt) (es : List CbEvent)
    (h : s.outcome = none → s.counter ≤ m) (hf : s.outcome = some false → s.counter = m + 1) :
    ((cbRun m s es).outcome = none → (cbRun m s es).counter ≤ m) ∧
      ((cbRun m s es).outcome = some false → (cbRun m s es).counter = m + 1) := by
  induction es generalizing s with
  | nil => exact ⟨h, hf⟩
  | cons e es ih =>
    apply ih
    all_goals
      unfold cbStep
      cases ho : s.outcome with
      | some b => simp_all
      | none =>
        cases e with
        | msg4 msg sdu wp =>
          simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
          split
          · simp [cbResolved]
          · split <;> simp_all
        | windowExpired draw =>
          have hc := h ho
          simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
          split <;> simp_all <;> omega

/-! ## Contention resolution, clause by clause -/

/-- A decoded PDU whose identity does not match discards the Temporary C-RNTI
and fails the Contention Resolution. -/
@[req "REQ-36321-5.1.5-019" "REQ-36321-5.1.5-020"]
theorem onReception_mismatch (c : RaCfg) (s : RaSt) (id : Option Bytes) (d : Nat)
    (hc : (s.msg3.map (·.ccchSdu.isSome)).getD false = true)
    (h : identityMatches s.msg3 id = false) :
    onReception c s (.tempCrnti (some id)) d = contentionFailed c s false d := by
  simp [onReception, hc, h]

/-- Subframe in which `mac-ContentionResolutionTimer` is (re)started for a BL or
enhanced coverage UE: the end of the last repetition, or with
`edt-SmallTBS-Enabled` the end of the transmission of the largest TBS, plus the
UE-eNB RTT on a non-terrestrial network. -/
@[req "REQ-36321-5.1.5-002" "REQ-36321-5.1.5-003" "REQ-36321-5.1.5-004" "REQ-36321-5.1.5-005"]
def crTimerStart (ntn smallTbs : Bool) (lastRepetitionEnd largestTbsEnd rtt : Nat) : Nat :=
  (if smallTbs then largestTbsEnd else lastRepetitionEnd) + if ntn then rtt else 0

theorem crTimerStart_le (n sm : Bool) (r t rtt : Nat) (h : r ≤ t) :
    r ≤ crTimerStart n sm r t rtt := by
  unfold crTimerStart
  cases sm <;> cases n <;> simp <;> omega

/-- A PDCCH addressed to the C-RNTI that resolves contention ends the procedure
successfully and discards the Temporary C-RNTI. -/
@[req "REQ-36321-5.1.5-008" "REQ-36321-5.1.5-010" "REQ-36321-5.1.5-011" "REQ-36321-5.1.5-013"]
theorem onReception_crnti (c : RaCfg) (s : RaSt) (g : Bool) (d : Nat)
    (h : crntiResolves c s.msg3 g = true) :
    (onReception c s (.crnti g) d).1.phase = .done true ∧
      (onReception c s (.crnti g) d).1.tempCrnti = none := by
  simp [onReception, h, complete]

/-- A decoded PDU with the matching identity promotes the Temporary C-RNTI. -/
@[req "REQ-36321-5.1.5-014" "REQ-36321-5.1.5-015"]
theorem onReception_temp (c : RaCfg) (s : RaSt) (id : Option Bytes) (d : Nat)
    (hc : (s.msg3.map (·.ccchSdu.isSome)).getD false = true)
    (h : identityMatches s.msg3 id = true) :
    (onReception c s (.tempCrnti (some id)) d).1.crnti = s.tempCrnti ∧
      (onReception c s (.tempCrnti (some id)) d).1.phase = .done true := by
  simp [onReception, hc, h, resolveTemp, complete]

/-- A PDU received before expiry and matching resolves contention for a BL or
enhanced coverage UE. -/
@[req "REQ-36321-5.1.5-021" "REQ-36321-5.1.5-022" "REQ-36321-5.1.5-023" "REQ-36321-5.1.5-024"]
theorem raStep_late_resolution (c : RaCfg) (s : RaSt) (late : Option Bytes) (b : Bool) (d : Nat)
    (hp : s.phase = .awaitContention) (hc : c.ceUe = true)
    (h : identityMatches s.msg3 late = true) :
    (raStep c s (.contentionExpired late b d)).1.crnti = s.tempCrnti ∧
      (raStep c s (.contentionExpired late b d)).1.tempCrnti = none ∧
      (raStep c s (.contentionExpired late b d)).1.phase = .done true := by
  simp [raStep, hp, hc, h, resolveTemp, complete]

/-- Otherwise the expiry is a failed Contention Resolution. -/
@[req "REQ-36321-5.1.5-027" "REQ-36321-5.1.5-028" "REQ-36321-5.1.5-029" "REQ-36321-5.1.5-030"]
theorem raStep_expiry_fails (c : RaCfg) (s : RaSt) (late : Option Bytes) (b : Bool) (d : Nat)
    (hp : s.phase = .awaitContention) (h : (c.ceUe && identityMatches s.msg3 late) = false) :
    raStep c s (.contentionExpired late b d) = contentionFailed c s b d := by
  simp [raStep, hp, h]

/-- At the maximum number of attempts the Random Access problem is reported, and
for NB-IoT the procedure ends unsuccessfully. -/
@[req "REQ-36321-5.1.5-034" "REQ-36321-5.1.5-035" "REQ-36321-5.1.5-036"]
theorem attemptFailed_problem (c : RaCfg) (s : RaSt) (d : Nat)
    (h : s.counter = c.preambleTransMax) (hs : c.onSCell = false) :
    RaOut.raProblem ∈ (attemptFailed c s false d).2 ∧
      (c.nbIot = true → (attemptFailed c s false d).1.phase = .done false) := by
  cases hb : c.nbIot <;> simp [attemptFailed, h, hs, hb, complete]

/-- A MAC-selected preamble is retried after a backoff drawn between 0 and the
backoff parameter. -/
@[req "REQ-36321-5.1.5-037" "REQ-36321-5.1.5-039"]
theorem nextAttempt_backoff (c : RaCfg) (s : RaSt) (d : Nat) (h : c.selectedByMac = true) :
    ∃ w, w ≤ s.backoffMs ∧ (nextAttempt c s d).phase = .ready w := by
  refine ⟨d % (s.backoffMs + 1), ?_, ?_⟩
  · have := Nat.mod_lt d (show 0 < s.backoffMs + 1 by omega)
    omega
  · unfold nextAttempt
    cases c.ceUe <;> simp [h]

/-! ## CB-Msg3-EDT resources and outcomes (5.1.6) -/

/-- NB-IoT carrier for CB-Msg3: the anchor with probability `anchorPermille`,
otherwise one of the non-anchor carriers, uniformly (`none` is the anchor). -/
@[req "REQ-36321-5.1.6-007" "REQ-36321-5.1.6-008" "REQ-36321-5.1.6-009"]
def cbCarrier (anchorPermille u1 u2 : Nat) (nonAnchor : List Nat) : Option Nat :=
  if u1 % 1000 < anchorPermille then none else nonAnchor[u2 % nonAnchor.length]?

theorem cbCarrier_mem (p u v : Nat) (l : List Nat) (c : Nat) (h : cbCarrier p u v l = some c) :
    c ∈ l := by
  unfold cbCarrier at h
  split at h
  · cases h
  · exact List.mem_of_getElem? h

/-- The response window starts at the end of the CB-Msg3 window plus the UE-eNB
RTT. -/
@[req "REQ-36321-5.1.6-034" "REQ-36321-5.1.6-036" "REQ-36321-5.1.6-037"]
def cbResponseStart (windowEnd rtt : Nat) : Nat := windowEnd + rtt

/-- A matching CMR ends the response window, discards the CB-RNTI and flushes
the HARQ buffer. -/
@[req "REQ-36321-5.1.6-041" "REQ-36321-5.1.6-042" "REQ-36321-5.1.6-043" "REQ-36321-5.1.6-048"]
theorem cbResolved_actions (s : CbSt) (r : MacCmr) (b : Bool) :
    (cbResolved s r b).1.outcome = some true ∧ CbOut.discardCbRnti ∈ (cbResolved s r b).2 ∧
      CbOut.stopTimer ∈ (cbResolved s r b).2 ∧ CbOut.flushHarq ∈ (cbResolved s r b).2 := by
  simp [cbResolved]

@[req "REQ-36321-5.1.6-044" "REQ-36321-5.1.6-045"]
theorem cbResolved_timing (s : CbSt) (r : MacCmr) (b : Bool) (t : Fin 64) (h : r.ta = some t) :
    CbOut.processTa t ∈ (cbResolved s r b).2 ∧ CbOut.startTat ∈ (cbResolved s r b).2 := by
  simp [cbResolved, h]

/-- An expired response window counts an attempt, and after the last one the
failure is reported to upper layers. -/
@[req "REQ-36321-5.1.6-052" "REQ-36321-5.1.6-053" "REQ-36321-5.1.6-055" "REQ-36321-5.1.6-056"]
theorem cbStep_last_expiry (m d : Nat) (s : CbSt) (h : s.outcome = none) (hc : s.counter = m) :
    (cbStep m s (.windowExpired d)).1.outcome = some false ∧
      (cbStep m s (.windowExpired d)).2 = [.discardCbRnti, .flushHarq, .failed] := by
  simp [cbStep, h, hc]

/-- Otherwise the CB-Msg3 is sent again after a backoff between 0 and the
backoff parameter. -/
@[req "REQ-36321-5.1.6-057" "REQ-36321-5.1.6-058" "REQ-36321-5.1.6-059"]
theorem cbStep_retransmit (m d : Nat) (s : CbSt) (h : s.outcome = none) (hc : s.counter ≠ m) :
    ∃ w, w ≤ s.backoffMs ∧ CbOut.retransmit w ∈ (cbStep m s (.windowExpired d)).2 := by
  refine ⟨d % (s.backoffMs + 1), ?_, ?_⟩
  · have := Nat.mod_lt d (show 0 < s.backoffMs + 1 by omega)
    omega
  · simp [cbStep, h, hc]

/-! ## Random Access Response outcomes -/

/-- A matching response of a contention free preamble completes the procedure
and indicates the power ramping. -/
@[req "REQ-36321-5.1.4-005" "REQ-36321-5.1.4-007" "REQ-36321-5.1.4-009"]
theorem rarSuccess_contentionFree (c : RaCfg) (s : RaSt) (m : MacRar) (msg3 : Msg3)
    (h : c.contentionFree = true) :
    (rarSuccess c s m msg3).1.phase = .done true ∧
      RaOut.powerRamping (s.counter - 1) ∈ (rarSuccess c s m msg3).2 := by
  simp [rarSuccess, h, complete]

/-- A response window without a matching response is a failed attempt. -/
@[req "REQ-36321-5.1.4-015"]
theorem raStep_windowExpired (c : RaCfg) (s : RaSt) (rapid : Fin 64) (b : Bool) (d : Nat)
    (h : s.phase = .awaitRar rapid) :
    raStep c s (.rarWindowExpired b d) = attemptFailed c s b d := by
  simp [raStep, h]

/-- On an SCell, the maximum number of attempts ends the procedure
unsuccessfully. -/
@[req "REQ-36321-5.1.4-020"]
theorem attemptFailed_sCell (c : RaCfg) (s : RaSt) (d : Nat) (h : s.counter = c.preambleTransMax)
    (hs : c.onSCell = true) : (attemptFailed c s false d).1.phase = .done false := by
  simp [attemptFailed, h, hs, complete]

/-! ## Procedure steps stated as lead-ins -/

/-- The procedure initialises the state and then handles the events in order. -/
@[req "REQ-36321-5.1.1-004" "REQ-36321-5.1.1-014" "REQ-36321-5.1.2-001" "REQ-36321-5.1.2-032"]
def raProcedure (c : RaCfg) (level : Fin 4) (crnti : Option (Fin 65536)) (es : List RaEvent) :
    RaSt :=
  raRun c (raInit level crnti) es

/-- After Msg3 the UE waits for contention resolution, restarting the timer at
each HARQ retransmission and monitoring the PDCCH meanwhile. -/
@[req "REQ-36321-5.1.5-001" "REQ-36321-5.1.5-006" "REQ-36321-5.1.5-007"]
def crMonitor (s : RaSt) (retransmission running : Bool) : Bool × Bool :=
  (s.phase == .awaitContention && retransmission, s.phase == .awaitContention && running)

/-- NB-IoT: a grant or assignment that ends the procedure is only valid on the
carrier used before it. -/
@[req "REQ-36321-5.1.4-010" "REQ-36321-5.1.5-012"]
def grantCarrier (nbIot : Bool) (before other : Nat) : Nat := if nbIot then before else other

/-- On a non-terrestrial network, the expiry without a grant for a Msg3
retransmission on the Temporary C-RNTI is a failed Contention Resolution. -/
@[req "REQ-36321-5.1.5-025" "REQ-36321-5.1.5-026"]
def ntnExpiry (c : RaCfg) (s : RaSt) (msg3GrantSeen suspend : Bool) (draw : Nat) :
    RaSt × List RaOut :=
  if msg3GrantSeen then (s, []) else contentionFailed c s suspend draw

theorem ntnExpiry_discards (c : RaCfg) (s : RaSt) (b : Bool) (d : Nat) :
    ntnExpiry c s false b d = contentionFailed c s b d := rfl

/-- The MAC entity may stop monitoring for responses once one matches. -/
@[req "REQ-36321-5.1.4-002"]
def mayStopRarMonitoring (p : RarPdu) (rapid : Fin 64) : Bool := (matching p rapid).isSome

/-- A response for the RA-RNTI is received whatever the gaps and the sidelink
priority. -/
@[req "REQ-36321-5.1.4-003"]
def rarReceived (assignment decodes _measurementGap _sidelinkGap : Bool) : Bool :=
  assignment && decodes

theorem rarReceived_gap (a d g s : Bool) : rarReceived a d g s = rarReceived a d false false := rfl

/-- An EDT preamble answered by a grant that is not for EDT cancels EDT, and the
Msg3 buffer is rebuilt for the new size. -/
@[req "REQ-36321-5.1.4-012" "REQ-36321-5.1.4-013"]
def edtFallback (edtPreamble edtGrant : Bool) (m : Msg3) (rebuilt : Msg3) : Bool × Msg3 :=
  if edtPreamble && !edtGrant then (true, rebuilt) else (false, m)

/-- Completion for DAPS handover is indicated to upper layers, and an RN resumes
its suspended subframe configuration. -/
@[req "REQ-36321-5.1.6-004" "REQ-36321-5.1.6-005" "REQ-36321-5.1.6-006"]
def completionIndications (daps success rnSuspended : Bool) : Bool × Bool :=
  (daps && success, success && rnSuspended)

/-! ## CB-Msg3-EDT configuration and resources (5.1.6) -/

/-- Per level criteria of CB-Msg3-EDT. -/
structure CbLevelCfg where
  rsrpThreshold : Option Int
  replicas : Nat
  windowPeriodicity : Nat
  deriving Repr, DecidableEq

structure CbResponseCfg where
  responseWindow : Nat
  maxAttempts : Nat
  powerRampingStep : Int
  initialTargetPower : Int
  deriving Repr, DecidableEq

@[req "REQ-36321-5.1.6-010" "REQ-36321-5.1.6-011" "REQ-36321-5.1.6-012"]
def cbLevelCfg (cfg : Fin 3 → CbLevelCfg) (level : Fin 3) : CbLevelCfg := cfg level

@[req "REQ-36321-5.1.6-013" "REQ-36321-5.1.6-014" "REQ-36321-5.1.6-015" "REQ-36321-5.1.6-016"]
def cbTargetPowerOf (c : CbResponseCfg) (counter : Nat) : Int :=
  cbMsg3TargetPower c.initialTargetPower c.powerRampingStep counter

/-- The procedure starts in the initial state and handles its events. -/
@[req "REQ-36321-5.1.6-017" "REQ-36321-5.1.6-025" "REQ-36321-5.1.6-030" "REQ-36321-5.1.6-035"]
def cbProcedure (maxAttempt : Nat) (es : List CbEvent) : CbSt := cbRun maxAttempt cbInit es

/-- The grants of a window: `replicas` subframes of the next window, each with a
frequency resource, both drawn by the oracles `t` and `f`. -/
@[req "REQ-36321-5.1.6-026" "REQ-36321-5.1.6-027" "REQ-36321-5.1.6-028" "REQ-36321-5.1.6-029"]
def cbGrants (replicas windowStart : Nat) (subframes freqs : List Nat) (t f : Nat → Nat) :
    List (Nat × Option Nat) :=
  (List.range replicas).filterMap (fun i =>
    (subframes[t i % subframes.length]?).map (fun s => (windowStart + s, freqs[f i % freqs.length]?)))

theorem cbGrants_length (r w : Nat) (sf fr : List Nat) (t f : Nat → Nat) :
    (cbGrants r w sf fr t f).length ≤ r := by
  unfold cbGrants
  exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)

/-- The first transmission of a window stores the PDU in the Msg3 buffer; on an
NTN TDD cell an invalid subframe postpones it. -/
@[req "REQ-36321-5.1.6-032" "REQ-36321-5.1.6-033"]
def cbFirstTransmission (s : CbSt) (pdu : Bytes) (subframe nextValid : Nat) (valid : Bool) :
    CbSt × Nat :=
  ({ s with msg3 := some (s.msg3.getD pdu) }, if valid then subframe else nextValid)

/-- A last CB-Msg4 without a matching CMR closes the response window. -/
@[req "REQ-36321-5.1.6-051"]
theorem cbStep_lastMsg4 (m : Nat) (s : CbSt) (msg : CbMsg4) (sdu : Bytes) (wp : Nat)
    (h : s.outcome = none) (hm : msg.match? sdu = none) (i : Fin 16)
    (hb : msg.backoff = some (i, true)) :
    CbOut.windowClosed ∈ (cbStep m s (.msg4 msg sdu wp)).2 := by
  simp [cbStep, h, hm, hb]

end FiveGLean.TS36321
