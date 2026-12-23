/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36321.Ce

/-!
# TS 36.321 clauses 5.4.4 to 5.4.6 and 5.4.8 to 5.4.10: SR, BSR, PHR and reports

In plain words: a phone with data and no grant sends a **Scheduling Request**
(a few bits that mean "give me resources"), at most `dsr-TransMax` times before
it gives up and does a random access. Once it has a grant it tells the network
how much data waits (**Buffer Status Report**) and how much transmit power it
has left (**Power Headroom Report**).

`srStep` is the per-TTI scheduling request procedure, `srRun_counter_le` its
bound; `bsrFormat` chooses the report format and `bsrFormat_fits` shows a
padding report always fits.
-/

namespace FiveGLean.TS36321

open FiveGLean.Spec

/-! ## Scheduling Request (5.4.4) -/

structure SrCfg where
  nbIot : Bool
  /-- `dsr-TransMax` and `dssr-TransMax`. -/
  dsrTransMax : Nat
  dssrTransMax : Nat
  /-- `rach-Skip` (MCG) or `rach-SkipSCG` (SCG) is configured. -/
  rachSkip : Bool

structure SrSt where
  pending : Bool := false
  srCounter : Nat := 0
  ssrCounter : Nat := 0
  srProhibit : Bool := false
  ssrProhibit : Bool := false
  deriving Repr, DecidableEq

/-- What a TTI offers to a pending SR. -/
structure SrTti where
  ulSchAvailable : Bool
  /-- A valid PUCCH (SPUCCH) resource for SR is configured in some TTI. -/
  anyPucch : Bool
  anySpucch : Bool
  validPucchNow : Bool
  validSpucchNow : Bool
  /-- Measurement gap, sidelink discovery gap or prioritized V2X
  transmission. -/
  blocked : Bool
  /-- NB-IoT: SR together with HARQ acknowledgement possible now. -/
  nbWithAck : Bool
  /-- NB-IoT: a PRACH resource for SR is configured in this TTI. -/
  nbPrachNow : Bool
  /-- NB-IoT: a PRACH resource for SR is configured in some TTI. -/
  nbAnyPrach : Bool

inductive SrAct where
  | signalPucch
  | signalSpucch
  | signalWithAck
  | signalPrach
  | releasePucch
  | releaseSpucch
  | releaseSrs
  | clearGrants
  | initiateRa
  | cancelRa
  deriving DecidableEq, Repr

/-- A triggered SR becomes pending; if none was pending both counters are reset. -/
@[req "REQ-36321-5.4.4-001" "REQ-36321-5.4.4-006"]
def srTrigger (s : SrSt) : SrSt :=
  if s.pending then s else { s with pending := true, srCounter := 0, ssrCounter := 0 }

/-- All pending SRs are cancelled and the prohibit timers stopped when a BSR
covering the last trigger is assembled, or when the grants accommodate all
pending data. -/
@[req "REQ-36321-5.4.4-002"]
def srCancel (s : SrSt) : SrSt := { s with pending := false, srProhibit := false, ssrProhibit := false }

/-- PUCCH or SPUCCH resources are valid with `logicalChannelSr-Restriction` if
it allows one of the channels. -/
@[req "REQ-36321-5.4.4-004" "REQ-36321-5.4.4-005"]
def srResourceValid (restriction : Option (List Nat)) (triggering : List Nat) : Bool :=
  match restriction with
  | none => true
  | some allowed => triggering.any (fun c => allowed.contains c)

theorem srResourceValid_unrestricted (t : List Nat) : srResourceValid none t = true := rfl

/-- The SPUCCH part of a TTI: signal on SPUCCH while `SSR_COUNTER <
dssr-TransMax`, otherwise release SPUCCH. -/
@[req "REQ-36321-5.4.4-009" "REQ-36321-5.4.4-010" "REQ-36321-5.4.4-011" "REQ-36321-5.4.4-012"]
def srSpucch (c : SrCfg) (s : SrSt) (t : SrTti) : SrSt × List SrAct :=
  if t.validSpucchNow && !s.ssrProhibit then
    if s.ssrCounter < c.dssrTransMax then
      ({ s with ssrCounter := s.ssrCounter + 1, ssrProhibit := true }, [.signalSpucch])
    else
      if !t.anyPucch then
        (srCancel s, [.releaseSpucch, .releasePucch, .releaseSrs, .clearGrants, .initiateRa])
      else (s, [.releaseSpucch])
  else (s, [])

/-- The PUCCH part of a TTI. -/
@[req "REQ-36321-5.4.4-017" "REQ-36321-5.4.4-018" "REQ-36321-5.4.4-019" "REQ-36321-5.4.4-023"]
def srPucch (c : SrCfg) (s : SrSt) (t : SrTti) : SrSt × List SrAct :=
  if t.validPucchNow && !s.srProhibit then
    if s.srCounter < c.dsrTransMax then
      ({ s with srCounter := s.srCounter + 1, srProhibit := true }, [.signalPucch])
    else
      (srCancel s, [.releasePucch, .releaseSpucch, .releaseSrs, .clearGrants, .initiateRa])
  else (s, [])

/-- NB-IoT: SR with the HARQ acknowledgement, on PRACH, or by random access. -/
@[req "REQ-36321-5.4.4-024" "REQ-36321-5.4.4-025" "REQ-36321-5.4.4-026" "REQ-36321-5.4.4-027"]
def srNb (s : SrSt) (t : SrTti) : SrSt × List SrAct :=
  if !t.nbWithAck && !t.nbAnyPrach then (srCancel s, [.initiateRa])
  else if t.nbWithAck then (s, [.signalWithAck, .cancelRa])
  else if t.nbPrachNow && !s.srProhibit then ({ s with srProhibit := true }, [.signalPrach])
  else (s, [])

/-- One TTI while an SR is pending. -/
@[req "REQ-36321-5.4.4-007" "REQ-36321-5.4.4-008" "REQ-36321-5.4.4-013" "REQ-36321-5.4.4-016"]
def srStep (c : SrCfg) (s : SrSt) (t : SrTti) : SrSt × List SrAct :=
  if !s.pending || t.ulSchAvailable then (s, [])
  else if c.nbIot then srNb s t
  else if !t.anyPucch && !t.anySpucch && !c.rachSkip then (srCancel s, [.initiateRa])
  else if t.blocked then (s, [])
  else
    let a := srSpucch c s t
    if a.1.pending then
      let b := srPucch c a.1 t
      (b.1, a.2 ++ b.2)
    else a

def srRun (c : SrCfg) (s : SrSt) : List SrTti → SrSt
  | [] => s
  | t :: ts => srRun c (srStep c s t).1 ts

/-- Without any valid resource a UE not using RACH skip starts random access. -/
theorem srStep_noResource (c : SrCfg) (s : SrSt) (t : SrTti) (hp : s.pending = true)
    (hu : t.ulSchAvailable = false) (hn : c.nbIot = false) (h1 : t.anyPucch = false)
    (h2 : t.anySpucch = false) (h3 : c.rachSkip = false) :
    (srStep c s t).2 = [.initiateRa] ∧ (srStep c s t).1.pending = false := by
  simp [srStep, hp, hu, hn, h1, h2, h3, srCancel]

/-- The counters never exceed the maximum numbers of SR transmissions. -/
structure SrInv (c : SrCfg) (s : SrSt) : Prop where
  sr : s.srCounter ≤ c.dsrTransMax
  ssr : s.ssrCounter ≤ c.dssrTransMax

theorem srInv_trigger (c : SrCfg) (s : SrSt) (h : SrInv c s) : SrInv c (srTrigger s) := by
  unfold srTrigger
  split
  · exact h
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩

theorem srSpucch_inv (c : SrCfg) (s : SrSt) (t : SrTti) (h : SrInv c s) :
    SrInv c (srSpucch c s t).1 := by
  obtain ⟨h1, h2⟩ := h
  unfold srSpucch
  repeat' split
  all_goals first
    | exact ⟨h1, h2⟩
    | exact ⟨h1, by simp only; omega⟩

theorem srPucch_inv (c : SrCfg) (s : SrSt) (t : SrTti) (h : SrInv c s) :
    SrInv c (srPucch c s t).1 := by
  obtain ⟨h1, h2⟩ := h
  unfold srPucch
  repeat' split
  all_goals first
    | exact ⟨h1, h2⟩
    | exact ⟨by simp only; omega, h2⟩

theorem srStep_inv (c : SrCfg) (s : SrSt) (t : SrTti) (h : SrInv c s) :
    SrInv c (srStep c s t).1 := by
  unfold srStep
  split
  · exact h
  split
  · unfold srNb
    repeat' split
    all_goals exact ⟨h.sr, h.ssr⟩
  split
  · exact ⟨h.sr, h.ssr⟩
  split
  · exact h
  have ha := srSpucch_inv c s t h
  simp only
  split
  · exact srPucch_inv c _ t ha
  · exact ha

/-- However many TTIs pass, an SR is signalled on PUCCH at most `dsr-TransMax`
times (and on SPUCCH `dssr-TransMax` times) before random access takes over. -/
theorem srRun_counter_le (c : SrCfg) (ts : List SrTti) (s : SrSt) (h : SrInv c s) :
    (srRun c s ts).srCounter ≤ c.dsrTransMax ∧ (srRun c s ts).ssrCounter ≤ c.dssrTransMax := by
  induction ts generalizing s with
  | nil => exact ⟨h.sr, h.ssr⟩
  | cons t ts ih => exact ih _ (srStep_inv c s t h)

/-! ## Buffer Status Reporting (5.4.5) -/

inductive BsrTrigger where
  | regular
  | periodic
  | padding
  deriving DecidableEq, Repr

/-- New data on a logical channel of an LCG triggers a Regular BSR if no LCG
had data, or if its priority is higher (a smaller value) than that of every
channel with data. -/
@[req "REQ-36321-5.4.5-003"]
def regularBsrOnData (newPriority : Nat) (withData : List Nat) : Bool :=
  withData.all (fun p => decide (newPriority < p))

theorem regularBsrOnData_empty (p : Nat) : regularBsrOnData p [] = true := rfl

theorem regularBsrOnData_higher (p q : Nat) (l : List Nat) (h : q ∈ l) (hpq : q ≤ p) :
    regularBsrOnData p l = false := by
  unfold regularBsrOnData
  rw [Bool.eq_false_iff]
  intro hall
  have := List.all_eq_true.1 hall q h
  simp only [decide_eq_true_eq] at this
  omega

/-- Triggers of a Padding, Regular (timer) and Periodic BSR. -/
@[req "REQ-36321-5.4.5-004" "REQ-36321-5.4.5-005" "REQ-36321-5.4.5-006"]
def bsrTriggers (paddingBits bsrBits : Nat) (retxExpired hasData periodicExpired : Bool) :
    List BsrTrigger :=
  (if bsrBits ≤ paddingBits then [.padding] else []) ++
    (if retxExpired && hasData then [.regular] else []) ++
    (if periodicExpired then [.periodic] else [])

inductive BsrFormat where
  | short
  | truncated
  | long
  deriving DecidableEq, Repr

/-- Size in octets of a BSR control element with its subheader. -/
def BsrFormat.octets : BsrFormat → Nat
  | .short => 2
  | .truncated => 2
  | .long => 4

/-- Format of a BSR: `lcgs` is the number of LCGs with data in the TTI, `pad`
the padding in octets for a padding BSR. `none` if a padding BSR does not
fit. -/
def bsrFormat (t : BsrTrigger) (lcgs pad : Nat) : Option BsrFormat :=
  match t with
  | .padding =>
    if pad < BsrFormat.short.octets then none
    else if pad < BsrFormat.long.octets then some (if 1 < lcgs then .truncated else .short)
    else some .long
  | _ => some (if 1 < lcgs then .long else .short)

/-- A padding BSR fits into the padding. -/
theorem bsrFormat_fits (lcgs pad : Nat) (f : BsrFormat) (h : bsrFormat .padding lcgs pad = some f) :
    f.octets ≤ pad := by
  simp only [bsrFormat] at h
  by_cases h1 : pad < BsrFormat.short.octets
  · simp [h1] at h
  by_cases h2 : pad < BsrFormat.long.octets
  · rw [ite_eq_right h1, ite_eq_left h2] at h
    cases h
    simp only [BsrFormat.octets] at h1
    split <;> simp only [BsrFormat.octets] <;> omega
  · rw [ite_eq_right h1, ite_eq_right h2] at h
    cases h
    simp only [BsrFormat.octets] at h2 ⊢
    omega

/-- A Regular or Periodic BSR is never truncated. -/
theorem bsrFormat_not_truncated (lcgs pad : Nat) (t : BsrTrigger) (ht : t ≠ .padding) :
    bsrFormat t lcgs pad ≠ some .truncated := by
  cases t <;> simp [bsrFormat] at ht ⊢ <;> split <;> simp

/-- A Regular BSR without UL resources triggers an SR, unless the prohibit timer
runs or the data is masked by `logicalChannelSR-Mask` with a configured grant. -/
@[req "REQ-36321-5.4.5-009"]
def bsrTriggersSr (regular ulResources srProhibitRunning configuredGrant masked withAck : Bool) :
    Bool :=
  regular && !ulResources && !srProhibitRunning && (!configuredGrant || !masked || withAck)

structure BsrCancel where
  /-- The grants can take all pending data but not also the BSR. -/
  dataFitsButNotBsr : Bool
  includedInPdu : Bool

/-- All triggered BSRs are cancelled when a BSR goes into a PDU, or the grants
take all data without it. -/
@[req "REQ-36321-5.4.5-014" "REQ-36321-5.4.5-015"]
def bsrCancelled (c : BsrCancel) : Bool := c.dataFitsButNotBsr || c.includedInPdu

/-- A MAC PDU carries at most one BSR, a Regular or Periodic one first. -/
@[req "REQ-36321-5.4.5-010" "REQ-36321-5.4.5-016" "REQ-36321-5.4.5-018"]
def bsrChoice (triggered : List BsrTrigger) : Option BsrTrigger :=
  if triggered.contains .regular then some .regular
  else if triggered.contains .periodic then some .periodic
  else if triggered.contains .padding then some .padding
  else none

theorem bsrChoice_regular_first (l : List BsrTrigger) (h : .regular ∈ l) :
    bsrChoice l = some .regular := by
  simp [bsrChoice, h]

theorem bsrChoice_not_padding (l : List BsrTrigger) (h : .regular ∈ l ∨ .periodic ∈ l) :
    bsrChoice l ≠ some .padding := by
  unfold bsrChoice
  rcases h with h | h
  · simp [h]
  · split
    · simp
    · simp [h]

/-- No BSR for EDT Msg3 nor for CP-PUR on the preconfigured grant; buffer size
zero with `rai-Activation` cancels pending BSRs. -/
@[req "REQ-36321-5.4.5-008" "REQ-36321-5.4.5-011" "REQ-36321-5.4.5-012"]
def bsrAllowed (edtMsg3 cpPurGrant raiZeroWithMoreData : Bool) : Bool :=
  !edtMsg3 && !cpPurGrant && !raiZeroWithMoreData

/-! ### Data Volume and Power Headroom report (NB-IoT) -/

inductive DprReport where
  | phLevel
  | extendedPhLevel
  deriving DecidableEq, Repr

/-- With `enhancedPHR`: a 14 dBm UE outside enhanced coverage level 0 reports the
power headroom level, otherwise the extended one. -/
@[req "REQ-36321-5.4.5-019" "REQ-36321-5.4.5-020" "REQ-36321-5.4.5-021"]
def dprReport (enhancedPhr extendedSupported powerClass14 : Bool) (ceLevel : Nat) : DprReport :=
  if enhancedPhr && extendedSupported then
    if powerClass14 && decide (ceLevel ≠ 0) then .phLevel else .extendedPhLevel
  else .phLevel

theorem dprReport_default (e p : Bool) (l : Nat) : dprReport false e p l = .phLevel := by
  simp [dprReport]

/-! ## Power Headroom Reporting (5.4.6) -/

/-- Events that may trigger a PHR. -/
structure PhrFacts where
  periodicExpired : Bool
  prohibitExpired : Bool
  /-- The path loss changed more than `dl-PathlossChange` on a reference cell. -/
  pathlossChanged : Bool
  /-- The power backoff due to power management changed more than
  `dl-PathlossChange` on a cell with UL resources or PUCCH. -/
  backoffChanged : Bool
  hasNewTxResources : Bool
  configured : Bool
  sCellActivated : Bool
  psCellAdded : Bool

@[req "REQ-36321-5.4.6-001" "REQ-36321-5.4.6-002" "REQ-36321-5.4.6-003" "REQ-36321-5.4.6-006"]
def phrTriggered (f : PhrFacts) : Bool :=
  (f.prohibitExpired && f.pathlossChanged && f.hasNewTxResources) || f.periodicExpired ||
    f.configured || f.sCellActivated || f.psCellAdded ||
    (f.prohibitExpired && f.hasNewTxResources && f.backoffChanged)

/-- Activation of an SCell or addition of the PSCell always triggers. -/
@[req "REQ-36321-5.4.6-004" "REQ-36321-5.4.6-005"]
theorem phrTriggered_activation (f : PhrFacts) (h : f.sCellActivated = true ∨ f.psCellAdded = true) :
    phrTriggered f = true := by
  unfold phrTriggered
  rcases h with h | h <;> simp [h]

/-- While the prohibit timer runs, only periodic, configuration, SCell and
PSCell events trigger. -/
theorem phrTriggered_prohibit (f : PhrFacts) (h : f.prohibitExpired = false)
    (ht : phrTriggered f = true) :
    f.periodicExpired = true ∨ f.configured = true ∨ f.sCellActivated = true ∨
      f.psCellAdded = true := by
  simp [phrTriggered, h] at ht
  grind

inductive PhrKind where
  | plain
  | extended
  | extended2
  | dualConnectivity
  deriving DecidableEq, Repr

structure PhrCfg where
  extendedPhr : Bool
  extendedPhr2 : Bool
  dualConnectivityPhr : Bool

/-- The PHR control element the MAC entity generates. -/
@[req "REQ-36321-5.4.6-012" "REQ-36321-5.4.6-019" "REQ-36321-5.4.6-026" "REQ-36321-5.4.6-028"]
def phrKind (c : PhrCfg) : PhrKind :=
  if c.extendedPhr then .extended
  else if c.extendedPhr2 then .extended2
  else if c.dualConnectivityPhr then .dualConnectivity
  else .plain

/-- The values obtained from the physical layer for each report. -/
inductive PhrValue where
  | type1Or3 (cell : Nat)
  | pcmax (cell : Nat)
  | type2 (cell : Nat)
  | type2OtherMac
  deriving DecidableEq, Repr

/-- Values for the extended PHR: Type 1 or 3 of each activated cell, PCMAX,c of
the cells with UL resources, and Type 2 of the PCell with simultaneous
PUCCH-PUSCH or a Frame Structure Type 3 cell. -/
@[req "REQ-36321-5.4.6-008" "REQ-36321-5.4.6-009" "REQ-36321-5.4.6-010" "REQ-36321-5.4.6-011"]
def extendedPhrValues (cells : List Nat) (hasUl : Nat → Bool) (type2 : Bool) : List PhrValue :=
  cells.flatMap (fun c => .type1Or3 c :: (if hasUl c then [.pcmax c] else [])) ++
    (if type2 then [.type2 0, .pcmax 0] else [])

/-- With `extendedPHR2` and an activated PUCCH SCell, Type 2 is reported for the
PCell and the PUCCH SCell. -/
@[req "REQ-36321-5.4.6-013" "REQ-36321-5.4.6-014" "REQ-36321-5.4.6-015" "REQ-36321-5.4.6-016"]
def extendedPhr2Values (cells : List Nat) (hasUl : Nat → Bool) (pucchSCell : Option Nat)
    (type2 : Bool) : List PhrValue :=
  cells.flatMap (fun c => .type1Or3 c :: (if hasUl c then [.pcmax c] else [])) ++
    match pucchSCell with
    | some s => [.type2 0, .type2 s, .pcmax 0, .pcmax s]
    | none => if type2 then [.type2 0, .pcmax 0] else []

/-- Dual Connectivity PHR: PCMAX,c of a cell is obtained if this MAC entity has
resources on it, or the other one does and `phr-ModeOtherCG` is real. -/
@[req "REQ-36321-5.4.6-020" "REQ-36321-5.4.6-021" "REQ-36321-5.4.6-024" "REQ-36321-5.4.6-025"]
def dcPhrValues (cells : List Nat) (ulThis ulOther : Nat → Bool) (modeOtherReal type2
    otherIsEutra : Bool) : List PhrValue :=
  cells.flatMap (fun c => .type1Or3 c ::
      (if ulThis c || (ulOther c && modeOtherReal) then [.pcmax c] else [])) ++
    (if type2 then [.type2 0, .pcmax 0] else []) ++
    (if otherIsEutra then .type2OtherMac :: (if modeOtherReal then [.pcmax 1] else []) else [])

/-- Every activated cell has a Type 1 or Type 3 value in every report. -/
theorem extendedPhrValues_all (cells : List Nat) (h : Nat → Bool) (t : Bool) (c : Nat)
    (hc : c ∈ cells) : .type1Or3 c ∈ extendedPhrValues cells h t :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, List.mem_cons_self⟩)

structure PhrTimers where
  periodic : Bool
  prohibit : Bool
  pending : Bool
  deriving Repr, DecidableEq

/-- After a PHR: restart both timers and cancel all triggered PHRs; the
periodic timer also starts with the first UL grant after a MAC reset. -/
@[req "REQ-36321-5.4.6-007" "REQ-36321-5.4.6-029" "REQ-36321-5.4.6-030" "REQ-36321-5.4.6-031"]
def phrSent (_ : PhrTimers) : PhrTimers := ⟨true, true, false⟩

/-- A PHR is generated only if it fits, with its subheader, after logical
channel prioritization. -/
def phrFits (ceOctets grantRoom : Nat) : Bool := decide (ceOctets + 1 ≤ grantRoom)

/-! ## AS RAI, Timing Advance and GNSS validity reports -/

/-- AS RAI left out of the MAC PDU is cancelled for EDT, CB-Msg3-EDT and PUR;
otherwise the UE may cancel it. -/
@[req "REQ-36321-5.4.8-001"]
def asRaiMustCancel (edtOrPur includedInPdu : Bool) : Bool := edtOrPur && !includedInPdu

/-- Triggers of a Timing Advance report in a non-terrestrial network. -/
@[req "REQ-36321-5.4.9-001" "REQ-36321-5.4.9-002"]
def taReportTriggered (upperLayers configuredNow reported : Bool) (current last : Nat)
    (offsetThreshold : Option Nat) : Bool :=
  upperLayers || (configuredNow && !reported) ||
    match offsetThreshold with
    | some t => decide (t ≤ (current - last) + (last - current))
    | none => false

/-- With no threshold and no explicit trigger, no report. -/
theorem taReport_none (c r : Bool) (x y : Nat) (h : (c && !r) = false) :
    taReportTriggered false c r x y none = false := by
  simp [taReportTriggered, h]

/-- At most one Timing Advance Report CE, from the latest estimate; including it
cancels all triggers. -/
@[req "REQ-36321-5.4.9-003" "REQ-36321-5.4.9-004" "REQ-36321-5.4.9-005"]
def taReportCe (triggers : Nat) (latest : Fin 16384) (fits : Bool) : Option (Fin 16384) × Nat :=
  if 0 < triggers && fits then (some latest, 0) else (none, triggers)

theorem taReportCe_cancels (n : Nat) (l v : Fin 16384) (f : Bool)
    (h : (taReportCe n l f).1 = some v) : v = l ∧ (taReportCe n l f).2 = 0 := by
  unfold taReportCe at h ⊢
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    simp [hc, h]
  · simp at h

/-- A request from upper layers to report the GNSS validity duration stops the
pTAG timer, if running, and starts random access. -/
@[req "REQ-36321-5.4.10-001"]
def gnssReportStart (pTagTimerRunning : Bool) : Bool × List SrAct :=
  (pTagTimerRunning, [.initiateRa])

/-- Including the report in a MAC PDU cancels all triggered reports. -/
@[req "REQ-36321-5.4.10-002"]
def gnssReportPending (triggered includedInPdu : Bool) : Bool := triggered && !includedInPdu

theorem gnssReportPending_included (t : Bool) : gnssReportPending t true = false := by
  simp [gnssReportPending]

/-! ## Reports, remaining cases -/

/-- With resources on both PUCCH and SPUCCH, all triggering channels are
considered for the resource restriction, and at `retxBSR-Timer` expiry all
channels with data. -/
@[req "REQ-36321-5.4.4-003"]
def srChannels (retxExpired : Bool) (triggering withData : List Nat) : List Nat :=
  if retxExpired then withData else triggering

/-- Too many SPUCCH requests without PUCCH release everything. -/
@[req "REQ-36321-5.4.4-014" "REQ-36321-5.4.4-015"]
theorem srSpucch_exhausted (c : SrCfg) (s : SrSt) (t : SrTti) (hv : t.validSpucchNow = true)
    (hp : s.ssrProhibit = false) (hm : ¬ s.ssrCounter < c.dssrTransMax)
    (ha : t.anyPucch = false) :
    SrAct.releaseSrs ∈ (srSpucch c s t).2 ∧ SrAct.clearGrants ∈ (srSpucch c s t).2 := by
  simp [srSpucch, hv, hp, hm, ha]

@[req "REQ-36321-5.4.4-020" "REQ-36321-5.4.4-021" "REQ-36321-5.4.4-022"]
theorem srPucch_exhausted (c : SrCfg) (s : SrSt) (t : SrTti) (hv : t.validPucchNow = true)
    (hp : s.srProhibit = false) (hm : ¬ s.srCounter < c.dsrTransMax) :
    SrAct.releasePucch ∈ (srPucch c s t).2 ∧ SrAct.releaseSrs ∈ (srPucch c s t).2 ∧
      SrAct.clearGrants ∈ (srPucch c s t).2 := by
  simp [srPucch, hv, hp, hm]

/-- With repetitions, `sr-ProhibitTimer` starts at the last one. -/
@[req "REQ-36321-5.4.4-028"]
def srProhibitStart (firstRepetition repetitions : Nat) : Nat := firstRepetition + (repetitions - 1)

/-- The bearers a BSR counts: those not suspended, and suspended ones if the UE
chooses to. -/
@[req "REQ-36321-5.4.5-001"]
def bsrBearers (bearers : List (Nat × Bool)) (countSuspended : Bool) : List Nat :=
  (bearers.filter (fun b => !b.2 || countSuspended)).map Prod.fst

theorem bsrBearers_active (l : List (Nat × Bool)) (b : Nat) (c : Bool) (h : (b, false) ∈ l) :
    b ∈ bsrBearers l c := by
  unfold bsrBearers
  exact List.mem_map.2 ⟨(b, false), List.mem_filter.2 ⟨h, by simp⟩, rfl⟩

/-- A grant for new data restarts `retxBSR-Timer`. -/
@[req "REQ-36321-5.4.5-013"]
def retxBsrRestart (newDataGrant running : Bool) : Bool := newDataGrant || running

/-- A padding BSR may go into a PDU without a Regular or Periodic BSR. -/
@[req "REQ-36321-5.4.5-017" "REQ-36321-5.14.1.4-015"]
def paddingBsrMayJoin (pduHasRegularOrPeriodic : Bool) : Bool := !pduHasRegularOrPeriodic

/-- All triggering events of a BSR, with `rai-Activation` cancelling on an empty
buffer when more data may follow. -/
@[req "REQ-36321-5.4.5-002" "REQ-36321-5.4.5-007"]
def bsrPending (triggers : List BsrTrigger) (raiActivation zeroBuffer moreExpected : Bool) :
    List BsrTrigger :=
  if raiActivation && zeroBuffer && moreExpected then [] else triggers

/-- Type 2 headroom of the PCell, or of the SpCell of this MAC entity, with its
`PCMAX,c`. -/
@[req "REQ-36321-5.4.6-017" "REQ-36321-5.4.6-018" "REQ-36321-5.4.6-022" "REQ-36321-5.4.6-023"]
def type2Values (spCell : Nat) (configured : Bool) : List PhrValue :=
  if configured then [.type2 spCell, .pcmax spCell] else []

/-- The plain PHR holds the Type 1 headroom of the PCell. -/
@[req "REQ-36321-5.4.6-027"]
def plainPhrValues : List PhrValue := [.type1Or3 0]

end FiveGLean.TS36321
