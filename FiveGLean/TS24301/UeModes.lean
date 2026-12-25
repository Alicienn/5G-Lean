/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clauses 4.2 to 4.3, 4.6 to 4.8: coordination, operation modes and NAS timers

Computable model of the coordination between EMM and ESM, the NAS signalling low priority
indication, the UE's modes of operation and the transitions of the tables of clause 4.3.2, the
relay node and the NAS timer values of NB-S1 and WB-S1/CE modes. Every `@[req]` declaration cites
at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.UeModes

open FiveGLean.Spec

/-! ## Coordination between EMM and ESM -/

/-- The EMM procedure in progress. -/
inductive Emm where
  | attach
  | serviceRequest (userDataViaControlPlane : Bool)
  | other
  | none
  deriving DecidableEq, Repr

/-- The MME suspends ESM messages during EMM procedures, except attach and service request, where
it may during the latter. -/
@[req "REQ-24301-4.2-002", req "REQ-24301-4.2-003"]
def mmeSuspends (e : Emm) (choosesDuringSr : Bool) : Bool :=
  match e with
  | .none | .attach => false
  | .serviceRequest _ => choosesDuringSr
  | .other => true

/-- A handover to S1 mode (from S1 mode or from another system) into a tracking area outside the
TAI list starts the suspension of ESM messages, which lasts until the tracking area updating
procedure is completed. `suspended` is the state left by the previous step, and the result says
whether transmission is suspended now. -/
@[req "REQ-24301-4.2-004"]
def mmeSuspendsForHandover (suspended handoverToS1 targetInList tauCompleted : Bool) : Bool :=
  !tauCompleted && (suspended || (handoverToS1 && !targetInList))

/-- The UE suspends ESM messages during EMM procedures, except attach and a service request for
user data over the control plane. -/
@[req "REQ-24301-4.2-005"]
def ueSuspends : Emm → Bool
  | .none | .attach | .serviceRequest true => false
  | _ => true

/-! ## NAS signalling low priority -/

/-- The situations in which the indicator is set to "not configured". -/
structure Situation where
  emergencyAttach : Bool
  /-- A PDN connection for emergency bearer services exists and an EMM procedure is performed. -/
  emergencyPdnDuringEmm : Bool
  establishingEmergencyPdn : Bool
  upperLayersNotLow : Bool
  esmForNotLowPdn : Bool
  emmWithNotLowPdn : Bool
  csfbEmergency : Bool
  ac11to15 : Bool
  paging : Bool
  dualPriority : Bool
  deriving DecidableEq, Repr

/-- Exceptions common to all low priority UEs. -/
def commonException (s : Situation) : Bool :=
  s.emergencyAttach || s.emergencyPdnDuringEmm || s.establishingEmergencyPdn || s.csfbEmergency ||
    s.ac11to15

/-- Exceptions of dual priority UEs. -/
def dualException (s : Situation) : Bool :=
  s.dualPriority && (s.upperLayersNotLow || s.esmForNotLowPdn || s.emmWithNotLowPdn)

/-- The content of the Device properties IE. -/
structure DeviceProperties where
  /-- "MS is configured for NAS signalling low priority". -/
  lowPriority : Bool
  deriving DecidableEq, Repr

/-- A UE configured for low priority includes the Device properties IE; the indicator is set
except in the listed cases. -/
@[req "REQ-24301-4.2A-001", req "REQ-24301-4.2A-009"]
def lowPriorityIndicator (configured : Bool) (s : Situation) : Option DeviceProperties :=
  if configured then some ⟨!(commonException s || dualException s || s.paging)⟩ else none

/-- In the cases common to all low priority UEs the indicator says "not configured". -/
@[req "REQ-24301-4.2A-002", req "REQ-24301-4.2A-003", req "REQ-24301-4.2A-007",
  req "REQ-24301-4.2A-008"]
theorem common_case_not_low (s : Situation)
    (h : s.emergencyAttach = true ∨ s.emergencyPdnDuringEmm = true ∨
      s.establishingEmergencyPdn = true ∨ s.csfbEmergency = true ∨ s.ac11to15 = true) :
    lowPriorityIndicator true s = some ⟨false⟩ := by
  rcases h with h | h | h | h | h <;> simp [lowPriorityIndicator, commonException, h]

/-- In the cases of a dual priority UE the indicator says "not configured". -/
@[req "REQ-24301-4.2A-004", req "REQ-24301-4.2A-005", req "REQ-24301-4.2A-006"]
theorem dual_case_not_low (s : Situation) (hd : s.dualPriority = true)
    (h : s.upperLayersNotLow = true ∨ s.esmForNotLowPdn = true ∨ s.emmWithNotLowPdn = true) :
    lowPriorityIndicator true s = some ⟨false⟩ := by
  rcases h with h | h | h <;> simp [lowPriorityIndicator, dualException, hd, h]

/-- The kinds of NAS level congestion control that may use the low priority indication. -/
inductive CongestionControl where
  | mobilityManagement
  | apnBased
  deriving DecidableEq, Repr

/-- With the indication given, the network may use it for either kind of congestion control, or
not at all. -/
@[req "REQ-24301-4.2A-010"]
def usesLowPriority (indication : Bool) (choice : Option CongestionControl) :
    Option CongestionControl :=
  if indication then choice else none

/-! ## Modes of operation -/

/-- The UE's modes of operation. -/
inductive Mode where
  | ps1
  | ps2
  | csPs1
  | csPs2
  deriving DecidableEq, Repr

/-- A UE attached for EPS services operates in one of the four modes, selected by whether it also
registers to non-EPS services and by the usage setting. -/
@[req "REQ-24301-4.3.1-001"]
def operationMode (registersNonEps voiceCentric : Bool) : Mode :=
  match registersNonEps, voiceCentric with
  | false, true => .ps1
  | false, false => .ps2
  | true, true => .csPs1
  | true, false => .csPs2

/-- The modes of a UE registered to EPS services only. -/
@[req "REQ-24301-4.3.1-002" "REQ-24301-4.3.1-003"]
theorem operationMode_epsOnly (voiceCentric : Bool) :
    operationMode false voiceCentric = if voiceCentric then .ps1 else .ps2 := by
  cases voiceCentric <;> rfl

/-- The modes of a UE registered to both EPS and non-EPS services. -/
@[req "REQ-24301-4.3.1-004" "REQ-24301-4.3.1-005"]
theorem operationMode_epsAndNonEps (voiceCentric : Bool) :
    operationMode true voiceCentric = if voiceCentric then .csPs1 else .csPs2 := by
  cases voiceCentric <;> rfl

/-- CS fallback and SMS over SGs require a CS/PS mode. -/
@[req "REQ-24301-4.3.1-006" "REQ-24301-4.3.1-010"]
def allowedModes (csfb smsOverSgs : Bool) (m : Mode) : Bool :=
  if csfb || smsOverSgs then m = .csPs1 || m = .csPs2 else true

/-- The voice domain preferences for E-UTRAN. -/
inductive Preference where
  | csOnly
  | imsOnly
  | csPreferred
  | imsPreferred
  deriving DecidableEq, Repr

/-- A domain for originating voice communication. -/
inductive Domain where
  | cs
  | ims
  deriving DecidableEq, Repr

/-- For a UE configured to use both CS fallback and IMS, the voice domain preference for E-UTRAN
selects the domains tried, in order; `none` for a UE not configured for both. -/
@[req "REQ-24301-4.3.1-007"]
def originatingDomains (csfbConfigured imsConfigured : Bool) (pref : Preference) :
    Option (List Domain) :=
  if csfbConfigured && imsConfigured then
    some (match pref with
      | .csOnly => [.cs]
      | .imsOnly => [.ims]
      | .csPreferred => [.cs, .ims]
      | .imsPreferred => [.ims, .cs])
  else none

/-- Fallback to other radio access for emergency calls that cannot fall back. -/
inductive EmergencyStep where
  | disableEutraAllowCallback
  | selectGeranUtran
  | selectCdma1x
  | establish
  deriving DecidableEq, Repr

/-- Steps of an emergency call that needs CS fallback, or 1xCS fallback when `onex` is set.
`unable` says that the UE was not allowed to attempt the fallback or that the attempt failed;
otherwise these sentences give no step (`none`). `disablesEutra` is the choice left by "should". -/
@[req "REQ-24301-4.3.1-008", req "REQ-24301-4.3.1-009"]
def emergencyWithoutCsfb (onex unable imsVoiceUnavailable disablesEutra : Bool) :
    Option (List EmergencyStep) :=
  if !unable then none
  else if onex then some [.selectCdma1x, .establish]
  else some ([.selectGeranUtran] ++
    (if imsVoiceUnavailable && disablesEutra then [.disableEutraAllowCallback] else []) ++
    [.establish])

/-! ## Changes of setting (clause 4.3.2) -/

/-- What a change leads to. -/
inductive Action where
  | disableEutra
  | mayDisableEutra
  | reenableEutra
  | combinedTauWithImsiAttach
  | combinedTauSmsOnly
  | toCsPs (m : Mode)
  | mayToPsAndDetachNonEps
  | nothing
  deriving DecidableEq, Repr

/-- Facts read by the tables of clause 4.3.2. -/
structure Facts where
  imsVoiceUnavailable : Bool
  csfbUnavailable : Bool
  csfbNotPreferredOrSmsOnly : Bool
  eutraDisabled : Bool
  stayInEutran : Bool
  csVoiceCapable : Bool
  smsOverIp : Bool
  unsuccessfulIms : Bool
  deriving DecidableEq, Repr

/-- Change of the usage setting (tables 4.3.2.2.1 and 4.3.2.2.2). -/
@[req "REQ-24301-4.3.2.2-001"]
def onUsageSetting (m : Mode) (toVoice : Bool) (f : Facts) : Action :=
  if toVoice then
    match m with
    | .ps1 | .ps2 =>
      if f.imsVoiceUnavailable then
        (if f.stayInEutran then .combinedTauWithImsiAttach else .disableEutra)
      else .nothing
    | _ =>
      if f.imsVoiceUnavailable && (f.csfbUnavailable || f.csfbNotPreferredOrSmsOnly) then
        .disableEutra
      else .nothing
  else if f.eutraDisabled then .reenableEutra else .nothing

/-- The CS/PS mode matching a PS mode. -/
def csPsOf : Mode → Mode
  | .ps1 => .csPs1
  | .ps2 => .csPs2
  | m => m

/-- Change of the voice domain preference (tables 4.3.2.3.1 and 4.3.2.3.2). The result is the list
of actions taken now, and whether E-UTRA is still to be re-enabled when the RR or RRC connection
(`rrc`) is released. -/
@[req "REQ-24301-4.3.2.3-001"]
def onPreference (m : Mode) (old new : Preference) (f : Facts) (disabledByPreference rrc : Bool) :
    List Action × Bool :=
  match m with
  | .ps1 | .ps2 =>
    (if (old = .imsOnly || old = .imsPreferred) && (new = .csOnly || new = .csPreferred) then
      [.toCsPs (csPsOf m), .combinedTauWithImsiAttach]
    else [], false)
  | _ =>
    ((if new = .imsOnly && f.smsOverIp && !f.imsVoiceUnavailable then [.mayToPsAndDetachNonEps]
      else []) ++
    (if new = .csOnly && m = .csPs1 && (f.csfbUnavailable || f.csfbNotPreferredOrSmsOnly) then
      [.disableEutra] else []) ++
    (if old = .csOnly && new ≠ .csOnly && disabledByPreference && !rrc then [.reenableEutra]
      else []),
     old = .csOnly && new ≠ .csOnly && disabledByPreference && rrc)

/-- The release of the RR or RRC connection performs a re-enabling that was left pending. -/
def onConnectionRelease (pending : Bool) : List Action := if pending then [.reenableEutra] else []

/-- While an RR or RRC connection exists, the re-enabling of E-UTRA is not done, and it is done
when that connection is released. -/
@[req "REQ-24301-4.3.2.3-003"]
theorem reenable_delayed_until_release (m : Mode) (new : Preference) (f : Facts)
    (hm : m = .csPs1 ∨ m = .csPs2) (h : new ≠ .csOnly) :
    Action.reenableEutra ∉ (onPreference m .csOnly new f true true).1 ∧
      onConnectionRelease (onPreference m .csOnly new f true true).2 = [.reenableEutra] := by
  rcases hm with rfl | rfl <;> cases new <;> simp_all [onPreference, onConnectionRelease]

/-- Change of the availability for voice calls in the IMS (tables 4.3.2.4.1 to 4.3.2.4.3): the
actions of every row that applies. `notAvailable` is the upper layers' indication that the UE is
not available for voice calls in the IMS, and `attemptingToUpdateMm` that the UE is in the state
EMM-REGISTERED.ATTEMPTING-TO-UPDATE-MM. -/
@[req "REQ-24301-4.3.2.4-001"]
def onImsAvailability (m : Mode) (pref : Preference) (notAvailable : Bool) (f : Facts)
    (attemptingToUpdateMm t3402Running : Bool) : List Action :=
  match m with
  | .ps1 =>
    (if notAvailable && pref = .imsPreferred then [.toCsPs .csPs1, .combinedTauWithImsiAttach]
      else []) ++
    (if notAvailable && f.smsOverIp && pref = .imsOnly then [.disableEutra] else []) ++
    (if notAvailable && f.smsOverIp && !f.csVoiceCapable then [.mayDisableEutra] else [])
  | .ps2 =>
    (if notAvailable && pref = .imsPreferred then [.toCsPs .csPs2, .combinedTauWithImsiAttach]
      else []) ++
    (if f.unsuccessfulIms && f.smsOverIp && (pref = .imsOnly || !f.csVoiceCapable) then
      [.toCsPs .csPs2, .combinedTauSmsOnly] else [])
  | .csPs1 =>
    (if notAvailable && (f.csfbUnavailable || f.csfbNotPreferredOrSmsOnly) then [.disableEutra]
      else []) ++
    (if notAvailable && attemptingToUpdateMm && t3402Running then [.mayDisableEutra] else [])
  | .csPs2 => []

/-- Change of the configuration on the use of SMS (tables 4.3.2.5.1 and 4.3.2.5.2). -/
@[req "REQ-24301-4.3.2.5-001"]
def onSmsConfiguration (m : Mode) (preferIp : Bool) (imsSms : Bool) (pref : Preference)
    (f : Facts) : List Action :=
  match m with
  | .ps1 | .ps2 =>
    if !preferIp || !imsSms then [.toCsPs (csPsOf m), .combinedTauWithImsiAttach] else []
  | _ =>
    if preferIp && imsSms && (!f.csVoiceCapable || pref = .imsOnly) then [.mayToPsAndDetachNonEps]
    else []

/-! ## NAS timer values -/

/-- The side that computes the timer, which selects the table. -/
inductive Side where
  | ue
  | mme
  deriving DecidableEq, Repr

/-- The signalling family of the timer. -/
inductive Family where
  | emm
  | esm
  deriving DecidableEq, Repr

/-- The NB-S1 extension: 240 s for EMM, 180 s for ESM timers. -/
def nbExtra : Family → Nat
  | .emm => 240
  | .esm => 180

/-- The value that a UE takes: in NB-S1 mode the value of the table plus the extension. -/
@[req "REQ-24301-4.7-001", req "REQ-24301-4.7-002", req "REQ-24301-4.7-003"]
def nbUeValue (nbS1 : Bool) (f : Family) (table : Nat) : Nat :=
  if nbS1 then table + nbExtra f else table

/-- The value that the MME takes: the network table value plus the extension when the MME
supports NB-S1 mode and the UE it talks to uses it. -/
@[req "REQ-24301-4.7-005", req "REQ-24301-4.7-006", req "REQ-24301-4.7-007"]
def nbMmeValue (mmeSupportsNbS1 ueUsesNbS1 : Bool) (f : Family) (networkTable : Nat) : Nat :=
  if mmeSupportsNbS1 && ueUsesNbS1 then networkTable + nbExtra f else networkTable

/-- A running procedure keeps the value computed when it started. -/
structure Procedure where
  value : Option Nat
  deriving DecidableEq, Repr

/-- What happens to a NAS procedure, as far as its timer value goes. `conditionsChanged` is any
change of what the value is computed from while the procedure runs. -/
inductive ProcedureEvent where
  | start
  | restart
  | completion
  | abort
  | conditionsChanged
  deriving DecidableEq, Repr

/-- The timer value is calculated when the procedure starts or restarts, is not recalculated while
it runs and is dropped when it completes or aborts. `computed` is what would be calculated now. -/
@[req "REQ-24301-4.7-004", req "REQ-24301-4.7-008", req "REQ-24301-4.8.1-003",
  req "REQ-24301-4.8.1-006"]
def Procedure.after (p : Procedure) (computed : Nat) : ProcedureEvent → Procedure
  | .start | .restart => ⟨some computed⟩
  | .completion | .abort => ⟨none⟩
  | .conditionsChanged => p

/-- The value in use: that of the running procedure, else the one computed now. -/
def valueDuring (p : Procedure) (current : Nat) : Nat := p.value.getD current

/-- Over satellite access too: the value calculated at the start of a procedure stays through any
later change of what it would be computed from, is dropped at completion or abort, and is
calculated again at a restart. -/
@[req "REQ-24301-4.8.2-002", req "REQ-24301-4.8.2-004"]
theorem value_kept_until_end (p : Procedure) (atStart later : Nat) (changes : List Nat) :
    let running := changes.foldl (fun q now => q.after now .conditionsChanged)
      (p.after atStart .start)
    valueDuring running later = atStart ∧ (running.after later .completion).value = none ∧
      (running.after later .abort).value = none ∧
      (running.after later .restart).value = some later := by
  have kept : ∀ q : Procedure,
      changes.foldl (fun q now => q.after now .conditionsChanged) q = q := by
    induction changes with
    | nil => intro q; rfl
    | cons x xs ih => intro q; simpa [Procedure.after] using ih q
  simp only [kept]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- What decides between the normal and the WB-S1/CE timer tables. -/
structure CeConditions where
  supportsCeModeB : Bool
  wbS1Mode : Bool
  satelliteAccess : Bool
  /-- The network indicated that the use of enhanced coverage is not restricted. -/
  enhancedCoverageNotRestricted : Bool
  /-- The network indicated that CE mode B is not restricted. -/
  ceModeBNotRestricted : Bool
  deriving DecidableEq, Repr

def CeConditions.applies (c : CeConditions) : Bool :=
  c.supportsCeModeB && c.wbS1Mode && !c.satelliteAccess &&
    (c.enhancedCoverageNotRestricted || c.ceModeBNotRestricted)

/-- WB-S1/CE: a UE that is not voice centric uses the CE table values when the conditions hold,
and so not before the network has indicated that the use is not restricted. -/
@[req "REQ-24301-4.8.1-001" "REQ-24301-4.8.1-002"]
def ceUeValue (voiceCentric : Bool) (c : CeConditions) (normal ce : Nat) : Nat :=
  if !voiceCentric && c.applies then ce else normal

/-- The MME uses the CE table values for a UE that supports CE mode B in WB-S1 mode, not over
satellite access, when the use is not restricted. -/
@[req "REQ-24301-4.8.1-005"]
def ceMmeValue (c : CeConditions) (normal ce : Nat) : Nat := if c.applies then ce else normal

/-- Over satellite access, WB-S1/CE values apply to UE and MME. -/
def satelliteValue (_side : Side) (_f : Family) (ceTable : Nat) : Nat := ceTable

end FiveGLean.TS24301.UeModes
