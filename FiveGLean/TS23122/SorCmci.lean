/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23122.Sor

/-!
# TS 23.122 clause C.4: steering of roaming in connected mode (SOR-CMCI)

The SOR connected mode control information (SOR-CMCI) tells the UE how long to
keep each PDU session or service before it enters idle mode and selects a higher
priority network. This module models the rules, the Tsor-cm timers, the stored
copies of the SOR-CMCI and the flow of clause C.4.3.

A timer value is the expiry measured from the start of the timer (see
AMB-2312203).

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23122

open FiveGLean.Spec

/-! ## SOR-CMCI rules -/

/-- The value of a Tsor-cm timer. -/
inductive TimerValue where
  | seconds (n : Nat)
  | infinity
  deriving DecidableEq, Repr

namespace TimerValue

def isZero (v : TimerValue) : Bool := v == .seconds 0

def le : TimerValue → TimerValue → Bool
  | _, .infinity => true
  | .infinity, .seconds _ => false
  | .seconds a, .seconds b => decide (a ≤ b)

def max (a b : TimerValue) : TimerValue := if a.le b then b else a

def min (a b : TimerValue) : TimerValue := if a.le b then a else b

theorem le_refl (a : TimerValue) : a.le a = true := by
  cases a <;> simp [le]

theorem min_le_right (a b : TimerValue) : (a.min b).le b = true := by
  unfold min
  split
  · assumption
  · exact le_refl b

end TimerValue

/-- The services a rule can name. -/
inductive SorService where
  | imsSignalling
  | voiceCall
  | videoCall
  | sms
  deriving DecidableEq, Repr

/-- The criterion of a SOR-CMCI rule. -/
inductive Criterion where
  | dnn (networkIdentifier : Nat)
  | sst (sst : Nat)
  | sstSd (sst sd : Nat)
  | service (s : SorService)
  | securityCheckFailed
  | matchAll
  | unsupported
  deriving DecidableEq, Repr

/-- Each criterion has its own timer value. -/
@[req "REQ-23122-C.4.1-013"]
structure Rule where
  criterion : Criterion
  value : TimerValue
  deriving DecidableEq, Repr

abbrev Cmci := List Rule

/-- A PDU session, with the services running on it, or a service. -/
structure SorActivity where
  id : Nat
  dnn : Option Nat := none
  sst : Option Nat := none
  sd : Option Nat := none
  services : List SorService := []
  emergency : Bool := false
  deriving Repr

/-- Whether a rule criterion matches a session or service: the DNN is compared by
its network identifier. -/
@[req "REQ-23122-C.4.2-006" "REQ-23122-C.4.2-007" "REQ-23122-C.4.2-008"]
def Criterion.matchesActivity (a : SorActivity) : Criterion → Bool
  | .dnn d => a.dnn == some d
  | .sst s => a.sst == some s
  | .sstSd s d => a.sst == some s && a.sd == some d
  | .service s => a.services.contains s
  | .securityCheckFailed | .matchAll | .unsupported => false

@[req "REQ-23122-C.4.2-009" "REQ-23122-C.4.2-010" "REQ-23122-C.4.2-011"
  "REQ-23122-C.4.2-012"]
theorem matchesActivity_service (a : SorActivity) (s : SorService) :
    (Criterion.service s).matchesActivity a = a.services.contains s := rfl

/-- The timer value that applies to a session or service: the highest of the
matching criteria, or else that of the match all rule. -/
@[req "REQ-23122-C.4.1-023" "REQ-23122-C.4.2-013"]
def applicable (cmci : Cmci) (a : SorActivity) : Option TimerValue :=
  match (cmci.filter (·.criterion.matchesActivity a)).map (·.value) with
  | [] => (cmci.find? (·.criterion == .matchAll)).map (·.value)
  | v :: vs => some (vs.foldl .max v)

/-- Emergency services, and everything when the UE is configured with high
priority access, are exempted. -/
@[req "REQ-23122-C.4.1-027" "REQ-23122-C.4.1-028" "REQ-23122-C.4.1-029"
  "REQ-23122-C.4.1-030"]
def exempt (highPriorityAccess : Bool) (a : SorActivity) : Bool := highPriorityAccess || a.emergency

/-- The timer to start for a session or service; a zero value starts none. -/
@[req "REQ-23122-C.4.2-014"]
def timerFor (hpa : Bool) (cmci : Cmci) (a : SorActivity) : Option TimerValue :=
  if exempt hpa a then none else
  match applicable cmci a with
  | some v => if v.isZero then none else some v
  | none => none

theorem timerFor_exempt (hpa : Bool) (cmci : Cmci) (a : SorActivity) (h : exempt hpa a = true) :
    timerFor hpa cmci a = none := by simp [timerFor, h]

theorem timerFor_nonzero (hpa : Bool) (cmci : Cmci) (a : SorActivity) (v : TimerValue)
    (h : timerFor hpa cmci a = some v) : v.isZero = false := by
  unfold timerFor at h
  split at h
  · simp at h
  · split at h
    · split at h
      · simp at h
      · rename_i hz
        injection h with h
        subst h
        simpa using hz
    · simp at h

/-- Without rules no timer starts. -/
@[req "REQ-23122-C.4.1-021"]
theorem timerFor_noRules (hpa : Bool) (a : SorActivity) : timerFor hpa [] a = none := by
  simp [timerFor, applicable]

/-- A wait of infinity lasts until the session is released or the service
stops. -/
@[req "REQ-23122-C.4.1-025"]
def expires (v : TimerValue) (elapsed : Nat) : Bool :=
  match v with
  | .infinity => false
  | .seconds n => decide (n ≤ elapsed)

theorem infinity_never_expires (t : Nat) : expires .infinity t = false := rfl

/-! ## Running timers -/

structure Running where
  activity : Nat
  value : TimerValue
  deriving DecidableEq, Repr

/-- The running Tsor-cm timers; the security check criterion has its own. -/
structure CmciState where
  checkTimer : Option TimerValue := none
  timers : List Running := []
  deriving Repr

/-- No Tsor-cm timer is running. -/
def CmciState.quiet (s : CmciState) : Bool := s.checkTimer.isNone && s.timers.isEmpty

/-- One timer per session or service that asks for one. -/
@[req "REQ-23122-C.4.2-001" "REQ-23122-C.4.1-024"]
def startTimers (hpa : Bool) (cmci : Cmci) (acts : List SorActivity) : List Running :=
  acts.filterMap fun a => (timerFor hpa cmci a).map fun v => { activity := a.id, value := v }

/-- A failed security check: with a matching rule its timer replaces all others
(a zero value only stops them); without one the running timers go on. -/
@[req "REQ-23122-C.4.2-002" "REQ-23122-C.4.2-003" "REQ-23122-C.4.2-005"]
def onCheckFailed (cmci : Cmci) (s : CmciState) : CmciState :=
  match cmci.find? (·.criterion == .securityCheckFailed) with
  | some r => { checkTimer := if r.value.isZero then none else some r.value, timers := [] }
  | none => s

theorem onCheckFailed_stops (cmci : Cmci) (s : CmciState) (r : Rule)
    (h : cmci.find? (·.criterion == .securityCheckFailed) = some r) :
    (onCheckFailed cmci s).timers = [] := by simp [onCheckFailed, h]

def highest (timers : List Running) : TimerValue :=
  timers.foldl (fun m t => m.max t.value) (.seconds 0)

/-- A session or service established while timers run: infinity stays infinity,
a finite value is capped by the highest running one. Nothing starts while the
security check timer runs. -/
@[req "REQ-23122-C.4.2-004" "REQ-23122-C.4.2-015" "REQ-23122-C.4.2-016"
  "REQ-23122-C.4.2-017"]
def onNewActivity (hpa : Bool) (cmci : Cmci) (a : SorActivity) (s : CmciState) : CmciState :=
  if s.checkTimer.isSome || s.timers.isEmpty then s else
  match timerFor hpa cmci a with
  | none => s
  | some .infinity => { s with timers := { activity := a.id, value := .infinity } :: s.timers }
  | some v => { s with timers := { activity := a.id, value := v.min (highest s.timers) } :: s.timers }

theorem onNewActivity_checkRunning (hpa : Bool) (cmci : Cmci) (a : SorActivity) (s : CmciState)
    (h : s.checkTimer.isSome = true) : onNewActivity hpa cmci a s = s := by
  simp [onNewActivity, h]

/-- The effect of a new SOR-CMCI on one running timer. -/
@[req "REQ-23122-C.4.2-020" "REQ-23122-C.4.2-021" "REQ-23122-C.4.2-022"]
def updateTimer (cmci : Cmci) (acts : List SorActivity) (t : Running) : Option Running :=
  match (acts.find? (·.id == t.activity)).bind (applicable cmci) with
  | none => some t
  | some v =>
    if v = .infinity then some { t with value := .infinity }
    else if v.isZero then none
    else if v.le t.value then some { t with value := v }
    else some t

/-- A new SOR-CMCI never lengthens a timer, except to infinity. -/
theorem updateTimer_le (cmci : Cmci) (acts : List SorActivity) (t t' : Running)
    (h : updateTimer cmci acts t = some t') :
    t'.activity = t.activity ∧ (t'.value = .infinity ∨ t'.value.le t.value = true) := by
  unfold updateTimer at h
  split at h
  · injection h with h
    subst h
    exact ⟨rfl, Or.inr (TimerValue.le_refl _)⟩
  · split at h
    · injection h with h
      subst h
      exact ⟨rfl, Or.inl rfl⟩
    · split at h
      · simp at h
      · split at h
        · rename_i hle
          injection h with h
          subst h
          exact ⟨rfl, Or.inr hle⟩
        · injection h with h
          subst h
          exact ⟨rfl, Or.inr (TimerValue.le_refl _)⟩

/-- A new SOR-CMCI received while timers run. Without rules all timers stop;
otherwise running timers are updated, and a session without a timer whose new
value is infinity gets one. -/
@[req "REQ-23122-C.4.1-012" "REQ-23122-C.4.1-018" "REQ-23122-C.4.2-018"
  "REQ-23122-C.4.2-019"]
def onNewCmci (hpa : Bool) (cmci : Cmci) (acts : List SorActivity) (s : CmciState) : CmciState :=
  if cmci.isEmpty then {} else
  let started := (startTimers hpa cmci acts).filter fun r =>
    r.value == .infinity && !s.timers.any (·.activity == r.activity)
  { s with timers := s.timers.filterMap (updateTimer cmci acts) ++ started }

theorem onNewCmci_noRules (hpa : Bool) (acts : List SorActivity) (s : CmciState) :
    (onNewCmci hpa [] acts s).quiet = true := rfl

/-- A successful security check stops the security check timer and applies the
rules; the current network is not of lowest priority. -/
@[req "REQ-23122-C.4.2-024"]
def onCheckSucceeded (hpa : Bool) (cmci : Cmci) (acts : List SorActivity) (s : CmciState) :
    CmciState :=
  if s.timers.isEmpty then { checkTimer := none, timers := startTimers hpa cmci acts }
  else onNewCmci hpa cmci acts { s with checkTimer := none }

/-- A timer stops with its session or service. -/
@[req "REQ-23122-C.4.2-023"]
def onReleased (id : Nat) (s : CmciState) : CmciState :=
  { s with timers := s.timers.filter (·.activity != id) }

/-- Entering idle mode or RRC inactive stops the timers, except after a lower
layer failure, where the connection may still be recovered. -/
@[req "REQ-23122-C.4.2-025"]
def onIdle (lowerLayerFailure : Bool) (s : CmciState) : CmciState :=
  if lowerLayerFailure then s else {}

/-- Another access technology than NG-RAN ends the procedure; switching to manual
mode stops the timers as well. -/
@[req "REQ-23122-C.4.2-029" "REQ-23122-C.4.1-026"]
def onTerminated (_ : CmciState) : CmciState := {}

theorem onTerminated_quiet (s : CmciState) : (onTerminated s).quiet = true := rfl

/-! ## After the timers -/

/-- What the UE does once it looks at the timers. -/
inductive CmciAction where
  | wait
  | stay
  /-- De-register, and search once idle. -/
  | deregisterAndSearch
  /-- Search (the UE is already idle). -/
  | search
  /-- Search after the exempted session is released and the UE is idle. -/
  | searchAfterExempt
  deriving DecidableEq, Repr

/-- When no timer is (still) running and a higher priority network may exist, the
UE leaves; an exempted session defers it. Timers only apply in automatic mode. -/
@[req "REQ-23122-C.4.2-026" "REQ-23122-C.4.2-027" "REQ-23122-C.4.2-028"]
def afterTimers (s : CmciState) (automatic warranted connected exemptOngoing : Bool) :
    CmciAction :=
  if !s.quiet then .wait
  else if !(automatic && warranted) then .stay
  else if exemptOngoing then .searchAfterExempt
  else if connected then .deregisterAndSearch
  else .search

theorem afterTimers_running (s : CmciState) (h : s.quiet = false) (a w c e : Bool) :
    afterTimers s a w c e = .wait := by simp [afterTimers, h]

theorem afterTimers_exempt (s : CmciState) (a w c : Bool) :
    afterTimers s a w c true ≠ .deregisterAndSearch := by
  unfold afterTimers
  cases s.quiet <;> cases a <;> cases w <;> simp

/-! ## The stored SOR-CMCI (clause C.4.1) -/

/-- The SOR-CMCI to use: the one received over NAS, else the one stored in the
ME, else the one of the USIM. -/
@[req "REQ-23122-C.4.1-002" "REQ-23122-C.4.1-003" "REQ-23122-C.4.1-004"]
def effectiveCmci (received me usim : Option Cmci) : Option Cmci := (received.or me).or usim

@[req "REQ-23122-C.1.1-003" "REQ-23122-C.1.1-005" "REQ-23122-C.1.2-007"
  "REQ-23122-C.1.2-009"]
theorem effectiveCmci_received (c : Cmci) (me usim : Option Cmci) :
    effectiveCmci (some c) me usim = some c := rfl

/-- The USIM file may be unavailable. -/
@[req "REQ-23122-C.4.1-022"]
theorem effectiveCmci_none : effectiveCmci none none none = none := rfl

/-- Rules with unsupported criteria are ignored. -/
@[req "REQ-23122-C.4.1-017"]
def supportedRules (c : Cmci) : Cmci := c.filter (·.criterion != .unsupported)

/-- How the SOR-CMCI reached the ME. -/
inductive CmciSource where
  /-- From the USIM, in a USAT REFRESH after a secured packet. -/
  | usatRefresh
  /-- In plain text, with the "Store SOR-CMCI in ME" indicator. -/
  | plainStore
  /-- In plain text, with "Do not store SOR-CMCI in ME". -/
  | plainDoNotStore
  deriving DecidableEq, Repr

/-- The copy stored in the non-volatile memory of the ME after a reception. -/
@[req "REQ-23122-C.4.1-005" "REQ-23122-C.4.1-006" "REQ-23122-C.4.1-007"
  "REQ-23122-C.4.1-011"]
def storeCmci (source : CmciSource) (received : Cmci) (me : Option Cmci) : Option Cmci :=
  match source with
  | .usatRefresh | .plainStore => some (supportedRules received)
  | .plainDoNotStore => me

/-- The old copy is deleted when a new one is to be stored. -/
@[req "REQ-23122-C.4.1-019" "REQ-23122-C.4.1-020" "REQ-23122-C.1.1-007"
  "REQ-23122-C.1.2-011"]
theorem storeCmci_replaces (s : CmciSource) (h : s ≠ .plainDoNotStore) (c : Cmci)
    (me : Option Cmci) : storeCmci s c me = some (supportedRules c) := by
  cases s <;> first | rfl | exact absurd rfl h

/-- Stored with the SUPI, it survives a switch off and is deleted by a new USIM. -/
@[req "REQ-23122-C.4.1-008" "REQ-23122-C.4.1-009"]
def cmciAfterSwitchOff (me : Option Cmci) : Option Cmci := me

@[req "REQ-23122-C.4.1-010"]
def cmciAfterNewUsim (_ : Option Cmci) : Option Cmci := none

/-- The network side may configure and send SOR-CMCI, in the ME or over NAS. -/
@[req "REQ-23122-C.4.1-001" "REQ-23122-C.1.1-006" "REQ-23122-C.1.2-010"]
def mayProvideCmci (operatorPolicy : Bool) : Bool := operatorPolicy

/-- The number of rules a ME can hold for a criterion. -/
structure CmciCapacity where
  voiceCall : Nat
  matchAll : Nat
  deriving Repr

@[req "REQ-23122-C.4.1-014" "REQ-23122-C.4.1-015" "REQ-23122-C.4.1-016"]
def minimumCapacity (c : CmciCapacity) : Bool := decide (1 ≤ c.voiceCall) && decide (1 ≤ c.matchAll)

/-! ## Providing SOR-CMCI after registration (clause C.4.3) -/

/-- A successful check stores the SOR-CMCI and applies it to running timers. -/
@[req "REQ-23122-C.4.3-003" "REQ-23122-C.4.3-004" "REQ-23122-C.4.3-005"]
def onCmciUpdate (hpa : Bool) (source : CmciSource) (received : Cmci) (acts : List SorActivity)
    (me : Option Cmci) (s : CmciState) : Option Cmci × CmciState :=
  (storeCmci source received me,
    if s.quiet then s else onNewCmci hpa (supportedRules received) acts s)

/-- A failed check of an SOR-CMCI update: apply a stored SOR-CMCI, else wait for
idle mode; in both cases the current network becomes of lowest priority. -/
@[req "REQ-23122-C.4.3-009" "REQ-23122-C.4.3-010" "REQ-23122-C.4.3-011"]
def onCmciFailure (f : SorFailure) (s : SorSituation) : Reaction :=
  if !f.visited || f.userListed || f.manual then .stay
  else if s.emergencyPdu then .afterEmergency true
  else if s.cmciStored then .applyCmci true
  else .waitIdle true

/-- Unlike in clause C.3, no session means waiting for idle mode, not releasing
the connection. -/
theorem onCmciFailure_noRelease (f : SorFailure) (s : SorSituation) (b : Bool) :
    onCmciFailure f s ≠ .releaseNow b := by
  unfold onCmciFailure
  repeat' split
  all_goals simp

/-- The acknowledgement of an SOR-CMCI update reports the CMCI support; for a
secured packet only after the UICC has accepted it. -/
@[req "REQ-23122-C.4.3-006" "REQ-23122-C.4.3-007" "REQ-23122-C.4.3-008"]
def ackCmci (requested securedPacket uiccOk : Bool) (s : SorSupport) : Option AckContainer :=
  ackContainer requested (!securedPacket || uiccOk) s

theorem ackCmci_secured (s : SorSupport) : ackCmci true true false s = none := rfl

/-- The manual to automatic mode case of this flow. -/
@[req "REQ-23122-C.4.3-016" "REQ-23122-C.4.3-017"]
theorem onSwitchToAutomatic_cmci :
    onSwitchToAutomatic true true false = .waitIdle true ∧
      onSwitchToAutomatic true true true = .afterEmergency true := ⟨rfl, rfl⟩

/-- After the acknowledgement in an SNPN, a SOR-SNPN-SI with a SOR-CMCI is
followed through the CMCI procedure. -/
@[req "REQ-23122-C.5-036"]
theorem snpn_newInformation_cmci (s : SorSituation) (h : s.cmciStored = true) :
    onNewInformation true true false s = .applyCmci false := by simp [onNewInformation, h]

end FiveGLean.TS23122
