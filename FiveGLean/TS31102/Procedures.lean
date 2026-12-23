/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS31102.Parameters
import FiveGLean.TS31102.Presence

/-!
# TS 31.102: USIM related procedures of the ME (clause 5)

Application selection and initialisation, language and emergency numbers, presence detection,
power saving (PSM, eDRX, MICO), short messages, access point name control, the dialling and
eCall rules, SUCI retrieval, application pairing, CSG and ePDG selection.
-/

namespace FiveGLean.TS31102

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## Application selection (clauses 5.1, 5.1.1.1) -/

inductive App where
  | usim
  | sim
  deriving DecidableEq

/-- A 3GPP ME uses the USIM whenever one is present, whatever the radio access technology, and
never the SIM then. -/
@[req "REQ-31102-5.1-001" "REQ-31102-5.1-002"]
def selectedApp (hasUsim hasSim : Bool) : Option App :=
  if hasUsim then some .usim else if hasSim then some .sim else none

theorem sim_never_with_usim (s : Bool) : selectedApp true s ≠ some .sim := by
  simp [selectedApp]

/-- Without an EF_DIR, or with no USIM listed in it, the ME may try the GSM application. -/
@[req "REQ-31102-5.1.1.1-001"]
def mayTryGsm (efDir : Option (List Bytes)) : Bool :=
  match efDir with
  | none => true
  | some usims => usims.isEmpty

/-- The application identifiers that start with a partial DF name. -/
def partialMatches (partialName : Bytes) (aids : List Bytes) : List Bytes :=
  aids.filter fun a => partialName.isPrefixOf a

/-- A partial name must identify one application only. -/
@[req "REQ-31102-5.1.1.1-003" "REQ-31102-5.1.1.1-004"]
def selectPartial (partialName : Bytes) (aids : List Bytes) : Option Bytes :=
  match partialMatches partialName aids with
  | [a] => some a
  | _ => none

theorem selectPartial_unique (p a : Bytes) (l : List Bytes) (h : selectPartial p l = some a) :
    partialMatches p l = [a] := by
  unfold selectPartial at h
  split at h
  · rename_i x e; rw [e]; simp_all
  · cases h

/-- The last selected USIM is still the current one after a deactivation and activation. -/
@[req "REQ-31102-5.1.1.1-002"]
structure CardMemory where
  lastSelected : Option Bytes

def CardMemory.restart (m : CardMemory) : CardMemory := m

theorem restart_keeps_selection (m : CardMemory) : m.restart.lastSelected = m.lastSelected := rfl

/-- The options "first" and "next/previous" mean nothing when no application was selected. -/
@[req "REQ-31102-5.1.1.1-005"]
def optionMeaningful (previouslySelected : Option Bytes) : Bool := previouslySelected.isSome

/-! ## Initialisation (clauses 5.1.1.2, 5.1.1.3) -/

/-- The preferred language: the EF_LI choice unless it starts with 'FFFF', is absent or holds
no language the ME supports; then EF_PL, and the ME default if neither is supported. -/
@[req "REQ-31102-5.1.1.2-001" "REQ-31102-5.1.1.2-002" "REQ-31102-5.1.1.2-003"
  "REQ-31102-5.1.1.2-004"]
def preferredLanguage (supported : List Nat) (efLi : Option (List (Option Nat)))
    (efPl : List Nat) (default : Nat) : Nat :=
  let fromPl := (efPl.find? supported.contains).getD default
  match efLi with
  | some (some first :: rest) =>
    ((some first :: rest).filterMap id |>.find? supported.contains).getD fromPl
  | _ => fromPl

theorem preferredLanguage_no_li (s p : List Nat) (d : Nat) :
    preferredLanguage s none p d = (p.find? s.contains).getD d := rfl

theorem preferredLanguage_supported (s p : List Nat) (li : Option (List (Option Nat))) (d : Nat)
    (hd : d ∈ s) : preferredLanguage s li p d ∈ s := by
  have key : ∀ (l : List Nat) (e : Nat), e ∈ s → (l.find? s.contains).getD e ∈ s := by
    intro l e he
    cases h : l.find? s.contains with
    | none => simpa using he
    | some x =>
      have := List.find?_some h
      simpa using this
  have pl := key p d hd
  unfold preferredLanguage
  split
  · exact key _ _ pl
  · exact pl

/-- What an ME without FDN support, without call control, or without ACL support may do. -/
inductive Traffic where
  | emergencyCall
  | mobileOriginatedCall
  | mobileOriginatedSms
  | pdnWithApn
  deriving DecidableEq

/-- Emergency calls stay allowed; the restricted traffic is that of the unsupported service. -/
@[req "REQ-31102-5.1.1.2-005" "REQ-31102-5.1.1.2-006" "REQ-31102-5.1.1.2-007"]
def initAllowed (fdnEnabledNoSupport bdnEnabledNoCc aclEnabledNoSupport : Bool) : Traffic → Bool
  | .emergencyCall => true
  | .mobileOriginatedCall => !(fdnEnabledNoSupport || bdnEnabledNoCc)
  | .mobileOriginatedSms => !fdnEnabledNoSupport
  | .pdnWithApn => !aclEnabledNoSupport

theorem emergency_always_allowed (a b c : Bool) : initAllowed a b c .emergencyCall = true := rfl

/-- The session starts when every procedure succeeded and not otherwise; the ME then tells the
USIM with a STATUS command. -/
@[req "REQ-31102-5.1.1.2-008" "REQ-31102-5.1.1.2-009" "REQ-31102-5.1.1.2-010"]
def initialise (procedures : List Bool) : Bool × Option String :=
  if procedures.all id then (true, some "STATUS: initialisation completed") else (false, none)

theorem initialise_session_iff (p : List Bool) : (initialise p).1 = true ↔ p.all id = true := by
  unfold initialise; split <;> simp_all

/-- With GSM access enabled, the GSM procedures are also performed for supported services. -/
@[req "REQ-31102-5.1.1.3-001"]
def gsmProcedure (gsmAccess serviceEnabled meSupports : Bool) : Bool :=
  gsmAccess && serviceEnabled && meSupports

/-! ## Termination and closure (clauses 5.1.2, 5.1.3) -/

inductive Termination where
  | status
  | release
  | close
  deriving DecidableEq

/-- The ME first announces the termination with a STATUS command, then terminates the session;
the application may then be closed. -/
@[req "REQ-31102-5.1.2.1-001" "REQ-31102-5.1.2.1-002" "REQ-31102-5.1.3-001"]
def terminationSteps : List Termination := [.status, .release, .close]

theorem termination_announced_first : terminationSteps.head? = some .status := rfl

/-- GSM termination procedures apply to the enabled services with GSM access. -/
@[req "REQ-31102-5.1.2.1.1-001"]
def gsmTermination (gsmAccess serviceEnabled : Bool) : Bool := gsmAccess && serviceEnabled

/-- A session reset follows the termination procedure with the application session reset. -/
@[req "REQ-31102-5.1.2.2-001"]
def resetSteps : List Termination := [.status, .release]

/-! ## Emergency numbers and presence detection (clauses 5.1.4, 5.1.9) -/

/-- Without a valid number in EF_ECC the ME uses its own emergency numbers. -/
@[req "REQ-31102-5.1.4-001"]
def emergencyNumbers {N : Type} (efEcc stored : List N) : List N :=
  if efEcc.isEmpty then stored else efEcc

theorem emergency_fallback {N : Type} (s : List N) : emergencyNumbers [] s = s := rfl

/-- The maximum delay, in seconds, to terminate a call after presence detection failed. -/
@[req "REQ-31102-5.1.9-001"]
def presenceFailureDeadline : Nat := 5

/-- A call is terminated within the deadline, except emergency calls which need not be. -/
@[req "REQ-31102-5.1.9-003"]
def mustTerminateBy (emergency : Bool) (failedAt : Nat) : Option Nat :=
  if emergency then none else some (failedAt + presenceFailureDeadline)

/-- Presence detection with STATUS may be suspended while a data context is active and no data
crossed the UICC-ME interface for 30 s; it resumes, with a STATUS, as soon as data is exchanged. -/
@[req "REQ-31102-5.1.9-002"]
def maySuspendPresence (activeContext : Bool) (idleSeconds : Nat) : Bool :=
  activeContext && decide (30 ≤ idleSeconds)

theorem no_suspend_when_active (b : Bool) : maySuspendPresence b 0 = false := by
  simp [maySuspendPresence]

/-! ## Power saving: PSM, eDRX and MICO (clauses 5.1.10 to 5.1.12) -/

inductive PowerMode where
  | psm
  | edrx
  | mico
  deriving DecidableEq

inductive UiccState where
  | active
  | suspended
  | deactivated
  deriving DecidableEq

/-- What the ME may do with the UICC when it enters a power saving mode. -/
structure PowerContext where
  suspendSupported : Bool
  pinDisabled : Bool
  deactivationAuthorised : Bool
  proactiveSessionOpen : Bool
  bipSessionOpen : Bool

/-- Suspension is preferred; without it the UICC may be deactivated only with the PIN disabled
(and, in eDRX, with deactivation authorised in EF_AD), after any proactive or BIP session. -/
@[req "REQ-31102-5.1.10-002" "REQ-31102-5.1.10-004" "REQ-31102-5.1.11-003"
  "REQ-31102-5.1.12-002"]
def allowedStates (mode : PowerMode) (c : PowerContext) : List UiccState :=
  if c.suspendSupported then [.active, .suspended]
  else if c.pinDisabled && (mode != .edrx || c.deactivationAuthorised) &&
      !c.proactiveSessionOpen && !c.bipSessionOpen then [.active, .deactivated]
  else [.active]

@[req "REQ-31102-5.1.10-014" "REQ-31102-5.1.11-006" "REQ-31102-5.1.12-011"
  "REQ-31102-5.1.12-004"]
theorem deactivation_waits (mode : PowerMode) (c : PowerContext)
    (h : .deactivated ∈ allowedStates mode c) :
    c.suspendSupported = false ∧ c.pinDisabled = true ∧ c.proactiveSessionOpen = false ∧
      c.bipSessionOpen = false := by
  unfold allowedStates at h
  cases s : c.suspendSupported <;> cases p : c.pinDisabled <;>
    cases ps : c.proactiveSessionOpen <;> cases b : c.bipSessionOpen <;> simp_all

@[req "REQ-31102-5.1.10-001" "REQ-31102-5.1.11-001" "REQ-31102-5.1.12-001"]
theorem suspension_allowed (mode : PowerMode) (c : PowerContext) (h : c.suspendSupported = true) :
    .suspended ∈ allowedStates mode c := by
  simp [allowedStates, h]

/-- The files whose content is compared to check that the same USIM is used. -/
inductive CheckedFile where
  | iccid
  | imsi
  | supiNai
  | loci
  deriving DecidableEq

@[req "REQ-31102-5.1.10-010" "REQ-31102-5.1.10-011" "REQ-31102-5.1.10-012"
  "REQ-31102-5.1.10-013"]
def checkedFiles (ust : ServiceTable) : List CheckedFile :=
  [.iccid] ++ (if avail ust 130 then [.supiNai] else [.imsi]) ++ [.loci]

@[req "REQ-31102-5.1.11-005" "REQ-31102-5.1.12-009" "REQ-31102-5.1.12-010"]
theorem checkedFiles_identity (ust : ServiceTable) :
    .iccid ∈ checkedFiles ust ∧ (.imsi ∈ checkedFiles ust ↔ avail ust 130 = false) ∧
      (.supiNai ∈ checkedFiles ust ↔ avail ust 130 = true) := by
  cases h : avail ust 130 <;> simp [checkedFiles, h]

/-- The same USIM is found when every checked file has its former content. -/
def sameUsim (ust : ServiceTable) (before after : CheckedFile → Bytes) : Bool :=
  (checkedFiles ust).all fun f => before f == after f

/-- The steps taken before the ME leaves the power saving mode (or before another transmission). -/
inductive Wake where
  | resume
  | reactivate
  | reinitialise
  | verify
  deriving DecidableEq

@[req "REQ-31102-5.1.10-003" "REQ-31102-5.1.11-002" "REQ-31102-5.1.12-003"]
def wakeSteps : UiccState → List Wake
  | .active => []
  | .suspended => [.resume]
  | .deactivated => [.reactivate, .reinitialise, .verify]

@[req "REQ-31102-5.1.10-005" "REQ-31102-5.1.10-006" "REQ-31102-5.1.10-007"
  "REQ-31102-5.1.10-008"]
theorem wake_from_deactivation : wakeSteps .deactivated = [.reactivate, .reinitialise, .verify] :=
  rfl

@[req "REQ-31102-5.1.11-004" "REQ-31102-5.1.12-005" "REQ-31102-5.1.12-006"
  "REQ-31102-5.1.12-007"]
theorem wake_from_suspension : wakeSteps .suspended = [.resume] := rfl

/-- A card whose checked files differ anywhere is not taken for the former one. -/
@[req "REQ-31102-5.1.10-009" "REQ-31102-5.1.12-008"]
theorem changed_card_detected (ust : ServiceTable) (before after : CheckedFile → Bytes)
    (f : CheckedFile) (m : f ∈ checkedFiles ust) (h : before f ≠ after f) :
    sameUsim ust before after = false := by
  unfold sameUsim
  refine Bool.eq_false_iff.2 fun a => h ?_
  exact beq_iff_eq.1 (List.all_eq_true.1 a f m)

/-! ## Procedures of clause 5.2 -/

/-- A successful AUTHENTICATE is followed by the update of the cipher and integrity keys. -/
@[req "REQ-31102-5.2.1-001"]
def afterAuthentication {K : Type} (response : Option (K × K)) (keys : K × K) : K × K :=
  response.getD keys

/-- When writing a TMSI into EF_LOCI fails with '6581', the ME terminates the session. -/
@[req "REQ-31102-5.2.5-001"]
def lociWriteOutcome (containsTmsi : Bool) (sw : UInt8 × UInt8) : Bool :=
  containsTmsi && sw == (0x65, 0x81)

/-- After a GBA_U bootstrapping the ME writes the B-TID and key lifetime into EF_GBABP. -/
@[req "REQ-31102-5.2.20-001"]
def recordBtid (m : GbaBootstrap) (btid lifetime : Bytes) : GbaBootstrap :=
  { m with btid := some btid, lifetime := some lifetime }

theorem recordBtid_keeps_rand (m : GbaBootstrap) (b l : Bytes) : (recordBtid m b l).rand = m.rand :=
  rfl

/-- The steps of the ME for a GBA_U NAF derivation. -/
inductive NafStep where
  | readGbabp
  | authenticate
  deriving DecidableEq

/-- The NAF derivation starts by reading EF_GBABP. -/
@[req "REQ-31102-5.2.21-001"]
def nafSteps : List NafStep := [.readGbabp, .authenticate]

theorem nafSteps_read_first : nafSteps.head? = some .readGbabp := rfl

/-- The NAS security context file is written according to the update rules and only when its
content changes, to spare the memory. -/
@[req "REQ-31102-5.2.26-001" "REQ-31102-5.2.30-003"]
def nscUpdate (stored current : Bytes) : Option Bytes :=
  if stored = current then none else some current

theorem nscUpdate_idempotent (c : Bytes) : nscUpdate c c = none := by simp [nscUpdate]

/-- A parameter of EF_NASCONFIG takes precedence over the ME's, which takes precedence over the
default of the management object. -/
@[req "REQ-31102-5.2.29-001" "REQ-31102-4.2.94-002" "REQ-31102-4.2.94-010"]
def nasParameter {V : Type} (file me : Option V) (default : V) : V := (file <|> me).getD default

theorem nasParameter_file {V : Type} (v : V) (m : Option V) (d : V) :
    nasParameter (some v) m d = v := rfl

/-- The configured minimum search period may override EF_HPPLMN. -/
@[req "REQ-31102-4.2.94-003"]
def searchPeriod (efHpplmn : Nat) (minimum : Option Nat) : Nat :=
  match minimum with
  | some m => max efHpplmn m
  | none => efHpplmn

theorem searchPeriod_at_least (p m : Nat) : m ≤ searchPeriod p (some m) := by
  simp [searchPeriod, Nat.le_max_right]

/-- The two override tags of EF_NASCONFIG carry the same value. -/
@[req "REQ-31102-4.2.94-004" "REQ-31102-4.2.94-005"]
def OverrideConsistent (lowPriority extendedBarring : Bool) : Prop :=
  lowPriority = extendedBarring

/-- A digit 'D' of an MCC is wild, as in the operator lists. -/
@[req "REQ-31102-4.2.94-006"]
def mccMatches (pattern : PlmnPattern) (mcc : List (Fin 10)) : Bool := pattern.matchesPlmn mcc

/-- With re-enabling configured, N1 mode is enabled again for 3GPP access on a re-attach required
detach. -/
@[req "REQ-31102-4.2.94-007"]
def reenableN1 (configured reattachRequired disabled : Bool) : Bool :=
  if configured && reattachRequired then false else disabled

/-- The retry timers and counts are inside the range of the management object. -/
@[req "REQ-31102-4.2.94-008" "REQ-31102-4.2.94-009"]
def retryInRange (low high value : Nat) : Prop := low ≤ value ∧ value ≤ high

/-- With service n°136 the ME matches the two 5GS records to the PLMN of the access type, the
first record to the GUTI of EF_5GS3GPPLOCI and EF_5GSN3GPPLOCI of the same access. -/
@[req "REQ-31102-5.2.30-001" "REQ-31102-5.2.30-002"]
def contextOfPlmn {α : Type} (records : NscPair α) (plmn : Plmn) : Option α :=
  if NscPair.holds records.1 plmn then records.1.map (·.2)
  else if NscPair.holds records.2 plmn then records.2.map (·.2)
  else none

/-- The context just stored for a PLMN is the one found for it. -/
theorem context_of_stored {α : Type} (s : NscPair α) (p : Plmn) (c : α) :
    contextOfPlmn (s.store p c) p = some c := by
  obtain ⟨x, y⟩ := s
  have own : NscPair.holds (some (p, c)) p = true := by simp [NscPair.holds]
  by_cases hx : NscPair.holds x p = true
  · simp [NscPair.store, contextOfPlmn, hx, own]
  · by_cases hy : NscPair.holds y p = true
    · simp [NscPair.store, contextOfPlmn, hx, hy, own]
    · cases x <;> cases y <;> simp [NscPair.store, contextOfPlmn, hx, hy, own]

/-- Storing the context of one PLMN keeps that of another, as long as the PLMN already has its
record or a record is empty. -/
theorem other_context_kept {α : Type} (s : NscPair α) (p q : Plmn) (c : α)
    (ne : p.encode ≠ q.encode)
    (room : NscPair.holds s.1 p = true ∨ NscPair.holds s.2 p = true ∨ s.1 = none ∨ s.2 = none) :
    contextOfPlmn (s.store p c) q = contextOfPlmn s q := by
  have new : NscPair.holds (some (p, c)) q = false := by simp [NscPair.holds, ne]
  have not_q : ∀ x : Option (Plmn × α), NscPair.holds x p = true → NscPair.holds x q = false := by
    intro x hx
    cases x with
    | none => rfl
    | some e =>
      have e1 : e.1.encode = p.encode := by simpa [NscPair.holds] using hx
      simp [NscPair.holds, e1, ne]
  have empty : NscPair.holds (none : Option (Plmn × α)) q = false := rfl
  obtain ⟨x, y⟩ := s
  by_cases hx : NscPair.holds x p = true
  · simp [NscPair.store, contextOfPlmn, hx, new, not_q _ hx]
  · by_cases hy : NscPair.holds y p = true
    · simp [NscPair.store, contextOfPlmn, hx, hy, new, not_q _ hy]
    · have ep : NscPair.holds (none : Option (Plmn × α)) p = false := rfl
      rcases room with r | r | r | r
      · exact absurd r hx
      · exact absurd r hy
      · obtain rfl : x = none := r
        simp [NscPair.store, contextOfPlmn, hy, ep, empty, new]
      · obtain rfl : y = none := r
        cases x with
        | none => simp [NscPair.store, contextOfPlmn, ep, empty, new]
        | some v => simp [NscPair.store, contextOfPlmn, hx, ep, empty, new]

/-! ## Short messages (clauses 5.3.3, 5.3.13) -/

/-- The status of an SMS whose report was not stored in EF_SMSR is '15'. -/
@[req "REQ-31102-5.3.3-001"]
def reportStatus (hasSmsrRecord : Bool) (stored : UInt8) : UInt8 :=
  if hasSmsrRecord then stored else 0x15

/-- A record marked free keeps its content until overwritten and may be read before. -/
@[req "REQ-31102-5.3.3-002" "REQ-31102-5.3.3-003"]
def freeRecord (record : UInt8 × Bytes) : UInt8 × Bytes := (0x00, record.2)

theorem freeRecord_keeps_message (r : UInt8 × Bytes) : (freeRecord r).2 = r.2 := rfl

/-- An EF_SMSR record is kept only while its SMS has status '1D'. -/
@[req "REQ-31102-5.3.13-002" "REQ-31102-5.3.13-003"]
def purgeSmsr (statusOfSms : Nat → UInt8) (records : List (Nat × Bytes)) : List (Nat × Bytes) :=
  records.filter fun r => statusOfSms r.1 == 0x1D

theorem purgeSmsr_reports_stored (s : Nat → UInt8) (l : List (Nat × Bytes)) (r : Nat × Bytes)
    (h : r ∈ purgeSmsr s l) : s r.1 = 0x1D := by
  simp [purgeSmsr] at h; exact h.2

/-- The remaining bytes of a purged record may be updated with 'FF'. -/
@[req "REQ-31102-5.3.13-001"]
def blankTail (size : Nat) (keep : Bytes) : Bytes := padFF size keep

/-! ## Access point name control list (clause 5.3.14) -/

/-- What the ME asks for: a named access point or the one the network provides. -/
inductive ApnRequest where
  | named (apn : Bytes)
  | networkProvided

/-- The list of EF_ACL: names, and possibly the "network provided APN" entry. -/
structure Acl where
  names : List Bytes
  networkProvided : Bool

/-- A PDP context request: the whole name is listed, or the "network provided APN" entry. -/
@[req "REQ-31102-5.3.14-001" "REQ-31102-5.3.14-002" "REQ-31102-5.3.14-003"]
def pdpAllowed (enabled : Bool) (acl : Acl) : ApnRequest → Bool
  | .named a => !enabled || acl.names.contains a
  | .networkProvided => !enabled || acl.networkProvided

/-- Attach and PDU session establishment: a named APN or DNN must be listed; a network provided
one is not checked. -/
@[req "REQ-31102-5.3.14-004" "REQ-31102-5.3.14-005" "REQ-31102-5.3.14-006"
  "REQ-31102-5.3.14-007"]
def attachAllowed (enabled : Bool) (acl : Acl) : ApnRequest → Bool
  | .named a => !enabled || acl.names.contains a
  | .networkProvided => true

theorem unlisted_apn_refused (acl : Acl) (a : Bytes) (h : a ∉ acl.names) :
    pdpAllowed true acl (.named a) = false ∧ attachAllowed true acl (.named a) = false := by
  simp [pdpAllowed, attachAllowed, h]

theorem network_apn_at_attach (acl : Acl) : attachAllowed true acl .networkProvided = true := rfl

/-! ## MMS notifications and ICE (clauses 5.3.29, 5.3.39) -/

@[req "REQ-31102-5.3.29-001"]
def readsMmsExtension (ust : ServiceTable) : Bool := avail ust 53

/-- An MMS notification marked free is still in memory until overwritten. -/
@[req "REQ-31102-5.3.29-002" "REQ-31102-5.3.29-003"]
def freeNotification (content : Bytes) : Bool × Bytes := (true, content)

/-- ICE information is readable even with the security features of the UE or UICC enabled; the
terminal discovers the feature by selecting an ICE file, and enabling or disabling the display
keeps the contents. -/
structure Ice where
  content : List Bytes
  displayEnabled : Bool

@[req "REQ-31102-5.3.39-001"]
def readIce (_securityEnabled : Bool) (i : Ice) : List Bytes := i.content

@[req "REQ-31102-5.3.39-002"]
def iceSupported (files : List String) : Bool :=
  files.any fun f => f = "EF_ICE_DN" || f = "EF_ICE_FF" || f = "EF_ICE_graphics"

@[req "REQ-31102-5.3.39-003"]
def setIceDisplay (i : Ice) (on : Bool) : Ice := { i with displayEnabled := on }

theorem setIceDisplay_keeps (i : Ice) (b : Bool) : (setIceDisplay i b).content = i.content := rfl

/-! ## eCall (clause 5.3.40) -/

/-- The two numbers of an eCall only USIM: test and reconfiguration, in that order. -/
structure ECallOnly (α : Type) where
  test : α
  reconfiguration : α

@[req "REQ-31102-5.3.40.1-001" "REQ-31102-5.3.40.1-002" "REQ-31102-5.3.40.1-003"
  "REQ-31102-5.3.40.1-004"]
def ECallOnly.entries {α : Type} (e : ECallOnly α) : List α := [e.test, e.reconfiguration]

theorem ECallOnly.entries_two {α : Type} (e : ECallOnly α) : e.entries.length = 2 := rfl

/-- With normal calls too, the last two entries of the service dialling file are the eCall ones. -/
@[req "REQ-31102-5.3.40.2-001" "REQ-31102-5.3.40.2-002"]
def sdnWithECall {α : Type} (normal : List α) (e : ECallOnly α) : List α :=
  normal ++ e.entries

theorem sdnWithECall_last_two {α : Type} (n : List α) (e : ECallOnly α) :
    (sdnWithECall n e).drop n.length = [e.test, e.reconfiguration] := by
  simp [sdnWithECall, ECallOnly.entries]

/-- A change of eCall mode is notified with one of these REFRESH modes. -/
inductive RefreshMode where
  | initFileChange
  | initFullFileChange
  | uiccReset
  | usimReset
  | sessionReset
  deriving DecidableEq

@[req "REQ-31102-5.3.40.3-001" "REQ-31102-5.3.40.3-002" "REQ-31102-5.3.40.3-003"
  "REQ-31102-5.3.40.3-004"]
def eCallChangeModes : List RefreshMode :=
  [.initFileChange, .initFullFileChange, .uiccReset, .usimReset, .sessionReset]

@[req "REQ-31102-5.3.40.3-005" "REQ-31102-5.3.40.3-006"]
theorem eCallChangeModes_all (m : RefreshMode) : m ∈ eCallChangeModes := by
  cases m <;> simp [eCallChangeModes]

/-- Without the files readable, the ME uses the default eCall test URI. -/
@[req "REQ-31102-5.3.40.4-001"]
def eCallTestUri (fromFile : Option Bytes) (default : Bytes) : Bytes := fromFile.getD default

/-! ## IMS and PS data off (clauses 5.3.42, 5.3.44, 5.3.45) -/

/-- An ME supporting UICC access to IMS reads EF_UICCIARI before registering. -/
@[req "REQ-31102-5.3.42-001"]
def imsRegistrationSteps (uiccAccess : Bool) : List String :=
  if uiccAccess then ["read EF_UICCIARI", "register"] else ["register"]

theorem iari_read_before_registration : (imsRegistrationSteps true).head? = some "read EF_UICCIARI" :=
  rfl

/-- An ME supporting PS Data Off reads EF_3GPPPSDATAOFF and uses the service list of the
second file. -/
@[req "REQ-31102-5.3.44-001" "REQ-31102-5.3.45-001" "REQ-31102-5.3.45-002"]
def psDataOffList (meSupports : Bool) (serviceList : Option (List Bytes)) : Option (List Bytes) :=
  if meSupports then serviceList else none

/-! ## SUCI calculation by the USIM (clause 5.3.48) -/

inductive SuciContext where
  | nswo
  | suci
  deriving DecidableEq

/-- With 5G NSWO activated (service n°142) the NSWO context is used; otherwise the SUCI context,
for an IMSI type SUPI. -/
@[req "REQ-31102-5.3.48-001" "REQ-31102-5.3.48-002"]
def suciContext (ust : ServiceTable) : Option SuciContext :=
  if avail ust 142 then some .nswo else if !avail ust 130 then some .suci else none

theorem suciContext_nswo (ust : ServiceTable) (h : avail ust 142 = true) :
    suciContext ust = some .nswo := by
  simp [suciContext, h]

/-- The NAI of a SUCI: username from the SUCI without the home network identifier, realm from the
home network identifier, the NID between the service and the MNC parts. -/
structure SuciNai where
  username : Bytes
  realm : Bytes
  nid : Option Bytes

@[req "REQ-31102-5.3.48-003" "REQ-31102-5.3.48-004" "REQ-31102-5.3.48-005"
  "REQ-31102-5.3.48-006"]
def constructSuciNai (ust : ServiceTable) (suciWithoutHomeNetwork homeRealm : Bytes)
    (efNid meNid : Option Bytes) : SuciNai :=
  ⟨suciWithoutHomeNetwork, homeRealm, if avail ust 146 then efNid else meNid⟩

/-- Service n°127 announces control plane based steering of roaming in the Registration Accept. -/
@[req "REQ-31102-5.3.49-001"]
def registrationCarriesSor (ust : ServiceTable) (initialInVplmn : Bool) : Bool :=
  avail ust 127 && initialInVplmn

/-- An ME supporting non-seamless WLAN offload reads EF_5GNSWOCONF and follows its
indicator. -/
@[req "REQ-31102-5.3.53-001"]
def nswoFromConfig (meSupportsNswo : Bool) (indicator : UInt8) : Option NswoMethod :=
  if meSupportsNswo then some (nswoMethod indicator) else none

theorem nswoFromConfig_enabled : nswoFromConfig true 0x01 = some .fiveG := rfl

/-! ## Images and data download (clauses 5.4.2, 5.4.3) -/

/-- The ME reads EF_IMG to find the files holding the instances of the image. -/
@[req "REQ-31102-5.4.2-001"]
def imageInstances {F : Type} (efImg : List (Nat × F)) (image : Nat) : List F :=
  (efImg.filter (·.1 == image)).map (·.2)

/-- The message identifiers of EF_CBMID join the Cell Broadcast search list. -/
@[req "REQ-31102-5.4.3-001"]
def searchList (current efCbmid : List Nat) : List Nat := current ++ efCbmid

theorem searchList_includes (c e : List Nat) (x : Nat) (h : x ∈ e) : x ∈ searchList c e :=
  List.mem_append_right _ h

/-! ## USAT application pairing (clause 5.4.13) -/

/-- The first proactive command of a USIM with service n°102, at once after TERMINAL PROFILE,
asks the ME for its IMEI or IMEISV. -/
@[req "REQ-31102-5.4.13-001" "REQ-31102-5.4.13-002" "REQ-31102-5.4.13-003"]
def firstProactive (ust : ServiceTable) : Option String :=
  if avail ust 102 then some "PROVIDE LOCAL INFORMATION (IMEI/IMEISV)" else none

/-- The pairing decision: the IMEI must have been provided and be in the allowed list. -/
@[req "REQ-31102-5.4.13-004" "REQ-31102-5.4.13-005" "REQ-31102-5.4.13-006"]
def pairingStatus (ust : ServiceTable) (allowed : ImeiAllowList) (imei : Option Nat) : Sw :=
  if !avail ust 102 then .ok
  else
    match imei with
    | some i => if allowed.authorised i then .ok else .conditionsNotSatisfied
    | none => .conditionsNotSatisfied

theorem pairing_blocks_unknown (ust : ServiceTable) (l : ImeiAllowList)
    (h : avail ust 102 = true) : pairingStatus ust l none = .conditionsNotSatisfied := by
  simp [pairingStatus, h]

theorem pairing_blocks_unlisted (ust : ServiceTable) (l : ImeiAllowList) (i : Nat)
    (h : avail ust 102 = true) (u : l.authorised i = false) :
    pairingStatus ust l (some i) = .conditionsNotSatisfied := by
  simp [pairingStatus, h, u]

/-- If AUTHENTICATE ran before the pairing succeeded, the UICC may trigger a new attach with
REFRESH (3G session reset). -/
@[req "REQ-31102-5.4.13-007"]
def refreshNeeded (authenticatedBeforePairing : Bool) : Option RefreshMode :=
  if authenticatedBeforePairing then some .sessionReset else none

/-! ## MexE and WLAN procedures (clauses 5.5, 5.6) -/

/-- The ME reads the root public key and trusted certificate files to find the certificates. -/
@[req "REQ-31102-5.5-001" "REQ-31102-5.5.2-001" "REQ-31102-5.5.3-001" "REQ-31102-5.5.4-001"]
def certificateFiles {F : Type} (records : List (Nat × F)) : List F := records.map (·.2)

@[req "REQ-31102-5.5.5-001"]
def certificateData {F D : Type} (read : F → D) (records : List (Nat × F)) : List D :=
  (certificateFiles records).map read

/-- The WLAN selection reads the user, home and operator identifier lists and the priority
files; the user may change only the user controlled lists. -/
structure WlanLists where
  user : List Bytes
  home : List Bytes
  operator : List Bytes

@[req "REQ-31102-5.6.1-001" "REQ-31102-5.6.1-002"]
def WlanLists.userSet (l : WlanLists) (new : List Bytes) : WlanLists := { l with user := new }

theorem userSet_keeps_operator (l : WlanLists) (n : List Bytes) :
    (l.userSet n).operator = l.operator ∧ (l.userSet n).home = l.home := ⟨rfl, rfl⟩

@[req "REQ-31102-5.6.2-001" "REQ-31102-5.6.2-002"]
def wlanPlmnSelection (user operator : List Plmn) : List Plmn := user ++ operator

/-- Full authentication uses the pseudonym of EF_Pseudo if valid, fast re-authentication the
identity of EF_WRI. -/
@[req "REQ-31102-5.6.3-001" "REQ-31102-5.6.3-002"]
def wlanIdentity (pseudonym : Option Bytes) (permanent : Bytes) : Bytes :=
  pseudonym.getD permanent

@[req "REQ-31102-5.6.4-001" "REQ-31102-5.6.4-002"]
def reauthIdentity (efWri : Option Bytes) (fullIdentity : Bytes) : Bytes := efWri.getD fullIdentity

/-! ## CSG access control (clause 5.8) -/

/-- A list of the USIM takes precedence over the one in the non-volatile memory of the ME. -/
@[req "REQ-31102-5.8.1-002" "REQ-31102-5.8.1-004" "REQ-31102-5.8.1-006"
  "REQ-31102-5.8.3-006"]
def preferUsim {α : Type} (usim me : Option α) : Option α := usim <|> me

theorem preferUsim_first {α : Type} (a : α) (b : Option α) : preferUsim (some a) b = some a := rfl

@[req "REQ-31102-5.8.1-001" "REQ-31102-5.8.1-003"]
def csgCandidates (allowed operator : List (Fin (2 ^ 27))) : List (Fin (2 ^ 27)) :=
  allowed ++ operator

/-- Without service n°92 all available CSGs may be shown in manual selection; with it EF_AD and
the display indicators decide. -/
@[req "REQ-31102-5.8.1-005" "REQ-31102-5.8.1-007" "REQ-31102-5.8.3-005"
  "REQ-31102-5.8.3-007"]
def shownCsgs {C : Type} (ust : ServiceTable) (operatorOnly : Bool) (operator all : List C) :
    List C :=
  if avail ust 92 && operatorOnly then operator else all

theorem shownCsgs_unrestricted {C : Type} (ust : ServiceTable) (o : Bool) (a b : List C)
    (h : avail ust 92 = false) : shownCsgs ust o a b = b := by
  simp [shownCsgs, h]

/-- The CSG type and HNB name associated to a CSG ID are displayed when they exist. -/
@[req "REQ-31102-5.8.2-001" "REQ-31102-5.8.2-002" "REQ-31102-5.8.2-003"]
def csgTypeOf {T : Type} (allowed operator : Fin (2 ^ 27) → Option T) (id : Fin (2 ^ 27)) :
    Option T :=
  allowed id <|> operator id

@[req "REQ-31102-5.8.3-001" "REQ-31102-5.8.3-002" "REQ-31102-5.8.3-003"
  "REQ-31102-5.8.3-004"]
def hnbNameOf {N : Type} (allowed operator : Fin (2 ^ 27) → Option N) (id : Fin (2 ^ 27)) :
    Option N :=
  allowed id <|> operator id

/-! ## ProSe counters and reporting (clauses 5.9.7, 5.9.8) -/

/-- The USIM takes precedence over the ME for a group in both; the ME memory is used when the
file is full. -/
@[req "REQ-31102-5.9.7-001" "REQ-31102-5.9.7-002" "REQ-31102-5.9.8-001"]
def combineCounters {V : Type} (usim me : Nat → Option V) (group : Nat) : Option V :=
  usim group <|> me group

theorem combineCounters_usim {V : Type} (u m : Nat → Option V) (g : Nat) (v : V)
    (h : u g = some v) : combineCounters u m g = some v := by
  simp [combineCounters, h]

/-! ## ePDG selection and configured IMS files (clauses 5.10, 5.13) -/

/-- What the files say: configured but empty when both are empty, else their content; the home
and emergency files follow the same rule. -/
inductive EpdgConfig (I S : Type) where
  | configuredEmpty
  | configured (ids : List I) (selection : List S)

@[req "REQ-31102-5.10.1-002" "REQ-31102-5.10.2-002" "REQ-31102-5.10.3-001"]
def homeEpdgConfig {I S : Type} : List I → List S → EpdgConfig I S
  | [], [] => .configuredEmpty
  | ids, sel => .configured ids sel

@[req "REQ-31102-5.13.1-002" "REQ-31102-5.13.2-002" "REQ-31102-5.13.3-001"]
def emergencyEpdgConfig {I S : Type} (ids : List I) (sel : List S) : EpdgConfig I S :=
  homeEpdgConfig ids sel

@[req "REQ-31102-5.10.1-001" "REQ-31102-5.10.2-001"]
def homeEpdgCandidates {I : Type} (ids fqdnFromSelection : List I) : List I :=
  ids ++ fqdnFromSelection

@[req "REQ-31102-5.13.1-001" "REQ-31102-5.13.2-001"]
def emergencyEpdgCandidates {I : Type} (ids fqdnFromSelection : List I) : List I :=
  homeEpdgCandidates ids fqdnFromSelection

/-- The From Preferred, IMS and XCAP configuration and multi-device data of the USIM are used
when the ME reads them. -/
@[req "REQ-31102-5.13.4-001" "REQ-31102-5.13.5-001" "REQ-31102-5.13.5-002"
  "REQ-31102-5.13.6-001"]
def usimConfiguration {C : Type} (read : Bool) (usim me : C) : C := if read then usim else me

end FiveGLean.TS31102
