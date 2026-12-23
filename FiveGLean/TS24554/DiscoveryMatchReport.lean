/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.DiscoveryAnnounce

/-!
# TS 24.554 clauses 6.2.8 to 6.2.10: match reports

After a match on PC5 the UE reports the code to the 5G DDNMF, which checks it and returns
the identity behind it. Open, restricted model A and restricted model B differ in the
matched code, the supervising timer and the checks. MIC verification (TS 33.503) is an
input.
-/

namespace FiveGLean.TS24554.Discovery

inductive ReportKind where
  | openDiscovery | restrictedA | restrictedB
  deriving Repr, DecidableEq

/-! ## The UTC-based counter -/

/-- A candidate counter: the 27 most significant bits of the lower layer time, one chosen
bit, and the 4 least significant bits received over PC5. -/
def counterCandidate (time : BitVec 32) (lsb : BitVec 4) (bit : BitVec 1) : BitVec 32 :=
  (time.extractLsb' 5 27 ++ bit ++ lsb)

def distance (a b : BitVec 32) : Nat := max a.toNat b.toNat - min a.toNat b.toNat

/-- The candidate nearest to the time provided by the lower layers. -/
@[req "REQ-24554-6.2.8.2-008" "REQ-24554-6.2.8.2-009" "REQ-24554-6.2.8.2-010"
  "REQ-24554-6.2.8.2-011"]
def reportCounter (time : BitVec 32) (lsb : BitVec 4) : BitVec 32 :=
  let a := counterCandidate time lsb 0
  let b := counterCandidate time lsb 1
  if distance a time ≤ distance b time then a else b

@[req "REQ-24554-6.2.9.2-010" "REQ-24554-6.2.9.2-011" "REQ-24554-6.2.10.2-010"
  "REQ-24554-6.2.10.2-011"]
theorem reportCounter_lsb (time : BitVec 32) (lsb : BitVec 4) :
    (reportCounter time lsb).extractLsb' 0 4 = lsb := by
  unfold reportCounter counterCandidate
  dsimp only
  split <;> bv_decide

@[req "REQ-24554-6.2.10.2-012"]
theorem reportCounter_nearest (time : BitVec 32) (lsb : BitVec 4) (bit : BitVec 1) :
    distance (reportCounter time lsb) time ≤ distance (counterCandidate time lsb bit) time := by
  have h : bit = 0 ∨ bit = 1 := by
    revert bit; decide
  unfold reportCounter
  dsimp only
  split <;> rcases h with rfl | rfl <;> omega

/-! ## Initiation -/

structure MatchEvent where
  kind : ReportKind
  requestStillInPlace : Bool := true
  lowerLayerInfo : Bool := true
  /-- T5064, T5066 or T5070 of the matching filter has not expired. -/
  filterTimerRunning : Bool := true
  authorisedInPlmn : Bool := true
  deriving Repr, DecidableEq

/-- The preconditions of a match report. -/
@[req "REQ-24554-6.2.8.1-001" "REQ-24554-6.2.8.2-001" "REQ-24554-6.2.8.2-002"
  "REQ-24554-6.2.8.2-003"]
def mayReport (m : MatchEvent) : Bool :=
  m.requestStillInPlace && m.lowerLayerInfo && m.filterTimerRunning && m.authorisedInPlmn

@[req "REQ-24554-6.2.8.2-004" "REQ-24554-6.2.8.2-005" "REQ-24554-6.2.9.1-001"
  "REQ-24554-6.2.9.2-001"]
theorem expired_filter_no_report (m : MatchEvent) (h : m.filterTimerRunning = false) :
    mayReport m = false := by simp [mayReport, h]

@[req "REQ-24554-6.2.9.2-002" "REQ-24554-6.2.9.2-003" "REQ-24554-6.2.9.2-004"
  "REQ-24554-6.2.9.2-005"]
theorem report_needs_request (m : MatchEvent) (h : mayReport m = true) :
    m.requestStillInPlace = true ∧ m.lowerLayerInfo = true ∧ m.authorisedInPlmn = true := by
  simp [mayReport] at h
  exact ⟨h.1.1.1, h.1.1.2, h.2⟩

@[req "REQ-24554-6.2.10.1-001" "REQ-24554-6.2.10.2-001" "REQ-24554-6.2.10.2-002"
  "REQ-24554-6.2.10.2-003"]
def mayReportModelB (m : MatchEvent) : Bool := mayReport m

@[req "REQ-24554-6.2.10.2-004" "REQ-24554-6.2.10.2-005"]
theorem modelB_needs_timer (m : MatchEvent) (h : m.filterTimerRunning = false) :
    mayReportModelB m = false := expired_filter_no_report m h

structure MatchReport where
  kind : ReportKind
  transaction : Nat
  /-- The whole discovery message (open) or the matched code (restricted). -/
  code : List UInt8
  counter : BitVec 32
  rpauid : Option Nat := none
  proseId : Option Nat := none
  monitoredPlmn : Option Nat := none
  visitedPlmn : Option Nat := none
  metadataWanted : Bool := false
  /-- The message and counter for the MIC check are sent (always for open discovery). -/
  micIncluded : Bool := true
  deriving Repr, DecidableEq

@[req "REQ-24554-6.2.8.2-006" "REQ-24554-6.2.8.2-007" "REQ-24554-6.2.8.2-012"
  "REQ-24554-6.2.8.2-013"]
def openReport (transaction : Nat) (message : List UInt8) (time : BitVec 32) (lsb : BitVec 4)
    (monitored : Nat) (roamingIn : Option Nat) (metadata : Bool) : MatchReport :=
  { kind := .openDiscovery, transaction, code := message, counter := reportCounter time lsb,
    monitoredPlmn := some monitored, visitedPlmn := roamingIn, metadataWanted := metadata }

@[req "REQ-24554-6.2.8.2-014" "REQ-24554-6.2.9.2-006" "REQ-24554-6.2.9.2-007"
  "REQ-24554-6.2.9.2-008"]
def restrictedReport (kind : ReportKind) (transaction rpauid proseId : Nat) (code : List UInt8)
    (time : BitVec 32) (lsb : BitVec 4) (micCheck : Bool) : MatchReport :=
  { kind, transaction, code, counter := reportCounter time lsb, rpauid := some rpauid,
    proseId := some proseId, micIncluded := micCheck }

@[req "REQ-24554-6.2.9.2-009" "REQ-24554-6.2.10.2-006" "REQ-24554-6.2.10.2-007"
  "REQ-24554-6.2.10.2-008"]
theorem restrictedReport_fields (k : ReportKind) (t r p : Nat) (c : List UInt8)
    (time : BitVec 32) (lsb : BitVec 4) (m : Bool) :
    (restrictedReport k t r p c time lsb m).rpauid = some r ∧
    (restrictedReport k t r p c time lsb m).proseId = some p := ⟨rfl, rfl⟩

@[req "REQ-24554-6.2.10.2-009"]
theorem restrictedReport_kind (k : ReportKind) (t r p : Nat) (c : List UInt8)
    (time : BitVec 32) (lsb : BitVec 4) (m : Bool) :
    (restrictedReport k t r p c time lsb m).kind = k := rfl

/-! ## The DDNMF -/

/-- Where an application code is registered. -/
inductive CodeScope where
  | plmnSpecific (plmn : Nat) | countrySpecific (mcc : Nat) | global
  deriving Repr, DecidableEq

structure ReportDdnmf where
  ownPlmn : Nat
  ownMcc : Nat
  ueContext : Bool := true
  /-- The PLMN inside an open application code. -/
  codePlmn : List UInt8 → Nat
  scopeOf : List UInt8 → CodeScope := fun _ => .global
  mayBeSentOn : List UInt8 → Option Nat → Bool := fun _ _ => true
  /-- The identity mapped to a code, or the target of the matching filter. -/
  lookup : List UInt8 → Option Nat
  micValid : MatchReport → Bool := fun _ => true
  counterValid : BitVec 32 → Bool := fun _ => true
  ueAuthorised : Bool := true

def causeUnknownCode : Nat := 4
def causeInvalidMic : Nat := 5
def causeInvalidCounter : Nat := 6
def causeInvalidMatch : Nat := 16

/-- Whether the DDNMF has a MIC to check. -/
def checksMic (r : MatchReport) : Bool := r.kind == .openDiscovery || r.micIncluded

inductive OpenRoute where
  /-- Forwarded with the procedures of TS 29.555. -/
  | peerDdnmf
  | handleHere
  deriving Repr, DecidableEq

/-- A code of another PLMN goes to that DDNMF. -/
@[req "REQ-24554-6.2.8.3-001" "REQ-24554-6.2.8.3-002" "REQ-24554-6.2.8.3-003"
  "REQ-24554-6.2.8.3-004"]
def routeOpen (d : ReportDdnmf) (r : MatchReport) : OpenRoute :=
  if d.codePlmn r.code != d.ownPlmn then .peerDdnmf else .handleHere

/-- Whether this DDNMF's databases hold the code: PLMN-specific codes of its PLMN,
country-specific ones of its country, and global ones. -/
@[req "REQ-24554-6.2.8.3-006" "REQ-24554-6.2.8.3-007" "REQ-24554-6.2.8.3-008"
  "REQ-24554-6.2.8.3-009"]
def inDatabase (d : ReportDdnmf) (r : MatchReport) : Bool :=
  match d.scopeOf r.code with
  | .plmnSpecific p => p == d.ownPlmn
  | .countrySpecific m => m == d.ownMcc
  | .global => true

@[req "REQ-24554-6.2.8.3-010"]
theorem global_in_database (d : ReportDdnmf) (r : MatchReport) (h : d.scopeOf r.code = .global) :
    inDatabase d r = true := by simp [inDatabase, h]

/-- The checks of a report; `none` means accept. -/
@[req "REQ-24554-6.2.8.3-005" "REQ-24554-6.2.8.3-011" "REQ-24554-6.2.8.3-012"
  "REQ-24554-6.2.8.5-001"]
def reportRefusal (d : ReportDdnmf) (r : MatchReport) : Option Nat :=
  if r.kind != .openDiscovery && !d.ueContext then some causeInvalidMatch
  else if !d.ueAuthorised then some causeUeAuthorization
  else if (d.lookup r.code).isNone then
    some (if r.kind = .openDiscovery then causeUnknownCode else causeInvalidMatch)
  else if r.kind = .openDiscovery && (!inDatabase d r || !d.mayBeSentOn r.code r.monitoredPlmn)
  then some causeUnknownCode
  else if checksMic r && !d.micValid r then some causeInvalidMic
  else if checksMic r && !d.counterValid r.counter then some causeInvalidCounter
  else none

@[req "REQ-24554-6.2.8.5-002" "REQ-24554-6.2.8.5-003" "REQ-24554-6.2.8.5-004"
  "REQ-24554-6.2.9.3-001"]
theorem accepted_report (d : ReportDdnmf) (r : MatchReport) (h : reportRefusal d r = none) :
    d.ueAuthorised = true ∧ (d.lookup r.code).isSome = true ∧
    (checksMic r = true → d.micValid r = true ∧ d.counterValid r.counter = true) := by
  unfold reportRefusal at h
  obtain ⟨_, h⟩ := ite_some_eq_none h
  obtain ⟨h2, h⟩ := ite_some_eq_none h
  obtain ⟨h3, h⟩ := ite_some_eq_none h
  obtain ⟨_, h⟩ := ite_some_eq_none h
  obtain ⟨h5, h⟩ := ite_some_eq_none h
  obtain ⟨h6, _⟩ := ite_some_eq_none h
  refine ⟨by simpa using h2, ?_, fun c => ?_⟩
  · simpa [Option.isSome_iff_ne_none] using h3
  · simp [c] at h5 h6
    exact ⟨h5, h6⟩

@[req "REQ-24554-6.2.9.3-002" "REQ-24554-6.2.9.3-003" "REQ-24554-6.2.9.3-004"
  "REQ-24554-6.2.9.3-005"]
theorem accepted_restricted_has_context (d : ReportDdnmf) (r : MatchReport)
    (h : reportRefusal d r = none) (k : r.kind ≠ .openDiscovery) : d.ueContext = true := by
  unfold reportRefusal at h
  repeat' split at h
  all_goals try contradiction
  simp_all

@[req "REQ-24554-6.2.9.5-001" "REQ-24554-6.2.10.5-001"]
theorem no_context_refused (d : ReportDdnmf) (r : MatchReport) (h : d.ueContext = false)
    (k : r.kind ≠ .openDiscovery) : reportRefusal d r = some causeInvalidMatch := by
  simp [reportRefusal, h, k]

@[req "REQ-24554-6.2.9.5-002" "REQ-24554-6.2.10.5-002"]
theorem unmatched_refused (d : ReportDdnmf) (r : MatchReport) (c : d.ueContext = true)
    (a : d.ueAuthorised = true) (h : d.lookup r.code = none) (k : r.kind ≠ .openDiscovery) :
    reportRefusal d r = some causeInvalidMatch := by simp [reportRefusal, c, a, h, k]

@[req "REQ-24554-6.2.9.5-003" "REQ-24554-6.2.9.5-004" "REQ-24554-6.2.10.5-003"
  "REQ-24554-6.2.10.5-004"]
theorem accepted_mic_counter (d : ReportDdnmf) (r : MatchReport) (h : reportRefusal d r = none)
    (k : checksMic r = true) : d.micValid r = true ∧ d.counterValid r.counter = true :=
  (accepted_report d r h).2.2 k

@[req "REQ-24554-6.2.9.5-005" "REQ-24554-6.2.10.5-005"]
theorem unauthorised_refused (d : ReportDdnmf) (r : MatchReport) (c : d.ueContext = true)
    (h : d.ueAuthorised = false) : reportRefusal d r = some causeUeAuthorization := by
  simp [reportRefusal, c, h]

structure ReportAck where
  transaction : Nat
  identity : Nat
  /-- T5072 or T5076. -/
  validity : Nat
  /-- T5074 or T5077. -/
  refresh : Option Nat
  currentTime : Nat
  metadata : Option (List UInt8)
  metadataMask : Option (List UInt8)
  deriving Repr, DecidableEq

inductive ReportResponse where
  | ack (a : ReportAck)
  | reject (transaction cause : Nat)
  deriving Repr, DecidableEq

structure AckValues where
  validity : Nat := 60
  refresh : Nat := 30
  time : Nat := 0
  metadata : Option (List UInt8) := none
  mask : Option (List UInt8) := none
  deriving Repr, DecidableEq

/-- The acknowledgement: the identity, its validity, the refresh timer (for restricted
discovery only when a MIC was sent), the time, and metadata if asked for (open and model
A) or if there is any (model B). -/
@[req "REQ-24554-6.2.8.3-013" "REQ-24554-6.2.8.3-014" "REQ-24554-6.2.8.3-015"
  "REQ-24554-6.2.8.3-016"]
def handleReport (d : ReportDdnmf) (r : MatchReport) (v : AckValues) : ReportResponse :=
  match reportRefusal d r, d.lookup r.code with
  | none, some i =>
    .ack { transaction := r.transaction, identity := i, validity := v.validity,
           refresh := if checksMic r then some v.refresh else none, currentTime := v.time,
           metadata := if r.kind != .restrictedB && !r.metadataWanted then none else v.metadata,
           metadataMask :=
             if r.kind = .openDiscovery && r.metadataWanted then v.mask else none }
  | c, _ => .reject r.transaction (c.getD causeInvalidMatch)

@[req "REQ-24554-6.2.8.3-017" "REQ-24554-6.2.8.3-018" "REQ-24554-6.2.9.3-007"
  "REQ-24554-6.2.9.3-012"]
theorem handleReport_ack (d : ReportDdnmf) (r : MatchReport) (v : AckValues) (a : ReportAck)
    (h : handleReport d r v = .ack a) :
    a.transaction = r.transaction ∧
    a.refresh = (if checksMic r then some v.refresh else none) ∧ a.currentTime = v.time ∧
    d.lookup r.code = some a.identity := by
  unfold handleReport at h
  split at h
  · cases h
    exact ⟨rfl, rfl, rfl, by assumption⟩
  · cases h

@[req "REQ-24554-6.2.9.3-006" "REQ-24554-6.2.9.3-008" "REQ-24554-6.2.9.3-009"
  "REQ-24554-6.2.9.3-010"]
theorem handleReport_validity (d : ReportDdnmf) (r : MatchReport) (v : AckValues)
    (a : ReportAck) (h : handleReport d r v = .ack a) : a.validity = v.validity := by
  unfold handleReport at h
  split at h
  · cases h; rfl
  · cases h

@[req "REQ-24554-6.2.8.3-019" "REQ-24554-6.2.9.3-013"]
theorem metadata_needs_flag (d : ReportDdnmf) (r : MatchReport) (v : AckValues) (a : ReportAck)
    (h : handleReport d r v = .ack a) (k : r.kind ≠ .restrictedB)
    (n : r.metadataWanted = false) : a.metadata = none ∧ a.metadataMask = none := by
  unfold handleReport at h
  split at h
  · cases h; simp [k, n]
  · cases h

/-- Without a MIC check there is no match report refresh timer. -/
@[req "REQ-24554-6.2.9.3-011" "REQ-24554-6.2.10.3-011"]
theorem refresh_needs_mic (d : ReportDdnmf) (r : MatchReport) (v : AckValues) (a : ReportAck)
    (h : handleReport d r v = .ack a) (n : checksMic r = false) : a.refresh = none := by
  simp [(handleReport_ack d r v a h).2.1, n]

/-- The DDNMF of the announcing or discoveree UE may be told about the match. -/
@[req "REQ-24554-6.2.9.3-014" "REQ-24554-6.2.10.3-014"]
def informsPeer (targetHomePlmn ownPlmn : Nat) (operatorChoice : Bool) : Bool :=
  targetHomePlmn != ownPlmn && operatorChoice

@[req "REQ-24554-6.2.10.3-001" "REQ-24554-6.2.10.3-002" "REQ-24554-6.2.10.3-003"
  "REQ-24554-6.2.10.3-004"]
def modelBAnswer (d : ReportDdnmf) (r : MatchReport) (v : AckValues) : ReportResponse :=
  handleReport d r v

@[req "REQ-24554-6.2.10.3-005" "REQ-24554-6.2.10.3-006" "REQ-24554-6.2.10.3-007"
  "REQ-24554-6.2.10.3-008"]
theorem modelBAnswer_identity (d : ReportDdnmf) (r : MatchReport) (v : AckValues)
    (a : ReportAck) (h : modelBAnswer d r v = .ack a) :
    a.transaction = r.transaction ∧ d.lookup r.code = some a.identity :=
  ⟨(handleReport_ack d r v a h).1, (handleReport_ack d r v a h).2.2.2⟩

@[req "REQ-24554-6.2.10.3-009" "REQ-24554-6.2.10.3-010" "REQ-24554-6.2.10.3-012"]
theorem modelBAnswer_timers (d : ReportDdnmf) (r : MatchReport) (v : AckValues) (a : ReportAck)
    (h : modelBAnswer d r v = .ack a) :
    a.validity = v.validity ∧ a.refresh = (if checksMic r then some v.refresh else none) ∧
    a.currentTime = v.time :=
  ⟨handleReport_validity d r v a h, (handleReport_ack d r v a h).2.1,
   (handleReport_ack d r v a h).2.2.1⟩

@[req "REQ-24554-6.2.10.3-013"]
theorem modelB_metadata (d : ReportDdnmf) (r : MatchReport) (v : AckValues) (a : ReportAck)
    (h : modelBAnswer d r v = .ack a) (k : r.kind = .restrictedB) : a.metadata = v.metadata := by
  unfold modelBAnswer handleReport at h
  split at h
  · cases h; simp [k]
  · cases h

/-! ## Completion by the UE -/

structure Mapping where
  code : List UInt8
  identity : Nat
  validity : Nat
  refresh : Option Nat
  mask : Option (List UInt8)
  deriving Repr, DecidableEq

structure UeReports where
  pending : Option MatchReport := none
  mappings : List Mapping := []
  clock : Nat := 0
  deriving Repr, DecidableEq

/-- A matching acknowledgement stores the mapping, replacing any older one of the same
identity, starts its timers and updates the clock; others are discarded. -/
@[req "REQ-24554-6.2.8.4-001" "REQ-24554-6.2.8.4-002" "REQ-24554-6.2.8.4-003"
  "REQ-24554-6.2.8.4-004"]
def onReportAck (u : UeReports) (a : ReportAck) : UeReports :=
  match u.pending with
  | some p =>
    if a.transaction = p.transaction then
      { pending := none, clock := a.currentTime,
        mappings := ⟨p.code, a.identity, a.validity, a.refresh, a.metadataMask⟩ ::
          u.mappings.filter (·.identity != a.identity) }
    else u
  | none => u

@[req "REQ-24554-6.2.8.4-005" "REQ-24554-6.2.9.4-001" "REQ-24554-6.2.9.4-002"
  "REQ-24554-6.2.9.4-003"]
theorem onReportAck_other (u : UeReports) (p : MatchReport) (a : ReportAck)
    (h : u.pending = some p) (n : a.transaction ≠ p.transaction) : onReportAck u a = u := by
  simp [onReportAck, h, n]

@[req "REQ-24554-6.2.10.4-001" "REQ-24554-6.2.10.4-002" "REQ-24554-6.2.10.4-003"]
theorem one_mapping_per_identity (u : UeReports) (p : MatchReport) (a : ReportAck)
    (h : u.pending = some p) (t : a.transaction = p.transaction) :
    ∀ m ∈ (onReportAck u a).mappings, m.identity = a.identity → m.code = p.code := by
  intro m hm e
  simp [onReportAck, h, t] at hm
  rcases hm with rfl | ⟨_, n⟩
  · rfl
  · exact absurd e n

/-- A cause #5 rejection for the pending report makes the UE drop it (the code is then
treated as unverified). -/
@[req "REQ-24554-6.2.8.4-006" "REQ-24554-6.2.9.4-004" "REQ-24554-6.2.10.4-004"]
def onInvalidMic (u : UeReports) (transaction cause : Nat) : UeReports :=
  match u.pending with
  | some p =>
    if transaction = p.transaction ∧ cause = causeInvalidMic then
      { u with pending := none, mappings := u.mappings.filter (·.code != p.code) }
    else u
  | none => u

/-- A successful report gives the UE the identity behind the code, stored locally. -/
@[req "REQ-24554-6.2.8.1-002" "REQ-24554-6.2.9.1-002" "REQ-24554-6.2.10.1-002"]
theorem report_yields_identity (u : UeReports) (p : MatchReport) (a : ReportAck)
    (h : u.pending = some p) (t : a.transaction = p.transaction) :
    ∃ m ∈ (onReportAck u a).mappings, m.identity = a.identity ∧ m.code = p.code := by
  refine ⟨⟨p.code, a.identity, a.validity, a.refresh, a.metadataMask⟩, ?_, rfl, rfl⟩
  simp [onReportAck, h, t]

/-! ## Abnormal cases -/

/-- The report is retransmitted only while the filter's timer runs; a PLMN change aborts
it. -/
@[req "REQ-24554-6.2.8.6.1-001" "REQ-24554-6.2.8.6.1-002" "REQ-24554-6.2.8.6.1-003"
  "REQ-24554-6.2.9.6.1-001"]
def reportRecovery (a : Abnormal) (filterTimerRunning : Bool) : Option Recovery :=
  match a with
  | .noResponse => if filterTimerRunning then some .retransmit else none
  | .plmnChange => none
  | x => some (recover x)

@[req "REQ-24554-6.2.9.6.1-002" "REQ-24554-6.2.10.6.1-001" "REQ-24554-6.2.10.6.1-002"]
theorem no_retransmit_after_expiry : reportRecovery .noResponse false = none := rfl

end FiveGLean.TS24554.Discovery
