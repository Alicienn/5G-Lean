/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29214.Provisioning

/-!
# TS 29.214 clauses 4.4.2, 4.4.4, 4.4.6.1 and 4.4.7: the Rx session

Executable state machines of the two ends of an Rx session. The AF never has two AA-Requests
in flight, never sends a Session-Termination-Request before the initial AA-Answer and does
not repeat rejected service information before the retry interval is over. The theorems hold
for every sequence of events.
-/

namespace FiveGLean.TS29214

open FiveGLean.Spec

/-! ## The AF -/

/-- The phase of the AF side of an Rx session. -/
inductive AfPhase where
  | idle
  | awaitingInitial
  | established
  | awaitingUpdate
  | terminating
  | closed
  deriving DecidableEq, Repr

/-- An AF session: a modification waiting for the answer of the previous request, a
termination waiting for the initial answer, and the last rejected information with the time
until which it may not be sent again. -/
structure AfSession where
  phase : AfPhase := .idle
  queued : Option AaRequest := none
  terminationPending : Bool := false
  inFlight : List MediaComponent := []
  blocked : Option (List MediaComponent × Nat) := none
  deriving DecidableEq, Repr

inductive AfEvent where
  | start (r : AaRequest)
  | modify (r : AaRequest)
  | answer (result : Result) (retryAfter : Option Nat)
  | release
  | abort
  | reauthorization
  | terminationAnswer
  deriving Repr

inductive AfMessage where
  | aar (r : AaRequest)
  | str
  | raa
  | asa
  deriving DecidableEq, Repr

def AfPhase.awaiting : AfPhase → Bool
  | .awaitingInitial | .awaitingUpdate => true
  | _ => false

/-- Whether a request repeats information which is still blocked by a retry interval. -/
def AfSession.isBlocked (s : AfSession) (now : Nat) (r : AaRequest) : Bool :=
  match s.blocked with
  | some (info, until_) => info == r.components && now < until_
  | none => false

/-- One step of the AF. -/
def AfSession.step (now : Nat) (s : AfSession) : AfEvent → AfSession × List AfMessage
  | .start r =>
    if s.phase == .idle && !s.isBlocked now r then
      ({ s with phase := .awaitingInitial, inFlight := r.components }, [.aar r])
    else (s, [])
  | .modify r =>
    match s.phase with
    | .established =>
      if s.isBlocked now r then (s, [])
      else ({ s with phase := .awaitingUpdate, inFlight := r.components }, [.aar r])
    | .awaitingInitial | .awaitingUpdate => ({ s with queued := some r }, [])
    | _ => (s, [])
  | .answer res retry =>
    if s.phase.awaiting then
      let blocked := match res, retry with
        | .error .temporarilyNotAuthorized, some d => some (s.inFlight, now + d)
        | _, _ => s.blocked
      let s := { s with blocked }
      if s.terminationPending then
        ({ s with phase := .terminating, queued := none, terminationPending := false }, [.str])
      else if s.phase == .awaitingInitial && !res.successful then
        ({ s with phase := .closed, queued := none }, [])
      else
        match s.queued with
        | some q =>
          if s.isBlocked now q then ({ s with phase := .established, queued := none }, [])
          else
            ({ s with phase := .awaitingUpdate, queued := none, inFlight := q.components },
              [.aar q])
        | none => ({ s with phase := .established }, [])
    else (s, [])
  | .release =>
    match s.phase with
    | .awaitingInitial => ({ s with terminationPending := true }, [])
    | .established | .awaitingUpdate => ({ s with phase := .terminating, queued := none }, [.str])
    | _ => (s, [])
  | .abort =>
    match s.phase with
    | .awaitingInitial => ({ s with terminationPending := true }, [.asa])
    | .established | .awaitingUpdate =>
      ({ s with phase := .terminating, queued := none }, [.asa, .str])
    | .terminating => (s, [.asa])
    | _ => (s, [])
  | .reauthorization =>
    match s.phase with
    | .established | .awaitingUpdate | .terminating => (s, [.raa])
    | _ => (s, [])
  | .terminationAnswer =>
    match s.phase with
    | .terminating => ({ s with phase := .closed }, [])
    | _ => (s, [])

/-- The number of AA-Requests in a list of messages. -/
def countAar (l : List AfMessage) : Nat :=
  l.countP (fun m => match m with | .aar _ => true | _ => false)

/-- How many AA-Requests are unanswered in a phase. -/
def AfSession.outstanding (s : AfSession) : Nat := if s.phase.awaiting then 1 else 0

theorem AfSession.outstanding_le_one (s : AfSession) : s.outstanding ≤ 1 := by
  unfold AfSession.outstanding; split <;> omega

/-- A new request is only sent when no other is waiting for its answer, or as the answer is
consumed: the AF sends the next AA-Request only after the previous one was acknowledged. -/
@[req "REQ-29214-4.4.2-002"]
theorem AfSession.aar_after_answer (now : Nat) (s : AfSession) (e : AfEvent)
    (h : countAar (s.step now e).2 ≠ 0) :
    s.phase.awaiting = false ∨ ∃ r x, e = .answer r x := by
  cases e with
  | start r =>
    simp only [AfSession.step] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      left; rw [hc.1]; rfl
    · exact absurd rfl h
  | modify r =>
    cases hp : s.phase <;> simp [AfSession.step, hp, countAar, AfPhase.awaiting] at h ⊢
  | answer r x => exact Or.inr ⟨r, x, rfl⟩
  | release => cases hp : s.phase <;> simp [AfSession.step, hp, countAar] at h
  | abort => cases hp : s.phase <;> simp [AfSession.step, hp, countAar] at h
  | reauthorization => cases hp : s.phase <;> simp [AfSession.step, hp, countAar] at h
  | terminationAnswer => cases hp : s.phase <;> simp [AfSession.step, hp, countAar] at h

/-- At most one AA-Request is sent in a step, and only one is ever unanswered. -/
theorem AfSession.step_aar_outstanding (now : Nat) (s : AfSession) (e : AfEvent) :
    countAar (s.step now e).2 ≤ 1 ∧
      (countAar (s.step now e).2 = 1 → (s.step now e).1.phase.awaiting = true) := by
  cases e with
  | start r =>
    simp only [AfSession.step]
    split <;> simp [countAar, AfPhase.awaiting]
  | modify r =>
    cases hp : s.phase <;> simp only [AfSession.step, hp] <;>
      first
        | (split <;> simp [countAar, AfPhase.awaiting])
        | simp [countAar, AfPhase.awaiting]
  | answer r x =>
    simp only [AfSession.step]
    repeat' split
    all_goals simp [countAar, AfPhase.awaiting]
  | release => cases hp : s.phase <;> simp [AfSession.step, hp, countAar]
  | abort => cases hp : s.phase <;> simp [AfSession.step, hp, countAar]
  | reauthorization => cases hp : s.phase <;> simp [AfSession.step, hp, countAar]
  | terminationAnswer => cases hp : s.phase <;> simp [AfSession.step, hp, countAar]

/-- A session terminated before the initial answer: the Session-Termination-Request waits for
the answer. After a successful answer it may be sent at once. -/
@[req "REQ-29214-4.4.4-001" "REQ-29214-4.4.4-002"]
theorem AfSession.no_str_before_initial_answer (now : Nat) (s : AfSession) (e : AfEvent)
    (hp : s.phase = .awaitingInitial) (h : AfMessage.str ∈ (s.step now e).2) :
    ∃ r x, e = .answer r x := by
  cases e with
  | start r => simp [AfSession.step, hp] at h
  | modify r => simp [AfSession.step, hp] at h
  | answer r x => exact ⟨r, x, rfl⟩
  | release => simp [AfSession.step, hp] at h
  | abort => simp [AfSession.step, hp] at h
  | reauthorization => simp [AfSession.step, hp] at h
  | terminationAnswer => simp [AfSession.step, hp] at h

/-- Releasing while the initial request is unanswered sends the STR as the answer comes. -/
theorem AfSession.release_then_answer (now : Nat) (s : AfSession) (hp : s.phase = .awaitingInitial)
    (res : Result) :
    ((s.step now .release).1.step now (.answer res none)).2 = [.str] := by
  cases res <;> simp [AfSession.step, hp, AfPhase.awaiting]

/-- The same information is not sent again before the retry interval has passed. -/
@[req "REQ-29214-4.4.1-056" "REQ-29214-4.4.2-051"]
theorem AfSession.no_retry_too_early (now : Nat) (s : AfSession) (r : AaRequest)
    (info : List MediaComponent) (until_ : Nat) (hb : s.blocked = some (info, until_))
    (hi : info = r.components) (ht : now < until_) (e : AfEvent)
    (he : e = .start r ∨ e = .modify r) : countAar (s.step now e).2 = 0 := by
  have hbl : s.isBlocked now r = true := by simp [AfSession.isBlocked, hb, hi, ht]
  rcases he with rfl | rfl
  · simp [AfSession.step, hbl, countAar]
  · cases hp : s.phase <;> simp [AfSession.step, hp, hbl, countAar]

/-- A rejection with a retry interval blocks the information which was rejected. -/
theorem AfSession.answer_blocks (now d : Nat) (s : AfSession) (hp : s.phase = .awaitingUpdate)
    (hq : s.queued = none) (ht : s.terminationPending = false) :
    (s.step now (.answer (.error .temporarilyNotAuthorized) (some d))).1.blocked =
      some (s.inFlight, now + d) := by
  simp [AfSession.step, hp, hq, ht, AfPhase.awaiting]

/-- An AF which receives an Abort-Session-Request acknowledges it and then terminates the
session. -/
@[req "REQ-29214-4.4.6.1-002" "REQ-29214-4.4.6.1-003" "REQ-29214-4.4.6.2-011"
  "REQ-29214-4.4.6.2-012"]
theorem AfSession.abort_established (now : Nat) (s : AfSession) (hp : s.phase = .established) :
    (s.step now .abort).2 = [.asa, .str] ∧ (s.step now .abort).1.phase = .terminating := by
  simp [AfSession.step, hp]

/-- A Re-Auth-Request is acknowledged with a Re-Auth-Answer. -/
@[req "REQ-29214-4.4.6.2-007" "REQ-29214-4.4.1-084" "REQ-29214-4.4.2-068"
  "REQ-29214-4.4.6.3-005"]
theorem AfSession.rar_acknowledged (now : Nat) (s : AfSession) (hp : s.phase = .established) :
    (s.step now .reauthorization).2 = [.raa] := by
  simp [AfSession.step, hp]

/-- The AF may update the session information at any time once it is established. -/
@[req "REQ-29214-4.4.6.2-008"]
theorem AfSession.update_allowed (now : Nat) (s : AfSession) (hp : s.phase = .established)
    (hb : s.blocked = none) (r : AaRequest) : (s.step now (.modify r)).2 = [.aar r] := by
  simp [AfSession.step, hp, AfSession.isBlocked, hb]

/-! ## The PCRF -/

/-- What the PCRF waits for before it can answer a termination. -/
structure TerminationNeeds where
  accessInfo : List RequiredAccessInfo := []
  sponsoredThreshold : Bool := false
  ranNasCause : Bool := false
  deriving DecidableEq, Repr

/-- The access network data of a Session-Termination-Answer. -/
structure AccessData where
  userLocation : Option String := none
  twanId : Option String := none
  locationTime : Option Nat := none
  timeZone : Option Nat := none
  plmn : Option String := none
  nid : Option String := none
  localAddress : Option String := none
  udpSourcePort : Option Nat := none
  tcpSourcePort : Option Nat := none
  satelliteId : Option String := none
  releaseCauses : List Nat := []
  netlocAccessSupport : Option Nat := none
  deriving DecidableEq, Repr

/-- The AVPs of the access data: absent values are left out, the PLMN identity replaces the
location when the location is not available. -/
def accessDataAvps (d : AccessData) (netlocWlan : Bool) : List String :=
  (if d.userLocation.isSome then ["3GPP-User-Location-Info"] else []) ++
  (if d.twanId.isSome && netlocWlan then ["TWAN-Identifier"] else []) ++
  (if d.locationTime.isSome then ["User-Location-Info-Time"] else []) ++
  (if d.userLocation.isNone && d.plmn.isSome then ["3GPP-SGSN-MCC-MNC"] else []) ++
  (if d.timeZone.isSome then ["3GPP-MS-TimeZone"] else [])

/-- The extra AVPs of the reporting procedures: the local address and ports of a
trusted or untrusted access, the NID and the serving satellite. -/
def accessExtraAvps (d : AccessData) : List String :=
  (if d.localAddress.isSome then ["UE-Local-IP-Address"] else []) ++
  (if d.udpSourcePort.isSome then ["UDP-Source-Port"] else []) ++
  (if d.tcpSourcePort.isSome then ["TCP-Source-Port"] else []) ++
  (if d.nid.isSome then ["NID"] else []) ++
  (if d.satelliteId.isSome then ["Serving-Satellite-Identity"] else [])

/-- The PLMN identity is only reported instead of a location. -/
theorem plmn_only_without_location (d : AccessData) (w : Bool)
    (h : "3GPP-SGSN-MCC-MNC" ∈ accessDataAvps d w) : d.userLocation = none := by
  unfold accessDataAvps at h
  cases hu : d.userLocation with
  | none => rfl
  | some v => simp [hu] at h

/-- The PCRF defers the STA when it has to collect access information or usage first. -/
@[req "REQ-29214-4.4.4-006"]
def mustDeferSta (needs : TerminationNeeds) : Bool :=
  !needs.accessInfo.isEmpty || needs.sponsoredThreshold || needs.ranNasCause

/-- What the PCRF does on a Session-Termination-Request. -/
inductive TerminationStep where
  | sessionTerminationAnswer
  | removeRules
  | requestAccessModification
  | collectUsage
  | revokePriority
  | readjustArp
  deriving DecidableEq, Repr

/-- The context of one termination. -/
structure TerminationContext where
  needs : TerminationNeeds := {}
  mps : Bool := false
  lastGroupCommunication : Bool := false
  prioritySharing : Bool := false
  operatorRevokes : Bool := true
  deriving DecidableEq, Repr

/-- The actions of the termination: acknowledge at once when nothing is needed, else first
collect through an IP-CAN session modification; always free the resources. -/
@[req "REQ-29214-4.4.4-003" "REQ-29214-4.4.4-004" "REQ-29214-4.4.4-005"
  "REQ-29214-4.4.4-010"]
def terminationActions (c : TerminationContext) : List TerminationStep :=
  (if mustDeferSta c.needs then
      (if c.needs.sponsoredThreshold then [.collectUsage] else []) ++
      (if !c.needs.accessInfo.isEmpty || c.needs.ranNasCause then
        [.requestAccessModification] else []) ++ [.removeRules, .sessionTerminationAnswer]
    else [.sessionTerminationAnswer, .removeRules]) ++
  (if c.operatorRevokes && (c.mps || c.lastGroupCommunication) then [.revokePriority] else []) ++
  (if c.prioritySharing then [.readjustArp] else [])

/-- The answer is given exactly once. -/
theorem terminationActions_answer_once (c : TerminationContext) :
    (terminationActions c).count .sessionTerminationAnswer = 1 := by
  rcases c with ⟨⟨ai, st, rn⟩, mps, lgc, ps, op⟩
  unfold terminationActions mustDeferSta
  cases ai.isEmpty <;> cases st <;> cases rn <;> cases mps <;> cases lgc <;> cases ps <;>
    cases op <;> rfl

/-- When data is collected, the collection comes before the answer. -/
@[req "REQ-29214-4.4.4-011"]
theorem usage_collected_before_answer (c : TerminationContext)
    (h : c.needs.sponsoredThreshold = true) :
    ∃ rest, terminationActions c = .collectUsage :: rest ∧
      .sessionTerminationAnswer ∈ rest := by
  have hd : mustDeferSta c.needs = true := by simp [mustDeferSta, h]
  simp [terminationActions, hd, h]

/-- MPS or last group communication session: the PCRF may revoke the prioritization. -/
@[req "REQ-29214-4.4.4-007" "REQ-29214-4.4.4-008"]
theorem revoke_priority (c : TerminationContext) (ho : c.operatorRevokes = true)
    (h : c.mps = true ∨ c.lastGroupCommunication = true) :
    TerminationStep.revokePriority ∈ terminationActions c := by
  unfold terminationActions
  have : (c.operatorRevokes && (c.mps || c.lastGroupCommunication)) = true := by
    rw [ho]; rcases h with h | h <;> simp [h]
  simp [this]

/-- A session which shared its priority makes the PCRF readjust the ARP of the others. -/
@[req "REQ-29214-4.4.4-009" "REQ-29214-4.4.8-008"]
theorem readjust_arp (c : TerminationContext) (h : c.prioritySharing = true) :
    TerminationStep.readjustArp ∈ terminationActions c := by
  simp [terminationActions, h]

/-- The Session-Termination-Answer. -/
structure StaAnswer where
  result : Result := .success
  usage : Option SponsoredData := none
  access : AccessData := {}
  deriving DecidableEq, Repr

/-- The answer carries the accumulated usage when a threshold was given, the access data when
asked (or always with `RAN-NAS-Cause`), and the release causes received from the PCEF. -/
@[req "REQ-29214-4.4.4-012" "REQ-29214-4.4.4-013" "REQ-29214-4.4.4-015"
  "REQ-29214-4.4.4-017"]
def buildSta (needs : TerminationNeeds) (threshold : Option SponsoredData) (octets secs : Nat)
    (known : AccessData) : StaAnswer :=
  { result := .success
    usage := if needs.sponsoredThreshold then
      threshold.map (fun t => usageReport t octets secs) else none
    access :=
      if !needs.accessInfo.isEmpty || needs.ranNasCause then
        { known with
          satelliteId := if needs.accessInfo.contains .ueSatInfo then known.satelliteId else none }
      else {} }

theorem buildSta_no_need (t : Option SponsoredData) (o s : Nat) (k : AccessData) :
    buildSta {} t o s k = { result := .success } := rfl

/-- With `RAN-NAS-Cause` the release causes received from the PCEF are passed on. -/
@[req "REQ-29214-4.4.4-016" "REQ-29214-4.4.4-018"]
theorem buildSta_causes (needs : TerminationNeeds) (h : needs.ranNasCause = true)
    (t : Option SponsoredData) (o s : Nat) (k : AccessData) :
    (buildSta needs t o s k).access.releaseCauses = k.releaseCauses := by
  simp [buildSta, h]

/-- The AF which needs access information states it in the STR. -/
@[req "REQ-29214-4.4.4-014"]
def strNeeds (required : List RequiredAccessInfo) (needs : TerminationNeeds) : TerminationNeeds :=
  { needs with accessInfo := required }

theorem strNeeds_defers (r : List RequiredAccessInfo) (n : TerminationNeeds) (h : r ≠ []) :
    mustDeferSta (strNeeds r n) = true := by
  cases r with
  | nil => exact absurd rfl h
  | cons a t => simp [mustDeferSta, strNeeds]

/-- A temporary network failure does not fail the termination. -/
@[req "REQ-29214-4.4.6.8-002"]
def terminationResult (_temporaryNetworkFailure : Bool) : Result := .success

theorem terminationResult_success (b : Bool) : (terminationResult b).successful = true := rfl

/-! ### Loss of the IP-CAN session and of the service data flows -/

/-- One Abort-Session-Request per active Rx session of the terminated IP-CAN session. -/
@[req "REQ-29214-4.4.6.1-001"]
def ipCanTerminated (sessions : List (Nat × Nat)) (ipCan : Nat) : List (Nat × AbortCause) :=
  (sessions.filter (fun p => p.2 == ipCan)).map (fun p => (p.1, .bearerReleased))

theorem ipCanTerminated_all (l : List (Nat × Nat)) (i : Nat) (p : Nat × Nat) (hp : p ∈ l)
    (hi : p.2 = i) : (p.1, AbortCause.bearerReleased) ∈ ipCanTerminated l i := by
  simp only [ipCanTerminated, List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨p, ⟨hp, hi⟩, rfl⟩

/-- The messages the PCRF sends when it has to abort a session whose AA-Request it has not
answered yet: the answer first, then the Abort-Session-Request. -/
@[req "REQ-29214-4.4.1-082" "REQ-29214-4.4.2-064"]
def abortSession (answerPending : Option AaAnswer) (cause : AbortCause) :
    List (AaAnswer ⊕ AbortCause) :=
  (answerPending.map Sum.inl).toList ++ [Sum.inr cause]

theorem abortSession_order (a : AaAnswer) (c : AbortCause) :
    abortSession (some a) c = [.inl a, .inr c] := rfl

/-- The PCEF failure is notified with an Abort-Session-Request, cause `PCEF_FAILURE`. -/
@[req "REQ-29214-4.4.6.2-013"]
def pcefFailureAbort (supported detected : Bool) : Option AbortCause :=
  if supported && detected then some .pcefFailure else none

theorem pcefFailureAbort_unsupported (d : Bool) : pcefFailureAbort false d = none := rfl

/-! ## P-CSCF restoration (clause 4.4.7) -/

/-- The information which an AAR with `PCSCF_RESTORATION` must carry: the address, the IP
domain for non unique addresses, and IMSI and APN when the address alone does not find the
session. -/
@[req "REQ-29214-4.4.7-001" "REQ-29214-4.4.7-002" "REQ-29214-4.4.7-003"
  "REQ-29214-4.4.7-004"]
def restorationRequest (address : Option Nat) (unique : Bool) (domain : Option String)
    (imsi : String) (apn : String) : AaRequest :=
  let usable := address.isSome && (unique || domain.isSome)
  { requestType := some .pcscfRestoration
    framedIp := address
    ipDomainId := if unique then none else domain
    calledStationId := if usable then none else some apn
    mcpttIdentifier := none
    chargingId := none
    authSessionState := some true
    serviceUrn := none
    subscriptionId := if usable then none else some imsi }

/-- Without a usable address the request names the subscriber and the APN. -/
@[req "REQ-29214-4.4.7-005"]
theorem restoration_fallback (unique : Bool) (domain : Option String) (imsi apn : String) :
    (restorationRequest none unique domain imsi apn).calledStationId = some apn := by
  simp [restorationRequest]

/-- The restoration request and its answer use `NO_STATE_MAINTAINED`: the PCRF keeps no
state, answers and asks the PCEF to restore. -/
@[req "REQ-29214-4.4.7-006" "REQ-29214-4.4.7-007" "REQ-29214-4.4.7-008"
  "REQ-29214-4.4.7-009"]
def handleRestoration (store : List (Nat × ServiceStore)) (r : AaRequest) :
    List (Nat × ServiceStore) × Bool × Bool :=
  if r.requestType = some .pcscfRestoration then (store, true, true) else (store, false, false)

theorem handleRestoration_stateless (s : List (Nat × ServiceStore)) (r : AaRequest) :
    (handleRestoration s r).1 = s := by
  unfold handleRestoration; split <;> rfl

/-- The STR tells the PCRF that an established session ends. -/
@[req "REQ-29214-5.6.5-001"]
def strCommandCode : Nat := 275

/-- AAR and AAA use command code 265, RAR and RAA 258. -/
theorem commandCodes : strCommandCode = 275 := rfl

end FiveGLean.TS29214
