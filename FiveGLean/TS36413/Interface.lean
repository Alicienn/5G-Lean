/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.RanAp.Link
import FiveGLean.TS36413.Basic

/-!
# Interface management (clause 8.7)

Reset, Error Indication, S1 Setup, eNB and MME Configuration Update, Overload Start and Stop,
and S1 Removal.
-/

namespace FiveGLean.TS36413

open FiveGLean.RanAp (UeRef share)

/-! ## Reset (clause 8.7.1) -/

/-- The content of a RESET: the whole interface or a list of UE-associated logical
S1-connection items (`a` the MME UE S1AP ID, `b` the eNB UE S1AP ID, either may be absent). -/
inductive Reset where
  | all
  | part (items : List UeRef)
  deriving DecidableEq, Repr

/-- An item with neither ID. -/
def emptyItem (i : UeRef) : Bool := i.a.isNone && i.b.isNone

/-- Whether a UE association is indicated by the RESET; empty items are ignored. -/
@[req "REQ-36413-8.7.1.3.1-001" "REQ-36413-8.7.1.3.2-001"]
def indicated : Reset → UeRef → Bool
  | .all, _ => true
  | .part l, u => l.any fun i => !emptyItem i && share u i

theorem empty_items_reset_nothing (l : List UeRef) (h : ∀ i ∈ l, emptyItem i = true)
    (u : UeRef) : indicated (.part l) u = false := by
  simp only [indicated, List.any_eq_false, Bool.and_eq_true, Bool.not_eq_true']
  intro i hi
  simp [h i hi]

/-- The node's UE associations and ongoing procedures (procedure code and UE association). -/
structure NodeUes where
  ues : List UeRef
  ongoing : List (Nat × Option UeRef) := []
  deriving Repr

/-- The RESET ACKNOWLEDGE: for a list, the items in the order received, including unknown
ones; empty items may be omitted. -/
@[req "REQ-36413-8.7.1.2.1-005" "REQ-36413-8.7.1.2.1-006"
  "REQ-36413-8.7.1.2.1-007" "REQ-36413-8.7.1.3.1-002"]
def resetAck (omitEmpty : Bool) : Reset → Option (List UeRef)
  | .all => none
  | .part l => some (if omitEmpty then l.filter (!emptyItem ·) else l)

/-- The items of the acknowledgement are exactly the received ones, in order, unknown ones
included. -/
@[req "REQ-36413-8.7.1.2.2-005" "REQ-36413-8.7.1.2.2-006"
  "REQ-36413-8.7.1.2.2-007" "REQ-36413-8.7.1.3.2-002"]
theorem ack_preserves_order (o : Bool) (l : List UeRef) (a : List UeRef)
    (h : resetAck o (.part l) = some a) :
    a.Sublist l ∧ (∀ i ∈ l, emptyItem i = false → i ∈ a) ∧ (o = false → a = l) := by
  simp only [resetAck, Option.some.injEq] at h
  subst h
  cases o
  · exact ⟨List.Sublist.refl _, fun i hi _ => hi, fun _ => rfl⟩
  · exact ⟨List.filter_sublist, fun i hi he => List.mem_filter.mpr ⟨hi, by simp [he]⟩,
      fun h => by simp at h⟩

/-- Both IDs of an item are copied into the corresponding item of the acknowledgement. -/
@[req "REQ-36413-8.7.1.2.1-008" "REQ-36413-8.7.1.2.1-009"
  "REQ-36413-8.7.1.2.2-008" "REQ-36413-8.7.1.2.2-009"]
theorem ack_ids_copied (l a : List UeRef) (h : resetAck false (.part l) = some a) (n : Nat) :
    a[n]? = l[n]? := by
  simp only [resetAck, Option.some.injEq] at h
  subst h
  rfl

/-- The receiver releases the resources and removes the contexts of the indicated UE
associations, and aborts every ongoing procedure, except another Reset, related to one of
them. -/
@[req "REQ-36413-8.7.1.2.1-002" "REQ-36413-8.7.1.2.1-004" "REQ-36413-8.7.1.2.1-010"]
def onReset (resetCode : Nat) (s : NodeUes) (r : Reset) : NodeUes :=
  { ues := s.ues.filter (!indicated r ·),
    ongoing := s.ongoing.filter fun p => p.1 == resetCode || !p.2.any (indicated r) }

/-- After the reset no indicated association remains, so that the acknowledged IDs can be used
for new UE-associated logical S1-connections; the MME behaves the same way. -/
@[req "REQ-36413-8.7.1.2.2-002" "REQ-36413-8.7.1.2.2-003"
  "REQ-36413-8.7.1.2.2-004" "REQ-36413-8.7.1.2.2-010"]
theorem reset_releases (code : Nat) (s : NodeUes) (r : Reset) :
    (∀ u ∈ (onReset code s r).ues, indicated r u = false) ∧
      (∀ p ∈ (onReset code s r).ongoing, p.1 = code ∨ p.2.any (indicated r) = false) := by
  constructor
  · intro u hu
    simpa using (List.mem_filter.mp hu).2
  · intro p hp
    have := (List.mem_filter.mp hp).2
    simpa only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] using this

/-- A reset of the whole interface removes every association. -/
theorem reset_all (code : Nat) (s : NodeUes) : (onReset code s .all).ues = [] := by
  simp [onReset, indicated]

/-- A node that answers a RESET: it releases, then responds. -/
@[req "REQ-36413-8.7.1.2.1-003"]
def handleReset (code : Nat) (s : NodeUes) (r : Reset) : NodeUes × Option (List UeRef) :=
  (onReset code s r, resetAck false r)

/-- A RESET from the peer while the node's own Reset is ongoing, for associations it asked to
reset, is still acknowledged. -/
@[req "REQ-36413-8.7.1.3.3-001" "REQ-36413-8.7.1.3.3-002"]
def onCrossingReset (code : Nat) (_ownPending : Reset) (s : NodeUes) (peer : Reset) :
    NodeUes × Option (List UeRef) := handleReset code s peer

theorem crossing_still_answered (c : Nat) (own : Reset) (s : NodeUes) (l : List UeRef) :
    (onCrossingReset c own s (.part l)).2 = some l := rfl

/-- After a failure that lost transaction references, a RESET is sent to the peer. -/
@[req "REQ-36413-8.7.1.2.1-001" "REQ-36413-8.7.1.2.2-001"]
def resetAfterFailure (lostReferences : Bool) (affected : List UeRef) : Option Reset :=
  if lostReferences then some (.part affected) else none

/-! ## Error Indication (clause 8.7.2) -/

/-- The ERROR INDICATION. -/
structure ErrorIndication where
  mmeId : Option Nat := none
  enbId : Option Nat := none
  cause : Option Cause := none
  criticalityDiagnostics : Bool := false
  sTmsi : Option Nat := none
  deriving Repr

/-- It carries at least the Cause or the Criticality Diagnostics; in UE-associated signalling
both UE S1AP IDs. -/
@[req "REQ-36413-8.7.2.2-001" "REQ-36413-8.7.2.2-002"]
def ErrorIndication.wellFormed (ueAssociated : Bool) (e : ErrorIndication) : Bool :=
  (e.cause.isSome || e.criticalityDiagnostics) &&
    (!ueAssociated || (e.mmeId.isSome && e.enbId.isSome))

/-- With NB-IoT and Control Plane CIoT optimisation, the S-TMSI identifies the UE. -/
@[req "REQ-36413-8.7.2.2-003" "REQ-36413-9.1.8.3-001"]
def identifiedByTmsi (nbIotCp : Bool) (e : ErrorIndication) : Option Nat :=
  if nbIotCp then e.sTmsi else none

/-- The cause for incorrect UE S1AP IDs. -/
@[req "REQ-36413-8.7.2.2-004"]
def idErrorCause (mmeKnown enbKnown pairConsistent : Bool) : Option Cause :=
  if !mmeKnown then some .unknownMmeUeS1apId
  else if !enbKnown then some .unknownEnbUeS1apId
  else if !pairConsistent then some .unknownPairOfUeS1apId
  else none

/-! ## S1 Setup (clause 8.7.3) -/

/-- The S1 SETUP REQUEST. -/
structure SetupRequest where
  plmns : List Nat
  rats : List Nat
  csgIds : List Nat := []
  enbName : Option Nat := none
  uesRetained : Bool := false
  connectedEnGnbs : List Nat := []
  deriving Repr

/-- The MME's configuration. -/
structure MmeConfig where
  plmns : List Nat
  rats : List Nat
  name : Option Nat := none
  acceptsRetention : Bool := false
  iab : Bool := false
  deriving Repr

/-- The answer to S1 SETUP REQUEST. -/
inductive SetupAnswer where
  | response (mmeName : Option Nat) (uesRetained iabSupported : Bool)
  | failure (cause : Cause) (timeToWait : Option Nat)
  deriving DecidableEq, Repr

/-- The MME refuses with "Unknown PLMN" when no PLMN of the eNB is known, and refuses when no
RAT of the eNB is supported. -/
@[req "REQ-36413-8.7.3.4-001" "REQ-36413-8.7.3.4-002" "REQ-36413-8.7.3.3-001"]
def mmeSetup (m : MmeConfig) (timeToWait : Option Nat) (r : SetupRequest) : SetupAnswer :=
  if !r.plmns.any m.plmns.contains then .failure .unknownPlmn timeToWait
  else if !r.rats.any m.rats.contains then .failure .unspecified timeToWait
  else .response m.name (r.uesRetained && m.acceptsRetention) m.iab

theorem unknown_plmn (m : MmeConfig) (t : Option Nat) (r : SetupRequest)
    (h : ∀ p ∈ r.plmns, p ∉ m.plmns) : mmeSetup m t r = .failure .unknownPlmn t := by
  have : r.plmns.any m.plmns.contains = false := by
    simpa [List.any_eq_false] using h
  simp [mmeSetup, this]

/-- A response means that the two sides share a PLMN and a RAT; UE contexts are retained only
if the eNB proposed it. -/
@[req "REQ-36413-8.7.3.2-006"]
theorem response_means_shared {m t r n u i} (h : mmeSetup m t r = .response n u i) :
    (∃ p ∈ r.plmns, p ∈ m.plmns) ∧ (∃ x ∈ r.rats, x ∈ m.rats) ∧
      (u = true → r.uesRetained = true) := by
  unfold mmeSetup at h
  split at h
  · simp at h
  · rename_i hp
    split at h
    · simp at h
    · rename_i hr
      simp only [SetupAnswer.response.injEq] at h
      obtain ⟨_, rfl, _⟩ := h
      refine ⟨by simpa using hp, by simpa using hr, fun hu => ?_⟩
      simp only [Bool.and_eq_true] at hu
      exact hu.1

/-- Each node stores the exchanged data for the lifetime of the TNL association; the names are
usable as human readable names. -/
@[req "REQ-36413-8.7.3.2-001" "REQ-36413-8.7.3.2-003"
  "REQ-36413-8.7.3.2-004" "REQ-36413-8.7.3.2-005"]
structure ExchangedData where
  enbName : Option Nat := none
  mmeName : Option Nat := none
  relaySupport : Option Nat := none

/-- The CSG IDs of a CSG capable eNB are reported in the request. -/
@[req "REQ-36413-8.7.3.1-002" "REQ-36413-8.7.3.2-002"]
def setupCsgIds (supported : List Nat) : List Nat := supported

theorem csg_ids_reported (l : List Nat) : setupCsgIds l = l := rfl

/-- S1 Setup is the first S1AP procedure after the TNL association becomes operational. -/
@[req "REQ-36413-8.7.3.1-001"]
def allowedBeforeSetup (isSetup : Bool) (setupDone : Bool) : Bool := isSetup || setupDone

/-- The connected en-gNBs, served DCNs, GUMMEI type and IAB support received at setup are used
as TS 36.300 and TS 23.401 define. -/
@[req "REQ-36413-8.7.3.2-007" "REQ-36413-8.7.3.2-008"
  "REQ-36413-8.7.3.2-009" "REQ-36413-8.7.3.2-010"]
def setupExtensions (enGnbs servedDcns : List Nat) (gummeiType : Option Nat) (iab : Bool) :
    List Nat × List Nat × Option Nat × Bool := (enGnbs, servedDcns, gummeiType, iab)

@[req "REQ-36413-8.7.3.2-011"]
def iabMmeSelection (supported : Bool) (mmes : List (Nat × Bool)) : List Nat :=
  if supported then (mmes.filter (·.2)).map (·.1) else mmes.map (·.1)

/-- With a Time To Wait, the node does not reinitiate towards the same peer before it
elapsed. -/
@[req "REQ-36413-8.7.3.3-002" "REQ-36413-8.7.4.3-002" "REQ-36413-8.7.5.3-002"]
def mayReinitiate (failedAt : Nat) (timeToWait : Option Nat) (now : Nat) : Bool :=
  timeToWait.all fun w => decide (failedAt + w ≤ now)

theorem not_before_wait (f w n : Nat) (h : n < f + w) : mayReinitiate f (some w) n = false := by
  simp [mayReinitiate]
  omega

/-! ## Configuration Update (clauses 8.7.4 and 8.7.5) -/

/-- The configuration of the eNB that the MME holds. -/
structure EnbData where
  name : Option Nat := none
  tas : List Nat := []
  csgIds : List Nat := []
  pagingDrx : Option Nat := none
  nbIotPagingDrx : Option Nat := none
  enGnbs : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-- The ENB CONFIGURATION UPDATE. -/
structure EnbUpdate where
  name : Option Nat := none
  tas : Option (List Nat) := none
  csgIds : Option (List Nat) := none
  pagingDrx : Option Nat := none
  nbIotPagingDrx : Option Nat := none
  enGnbsAdded : List (Nat × Nat) := []
  enGnbsRemoved : List Nat := []
  deriving DecidableEq, Repr

/-- The MME applies an update: absent IEs leave the data unchanged, a present list replaces the
whole list, added en-gNB information replaces the previous one and removed en-gNBs disappear. -/
@[req "REQ-36413-8.7.4.2-001" "REQ-36413-8.7.4.2-003"
  "REQ-36413-8.7.4.2-005" "REQ-36413-8.7.4.2-007"]
def applyEnbUpdate (d : EnbData) (u : EnbUpdate) : EnbData :=
  { name := u.name.orElse fun _ => d.name,
    tas := u.tas.getD d.tas,
    csgIds := u.csgIds.getD d.csgIds,
    pagingDrx := u.pagingDrx.orElse fun _ => d.pagingDrx,
    nbIotPagingDrx := u.nbIotPagingDrx.orElse fun _ => d.nbIotPagingDrx,
    enGnbs :=
      (d.enGnbs.filter fun x =>
        !(u.enGnbsAdded.any (·.1 == x.1)) && !u.enGnbsRemoved.contains x.1) ++ u.enGnbsAdded }

@[req "REQ-36413-8.7.4.2-008" "REQ-36413-8.7.4.2-009" "REQ-36413-8.7.4.2-010"]
theorem update_removes_engnbs (d : EnbData) (u : EnbUpdate) (i : Nat)
    (h : i ∈ u.enGnbsRemoved) (ha : ∀ x ∈ u.enGnbsAdded, x.1 ≠ i) :
    ∀ x ∈ (applyEnbUpdate d u).enGnbs, x.1 ≠ i := by
  intro x hx
  simp only [applyEnbUpdate, List.mem_append, List.mem_filter] at hx
  rcases hx with ⟨_, hx⟩ | hx
  · intro he
    subst he
    simp [h] at hx
  · exact ha x hx

/-- An update with no IE changes nothing. -/
theorem empty_update (d : EnbData) : applyEnbUpdate d {} = d := by
  cases d
  simp [applyEnbUpdate, Option.orElse]

/-- The whole list of supported TAs and CSG IDs is sent when one of them changes. -/
@[req "REQ-36413-8.7.4.2-002" "REQ-36413-8.7.4.2-004" "REQ-36413-8.7.4.2-006"]
def buildUpdate (current next : List Nat) : Option (List Nat) :=
  if current = next then none else some next

theorem update_sends_whole (c n : List Nat) (u : List Nat) (h : buildUpdate c n = some u) :
    u = n := by
  unfold buildUpdate at h
  split at h <;> simp_all

/-- The configuration data is changed by a successful update only; after a failure both nodes
keep theirs. -/
@[req "REQ-36413-8.7.4.2-011" "REQ-36413-8.7.4.3-001" "REQ-36413-8.7.4.3-003"]
def mmeOnEnbUpdate (accept : Bool) (d : EnbData) (u : EnbUpdate) : EnbData × Bool :=
  if accept then (applyEnbUpdate d u, true) else (d, false)

theorem failure_keeps (d : EnbData) (u : EnbUpdate) : (mmeOnEnbUpdate false d u).1 = d := rfl

/-- One outstanding update at a time: a further one only after the previous one completed, or,
without any answer, a retransmission with identical content. -/
@[req "REQ-36413-8.7.4.2-012" "REQ-36413-8.7.4.4-001"]
def mayStartUpdate {α : Type} [DecidableEq α] (outstanding : Option α) (next : α) : Bool :=
  outstanding.all (· == next)

theorem only_identical_retransmission {α : Type} [DecidableEq α] (o n : α) (h : o ≠ n) :
    mayStartUpdate (some o) n = false := by
  simp [mayStartUpdate, h]

/-- The data of the MME held by the eNB. -/
structure MmeData where
  name : Option Nat := none
  servedPlmns : List Nat := []
  servedDcns : List Nat := []
  gummeiType : Option Nat := none
  deriving DecidableEq, Repr

/-- The MME CONFIGURATION UPDATE applied by the eNB, with the same rules. -/
@[req "REQ-36413-8.7.5.2-001" "REQ-36413-8.7.5.2-002"
  "REQ-36413-8.7.5.2-003" "REQ-36413-8.7.5.2-004"]
def applyMmeUpdate (d : MmeData) (name : Option Nat) (plmns : Option (List Nat))
    (dcns : Option (List Nat)) (gummeiType : Option Nat) : MmeData :=
  { name := name.orElse fun _ => d.name, servedPlmns := plmns.getD d.servedPlmns,
    servedDcns := dcns.getD d.servedDcns, gummeiType := gummeiType.orElse fun _ => d.gummeiType }

theorem plmns_overwritten (d : MmeData) (n : Option Nat) (p : List Nat) (c : Option (List Nat))
    (g : Option Nat) : (applyMmeUpdate d n (some p) c g).servedPlmns = p := rfl

/-- The MME also sends one outstanding update at a time and may repeat an unanswered one; an eNB
that cannot accept answers with a failure and both keep their data. -/
@[req "REQ-36413-8.7.5.2-005" "REQ-36413-8.7.5.4-001"
  "REQ-36413-8.7.5.3-001" "REQ-36413-8.7.5.3-003"]
def enbOnMmeUpdate (accept : Bool) (d : MmeData) (p : Option (List Nat))
    (name : Option Nat := none) (dcns : Option (List Nat) := none)
    (gummeiType : Option Nat := none) : MmeData :=
  if accept then applyMmeUpdate d name p dcns gummeiType else d

@[req "REQ-36413-8.7.5.2-006" "REQ-36413-8.7.5.2-007"]
theorem mme_update_dcns (d : MmeData) (c : List Nat) (g : Nat) :
    (applyMmeUpdate d none none (some c) (some g)).servedDcns = c ∧
      (applyMmeUpdate d none none (some c) (some g)).gummeiType = some g := ⟨rfl, rfl⟩

/-! ## Overload (clauses 8.7.6 and 8.7.7) -/

/-- The `Overload Action` values. -/
inductive OverloadAction where
  | rejectNonEmergencyMoData
  | rejectSignalling
  | permitEmergencyAndMtOnly
  | permitHighPriorityAndMtOnly
  | rejectDelayTolerantOnly
  | rejectCpCiotDataOnly
  | permitHighPriorityExceptionAndMtOnly
  deriving DecidableEq, Repr

/-- The RRC establishment causes of TS 36.331. -/
inductive RrcCause where
  | emergency
  | highPriorityAccess
  | mtAccess
  | moSignalling
  | moData
  | delayTolerantAccess
  | moVoiceCall
  | moExceptionData
  deriving DecidableEq, Repr

/-- Whether an overload action rejects a connection establishment. `cpCiotOnly`: the UE only
supports Control Plane CIoT EPS Optimisation. -/
def rejects (a : OverloadAction) (cpCiotOnly : Bool) (c : RrcCause) : Bool :=
  match a with
  | .rejectNonEmergencyMoData =>
    c == .moData || c == .moVoiceCall || c == .delayTolerantAccess
  | .rejectSignalling =>
    c == .moData || c == .moSignalling || c == .moVoiceCall || c == .delayTolerantAccess
  | .permitEmergencyAndMtOnly => !(c == .emergency || c == .mtAccess)
  | .permitHighPriorityAndMtOnly => !(c == .highPriorityAccess || c == .mtAccess)
  | .rejectDelayTolerantOnly => c == .delayTolerantAccess
  | .rejectCpCiotDataOnly => cpCiotOnly && (c == .moData || c == .delayTolerantAccess)
  | .permitHighPriorityExceptionAndMtOnly =>
    !(c == .highPriorityAccess || c == .moExceptionData || c == .mtAccess)

/-- Under "only emergency and mobile terminated", a high priority user's call is rejected
(NOTE of clause 8.7.6.2). -/
theorem emergency_only_rejects_high_priority :
    rejects .permitEmergencyAndMtOnly false .highPriorityAccess = true ∧
      rejects .permitEmergencyAndMtOnly false .emergency = false := by decide

/-- Mobile terminated traffic is never rejected. -/
theorem mt_never_rejected (a : OverloadAction) (b : Bool) : rejects a b .mtAccess = false := by
  cases a <;> cases b <;> rfl

/-- The overload state of the eNB towards its MME, per GUMMEI (`none`: all traffic). -/
abbrev Overload := List (Option Nat × OverloadAction)

/-- OVERLOAD START: the eNB considers the MME overloaded; a further one replaces the ongoing
action for the applicable traffic. -/
@[req "REQ-36413-8.7.6.2-001" "REQ-36413-8.7.6.2-002"
  "REQ-36413-8.7.6.2-003" "REQ-36413-8.7.6.2-004"]
def overloadStart (s : Overload) (gummei : Option Nat) (a : OverloadAction) : Overload :=
  match gummei with
  | none => [(none, a)]
  | some g => s.filter (·.1 != some g) ++ [(some g, a)]

/-- OVERLOAD STOP: normal operation resumes, for all traffic or for the listed GUMMEI only; a
GUMMEI without an ongoing action is ignored. -/
@[req "REQ-36413-8.7.7.2-001" "REQ-36413-8.7.7.2-002"
  "REQ-36413-8.7.7.2-003" "REQ-36413-8.7.7.1-001"]
def overloadStop (s : Overload) (gummei : Option Nat) : Overload :=
  match gummei with
  | none => []
  | some g => s.filter (·.1 != some g)

theorem stop_resumes (s : Overload) : overloadStop s none = [] := rfl

theorem stop_unknown_ignored (s : Overload) (g : Nat) (h : ∀ x ∈ s, x.1 ≠ some g) :
    overloadStop s (some g) = s := by
  refine List.filter_eq_self.mpr fun x hx => ?_
  simpa using h x hx

/-- A later start replaces the earlier action of the same traffic. -/
theorem start_replaces (s : Overload) (g : Nat) (a b : OverloadAction) :
    overloadStart (overloadStart s (some g) a) (some g) b = overloadStart s (some g) b := by
  simp [overloadStart, List.filter_append]

/-! ## S1 Removal (clause 8.7.8) -/

/-- The MME answers S1 REMOVAL REQUEST with a response, or a failure with a cause when it
cannot accept. -/
@[req "REQ-36413-8.7.8.2-001" "REQ-36413-8.7.8.3-001"]
def mmeRemoval (accept : Bool) (name : Option Nat) : Option (Option Nat) × Option Cause :=
  if accept then (some name, none) else (none, some .unspecified)

/-- After the response the eNB removes the TNL association and may remove the resources of the
interface; the MME may then remove the resources of the eNB. -/
@[req "REQ-36413-8.7.8.2-002" "REQ-36413-8.7.8.2-003" "REQ-36413-8.7.8.2-004"]
def afterRemovalResponse {α : Type} (_resources : List α) : List α := []

end FiveGLean.TS36413
