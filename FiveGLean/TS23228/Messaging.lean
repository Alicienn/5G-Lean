/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.Redirection

/-!
# TS 23.228 clauses 5.14 to 5.17: MRF services, number translation, messaging and refresh

Media Resource Function interactions, E.164 translation before HSS queries, immediate and
session based IMS messaging with its size limits, and session refresh.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-! ## 5.14 and 5.15 -/

/-- The uses of MRFC/MRFP resources: ad hoc sessions initiated by the UE directly, service
control for multiparty sessions, announcements and transcoding, and services also configured
over Ut. -/
@[req "REQ-23228-5.14.1-001" "REQ-23228-5.14.2-001" "REQ-23228-5.14.3-001"]
inductive MrfUse where
  | directFromUe | serviceControl | withUt
  deriving DecidableEq, Repr

/-- A transcoding request identifies the systems that need it and reserves MRFP resources; the MRFC
grants it unless resources are lacking, supporting offer/answer (RFC 3264). -/
structure TranscodingRequest where
  systems : String × String
  resources : Nat
  offer : List String
  deriving DecidableEq, Repr

@[req "REQ-23228-5.14.4-001" "REQ-23228-5.14.4-002" "REQ-23228-5.14.4-003"]
def mrfcGrant (free : Nat) (supported : String → Bool) (r : TranscodingRequest) :
    Option (List String) :=
  if r.resources ≤ free then some (r.offer.filter supported) else none

theorem granted_unless_resources_lacking (f : Nat) (s : String → Bool) (r : TranscodingRequest)
    (h : r.resources ≤ f) : (mrfcGrant f s r).isSome = true := by
  simp [mrfcGrant, h]

theorem answer_within_offer (f : Nat) (s : String → Bool) (r : TranscodingRequest)
    (a : List String) (h : mrfcGrant f s r = some a) : ∀ x ∈ a, x ∈ r.offer := by
  unfold mrfcGrant at h
  split at h
  · obtain rfl := Option.some.inj h
    intro x hx
    exact (List.mem_filter.1 hx).1
  · exact absurd h (by simp)

/-- An E.164 number in a `user=phone` SIP URI is converted to TEL form before the HSS or SLF query;
on failure transit functionality or a BGCF may route it. -/
@[req "REQ-23228-5.15.0-001" "REQ-23228-5.15.0-002"]
def icscfLookup (hssKnows : String → Bool) (transit : Option String) (number : String) :
    Option String :=
  let tel := "tel:" ++ number
  if hssKnows tel then some tel else transit

/-! ## 5.16.1: immediate messaging -/

/-- A MESSAGE request: content type and length. -/
structure ImMessage where
  contentType : String
  length : Nat
  recipient : String
  deriving DecidableEq, Repr

/-- Users exchange immediate messages of any multimedia type, restricted by operator policy and
user preferences: pictures, video and sound clips in access specific formats. -/
@[req "REQ-23228-5.16.1.1.0-001" "REQ-23228-5.16.1.1.0-002" "REQ-23228-5.16.1.1.0-003"]
structure MessagePolicy where
  acceptedTypes : String → Bool
  maxBytes : Nat
  /-- MESSAGE requests are held for an unreachable user with that service. -/
  holdForUnreachable : Bool := false

/-- A message above the size limit of MESSAGE goes by other means. -/
@[req "REQ-23228-5.16.1.1.0-004"]
def deliveryMeans (limit : Nat) (m : ImMessage) : String :=
  if limit < m.length then "other means" else "MESSAGE"

/-- The network may refuse an oversized terminating MESSAGE, saying it is too large. -/
@[req "REQ-23228-5.16.1.1.0-005" "REQ-23228-5.16.1.1.1-001" "REQ-23228-5.16.1.1.1-003"]
def screenMessage (p : MessagePolicy) (m : ImMessage) : Except Nat ImMessage :=
  if p.maxBytes < m.length then .error 413
  else if !p.acceptedTypes m.contentType then .error 415
  else .ok m

theorem oversized_refused (p : MessagePolicy) (m : ImMessage) (h : p.maxBytes < m.length) :
    screenMessage p m = .error 413 := by
  simp [screenMessage, h]

theorem passed_within_limits (p : MessagePolicy) (m n : ImMessage)
    (h : screenMessage p m = .ok n) : n = m ∧ m.length ≤ p.maxBytes := by
  unfold screenMessage at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · exact ⟨(Except.ok.inj h).symm, by omega⟩

/-- The request may be routed to an AS; a user's blocking service drops messages that match its
criteria and the AS answers with an error. -/
@[req "REQ-23228-5.16.1.1.1-002" "REQ-23228-5.16.1.1.1-004" "REQ-23228-5.16.1.1.1-005"
  "REQ-23228-5.16.1.1.1-006"]
def asMessageService (blocks : ImMessage → Bool) (m : ImMessage) : Except Nat ImMessage :=
  if blocks m then .error 403 else .ok m

theorem blocked_gets_error (b : ImMessage → Bool) (m : ImMessage) (h : b m = true) :
    asMessageService b m = .error 403 := by
  simp [asMessageService, h]

/-- To an unregistered user the request is screened by the same policy; a user with a holding
service has it kept by the AS and delivered when reachable. -/
inductive Unregistered where
  | rejected (code : Nat) | held | forwarded
  deriving DecidableEq, Repr

@[req "REQ-23228-5.16.1.1.2-001" "REQ-23228-5.16.1.1.2-002" "REQ-23228-5.16.1.1.2-003"
  "REQ-23228-5.16.1.1.2-004"]
def toUnregistered (p : MessagePolicy) (viaAs : Bool) (m : ImMessage) : Unregistered :=
  match screenMessage p m with
  | .error c => .rejected c
  | .ok _ => if p.holdForUnreachable then .held else if viaAs then .forwarded else .rejected 480

theorem held_when_service_active (p : MessagePolicy) (v : Bool) (m n : ImMessage)
    (h : screenMessage p m = .ok n) (hh : p.holdForUnreachable = true) :
    toUnregistered p v m = .held := by
  simp [toUnregistered, h, hh]

/-- One immediate message to many recipients: addressed to a PSI, the hosting AS creates a message
per group member; the user's AS creates one per intended recipient. -/
@[req "REQ-23228-5.16.1.2-001" "REQ-23228-5.16.1.2-002" "REQ-23228-5.16.1.2-003"]
def fanOut (recipients : List String) (m : ImMessage) : List ImMessage :=
  recipients.map fun r => { m with recipient := r }

theorem every_recipient_gets_one (r : List String) (m : ImMessage) (x : String) (h : x ∈ r) :
    ∃ n ∈ fanOut r m, n.recipient = x ∧ n.length = m.length :=
  ⟨{ m with recipient := x }, List.mem_map.2 ⟨x, h, rfl⟩, rfl, rfl⟩

/-! ## 5.16.2: session based messaging -/

/-- A messaging session: it has a messaging media component, maybe others; the invited UE hosts
the message session over a reliable connection-oriented transport, on a general purpose or
dedicated bearer, end to end or through intermediate nodes. -/
@[req "REQ-23228-5.16.2.1-002" "REQ-23228-5.16.2.1-003" "REQ-23228-5.16.2.1-004"
  "REQ-23228-5.16.2.1-005"]
structure MessagingSession where
  host : String
  otherMedia : List String := []
  transport : String := "TCP"
  dedicatedBearer : Bool := false
  intermediates : List String := []
  deriving DecidableEq, Repr

def MessagingSession.media (s : MessagingSession) : List String := "message" :: s.otherMedia

theorem messaging_component_present (s : MessagingSession) : "message" ∈ s.media :=
  List.mem_cons_self

/-- Session based messaging uses the ordinary IMS routing, security and service control. -/
@[req "REQ-23228-5.16.2.1-001" "REQ-23228-5.16.2.1-006"]
def messagingDelivery (path : List String) (s : MessagingSession) : List String :=
  path ++ s.intermediates

/-- The functionality: per message, content and size based charging, operator policy on size and
content, maximum size indication, messaging alone or with other media. -/
@[req "REQ-23228-5.16.2.1-007" "REQ-23228-5.16.2.1-008" "REQ-23228-5.16.2.1-009"
  "REQ-23228-5.16.2.1-010"]
structure MessagingCapabilities where
  chargePerMessage : Bool := false
  chargeByContent : Bool := false
  policyOnSize : Bool := true
  indicatesMaximum : Bool := true
  deriving DecidableEq, Repr

@[req "REQ-23228-5.16.2.1-011" "REQ-23228-5.16.2.1-012"]
def messagingOnly (s : MessagingSession) : Bool := s.otherMedia.isEmpty

/-- Charging on content, type or number of messages needs an intermediate messaging AS that
inspects signalling and messages; it may also charge by time or volume. -/
@[req "REQ-23228-5.16.2.1-013" "REQ-23228-5.16.2.1-014"]
def needsIntermediate (c : MessagingCapabilities) : Bool :=
  c.chargePerMessage || c.chargeByContent

theorem content_charging_needs_as (c : MessagingCapabilities) (h : c.chargeByContent = true) :
    needsIntermediate c = true := by
  simp [needsIntermediate, h]

/-- Users exchange messages in a session, with any multimedia content subject to policy. -/
@[req "REQ-23228-5.16.2.2.0-001" "REQ-23228-5.16.2.2.0-002" "REQ-23228-5.16.2.2.0-003"]
def sessionContentAllowed (p : String → Bool) (contentType : String) : Bool := p contentType

/-! ### Maximum message sizes -/

/-- The indications of the maximum message size each side accepts to receive: in the SDP offer of
UE#1 and in the 200 OK of the other side. -/
structure SizeLimits where
  offerer : Option Nat := none
  answerer : Option Nat := none
  deriving DecidableEq, Repr

/-- Messages within the session stay within the limit of the receiver. -/
@[req "REQ-23228-5.16.2.2.1-001" "REQ-23228-5.16.2.2.1-002" "REQ-23228-5.16.2.2.1-003"]
def maySend (l : SizeLimits) (fromOfferer : Bool) (size : Nat) : Bool :=
  (if fromOfferer then l.answerer else l.offerer).all (size ≤ ·)

theorem within_receiver_limit (l : SizeLimits) (n s : Nat) (h : l.answerer = some n)
    (hm : maySend l true s = true) : s ≤ n := by
  simpa [maySend, h] using hm

/-- A multiparty conference is controlled by an MRFC/MRFP or IMS AS, which may be co-located, and
later participants invite at any time; offer and 200 OK carry the maximum sizes. -/
@[req "REQ-23228-5.16.2.2.2-001" "REQ-23228-5.16.2.2.2-002" "REQ-23228-5.16.2.2.2-003"
  "REQ-23228-5.16.2.2.2-005"]
structure Conference where
  controller : String
  colocatedAs : Bool := false
  hostLimit : Option Nat := none
  participants : List (String × Option Nat) := []
  deriving Repr

@[req "REQ-23228-5.16.2.2.2-004" "REQ-23228-5.16.2.2.2-006" "REQ-23228-5.16.2.2.2-007"]
def Conference.join (c : Conference) (who : String) (limit : Option Nat) (logicAllows : Bool) :
    Conference :=
  if logicAllows then { c with participants := c.participants ++ [(who, limit)] } else c

/-- Messages go between participants through the MRFC/MRFP or AS, within the limits of the
sender and of the host of the PSI. -/
@[req "REQ-23228-5.16.2.2.2-008" "REQ-23228-5.16.2.2.2-009"]
def Conference.relay (c : Conference) (size : Nat) : List String :=
  if c.hostLimit.all (size ≤ ·) then
    (c.participants.filter fun p => p.2.all (size ≤ ·)).map (·.1)
  else []

theorem relayed_within_limit (c : Conference) (s : Nat) (n : String) (h : n ∈ c.relay s) :
    ∃ p ∈ c.participants, p.1 = n ∧ p.2.all (s ≤ ·) = true := by
  unfold Conference.relay at h
  split at h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    have := List.mem_filter.1 hp
    exact ⟨p, this.1, rfl, this.2⟩
  · exact absurd h List.not_mem_nil

/-! ### With an intermediate node -/

/-- The AS in the middle may change addresses and ports, reject the set-up or decrease the
maximum size indication. -/
structure IntermediateAs where
  address : String
  reject : Bool := false
  sizeCap : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-23228-5.16.2.2.3-001" "REQ-23228-5.16.2.2.3-002" "REQ-23228-5.16.2.2.3-003"
  "REQ-23228-5.16.2.2.3-004"]
def IntermediateAs.offerThrough (a : IntermediateAs) (offerer : Option Nat) (policy : Bool) :
    Option (String × Option Nat) :=
  if a.reject || !policy then none else some (a.address, offerer)

/-- The AS may only reduce the indication. -/
def reduceLimit (cap limit : Option Nat) : Option Nat :=
  match cap, limit with
  | some c, some l => some (min c l)
  | some c, none => some c
  | none, l => l

@[req "REQ-23228-5.16.2.2.3-005" "REQ-23228-5.16.2.2.3-006" "REQ-23228-5.16.2.2.3-007"]
def IntermediateAs.answerThrough (a : IntermediateAs) (answer : Option Nat) : Option Nat :=
  reduceLimit a.sizeCap answer

theorem as_never_raises (a : IntermediateAs) (l r : Nat) (h : a.answerThrough (some l) = some r) :
    r ≤ l := by
  simp only [IntermediateAs.answerThrough, reduceLimit] at h
  cases hc : a.sizeCap with
  | none => rw [hc] at h; exact Nat.le_of_eq (Option.some.inj h).symm
  | some c =>
    rw [hc] at h
    obtain rfl := Option.some.inj h
    exact Nat.min_le_right _ _

/-- Messages go through the AS within the limits of both, possibly reduced by the AS. -/
@[req "REQ-23228-5.16.2.2.3-008" "REQ-23228-5.16.2.2.3-009"]
def relayViaAs (a : IntermediateAs) (receiver : Option Nat) (size : Nat) : Bool :=
  (a.answerThrough receiver).all (size ≤ ·)

/-- At release the UEs may keep their bearer for other services. -/
@[req "REQ-23228-5.16.2.2.4-001" "REQ-23228-5.16.2.2.4-002" "REQ-23228-5.16.2.2.5-001"]
def releaseMessaging (otherServicesUseBearer : Bool) : Bool := !otherServicesUseBearer

theorem bearer_kept_for_others : releaseMessaging true = false := rfl

/-! ## 5.17: refreshing sessions -/

/-- Stateful elements may refresh active sessions periodically, and User Agents support the SIP
session timer mechanism. -/
@[req "REQ-23228-5.17-001" "REQ-23228-5.17-002"]
def needsRefresh (lastRefresh interval now : Nat) : Bool := decide (lastRefresh + interval ≤ now)

theorem refresh_due_after_interval (l i n : Nat) (h : l + i ≤ n) : needsRefresh l i n = true := by
  simp [needsRefresh, h]

end FiveGLean.TS23228
