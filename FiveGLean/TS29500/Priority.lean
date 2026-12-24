/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Framework

/-!
# TS 29.500: SBI message priority and content encodings (clauses 6.8, 6.9)

The `3gpp-Sbi-Message-Priority` mechanism (0 is the highest priority, default 24), the
deprecated HTTP/2 stream priority, DSCP marking and discovery of supported encodings.
-/

namespace FiveGLean.TS29500

open FiveGLean.Spec

/-! ## Clause 6.8: message priority -/

/-- An SBI message priority, 0 (highest) to 31. -/
abbrev SmpValue := Fin 32

/-- Clause 6.8.4: the default priority of a request without the header. -/
def defaultPriority : SmpValue := 24

/-- Clauses 6.8.2, 6.8.4: the effective priority of a request is the header value, and 24 without
the header. -/
@[req "REQ-29500-6.8.2-001" "REQ-29500-6.8.4-007"]
def requestPriority (header : Option SmpValue) : SmpValue := header.getD defaultPriority

/-- Clauses 6.8.2, 6.8.5: a response without the header has the request's priority. -/
@[req "REQ-29500-6.8.2-003" "REQ-29500-6.8.5-004"]
def responsePriority (request response : Option SmpValue) : SmpValue :=
  response.getD (requestPriority request)

theorem responsePriority_inherits (r : Option SmpValue) :
    responsePriority r none = requestPriority r := rfl

/-- Clause 6.8.6: the server adds the header only to change the priority. -/
@[req "REQ-29500-6.8.6-004" "REQ-29500-6.8.2-004"]
def responseHeader (request : Option SmpValue) (wanted : SmpValue) : Option SmpValue :=
  if wanted = requestPriority request then none else some wanted

theorem responsePriority_responseHeader (r : Option SmpValue) (w : SmpValue) :
    responsePriority r (responseHeader r w) = w := by
  unfold responseHeader responsePriority
  split
  · rename_i h; simp [h]
  · simp

/-- Clauses 6.8.1, 6.8.6: servers and proxies order work by message priority. -/
@[req "REQ-29500-6.8.1-002" "REQ-29500-6.8.6-001"]
def serveFirst (a b : Option SmpValue) : Bool :=
  decide ((requestPriority a).val ≤ (requestPriority b).val)

/-- Clauses 6.8.1, 6.8.3, 6.8.6: the deprecated stream priority is accepted and ignored. -/
@[req "REQ-29500-6.8.1-003" "REQ-29500-6.8.3-001" "REQ-29500-6.8.6-003"]
def processPriority (_streamWeight : Option Nat) (header : Option SmpValue) : SmpValue :=
  requestPriority header

theorem processPriority_ignores_stream (a b : Option Nat) (h : Option SmpValue) :
    processPriority a h = processPriority b h := rfl

/-- Clause 6.8.1: an HTTP/2 client, server or proxy of an SBI takes the message priority from the
custom header; it may also support the stream priority (`supportsStream`), and only then keeps the
stream weight received. -/
@[req "REQ-29500-6.8.1-004"]
def nodePriority (supportsStream : Bool) (streamWeight : Option Nat) (header : Option SmpValue) :
    SmpValue × Option Nat :=
  (requestPriority header, if supportsStream then streamWeight else none)

/-- Clause 6.8.6: a server should not set stream priority information. -/
def serverStreamPriority : Option Nat := none

/-- Clause 6.8.5: the client chooses the priority, sends the header and, if it also uses
stream priority, maps the value to a weight (higher priority, larger weight). -/
@[req "REQ-29500-6.8.5-003"]
def clientWeight (useStreamPriority : Bool) (p : SmpValue) : Option Nat :=
  if useStreamPriority then some (256 - 8 * p.val) else none

/-- Clause 6.8.7: a proxy forwards the value unchanged unless local policy (e.g. a SEPP
towards a roaming partner) overrides it, and uses it for throttling and relaying. -/
@[req "REQ-29500-6.8.7-001" "REQ-29500-6.8.7-002" "REQ-29500-6.8.7-003"]
def proxyForward (override : SmpValue → Option SmpValue) (header : Option SmpValue) :
    Option SmpValue :=
  header.map (fun p => (override p).getD p)

theorem proxyForward_id (h : Option SmpValue) : proxyForward (fun _ => none) h = h := by
  cases h <;> rfl

@[req "REQ-29500-6.8.6-002"]
def proxyShedsFirst (a b : Option SmpValue) : Bool := !serveFirst a b

/-- Clause 6.8.7: a proxy sheds the lower priority message first, taking for a request the header
value (24 without it) and for a response its own header value, else that of its request. -/
@[req "REQ-29500-6.8.7-004"]
theorem proxyShedsFirst_messages (reqA reqB respA respB : Option SmpValue) :
    (proxyShedsFirst reqA reqB = true ↔ (requestPriority reqB).val < (requestPriority reqA).val) ∧
    (proxyShedsFirst (some (responsePriority reqA respA)) (some (responsePriority reqB respB)) =
        true ↔ (responsePriority reqB respB).val < (responsePriority reqA respA).val) := by
  have h : ∀ a b : Option SmpValue,
      proxyShedsFirst a b = true ↔ (requestPriority b).val < (requestPriority a).val := by
    intro a b
    simp [proxyShedsFirst, serveFirst]
  exact ⟨h _ _, h _ _⟩

/-- Clause 6.8.8: traffic may be classed by DSCP; the priority value takes part in the
choice of the connection used. -/
@[req "REQ-29500-6.8.8-001" "REQ-29500-6.8.8-002"]
def selectConnection {Conn : Type} (classOf : SmpValue → Nat) (conns : List (Nat × Conn))
    (p : SmpValue) : Option Conn :=
  (conns.find? (·.1 == classOf p)).map (·.2)

/-- Priority related facts a sender knows about the UE and procedure. -/
structure PriorityContext where
  priorityService : Bool := false
  emergency : Bool := false
  establishesSession : Bool := false
  failureDeregisters : Bool := false
  optionalOrDelayTolerant : Bool := false
  deriving DecidableEq, Repr

/-- A recommended assignment of values (smaller is higher); the numbers are an operator
choice, the ordering is what clause 6.8.4 recommends. -/
@[req "REQ-29500-6.8.4-005" "REQ-29500-6.8.4-006" "REQ-29500-6.8.4-008" "REQ-29500-6.8.4-010"]
def recommendedPriority (c : PriorityContext) : SmpValue :=
  if c.priorityService then 2
  else if c.emergency then 4
  else if c.failureDeregisters then 16
  else if c.optionalOrDelayTolerant then 28
  else if c.establishesSession then 26
  else defaultPriority

/-- Clause 6.8.4: priority services above emergency, emergency above the rest. -/
theorem recommended_order :
    (recommendedPriority { priorityService := true }).val <
      (recommendedPriority { emergency := true }).val ∧
    (recommendedPriority { emergency := true }).val < (recommendedPriority {}).val ∧
    (recommendedPriority {}).val < (recommendedPriority { establishesSession := true }).val := by
  decide

/-- Clause 6.8.4: a request whose failure would deregister users is above every request of a user
that is not registered, which can deregister nobody (priority services and emergency apart). -/
@[req "REQ-29500-6.8.4-009"]
theorem deregistering_above_unregistered (c d : PriorityContext)
    (hc : c.priorityService = false ∧ c.emergency = false ∧ c.failureDeregisters = true)
    (hd : d.priorityService = false ∧ d.emergency = false ∧ d.failureDeregisters = false) :
    (recommendedPriority c).val < (recommendedPriority d).val := by
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨h4, h5, h6⟩ := hd
  cases ho : d.optionalOrDelayTolerant <;> cases he : d.establishesSession <;>
    simp only [recommendedPriority, h1, h2, h3, h4, h5, h6, ho, he, Bool.false_eq_true, ↓reduceIte] <;>
    decide

/-- Clause 6.8.4: a UE with a priority RRC cause or subscription gets a priority value. -/
@[req "REQ-29500-6.8.4-002"]
def priorityForUe (rrcPriorityCause prioritySubscription : Bool) (c : PriorityContext) :
    SmpValue :=
  recommendedPriority { c with priorityService := rrcPriorityCause || prioritySubscription }

/-- Clause 6.8.4: the same service keeps the same ordered values on all interfaces; using the
mechanism may add traffic. -/
@[req "REQ-29500-6.8.4-003"]
def consistentAcrossInterfaces (assignments : List (String × List SmpValue)) : Bool :=
  assignments.all (fun a => assignments.all (fun b => a.2 == b.2))

/-! ## Clause 6.9: discovering supported communication options -/

/-- A content encoding such as `gzip`. -/
abbrev Encoding := String

/-- Clause 6.9.2.1: the two ways for a consumer to learn request encodings. -/
inductive EncodingSource where
  | options
  | responseHeader
  deriving DecidableEq, Repr

/-- Clauses 6.9.1, 6.9.2.1: how a consumer learns the producer's request encodings:
OPTIONS or `Accept-Encoding` in responses. -/
@[req "REQ-29500-6.9.1-001"]
def learnedEncodings (options response : Option (List Encoding)) : List Encoding :=
  (options.orElse fun _ => response).getD []

/-- Clause 6.9.2.1: large requests (e.g. NF registration) may be gzip coded. -/
@[req "REQ-29500-6.9.2.1-002"]
def requestEncoding (size threshold : Nat) (supported : List Encoding) : Option Encoding :=
  if threshold < size ∧ supported.contains "gzip" then some "gzip" else none

/-- Clause 6.9.2.1: answer to OPTIONS lists the supported request encodings. -/
@[req "REQ-29500-6.9.2.1-006"]
def optionsResponse (supported : List Encoding) : Nat × Option (List Encoding) :=
  (200, if supported.isEmpty then none else some supported)

/-- Clause 6.9.2.1: an unsupported request encoding yields 415 with `Accept-Encoding`; a
successful response may advertise the supported ones (`advertise` is the producer's choice), if
there are any. -/
@[req "REQ-29500-6.9.2.1-007" "REQ-29500-6.9.2.1-008"]
def receiveEncoded (advertise : Bool) (supported : List Encoding) (used : Option Encoding) :
    Nat × Option (List Encoding) :=
  let success : Nat × Option (List Encoding) :=
    (200, if advertise && !supported.isEmpty then some supported else none)
  match used with
  -- content codings are case-insensitive (RFC 9110)
  | some e =>
    if supported.any (·.toLower == e.toLower) then success else (415, some supported)
  | none => success

theorem receiveEncoded_415 (a : Bool) (s : List Encoding) (e : Encoding)
    (h : ∀ x ∈ s, x.toLower ≠ e.toLower) : (receiveEncoded a s (some e)).1 = 415 := by
  have : s.any (·.toLower == e.toLower) = false := by simpa [List.any_eq_false] using h
  simp [receiveEncoded, this]

/-- Clause 6.9.2.1: for notifications, the encodings come from
`3gpp-Sbi-Notif-Accepted-Encoding` of the subscription request. -/
def notificationEncodings (header : Option (List Encoding)) : List Encoding := header.getD []

/-- Clauses 6.9.2.2: a response is coded only with an encoding the request accepted. -/
@[req "REQ-29500-6.9.2.2-004"]
def responseEncoding (accept : Option (List Encoding)) (supported : List Encoding) :
    Option Encoding :=
  (accept.getD []).find? supported.contains

theorem responseEncoding_accepted (a : Option (List Encoding)) (s : List Encoding) (e : Encoding)
    (h : responseEncoding a s = some e) : e ∈ a.getD [] ∧ e ∈ s := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  exact ⟨h1, List.contains_iff_mem.mp h2⟩

end FiveGLean.TS29500
