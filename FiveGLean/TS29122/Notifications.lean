/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29122.Framework

/-!
# TS 29.122 clause 5.2.5: delivery of notifications

Notifications go over a separate HTTP connection towards the SCS/AS, optionally checked with a
test notification, or over a Websocket that the SCS/AS opens to a URI assigned by the SCEF. The
Websocket framing is modelled as the list of the lines of a frame, with a decoder that is the
inverse of the encoder.
-/

namespace FiveGLean.TS29122.Notify

open FiveGLean.Spec

/-! ## Delivery over HTTP and test notification (clauses 5.2.5.1 to 5.2.5.3) -/

/-- What the SCS/AS asks of a subscription about its notifications. -/
structure Destination where
  uri : String
  testNotification : Bool := false
  websocket : Bool := false
  deriving DecidableEq, Repr

/-- Features that the two sides support. -/
structure Support where
  testEvent : Bool := false
  websocket : Bool := false
  deriving DecidableEq, Repr

/-- The Websocket feature implies the test event feature. -/
@[req "REQ-29122-5.2.5.4-001"]
def Support.wellFormed (s : Support) : Bool := !s.websocket || s.testEvent

/-- Both ends may support delivery over a Websocket. -/
@[req "REQ-29122-5.2.5.1-003"]
def websocketOption (scef scs : Support) : Bool := scef.websocket && scs.websocket

/-- A subscription has to name a destination and both ends always deliver over HTTP. -/
@[req "REQ-29122-5.2.5.1-001" "REQ-29122-5.2.5.2-001"]
def Destination.ok (d : Destination) : Bool := !d.uri.isEmpty

/-- The SCEF is the HTTP client of the notification connection; its peer serves it. -/
@[req "REQ-29122-5.2.5.2-003"]
def httpRoles : String × String := ("SCEF", "SCS/AS")

/-- Subscriptions that give the same destination share one connection. -/
@[req "REQ-29122-5.2.5.2-002"]
def connections (ds : List Destination) : List String := (ds.map (·.uri)).eraseDups

/-- A client opening the notification connection negotiates HTTP/2 with the upgrade mechanism
like the SCS/AS does for requests, with the roles exchanged. -/
@[req "REQ-29122-5.2.5.2-004"]
def upgradingClient : String := httpRoles.1

/-- What the SCEF sends on reception of a creation or update with `requestTestNotification`:
a `TestNotification` to the destination, immediately, when the feature is supported. -/
@[req "REQ-29122-5.2.5.1-002" "REQ-29122-5.2.5.3-001" "REQ-29122-5.2.5.3-003"]
def testNotificationTo (s : Support) (d : Destination) : Option String :=
  if s.testEvent && d.testNotification then some d.uri else none

/-- Without the feature no test notification is sent. -/
theorem testNotificationTo_unsupported (d : Destination) (w : Bool) :
    testNotificationTo ⟨false, w⟩ d = none := rfl

/-- `requestTestNotification` keeps the value given at creation in later requests and
responses. -/
@[req "REQ-29122-5.2.5.3-002"]
def retainedTestFlag (atCreation : Bool) (_later : Option Bool) : Bool := atCreation

/-- The SCS/AS concludes that delivery does not work when no test notification arrives within its
timer. -/
@[req "REQ-29122-5.2.5.3-004"]
def deliveryUsable (elapsed timer : Nat) (received : Bool) : Option Bool :=
  if received then some true else if timer < elapsed then some false else none

/-! ## Websocket delivery (clause 5.2.5.4) -/

/-- Outcome of trying to reach the SCS/AS with an HTTP notification first. -/
inductive Channel where
  | http
  | websocket
  deriving DecidableEq, Repr

/-- The recommended choice of the SCS/AS: try HTTP with a test notification unless it already
knows that HTTP works; use a Websocket when the test notification does not arrive. -/
@[req "REQ-29122-5.2.5.4-002" "REQ-29122-5.2.5.4-003"]
def channelFor (httpKnownToWork : Option Bool) (testArrived : Bool) : Channel :=
  match httpKnownToWork with
  | some true => .http
  | some false => .websocket
  | none => if testArrived then .http else .websocket

/-- Requesting the Websocket URI in a new subscription ends the original one. -/
@[req "REQ-29122-5.2.5.4-004"]
def replaceSubscription (subs : List String) (old new : String) : List String :=
  (subs.erase old) ++ [new]

/-- A subscription resource with the Websocket URI assigned to it, if any. -/
structure Subscription where
  websocketUri : Option String := none
  deriving DecidableEq, Repr

/-- Processing of a creation or update: a request with `requestWebsocketUri` gets a URI, and a
second request for a new one is rejected. -/
@[req "REQ-29122-5.2.5.4-005" "REQ-29122-5.2.5.4-006"]
def requestWebsocket (s : Subscription) (requested : Bool) (fresh : String) :
    Option Subscription :=
  if requested then
    if s.websocketUri.isSome then none else some { websocketUri := some fresh }
  else some s

/-- A URI is assigned once and never replaced. -/
theorem requestWebsocket_keeps (s s' : Subscription) (r : Bool) (u v : String)
    (hs : s.websocketUri = some u) (h : requestWebsocket s r v = some s') :
    s'.websocketUri = some u := by
  unfold requestWebsocket at h
  cases r <;> simp_all

/-- States of the connection from the SCS/AS to the assigned URI. -/
inductive Socket where
  | none
  /-- HTTP connection opened to the URI. -/
  | http
  /-- Upgraded to the Websocket protocol. -/
  | websocket
  deriving DecidableEq, Repr

/-- The receiver opens an HTTP connection to the URI and upgrades it. -/
@[req "REQ-29122-5.2.5.4-007"]
def socketStep : Socket → Socket
  | .none => .http
  | .http => .websocket
  | .websocket => .websocket

/-- The security of clause 6 applies to the upgraded connection. -/
@[req "REQ-29122-5.2.5.4-026"]
def socketSecured (tls authorized : Bool) : Bool := tls && authorized

/-! ### Framing -/

/-- A line of a Websocket frame. -/
inductive Line where
  /-- `3GPP-WS-Notif-Seq: <n>` -/
  | seq (n : Nat)
  /-- `<code> <reason>`, in an acknowledgement. -/
  | status (code : Nat) (reason : String)
  /-- An HTTP header line. -/
  | header (name value : String)
  /-- The empty line ending the headers. -/
  | blank
  /-- The content. -/
  | content (body : String)
  deriving DecidableEq, Repr

/-- Text of a line: every header line, the sequence line and the status line end with CRLF. -/
@[req "REQ-29122-5.2.5.4-008" "REQ-29122-5.2.5.4-012" "REQ-29122-5.2.5.4-019"]
def Line.render : Line → String
  | .seq n => "3GPP-WS-Notif-Seq: " ++ toString n ++ "\r\n"
  | .status c r => toString c ++ " " ++ r ++ "\r\n"
  | .header n v => n ++ ": " ++ v ++ "\r\n"
  | .blank => "\r\n"
  | .content b => b

/-- Payload of the binary Websocket data frame. -/
def render (ls : List Line) : String := String.join (ls.map Line.render)

/-- A sequence number fits in four bytes. -/
def seqOk (n : Nat) : Bool := n < 2 ^ 32

/-- A notification as sent by the SCEF. -/
structure NotificationFrame where
  seq : Nat
  contentType : String
  encoding : Option String := none
  content : String
  deriving DecidableEq, Repr

/-- The lines of a notification: sequence number, headers (`Content-Type` and `Content-Length`
mandatory, `Content-Encoding` optional), blank line and content. -/
@[req "REQ-29122-5.2.5.4-009" "REQ-29122-5.2.5.4-010" "REQ-29122-5.2.5.4-011"
  "REQ-29122-5.2.5.4-013"]
def NotificationFrame.encode (f : NotificationFrame) : List Line :=
  .seq f.seq :: .header "Content-Type" f.contentType ::
    (match f.encoding with
      | some e => [Line.header "Content-Encoding" e]
      | none => []) ++
    [.header "Content-Length" (toString f.content.utf8ByteSize), .blank, .content f.content]

/-- Reading the lines of a notification back. -/
@[req "REQ-29122-5.2.5.4-014"]
def decodeNotification : List Line → Option NotificationFrame
  | [.seq n, .header "Content-Type" t, .header "Content-Length" l, .blank, .content b] =>
    if l = toString b.utf8ByteSize ∧ n < 2 ^ 32 then some ⟨n, t, none, b⟩ else none
  | [.seq n, .header "Content-Type" t, .header "Content-Encoding" e, .header "Content-Length" l,
      .blank, .content b] =>
    if l = toString b.utf8ByteSize ∧ n < 2 ^ 32 then some ⟨n, t, some e, b⟩ else none
  | _ => none

/-- Decoding an encoded notification gives it back. -/
theorem decode_encode (f : NotificationFrame) (h : f.seq < 2 ^ 32) :
    decodeNotification f.encode = some f := by
  obtain ⟨s, t, e, c⟩ := f
  have h' : s < 4294967296 := h
  cases e <;> simp [NotificationFrame.encode, decodeNotification, h']

/-- An acknowledgement of the SCS/AS. -/
structure AckFrame where
  seq : Nat
  status : Nat
  reason : String
  headers : List (String × String) := []
  content : String := ""
  deriving DecidableEq, Repr

/-- The lines of an acknowledgement: sequence number of the notification, status line, the
optional headers, blank line and the content if any. -/
@[req "REQ-29122-5.2.5.4-015" "REQ-29122-5.2.5.4-016" "REQ-29122-5.2.5.4-017"
  "REQ-29122-5.2.5.4-018"]
def AckFrame.encode (f : AckFrame) : List Line :=
  .seq f.seq :: .status f.status f.reason ::
    f.headers.map (fun h => Line.header h.1 h.2) ++
    [.blank] ++ (if f.content = "" then [] else [.content f.content])

/-- The content of the response ends the frame, after the blank line. -/
@[req "REQ-29122-5.2.5.4-020" "REQ-29122-5.2.5.4-021"]
def AckFrame.wellFormed (f : AckFrame) : Bool :=
  f.headers.all (fun h => ["Content-Type", "Content-Encoding", "Content-Length"].contains h.1) &&
    f.seq < 2 ^ 32

/-! ### Acknowledgement, retransmission and duplicates -/

/-- Notifications sent and not yet acknowledged. -/
abbrev Outstanding := List Nat

/-- The SCEF may send the next notification without waiting. -/
@[req "REQ-29122-5.2.5.4-027"]
def send (o : Outstanding) (n : Nat) : Outstanding := o ++ [n]

/-- An acknowledgement settles the notification with the same sequence number. -/
@[req "REQ-29122-5.2.5.4-022"]
def acknowledge (o : Outstanding) (ack : Nat) : Outstanding := o.filter (· != ack)

/-- A sequence number is outstanding after an acknowledgement exactly when it was before and it
is not the one acknowledged. -/
theorem mem_acknowledge (o : Outstanding) (a n : Nat) : n ∈ acknowledge o a ↔ n ∈ o ∧ n ≠ a := by
  simp [acknowledge]

/-- After a time-out the notifications still outstanding are sent again with their number. -/
@[req "REQ-29122-5.2.5.4-023"]
def retransmit (o : Outstanding) (elapsed timeout : Nat) : List Nat :=
  if timeout ≤ elapsed then o else []

/-- The receiver drops a notification whose number it has seen within the window. -/
@[req "REQ-29122-5.2.5.4-024"]
def isDuplicate (seen : List (Nat × Nat)) (window now n : Nat) : Bool :=
  seen.any fun p => p.1 == n && now - p.2 ≤ window

/-- A notification just received is a duplicate at once. -/
theorem isDuplicate_self (s : List (Nat × Nat)) (w t n : Nat) :
    isDuplicate ((n, t) :: s) w t n = true := by
  simp [isDuplicate]

/-- The SCS/AS sends periodic `PING` frames: due when the period has passed. -/
@[req "REQ-29122-5.2.5.4-025"]
def pingDue (sinceLast period : Nat) : Bool := period ≤ sinceLast

/-! ## Notifications that may use a Websocket -/

/-- Whether a notification is delivered over the Websocket: both ends support the feature and
negotiated it. -/
def websocketUsable (scef scs : Support) (requested : Bool) : Bool :=
  scef.websocket && scs.websocket && requested

/-- A notification of this kind may alternatively use the Websocket; the choice falls back to
HTTP. -/
def deliveryChannel (scef scs : Support) (requested : Bool) : Channel :=
  if websocketUsable scef scs requested then .websocket else .http

/-- The notifications of clause 5 that may use the Websocket. -/
def websocketNotifications : List String :=
  ["MonitoringNotification", "ConsentRevocNotif"]

/-- Monitoring notifications and consent revocations may use the Websocket. -/
@[req "REQ-29122-5.3.3A.2.3.2-001" "REQ-29122-5.3.3A.3.3.2-001"]
def monitoringWebsocket := deliveryChannel

/-- BDT warnings and bearer level notifications of chargeable party may use it. -/
@[req "REQ-29122-5.4.3A.2.3.2-001" "REQ-29122-5.5.3A.2.3.2-001"]
def chargingWebsocket := deliveryChannel

/-- The NIDD notifications may use it. -/
@[req "REQ-29122-5.6.3A.2.3.2-001" "REQ-29122-5.6.3A.3.3.2-001" "REQ-29122-5.6.3A.4.3.2-001"
  "REQ-29122-5.6.3A.5.3.2-001"]
def niddWebsocket := deliveryChannel

/-- The device triggering and group delivery notifications may use it. -/
@[req "REQ-29122-5.7.3A.2.3.1-008" "REQ-29122-5.8.2.2A.2.3.2-001"
  "REQ-29122-5.8.3.2A.2.3.1-008"]
def messagingWebsocket := deliveryChannel

/-- Network status, PFD, configuration and user plane notifications may use it. -/
@[req "REQ-29122-5.9.3A.2.3.2-001" "REQ-29122-5.11.3A.2.3.2-001"
  "REQ-29122-5.13.3A.2.3.1-007" "REQ-29122-5.14.3A.2.3.2-001"]
def otherWebsocket := deliveryChannel

/-- Without a request from the SCS/AS the notification goes over HTTP. -/
theorem deliveryChannel_noRequest (a b : Support) : deliveryChannel a b false = .http := by
  simp [deliveryChannel, websocketUsable]

end FiveGLean.TS29122.Notify
