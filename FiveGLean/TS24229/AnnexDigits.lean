/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.229 annex N: overlap signalling

The digit collection function (a B2BUA that gathers digits from INFO requests) and the
en-bloc conversion function with its multiple-INVITE and in-dialog methods.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Digit collection (annexes N.2) -/

/-- How an entity takes part in a session. -/
inductive DigitEntityMode where
  | b2bua
  | proxy
  | userAgent
  deriving DecidableEq, Repr

/-- The digit collection function is performed by an entity acting as a B2BUA. -/
@[req "REQ-24229-N.2.1-002"]
def mayPerformDigitCollection (mode : DigitEntityMode) : Bool := mode == .b2bua

/-- Whether a number suffices to route. -/
inductive Analysis where
  | enough
  | needMore
  | neverEnough
  deriving DecidableEq, Repr

/-- What the function does with the initial INVITE request. -/
inductive InviteReaction where
  | forward
  | collect
  | notFound
  deriving DecidableEq, Repr

/-- Collection needs an SDP offer and support of reliable responses; without it a request
with too few digits is answered 404. -/
@[req "REQ-24229-N.2.2.1-001" "REQ-24229-N.2.2.1-003" "REQ-24229-N.2.2.1-004"]
def onDigitInvite (a : Analysis) (sdpOffer choosesToCollect reliable : Bool) : InviteReaction :=
  match a with
  | .enough => .forward
  | .neverEnough => .notFound
  | .needMore => if sdpOffer && choosesToCollect && reliable then .collect else .notFound

theorem no_offer_never_collects (a : Analysis) (c r : Bool) :
    onDigitInvite a false c r ≠ .collect := by
  cases a <;> simp [onDigitInvite]

/-- The state of an ongoing collection. -/
structure DigitCollection where
  stored : String := ""
  pending : String := ""
  forwarded : Bool := false
  earlyDialog : Bool := false
  routed : Bool := false
  timerRunning : Bool := false
  deriving DecidableEq, Repr

/-- The collection starts with the reliable 183 and the digit collection timer. -/
@[req "REQ-24229-N.2.2.1-005"]
def startCollection (digits : String) : Nat × DigitCollection :=
  (183, { stored := digits, timerRunning := true })

/-- When the timer expires the call setup ends with 484. -/
@[req "REQ-24229-N.2.2.1-006"]
def onDigitTimer (s : DigitCollection) : Option Nat :=
  if s.timerRunning then some 484 else none

/-- What an INFO request with digits leads to. -/
structure InfoReaction where
  okToSender : Bool
  forwardInfo : Bool
  forwardInvite : Bool := false
  deriving DecidableEq, Repr

/-- Before forwarding, digits accumulate; after forwarding without early dialog they are
kept for later; with an early dialog the INFO is passed on; after ringing or answer the
operator policy decides. -/
@[req "REQ-24229-N.2.2.2-001" "REQ-24229-N.2.2.2-002"
  "REQ-24229-N.2.2.2-003" "REQ-24229-N.2.2.2-004"]
def onDigitInfo (s : DigitCollection) (digits : String) (enough dropAfterRinging : Bool) :
    DigitCollection × InfoReaction :=
  if !s.forwarded then
    let all := s.stored ++ digits
    ({ s with stored := all, forwarded := enough, timerRunning := !enough },
     { okToSender := true, forwardInfo := false, forwardInvite := enough })
  else if !s.earlyDialog then
    ({ s with pending := s.pending ++ digits }, { okToSender := true, forwardInfo := false })
  else if s.routed && dropAfterRinging then (s, { okToSender := true, forwardInfo := false })
  else (s, { okToSender := false, forwardInfo := true })

@[req "REQ-24229-N.2.2.2-005"]
theorem enough_digits_forward (s : DigitCollection) (d : String) (p : Bool)
    (h : s.forwarded = false) :
    (onDigitInfo s d true p).2.forwardInvite = true ∧
    (onDigitInfo s d true p).1.timerRunning = false := by
  simp [onDigitInfo, h]

@[req "REQ-24229-N.2.2.2-007" "REQ-24229-N.2.2.2-009"]
theorem keeps_digits_without_dialog (s : DigitCollection) (d : String) (e p : Bool)
    (h : s.forwarded = true) (h2 : s.earlyDialog = false) :
    (onDigitInfo s d e p).2.okToSender = true ∧
    (onDigitInfo s d e p).1.pending = s.pending ++ d := by
  simp [onDigitInfo, h, h2]

/-- The provisional response of the destination releases the digits kept: one INFO request
whose Request-URI holds the digits received since the INVITE request was forwarded. The pair
is the method and the digits of the Request-URI. -/
@[req "REQ-24229-N.2.2.2-010" "REQ-24229-N.2.2.2-011"]
def onDestinationProvisional (s : DigitCollection) : Option (String × String) :=
  if s.pending.isEmpty then none else some ("INFO", s.pending)

@[req "REQ-24229-N.2.2.2-012"]
theorem early_dialog_forwards (s : DigitCollection) (d : String) (e p : Bool)
    (h : s.forwarded = true) (h2 : s.earlyDialog = true) (h3 : s.routed = false) :
    (onDigitInfo s d e p).2.forwardInfo = true := by
  simp [onDigitInfo, h, h2, h3]

@[req "REQ-24229-N.2.2.2-013" "REQ-24229-N.2.2.2-015"]
theorem routed_policy (s : DigitCollection) (d : String) (e : Bool) (h : s.forwarded = true)
    (h2 : s.earlyDialog = true) (h3 : s.routed = true) :
    ((onDigitInfo s d e true).2.okToSender = true ∧
      (onDigitInfo s d e true).2.forwardInfo = false) ∧
    (onDigitInfo s d e false).2.forwardInfo = true := by
  simp [onDigitInfo, h, h2, h3]

/-- A 404 or 484 to the forwarded INVITE is absorbed and the timer restarted. -/
@[req "REQ-24229-N.2.2.3-002"]
def onIncompleteResponse (status : Nat) (s : DigitCollection) : DigitCollection × Bool :=
  if status = 404 || status = 484 then ({ s with timerRunning := true }, false) else (s, true)

theorem incomplete_not_forwarded (s : DigitCollection) :
    (onIncompleteResponse 484 s).2 = false := rfl

/-! ### Forwarding on both legs (annex N.2.3) -/

/-- Only the absorbed responses and late INFO requests stay at the function. -/
@[req "REQ-24229-N.2.3-001"]
def forwardsMessage (absorbedResponse lateInfo : Bool) : Bool := !absorbedResponse && !lateInfo

/-- The To tag given in the 183 is replaced by the destination's one, and the function's
Contact and route in mid-dialog requests are rewritten until the destination's 183. -/
structure LegRewrite where
  toTag : String
  requestUri : String
  route : List String
  deriving DecidableEq, Repr

@[req "REQ-24229-N.2.3-004"]
def rewriteToTag (own destination tag : String) : String :=
  if tag == own then destination else tag

@[req "REQ-24229-N.2.3-007"]
def rewriteRequestUri (functionUri destinationContact uri : String) : String :=
  if uri == functionUri then destinationContact else uri

@[req "REQ-24229-N.2.3-010"]
def rewriteRoute (givenRoute destinationRoute route : List String) : List String :=
  if route = givenRoute then destinationRoute else route

theorem foreign_uri_kept (f d u : String) (h : u ≠ f) : rewriteRequestUri f d u = u := by
  simp [rewriteRequestUri, h]

/-! ## En-bloc conversion (annex N.3) -/

/-- Where the conversion may sit, and when the end of address signalling is determined: the
maximum numbering length, number analysis, or an inter digit timer with the minimum length. -/
def endOfAddressing (length maximum minimum : Nat) (analysisComplete timerExpired : Bool) :
    Bool :=
  length ≥ maximum || analysisComplete || (timerExpired && length ≥ minimum)

theorem max_length_ends (m n : Nat) (a t : Bool) : endOfAddressing m m n a t = true := by
  simp [endOfAddressing]

/-- A newer INVITE with the same Call-ID and From replaces the one being held when it has
more digits; the other gets 484. -/
def onRepeatedInvite (previousDigits newDigits : Nat) : String × Nat :=
  if previousDigits < newDigits then ("reject-previous", 484) else ("reject-new", 484)

theorem more_digits_replace (p n : Nat) (h : p < n) :
    onRepeatedInvite p n = ("reject-previous", 484) := by simp [onRepeatedInvite, h]

/-- On expiry an incomplete number is answered 484, otherwise the INVITE goes on; afterwards
the function acts as a proxy. -/
@[req "REQ-24229-N.3.2-002"]
def onInterDigitExpiry (incomplete : Bool) : String := if incomplete then "484" else "forward"

/-- The in-dialog method. -/
@[req "REQ-24229-N.3.3-001" "REQ-24229-N.3.3-002"
  "REQ-24229-N.3.3-003"]
def onEnBlocInvite (a : Analysis) (sdpOffer choosesToCollect reliable : Bool) : InviteReaction :=
  onDigitInvite a sdpOffer choosesToCollect reliable

@[req "REQ-24229-N.3.3-006"]
def onEnBlocInfo (stored digits : String) (forwarded : Bool) : String × Bool :=
  if forwarded then (stored, false) else (stored ++ digits, true)

def onEnBlocComplete (stored : String) (complete : Bool) : Option String :=
  if complete then some stored else none

/-- On expiry of the in-dialog method an incomplete number is answered 484; otherwise the
INVITE request goes to the next hop with all the digits received. The pair is the action and
the digits forwarded. -/
@[req "REQ-24229-N.3.3-010"]
def onEnBlocExpiry (incomplete : Bool) (received : String) : String × Option String :=
  (onInterDigitExpiry incomplete, if incomplete then none else some received)

/-- A late INFO is answered and not forwarded; everything else is forwarded with the To tag
rewritten. -/
theorem late_info_absorbed (s d : String) : (onEnBlocInfo s d true).2 = false := rfl

/-- After forwarding and without an early dialog, the INFO is answered and the digits kept. -/
@[req "REQ-24229-N.2.2.2-008"]
theorem onDigitInfo_pending (s : DigitCollection) (d : String) (e r : Bool)
    (hf : s.forwarded = true) (he : s.earlyDialog = false) :
    (onDigitInfo s d e r).2.okToSender = true ∧
    (onDigitInfo s d e r).1.pending = s.pending ++ d := by
  simp [onDigitInfo, hf, he]

/-- After ringing, the function may answer the INFO and not forward it. -/
@[req "REQ-24229-N.2.2.2-014"]
theorem onDigitInfo_dropped (s : DigitCollection) (d : String) (e : Bool)
    (hf : s.forwarded = true) (he : s.earlyDialog = true) (hr : s.routed = true) :
    (onDigitInfo s d e true).2 = { okToSender := true, forwardInfo := false } := by
  simp [onDigitInfo, hf, he, hr]

end FiveGLean.TS24229
