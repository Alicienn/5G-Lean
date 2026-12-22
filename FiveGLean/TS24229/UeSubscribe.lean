/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.UeRegisterResponse

/-!
# TS 24.229 clause 5.1.1.3: subscription to the registration-state event package

After registering, the UE subscribes to the "reg" event package (RFC 3680, RFC 6665) of its
default public user identity and keeps the subscription refreshed.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-- The requested duration of the subscription, in seconds. -/
def subscriptionExpires : Nat := 600000

/-- The SUBSCRIBE request for the reg event package: Request-URI, From and To are the default
public user identity. -/
@[req "REQ-24229-5.1.1.3-004" "REQ-24229-5.1.1.3-005" "REQ-24229-5.1.1.3-006"
  "REQ-24229-5.1.1.3-007"]
def buildRegSubscribe (defaultId : String) : Msg :=
  { start := .request "SUBSCRIBE" defaultId
    headers := [hdr "From" defaultId, hdr "To" defaultId, hdr "Event" "reg",
      hdr "Expires" (toString subscriptionExpires)] }

/-- The subscription request of a registration state, if it has a default identity. It is sent
on a 2xx response to the initial registration, including one that binds a new contact
address. -/
@[req "REQ-24229-5.1.1.3-001" "REQ-24229-5.1.1.3-002"]
def subscribeAfterRegister (st : RegistrationState) (code : Nat) : Option Msg :=
  if 200 ≤ code ∧ code < 300 then st.defaultIdentity.map buildRegSubscribe else none

/-- Once a NOTIFY arrives on both the new and an earlier subscription dialog, the UE may keep
only the new one. -/
@[req "REQ-24229-5.1.1.3-003"]
def pruneDialogs (terminate : Bool) (notified : List Nat) (old : List Nat) (new : Nat) :
    List Nat :=
  if terminate && notified.contains new && old.all notified.contains then [new]
  else old ++ [new]

/-- The established reg event subscription. -/
structure RegSubscription where
  dialog : Nat
  expiresAt : Nat
  deriving DecidableEq, Repr

@[req "REQ-24229-5.1.1.3-008" "REQ-24229-5.1.1.3-009" "REQ-24229-5.1.1.3-010"]
def subscribeContentOk (m : Msg) (defaultId : String) : Bool :=
  m.values "To" == [defaultId] && m.values "Event" == ["reg"] &&
    m.values "Expires" == ["600000"]

/-- On the dialog establishing NOTIFY the UE stores the dialog and takes the expiration time
from the "expires" parameter of Subscription-State, else from Expires of the 2xx. -/
@[req "REQ-24229-5.1.1.3-013" "REQ-24229-5.1.1.3-014" "REQ-24229-5.1.1.3-015"
  "REQ-24229-5.1.1.3-016"]
def onFirstNotify (dialog now : Nat) (stateExpires : Option Nat) (okExpires : Nat) :
    RegSubscription :=
  ⟨dialog, now + stateExpires.getD okExpires⟩

/-- Time, counted from the start of the interval, at which a registration or subscription of
`interval` seconds is refreshed: 600 s before the end if it exceeds 1200 s, else half way. -/
def refreshAfter (interval : Nat) : Nat :=
  if 1200 < interval then interval - 600 else interval / 2

/-- When the continued subscription is wanted, refresh at `refreshAfter`. -/
@[req "REQ-24229-5.1.1.3-017"]
def refreshTime (required : Bool) (start interval : Nat) : Option Nat :=
  if required then some (start + refreshAfter interval) else none

/-- The fate of a subscription whose refresh failed. -/
inductive RefreshFailure where
  /-- Still valid until the recorded expiry. -/
  | keep
  /-- Invalid: start a new initial subscription. -/
  | resubscribe
  deriving DecidableEq, Repr

@[req "REQ-24229-5.1.1.3-018" "REQ-24229-5.1.1.3-019"]
def onRefreshFailure (code : Nat) : RefreshFailure :=
  if code = 481 then .resubscribe else .keep

/-- The refresh always happens before the expiry. -/
theorem refreshAfter_lt (i : Nat) (h : 0 < i) : refreshAfter i < i := by
  unfold refreshAfter
  split <;> omega

/-- Above 1200 s the refresh leaves at least the 600 s margin. -/
theorem refreshAfter_margin (i : Nat) (h : 1200 < i) : i - refreshAfter i = 600 := by
  unfold refreshAfter
  simp [h]
  omega

#guard refreshAfter 600000 = 599400
#guard refreshAfter 1200 = 600

end FiveGLean.TS24229
