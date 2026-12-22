/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.UeDeregister

/-!
# TS 24.229 clause 5.1.2: subscription and notification

The handling of NOTIFY requests of the reg event package and the general SUBSCRIBE rule.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-- One registration element of a NOTIFY body with its GRUUs (RFC 5628). -/
structure RegInfo where
  aor : String
  active : Bool
  pubGruu : Option String := none
  tempGruu : Option String := none
  deriving DecidableEq, Repr

/-- What the UE knows about one public user identity. -/
structure IdentityState where
  impu : String
  registered : Bool
  pubGruu : Option String := none
  tempGruu : Option String := none
  deriving DecidableEq, Repr

/-- The state of the reg event subscription after a NOTIFY. -/
structure NotifyState where
  dialog : Nat
  expiresAt : Nat
  identities : List IdentityState
  deriving DecidableEq, Repr

/-- The entry for one registration element: an active element registers the identity (keeping
its GRUUs when the UE supports GRUU), a terminated one deregisters it and removes them. -/
@[req "REQ-24229-5.1.2.1-004" "REQ-24229-5.1.2.1-005" "REQ-24229-5.1.2.1-006"]
def identityOf (gruu : Bool) (r : RegInfo) : IdentityState :=
  if r.active then
    { impu := r.aor, registered := true,
      pubGruu := if gruu then r.pubGruu else none,
      tempGruu := if gruu then r.tempGruu else none }
  else { impu := r.aor, registered := false }

/-- A NOTIFY replaces the entries of the identities it names, stores the dialog and takes the
expiration from Subscription-State, else from the 2xx to SUBSCRIBE. -/
@[req "REQ-24229-5.1.2.1-001" "REQ-24229-5.1.2.1-002" "REQ-24229-5.1.2.1-003"]
def onNotify (st : NotifyState) (gruu : Bool) (dialog now : Nat) (stateExpires : Option Nat)
    (okExpires : Nat) (elements : List RegInfo) : NotifyState :=
  { dialog := dialog
    expiresAt := now + stateExpires.getD okExpires
    identities :=
      (st.identities.filter fun i => !elements.any (·.aor == i.impu)) ++
        elements.map (identityOf gruu) }

/-- A terminated identity has no GRUUs left. -/
theorem terminated_has_no_gruu (g : Bool) (r : RegInfo) (h : r.active = false) :
    (identityOf g r).pubGruu = none ∧ (identityOf g r).tempGruu = none := by
  simp [identityOf, h]

/-- The earliest time a SUBSCRIBE may be retried after a 503 with Retry-After. -/
@[req "REQ-24229-5.1.2.2-001"]
def subscribeRetryAllowed (now received : Nat) (retryAfter : Option Nat) : Bool :=
  match retryAfter with
  | some r => decide (received + r ≤ now)
  | none => true

#guard !subscribeRetryAllowed 10 0 (some 30)
#guard (onNotify ⟨0, 0, []⟩ true 1 5 (some 10) 99 [⟨"a", true, some "g", none⟩]).identities
  = [⟨"a", true, some "g", none⟩]

end FiveGLean.TS24229
