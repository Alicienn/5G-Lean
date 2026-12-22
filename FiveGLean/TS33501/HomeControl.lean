/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Initiation

/-!
# TS 33.501 clauses 6.1.4 and 6.1.5: authentication confirmation at the UDM and
home network triggered re-authentication

The UDM stores the result of each authentication, may clear stale keys in an old
AUSF, may refuse a UECM registration that has no recent authentication (home
operator policy of clause 6.1.4.2), and may ask an AMF to re-authenticate.
Time is a natural number (seconds).
-/

namespace FiveGLean.TS33501

/-- Content of a Nudm_UEAuthentication_ResultConfirmation request. -/
structure ResultConfirmation where
  supi : Octets
  success : Bool
  timestamp : Nat
  method : AuthMethod
  servingNetworkName : String
  deriving DecidableEq, Repr

/-- The authentication state the UDM keeps per subscriber. -/
structure UdmAuthStatus where
  last : Option ResultConfirmation := none
  /-- AUSF instance that last reported a success. -/
  ausf : Option Nat := none
  deriving DecidableEq, Repr

/-- The UDM's answer to a confirmation, with the old AUSF to clear if it chose
to. -/
structure ConfirmResult where
  status : UdmAuthStatus
  clearOldAusf : Option Nat
  deriving DecidableEq, Repr

/-- The UDM records the status (SUPI, result, timestamp, serving network name)
and, on success, the reporting AUSF; `clearOld` is the policy that decides to
remove the stale parameters held by a previous AUSF. -/
@[req "REQ-33501-6.1.4.1-002" "REQ-33501-6.1.4.1-003" "REQ-33501-6.1.4.1-009" "REQ-33501-6.1.4.1-004"]
def udmConfirm (clearOld : Bool) (ausf : Nat) (c : ResultConfirmation)
    (s : UdmAuthStatus) : ConfirmResult :=
  if c.success then
    { status := { last := some c, ausf := some ausf },
      clearOldAusf := match s.ausf with
        | some old => if old != ausf && clearOld then some old else none
        | none => none }
  else
    { status := { s with last := some c }, clearOldAusf := none }

/-- A failure never clears or replaces the AUSF instance. -/
theorem failure_keeps_ausf (b : Bool) (a : Nat) (c : ResultConfirmation) (s : UdmAuthStatus)
    (h : c.success = false) :
    (udmConfirm b a c s).status.ausf = s.ausf ∧ (udmConfirm b a c s).clearOldAusf = none := by
  simp [udmConfirm, h]

/-- The stale AUSF is never the reporting one. -/
theorem cleared_ausf_is_old (b : Bool) (a old : Nat) (c : ResultConfirmation)
    (s : UdmAuthStatus) (h : (udmConfirm b a c s).clearOldAusf = some old) : old ≠ a := by
  unfold udmConfirm at h
  split at h
  · simp only at h
    split at h
    · split at h
      · rename_i hc; simp only [Option.some.injEq] at h; subst h
        simp at hc; exact hc.1
      · simp at h
    · simp at h
  · simp at h

/-- Trust category the home network gives to a visited network (clause 6.1.4.2,
a home operator policy). -/
inductive VisitedCategory where
  | immediatelyPreceding
  | recentAnywhere
  | noCheck
  deriving DecidableEq, Repr

structure LinkingPolicy where
  category : String → VisitedCategory
  /-- How old "immediately preceding" may be. -/
  immediate : Nat
  /-- How old "sufficiently recent" may be. -/
  recent : Nat

inductive UecmAnswer where
  | accept
  /-- Reject, possibly asking the visited network to authenticate again. -/
  | reject (authenticateAgain : Bool)
  deriving DecidableEq, Repr

/-- The check of a Nudm_UECM_Registration request against the last successful
authentication. -/
@[req "REQ-33501-6.1.4.1-011" "REQ-33501-6.1.4.2-001" "REQ-33501-6.1.4.2-002"]
def udmCheckUecm (p : LinkingPolicy) (askAgain : Bool) (now : Nat) (snName : String)
    (s : UdmAuthStatus) : UecmAnswer :=
  let ok (age : Nat) (sameNetwork : Bool) : Bool :=
    match s.last with
    | some c => c.success && now - c.timestamp ≤ age &&
        (!sameNetwork || c.servingNetworkName == snName)
    | none => false
  match p.category snName with
  | .noCheck => .accept
  | .immediatelyPreceding => if ok p.immediate true then .accept else .reject askAgain
  | .recentAnywhere => if ok p.recent false then .accept else .reject askAgain

/-- Without any recorded authentication, only an unchecked network is accepted. -/
theorem no_status_rejects (p : LinkingPolicy) (a : Bool) (now : Nat) (n : String)
    (h : p.category n ≠ .noCheck) : udmCheckUecm p a now n {} = .reject a := by
  cases hc : p.category n <;> simp_all [udmCheckUecm]

/-- Access over which an AMF serves the UE. -/
inductive Access where
  | threeGpp
  | nonThreeGpp
  deriving DecidableEq, Repr

/-- An AMF registered at the UDM for one access, with the callback URI for
re-authentication notifications. -/
@[req "REQ-33501-6.1.5.2-003"]
structure RegisteredAmf where
  id : Nat
  access : Access
  callbackUri : String
  deriving DecidableEq, Repr

/-- The UDM picks one AMF to re-authenticate the UE (`prefer` is its local
criterion), and after a failure retries with an AMF of the other access. -/
@[req "REQ-33501-6.1.5.2-006" "REQ-33501-6.1.5.2-009" "REQ-33501-6.1.5.2-010"]
def udmSelectAmf (prefer : RegisteredAmf → Bool) (tried : List Nat)
    (amfs : List RegisteredAmf) : Option RegisteredAmf :=
  let remaining := amfs.filter fun a => !tried.contains a.id
  (remaining.find? prefer).or remaining.head?

theorem selected_not_tried (p : RegisteredAmf → Bool) (tried : List Nat)
    (l : List RegisteredAmf) (a : RegisteredAmf) (h : udmSelectAmf p tried l = some a) :
    a.id ∉ tried := by
  have hm : a ∈ l.filter (fun a => !tried.contains a.id) := by
    rcases Option.or_eq_some_iff.mp h with h1 | ⟨_, h1⟩
    · exact List.mem_of_find?_eq_some h1
    · exact List.mem_of_head? h1
  simpa using (List.mem_filter.mp hm).2

/-- AMF state for a re-authentication asked by the home network. -/
structure AmfReauth where
  authenticationPending : Bool := false
  deriving DecidableEq, Repr

inductive ReauthReply where
  | failure
  | acknowledge
  deriving DecidableEq, Repr

/-- On a re-authentication notification the AMF decides on policy and UE state
(`canRun`); an accepted request for an unreachable UE sets the pending flag. -/
@[req "REQ-33501-6.1.5.2-007" "REQ-33501-6.1.5.2-008"]
def amfOnReauthNotification (canRun reachable : Bool) (s : AmfReauth) :
    ReauthReply × AmfReauth × Bool :=
  if !canRun then (.failure, s, false)
  else if reachable then (.acknowledge, s, true)
  else (.acknowledge, { authenticationPending := true }, false)

/-- When the UE becomes reachable again the AMF runs a pending authentication
and resets the flag. The boolean says whether to run it now. -/
def amfOnReachable (s : AmfReauth) : AmfReauth × Bool :=
  ({ authenticationPending := false }, s.authenticationPending)

/-- A request accepted for an unreachable UE is run once it is reachable. -/
theorem pending_runs_when_reachable (s : AmfReauth) :
    (amfOnReachable (amfOnReauthNotification true false s).2.1).2 = true := by
  simp [amfOnReauthNotification, amfOnReachable]

end FiveGLean.TS33501
