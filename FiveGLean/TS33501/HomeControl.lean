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

/-- The authentication state the UDM keeps per subscriber: the latest result, and apart
from it the latest successful one, which the linking checks of clause 6.1.4.2 use. -/
structure UdmAuthStatus where
  last : Option ResultConfirmation := none
  /-- The most recent successfully verified authentication confirmation. -/
  lastSuccess : Option ResultConfirmation := none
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
@[req "REQ-33501-6.1.4.1-002" "REQ-33501-6.1.4.1-003" "REQ-33501-6.1.4.1-009"]
def udmConfirm (clearOld : Bool) (ausf : Nat) (c : ResultConfirmation)
    (s : UdmAuthStatus) : ConfirmResult :=
  if c.success then
    { status := { last := some c, lastSuccess := some c, ausf := some ausf },
      clearOldAusf := match s.ausf with
        | some old => if old != ausf && clearOld then some old else none
        | none => none }
  else
    { status := { s with last := some c }, clearOldAusf := none }

/-- The service operations the UDM invokes at an AUSF. -/
inductive AusfServiceCall where
  | ueAuthenticationDeregister (ausf : Nat)
  deriving DecidableEq, Repr

/-- To delete the parameters of an old AUSF the UDM uses the
Nausf_UEAuthentication_deregister operation. -/
def udmClearCall (r : ConfirmResult) : Option AusfServiceCall :=
  r.clearOldAusf.map .ueAuthenticationDeregister

@[req "REQ-33501-6.1.4.1-004"]
theorem clear_uses_deregister (r : ConfirmResult) (old : Nat) (h : r.clearOldAusf = some old) :
    udmClearCall r = some (.ueAuthenticationDeregister old) := by
  simp [udmClearCall, h]

/-- A failure never clears or replaces the AUSF instance. -/
theorem failure_keeps_ausf (b : Bool) (a : Nat) (c : ResultConfirmation) (s : UdmAuthStatus)
    (h : c.success = false) :
    (udmConfirm b a c s).status.ausf = s.ausf ∧ (udmConfirm b a c s).clearOldAusf = none := by
  simp [udmConfirm, h]

/-- A failed authentication is recorded but does not erase the last successful one: the
linking check of clause 6.1.4.2 compares with "the most recent successfully verified
authentication confirmation", so a failed attempt must not make the next registration fail. -/
theorem failure_keeps_last_success (b : Bool) (a : Nat) (c : ResultConfirmation)
    (s : UdmAuthStatus) (h : c.success = false) :
    (udmConfirm b a c s).status.lastSuccess = s.lastSuccess := by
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

/-- An authentication is recent enough when it is not in the future and not older than
`age` seconds. A timestamp ahead of the UDM clock is never recent: natural number
subtraction would otherwise turn it into age 0. -/
def isRecent (now age timestamp : Nat) : Bool := decide (timestamp ≤ now ∧ now - timestamp ≤ age)

/-- The check of a Nudm_UECM_Registration request against the last successful
authentication. -/
@[req "REQ-33501-6.1.4.1-011" "REQ-33501-6.1.4.2-001" "REQ-33501-6.1.4.2-002"]
def udmCheckUecm (p : LinkingPolicy) (askAgain : Bool) (now : Nat) (snName : String)
    (s : UdmAuthStatus) : UecmAnswer :=
  let ok (age : Nat) (sameNetwork : Bool) : Bool :=
    match s.lastSuccess with
    | some c => c.success && isRecent now age c.timestamp &&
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

/-- A checked network is accepted only after a successful authentication that is recent
(and, for the first category, was made in that very network). -/
theorem accepted_needs_recent_success (p : LinkingPolicy) (a : Bool) (now : Nat) (n : String)
    (s : UdmAuthStatus) (h : udmCheckUecm p a now n s = .accept) (hc : p.category n ≠ .noCheck) :
    ∃ c, s.lastSuccess = some c ∧ c.success = true ∧ c.timestamp ≤ now := by
  unfold udmCheckUecm at h
  cases hcat : p.category n <;> simp only [hcat] at h hc
  · cases hs : s.lastSuccess with
    | none => simp [hs] at h
    | some c =>
      simp only [hs, isRecent, Bool.and_eq_true, decide_eq_true_eq] at h
      split at h
      · rename_i hok
        exact ⟨c, rfl, hok.1.1, hok.1.2.1⟩
      · cases h
  · cases hs : s.lastSuccess with
    | none => simp [hs] at h
    | some c =>
      simp only [hs, isRecent, Bool.and_eq_true, decide_eq_true_eq] at h
      split at h
      · rename_i hok
        exact ⟨c, rfl, hok.1.1, hok.1.2.1⟩
      · cases h
  · exact absurd rfl hc

/-- A timestamp in the future is not accepted as a recent authentication. -/
theorem future_timestamp_not_recent (now age t : Nat) (h : now < t) : isRecent now age t = false := by
  simp [isRecent]; omega

/-- Access over which an AMF serves the UE. -/
inductive Access where
  | threeGpp
  | nonThreeGpp
  deriving DecidableEq, Repr

/-- An AMF registered at the UDM for one access, with the callback URI for
re-authentication notifications. -/
structure RegisteredAmf where
  id : Nat
  access : Access
  callbackUri : String
  deriving DecidableEq, Repr

/-- The UDM picks one AMF to re-authenticate the UE (`prefer` is its local
criterion), and after a failure retries with an AMF of the other access. -/
@[req "REQ-33501-6.1.5.2-006"]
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

/-- After a failure from an AMF, the UDM looks for one serving the UE over the other
access and may retry with it. -/
@[req "REQ-33501-6.1.5.2-009"]
def udmRetryAmf (failed : RegisteredAmf) (amfs : List RegisteredAmf) : Option RegisteredAmf :=
  amfs.find? fun a => a.access != failed.access

theorem retry_uses_other_access (f a : RegisteredAmf) (l : List RegisteredAmf)
    (h : udmRetryAmf f l = some a) : a ∈ l ∧ a.access ≠ f.access :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The Nudm_UECM_Re-AuthenticationNotification of step 2, sent to the callback URI of the
AMF with the SUPI of the UE. -/
structure ReauthNotification where
  callbackUri : String
  supi : Octets
  deriving DecidableEq, Repr

/-- If an AMF of the other access is available, the UDM may select it and retry step 2. -/
@[req "REQ-33501-6.1.5.2-010"]
def udmRetryNotification (failed : RegisteredAmf) (amfs : List RegisteredAmf) (supi : Octets) :
    Option ReauthNotification :=
  (udmRetryAmf failed amfs).map fun a => { callbackUri := a.callbackUri, supi }

/-- AMF state for a re-authentication asked by the home network. -/
structure AmfReauth where
  authenticationPending : Bool := false
  deriving DecidableEq, Repr

inductive ReauthReply where
  | failure
  | acknowledge
  deriving DecidableEq, Repr

/-- The UE state the AMF looks at when the home network asks for a re-authentication. -/
structure AmfUeState where
  underHandover : Bool
  underAuthentication : Bool
  deriving DecidableEq, Repr

/-- On a re-authentication notification the AMF decides with its local policy on the UE state
whether to run the authentication; an accepted request for an unreachable UE sets the
pending flag. -/
@[req "REQ-33501-6.1.5.2-007" "REQ-33501-6.1.5.2-008"]
def amfOnReauthNotification (localPolicy : AmfUeState → Bool) (ue : AmfUeState)
    (reachable : Bool) (s : AmfReauth) : ReauthReply × AmfReauth × Bool :=
  if !localPolicy ue then (.failure, s, false)
  else if reachable then (.acknowledge, s, true)
  else (.acknowledge, { authenticationPending := true }, false)

/-- When the UE becomes reachable again (or re-attaches to the same AMF) the AMF checks the
flag and runs the authentication if it is set. The flag stays set: it is reset only once
the re-authentication is done. -/
def amfOnReachable (s : AmfReauth) : AmfReauth × Bool := (s, s.authenticationPending)

/-- Once the UE has been re-authenticated the AMF resets the flag. -/
def amfReauthDone (_ : AmfReauth) : AmfReauth := { authenticationPending := false }

/-- A request accepted for an unreachable UE is run once it is reachable. -/
theorem pending_runs_when_reachable (policy : AmfUeState → Bool) (ue : AmfUeState)
    (h : policy ue = true) (s : AmfReauth) :
    (amfOnReachable (amfOnReauthNotification policy ue false s).2.1).2 = true := by
  simp [amfOnReauthNotification, amfOnReachable, h]

/-- Becoming reachable does not clear the flag, so an authentication that is interrupted
before it completes is run again at the next opportunity. -/
theorem reachable_keeps_pending (s : AmfReauth) : (amfOnReachable s).1 = s := rfl

/-- The flag is gone after the re-authentication completes. -/
theorem done_clears_pending (s : AmfReauth) : (amfReauthDone s).authenticationPending = false := rfl

end FiveGLean.TS33501
