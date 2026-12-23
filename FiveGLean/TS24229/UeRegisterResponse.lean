/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.UeRegister

/-!
# TS 24.229 clause 5.1.1.2.1: responses to the initial REGISTER request

* What the UE stores from the 401 (Unauthorized) and 200 (OK) responses.
* Reaction to 305 (Use Proxy), 423 (Interval Too Brief), Retry-After, other failures and the
  expiry of timer F, including the choice of another P-CSCF.

The retry delay of RFC 5626 clause 4.5 is taken from RFC 5626: the upper bound is
`min(max-time, base-time * 2^failures)` and the delay is drawn in the upper half of it. The
random draw is a parameter.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Failure responses the UE sends -/

/-- A UE may mark a failure response it sends with a Response-Source header field, depending on
operator policy. Following the ABNF of clause 7.2.17 the value is an `fe` parameter holding the
URN `urn:3gpp:fe` extended with the fe-id `ue` and the side. -/
@[req "REQ-24229-5.1.0-002"]
def withResponseSource (policy originating : Bool) (resp : Msg) : Msg :=
  if policy then
    resp.add [{ name := "Response-Source",
                value := "fe=<urn:3gpp:fe:ue." ++ (if originating then "orig" else "term") ++ ">" }]
  else resp

/-- Without that policy the response is unchanged. -/
theorem withResponseSource_off (o : Bool) (r : Msg) : withResponseSource false o r = r := rfl

/-! ## 401 (Unauthorized) -/

/-- The media plane security mechanisms announced by the P-CSCF: the Security-Server values
labelled "mediasec". -/
@[req "REQ-24229-5.1.1.2.1-031"]
def storedMediaSecurity (resp : Msg) : List String :=
  ((resp.all "Security-Server").filter (·.hasParam "mediasec")).map (·.value)

/-- A media security mechanism may be initiated on new media only if the server offered it. -/
@[req "REQ-24229-5.1.1.2.1-032" "REQ-24229-5.1.1.2.1-039" "REQ-24229-5.1.1.4.1-024"]
def mayInitiateMedia (offered : List String) (chosen : String) : Bool := offered.contains chosen

/-! ## 200 (OK) -/

/-- What the UE keeps about a registration. -/
structure RegistrationState where
  contact : String
  expiry : Nat
  /-- The first URI of P-Associated-URI. -/
  defaultIdentity : Option String
  /-- The registered identity is barred when it is absent from P-Associated-URI. -/
  barred : Bool
  serviceRoute : List String
  pubGruu : Option String := none
  tempGruu : Option String := none
  tempGruuCookie : Option String := none
  /-- Whether the S-CSCF applied RFC 5626. -/
  outbound : Bool := false
  icsi : List String := []
  homeVerstat : Bool := false
  mediaSecurity : List String := []
  keepAlive : Bool := false
  deriving DecidableEq, Repr

/-- The Contact of the response that matches the one of the request. -/
def matchingContact (req resp : Msg) : Option Header :=
  (req.header? "Contact").bind fun c => (resp.all "Contact").find? (·.value == c.value)

/-- The GRUU values taken from the matching Contact: both kinds for an ordinary UE, and for a
bulk registration the public GRUU and the temporary GRUU cookie of RFC 6140. -/
def gruusOf (bulk : Bool) (contact : Header) :
    Option String × Option String × Option String :=
  if bulk then
    (contact.paramValue? "pub-gruu", none, contact.paramValue? "temp-gruu-cookie")
  else (contact.paramValue? "pub-gruu", contact.paramValue? "temp-gruu", none)

/-- When the request asked for RFC 5626 outbound, the response confirms it with "outbound" in
Require; otherwise the S-CSCF does not support it. -/
@[req "REQ-24229-5.1.1.2.1-035" "REQ-24229-5.1.1.2.1-036"]
def outboundConfirmed (req resp : Msg) : Bool :=
  ((req.header? "Contact").any fun h => h.hasParam "reg-id" && h.hasParam "+sip.instance")
    && req.hasValue "Supported" "outbound" && resp.hasValue "Require" "outbound"

/-- Whether additional IMS flows may be registered for the same private identity: only when
the S-CSCF applied RFC 5626. -/
def mayAddFlows (st : RegistrationState) : Bool := st.outbound

/-- The ICSI values the IM CN subsystem supports, from Feature-Caps. -/
@[req "REQ-24229-5.1.1.2.1-040"]
def featureCapsIcsi (resp : Msg) : List String :=
  (resp.all "Feature-Caps").filterMap (·.paramValue? "+g.3gpp.icsi-ref")

/-- Process the 200 (OK) response to REGISTER. `behindNat = false` means the UE found it is not
behind a NAT, in which case it does not send keep-alives. -/
@[req "REQ-24229-5.1.1.2.1-033" "REQ-24229-5.1.1.2.1-034"]
def onRegisterOk (req resp : Msg) (bulk : Bool) (impu : String) (now expiresSeconds : Nat)
    (behindNat verstatSupported : Bool) : RegistrationState :=
  let contact := (matchingContact req resp).getD (hdr "Contact" "")
  let associated := resp.values "P-Associated-URI"
  let gruuAsked := req.hasValue "Supported" "gruu"
  let (pub, temp, cookie) :=
    if gruuAsked then gruusOf bulk contact else (none, none, none)
  { contact := (req.header? "Contact").elim "" (·.value)
    expiry := now + expiresSeconds
    defaultIdentity := associated.head?
    barred := !associated.contains impu
    serviceRoute := resp.values "Service-Route"
    pubGruu := pub, tempGruu := temp, tempGruuCookie := cookie
    outbound := outboundConfirmed req resp
    icsi := featureCapsIcsi resp
    homeVerstat := verstatSupported &&
      (resp.all "Feature-Caps").any (·.hasParam "+g.3gpp.verstat")
    mediaSecurity := storedMediaSecurity resp
    keepAlive := behindNat &&
      (resp.header? "Via").any fun v => (v.paramValue? "keep").isSome }

/-! ## Failures -/

/-- The P-CSCF addresses a UE knows, with the time until which each is unavailable. -/
structure PcscfList where
  addresses : List String
  unavailableUntil : List (String × Nat) := []
  deriving DecidableEq, Repr

def PcscfList.available (l : PcscfList) (now : Nat) (a : String) : Bool :=
  l.unavailableUntil.all fun p => p.1 != a || p.2 ≤ now

/-- Mark an address unavailable until `until`. -/
def PcscfList.markUnavailable (l : PcscfList) (a : String) (until_ : Nat) : PcscfList :=
  { l with unavailableUntil := (a, until_) :: l.unavailableUntil }

/-- A locally stored P-CSCF other than the current one that is not marked unavailable. -/
def PcscfList.other (l : PcscfList) (now : Nat) (current : String) : Option String :=
  l.addresses.find? fun a => a != current && l.available now a

/-- What the UE does next. -/
inductive NextStep where
  /-- Register using this stored P-CSCF. -/
  | registerWith (pcscf : String)
  /-- Run P-CSCF discovery again, then register. -/
  | discover
  deriving DecidableEq, Repr

/-- Choose the next P-CSCF after a failure: a stored one if possible, else discovery. -/
@[req "REQ-24229-5.1.1.2.1-047" "REQ-24229-5.1.1.2.1-048" "REQ-24229-5.1.1.2.1-051"
  "REQ-24229-5.1.1.2.1-058"]
def nextPcscf (l : PcscfList) (now : Nat) (current : String) : NextStep :=
  match l.other now current with
  | some a => .registerWith a
  | none => .discover

/-- The base and maximum retry times, in seconds, provided by the network in the management
object or, if absent, the RFC 5626 defaults. -/
@[req "REQ-24229-5.1.1.2.1-060"]
def retryTimes (network : Option (Nat × Nat)) (defaults : Nat × Nat) : Nat × Nat :=
  network.getD defaults

/-- RFC 5626 clause 4.5 defaults (base-time when all flows failed, max-time). -/
def rfc5626Defaults : Nat × Nat := (30, 1800)

/-- RFC 5626 clause 4.5 upper bound of the retry delay after `failures` consecutive
failures. -/
def retryUpperBound (base maxTime failures : Nat) : Nat := min maxTime (base * 2 ^ failures)

/-- The actual delay: between half of the upper bound and the upper bound. -/
@[req "REQ-24229-5.1.1.2.1-054"]
def retryDelay (base maxTime failures : Nat) (draw : Nat) : Nat :=
  let w := retryUpperBound base maxTime failures
  w / 2 + min draw (w - w / 2)

/-- The margin added to the last retry delay when a P-CSCF is marked unavailable. -/
def unavailableMargin : Nat := 300

/-- A response that carries no Retry-After, or the expiry of timer F: mark the P-CSCF
unavailable for the last retry delay plus five minutes. -/
@[req "REQ-24229-5.1.1.2.1-046" "REQ-24229-5.1.1.2.1-055"]
def onUnanswered (l : PcscfList) (now delay : Nat) (current : String) : PcscfList :=
  l.markUnavailable current (now + delay + unavailableMargin)

/-- What the UE does on a failure response to the initial REGISTER request. -/
inductive FailureAction where
  /-- 305: ignore Contact, release media bearers, pick a different P-CSCF. -/
  | redirect (next : Option String)
  /-- 423: register again with this expiration interval. -/
  | retryWithExpires (expires : Nat)
  /-- Do not automatically register through the same IP-CAN and P-CSCF before this time. -/
  | wait (until_ : Nat)
  /-- Mark the P-CSCF unavailable and register after `delay` seconds. -/
  | backoff (list : PcscfList) (delay : Nat) (next : NextStep)
  /-- The response is handled elsewhere (no action of this clause). -/
  | none
  deriving DecidableEq, Repr

/-- The new expiration interval after 423 (Interval Too Brief): at least Min-Expires. -/
@[req "REQ-24229-5.1.1.2.1-043" "REQ-24229-5.1.1.2.1-044"]
def expiresAfter423 (minExpires : Nat) : Nat := max defaultExpires minExpires

/-- After 305 (Use Proxy) the Contact is ignored and an address different from the current one
is selected. -/
def onUseProxy (l : PcscfList) (current : String) : Option String :=
  l.addresses.find? (· != current)

/-- Failure codes after which the initial registration may simply be attempted again. -/
@[req "REQ-24229-5.1.1.2.1-045"]
def mayRetryInitial (code : Nat) : Bool := [408, 500, 504, 600, 403].contains code

/-- A Retry-After longer than timer F on a 503 makes the P-CSCF unavailable for that time. -/
@[req "REQ-24229-5.1.1.2.1-050" "REQ-24229-5.1.1.2.1-052"]
def onServiceUnavailable (l : PcscfList) (now retryAfter timerF : Nat) (current : String) :
    PcscfList × Option NextStep :=
  if timerF < retryAfter then
    let l' := l.markUnavailable current (now + retryAfter)
    (l', some (nextPcscf l' now current))
  else (l, .none)

/-- The reaction to a failure response. `delay` is the RFC 5626 retry delay. -/
@[req "REQ-24229-5.1.1.2.1-049" "REQ-24229-5.1.1.2.1-053" "REQ-24229-5.1.1.2.1-056"
  "REQ-24229-5.1.1.2.1-057"]
def onRegisterFailure (l : PcscfList) (now : Nat) (current : String) (code : Nat)
    (retryAfter minExpires : Option Nat) (delay : Nat) : FailureAction :=
  if code = 305 then .redirect (onUseProxy l current)
  else if code = 423 then .retryWithExpires (expiresAfter423 (minExpires.getD 0))
  else if code < 400 ∨ 700 ≤ code then .none
  else match retryAfter with
    | some r => if code = 503 then .none else .wait (now + r)
    | Option.none =>
      let l' := onUnanswered l now delay current
      .backoff l' delay (nextPcscf l' now current)

/-- A stored P-CSCF chosen after a failure is never the failed one. -/
theorem nextPcscf_ne_current (l : PcscfList) (now : Nat) (cur a : String)
    (h : nextPcscf l now cur = .registerWith a) : a ≠ cur := by
  unfold nextPcscf at h
  split at h
  · rename_i b hb
    cases h
    have := List.find?_some hb
    simp only [Bool.and_eq_true, bne_iff_ne] at this
    exact this.1
  · cases h

/-- A P-CSCF marked unavailable is not available before the end of the mark. -/
theorem markUnavailable_not_available (l : PcscfList) (a : String) (t now : Nat)
    (h : now < t) : (l.markUnavailable a t).available now a = false := by
  simp [PcscfList.markUnavailable, PcscfList.available, Nat.not_le.mpr h]

/-- The retry delay never exceeds max-time. -/
theorem retryDelay_le_max (base maxTime failures draw : Nat) :
    retryDelay base maxTime failures draw ≤ maxTime := by
  have h : retryUpperBound base maxTime failures ≤ maxTime := Nat.min_le_left _ _
  show retryUpperBound base maxTime failures / 2 +
    min draw (retryUpperBound base maxTime failures -
      retryUpperBound base maxTime failures / 2) ≤ maxTime
  omega

/-- The new interval of a 423 covers Min-Expires. -/
theorem minExpires_le (n : Nat) : n ≤ expiresAfter423 n := Nat.le_max_right _ _

/-- After 305 the UE never stays with the same P-CSCF. -/
theorem onUseProxy_ne (l : PcscfList) (cur a : String) (h : onUseProxy l cur = some a) :
    a ≠ cur := by
  have := List.find?_some h
  simpa using this

#guard retryDelay 30 1800 0 0 = 15
#guard retryDelay 30 1800 10 100000 = 1800
#guard onRegisterFailure ⟨["a", "b"], []⟩ 0 "a" 500 none none 30
  = .backoff ⟨["a", "b"], [("a", 330)]⟩ 30 (.registerWith "b")
#guard onRegisterFailure ⟨["a", "b"], []⟩ 0 "a" 423 none (some 700000) 30
  = .retryWithExpires 700000
#guard (onServiceUnavailable ⟨["a"], []⟩ 0 1000 128 "a").2 = some .discover

/-! ## What the 200 (OK) stores, and 305 (Use Proxy) -/

@[req "REQ-24229-5.1.1.2.1-062" "REQ-24229-5.1.1.2.1-063" "REQ-24229-5.1.1.2.1-064"]
theorem onRegisterOk_stores (req resp : Msg) (bulk : Bool) (impu : String) (now e : Nat)
    (nat v : Bool) :
    (onRegisterOk req resp bulk impu now e nat v).defaultIdentity =
        (resp.values "P-Associated-URI").head? ∧
      (onRegisterOk req resp bulk impu now e nat v).barred =
        !(resp.values "P-Associated-URI").contains impu ∧
      (onRegisterOk req resp bulk impu now e nat v).serviceRoute =
        resp.values "Service-Route" := ⟨rfl, rfl, rfl⟩

/-- What the UE does on 305 (Use Proxy). -/
inductive UseProxyStep where
  | releaseBearers
  | discoverPcscf
  | selectPcscf (address : String)
  | initialRegistration
  deriving DecidableEq, Repr

/-- Release the media bearers, obtain an address other than the current one, register
afresh. -/
@[req "REQ-24229-5.1.1.2.1-066"]
def useProxyPlan (l : PcscfList) (current : String) : List UseProxyStep :=
  [.releaseBearers,
   match onUseProxy l current with
   | some a => .selectPcscf a
   | none => .discoverPcscf,
   .initialRegistration]

@[req "REQ-24229-5.1.1.2.1-065" "REQ-24229-5.1.1.2.1-068"]
theorem useProxy_releases_then_registers (l : PcscfList) (c : String) :
    (useProxyPlan l c).head? = some .releaseBearers ∧
      (useProxyPlan l c).getLast? = some .initialRegistration := ⟨rfl, rfl⟩

@[req "REQ-24229-5.1.1.2.1-067"]
theorem useProxy_selects_other (l : PcscfList) (c a : String)
    (h : .selectPcscf a ∈ useProxyPlan l c) : a ≠ c ∧ a ∈ l.addresses := by
  unfold useProxyPlan at h
  cases hu : onUseProxy l c with
  | none => simp [hu] at h
  | some b =>
    simp only [hu, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      UseProxyStep.selectPcscf.injEq] at h
    subst h
    refine ⟨?_, List.mem_of_find?_eq_some hu⟩
    simpa using List.find?_some hu

/-- The same applies to a 305 on a reregistration. -/
@[req "REQ-24229-5.1.1.4.1-048" "REQ-24229-5.1.1.4.1-049" "REQ-24229-5.1.1.4.1-050"
  "REQ-24229-5.1.1.4.1-051"]
theorem useProxy_reregistration (l : PcscfList) (c : String) :
    useProxyPlan l c =
      [.releaseBearers,
       (onUseProxy l c).elim .discoverPcscf .selectPcscf,
       .initialRegistration] := by
  unfold useProxyPlan
  cases onUseProxy l c <;> rfl

/-- Another stored and available P-CSCF is registered with. -/
@[req "REQ-24229-5.1.2A.1.6-010" "REQ-24229-5.1.2A.1.6-015"]
theorem nextPcscf_stored (l : PcscfList) (now : Nat) (cur a : String)
    (h : l.other now cur = some a) : nextPcscf l now cur = .registerWith a := by
  simp [nextPcscf, h]

/-- Without another stored and available P-CSCF the addresses are discovered again. -/
@[req "REQ-24229-5.1.2A.1.6-006" "REQ-24229-5.1.2A.1.6-011" "REQ-24229-5.1.2A.1.6-016"]
theorem nextPcscf_rediscovers (l : PcscfList) (now : Nat) (cur : String)
    (h : l.other now cur = none) : nextPcscf l now cur = .discover := by
  simp [nextPcscf, h]

end FiveGLean.TS24229
