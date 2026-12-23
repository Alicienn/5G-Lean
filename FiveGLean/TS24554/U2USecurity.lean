/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.U2UDiscovery

/-!
# TS 24.554 clause 8a.2.10: UE-to-UE relay direct link security establishment

Initiation, checks, acceptance, rejection causes and abnormal cases. Keys, MICs and the
authentication procedures are inputs.
-/

namespace FiveGLean.TS24554.U2U.Security

def causeIntegrityFailure : Nat := 7
def causeCongestion : Nat := 13
def causeEndUeFailure : Nat := 20
def causeRelaySecurityFailure : Nat := 22
def causeCannotTrigger : Nat := 25
def causeProtocolError : Nat := 111

/-! ## Initiation -/

structure Preconditions where
  establishmentRequestReceived : Bool
  initiatorIsTargetEndUeAuthorised : Bool
  securityWithNetworkAssistance : Bool
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-204" "REQ-24554-8.2.15.3-205" "REQ-24554-8.2.15.3-206"
  "REQ-24554-8.2.15.3-207"]
def mayInitiate (p : Preconditions) : Bool :=
  p.establishmentRequestReceived && p.initiatorIsTargetEndUeAuthorised &&
  p.securityWithNetworkAssistance

inductive KeyFreshness where
  | controlPlane (nonce1 : List UInt8)
  | userPlane (knrpFreshness1 : List UInt8)
  deriving Repr, DecidableEq

structure Request where
  freshness : KeyFreshness
  capabilities : List Nat
  knrpSessMsb : Option Nat := none
  signallingIntegrityRequired : Bool := true
  rsc : Nat
  counterLsb : BitVec 4
  suci : Option Nat := none
  userSecurityKeyId : Option Nat := none
  hplmn : Option Nat := none
  mic : Option (List UInt8) := none
  deriving Repr, DecidableEq

structure Initiator where
  controlPlane : Bool
  capabilities : List Nat
  /-- The UP-PRUK ID or CP-PRUK ID valid for the security procedure in use. -/
  validPruk : Option Nat := none
  /-- The UP-PRUK ID is in NAI format, which carries the home network. -/
  prukIdIsNai : Bool := false
  hplmn : Nat
  forDirectCommunication : Bool
  deriving Repr, DecidableEq

/-- The request: freshness for the security procedure in use, capabilities, the MSB of the
KNRP-sess ID, the policy, the RSC and the counter LSBs. The UE identifies itself only for
direct communication with the relay: by PRUK ID if it has one, otherwise by SUCI. -/
@[req "REQ-24554-8.2.15.3-208" "REQ-24554-8.2.15.3-209" "REQ-24554-8.2.15.3-210"
  "REQ-24554-8.2.15.3-211"]
def makeRequest (i : Initiator) (rsc : Nat) (counter : BitVec 32) (nonce : List UInt8)
    (msb suci : Nat) (mic : Option (List UInt8)) : Request :=
  { freshness := if i.controlPlane then .controlPlane nonce else .userPlane nonce,
    capabilities := i.capabilities, knrpSessMsb := some msb, rsc,
    counterLsb := counter.extractLsb' 0 4,
    suci := if i.forDirectCommunication && i.validPruk.isNone then some suci else none,
    userSecurityKeyId := if i.forDirectCommunication then i.validPruk else none,
    hplmn := if i.forDirectCommunication && !i.controlPlane && i.validPruk.isSome &&
      !i.prukIdIsNai then some i.hplmn else none,
    mic }

@[req "REQ-24554-8.2.15.3-212" "REQ-24554-8.2.15.3-213" "REQ-24554-8.2.15.3-214"
  "REQ-24554-8.2.15.3-215"]
theorem request_policy (i : Initiator) (r : Nat) (c : BitVec 32) (n : List UInt8) (b s : Nat)
    (m : Option (List UInt8)) :
    (makeRequest i r c n b s m).capabilities = i.capabilities ∧
    (makeRequest i r c n b s m).knrpSessMsb = some b ∧
    (makeRequest i r c n b s m).signallingIntegrityRequired = true := ⟨rfl, rfl, rfl⟩

@[req "REQ-24554-8.2.15.3-216" "REQ-24554-8.2.15.3-217"]
theorem request_rsc_counter (i : Initiator) (r : Nat) (c : BitVec 32) (n : List UInt8)
    (b s : Nat) (m : Option (List UInt8)) :
    (makeRequest i r c n b s m).rsc = r ∧
    (makeRequest i r c n b s m).counterLsb = c.extractLsb' 0 4 := ⟨rfl, rfl⟩

@[req "REQ-24554-8.2.15.3-218" "REQ-24554-8.2.15.3-219" "REQ-24554-8.2.15.3-220"]
theorem suci_only_without_pruk (i : Initiator) (r : Nat) (c : BitVec 32) (n : List UInt8)
    (b s : Nat) (m : Option (List UInt8)) :
    (makeRequest i r c n b s m).suci = some s ↔
      i.forDirectCommunication = true ∧ i.validPruk = none := by
  cases h : i.forDirectCommunication <;> cases k : i.validPruk <;> simp [makeRequest, h, k]

@[req "REQ-24554-8.2.15.3-221" "REQ-24554-8.2.15.3-222" "REQ-24554-8.2.15.3-223"]
theorem pruk_id_sent (i : Initiator) (r : Nat) (c : BitVec 32) (n : List UInt8) (b s : Nat)
    (m : Option (List UInt8)) (d : i.forDirectCommunication = true) :
    (makeRequest i r c n b s m).userSecurityKeyId = i.validPruk := by simp [makeRequest, d]

@[req "REQ-24554-8.2.15.3-224" "REQ-24554-8.2.15.3-225"]
theorem hplmn_only_with_up_pruk (i : Initiator) (r : Nat) (c : BitVec 32) (n : List UInt8)
    (b s : Nat) (m : Option (List UInt8))
    (h : (makeRequest i r c n b s m).hplmn.isSome = true) :
    i.validPruk.isSome = true ∧ i.controlPlane = false ∧ i.prukIdIsNai = false ∧
    (makeRequest i r c n b s m).mic = m := by
  simp only [makeRequest] at h
  split at h
  · rename_i g
    simp at g
    exact ⟨g.1.2, g.1.1.2, g.2, rfl⟩
  · simp at h

structure State where
  t5201Running : Bool := false
  retransmissions : Nat := 0
  maximum : Nat
  aborted : Bool := false
  securityContext : Bool := false
  deriving Repr, DecidableEq

/-- The request is passed down and T5201 started; none is sent while it runs. -/
@[req "REQ-24554-8.2.15.3-226" "REQ-24554-8.2.15.3-227"]
def send (s : State) (r : Request) : Option (State × Request) :=
  if s.t5201Running || s.aborted then none else some ({ s with t5201Running := true }, r)

theorem no_second_request (s : State) (r : Request) (h : s.t5201Running = true) :
    send s r = none := by simp [send, h]

/-! ## The target UE -/

structure Target where
  authorisedRelay : Bool
  inCoverage : Bool
  isRelay : Bool
  networkAssisted : Bool
  congested : Bool := false
  securityProcedureOk : Bool := true
  micValid : Bool := true
  otherFailure : Bool := false
  deriving Repr, DecidableEq

inductive Verdict where
  | accept
  | reject (cause : Nat)
  deriving Repr, DecidableEq

/-- The checks on a request, in the order of the rejection causes of the clause. -/
@[req "REQ-24554-8.2.15.3-228" "REQ-24554-8.2.15.3-229" "REQ-24554-8.2.15.3-230"
  "REQ-24554-8.2.15.3-231"]
def check (t : Target) : Verdict :=
  if t.isRelay && t.networkAssisted && !t.inCoverage then .reject causeCannotTrigger
  else if t.congested then .reject causeCongestion
  else if !t.micValid then .reject causeIntegrityFailure
  else if !t.securityProcedureOk then .reject causeRelaySecurityFailure
  else if !t.authorisedRelay || t.otherFailure then .reject causeProtocolError
  else .accept

/-- Which procedure supplies the keys, then security mode control. -/
inductive KeyProcedure where
  | authenticationAndKeyAgreement | keyRequest
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-232" "REQ-24554-8.2.15.3-233" "REQ-24554-8.2.15.3-234"
  "REQ-24554-8.2.15.3-235"]
def keyProcedure (controlPlane : Bool) : KeyProcedure :=
  if controlPlane then .authenticationAndKeyAgreement else .keyRequest

@[req "REQ-24554-8.2.15.3-236"]
def startsSecurityMode (newKey : Bool) : Bool := newKey

structure Accept where
  pqfis : List Nat := []
  qosRules : List Nat := []
  addressConfig : Option Nat := none
  linkLocalV6 : Option (List UInt8) := none
  mac : Option (List UInt8) := none
  deriving Repr, DecidableEq

/-- IP address configuration values of the accept message: 1 IPv6 router, 2 DHCPv4 server,
3 both, 4 not supported. -/
@[req "REQ-24554-8.2.15.3-241" "REQ-24554-8.2.15.3-242" "REQ-24554-8.2.15.3-243"
  "REQ-24554-8.2.15.3-244"]
def addressConfig (v4 v6 : Bool) : Nat :=
  match v4, v6 with
  | false, true => 1
  | true, false => 2
  | true, true => 3
  | false, false => 4

@[req "REQ-24554-8.2.15.3-237" "REQ-24554-8.2.15.3-238" "REQ-24554-8.2.15.3-239"
  "REQ-24554-8.2.15.3-240"]
def makeAccept (pqfis rules : List Nat) (ip : Option (Bool × Bool))
    (completeHadLinkLocal : Bool) (ownLinkLocal : List UInt8)
    (ethernet : Option (List UInt8)) : Accept :=
  { pqfis, qosRules := rules, addressConfig := ip.map (fun p => addressConfig p.1 p.2),
    linkLocalV6 := if ip = some (false, false) && completeHadLinkLocal then some ownLinkLocal
      else none,
    mac := ethernet }

@[req "REQ-24554-8.2.15.3-245" "REQ-24554-8.2.15.3-246" "REQ-24554-8.2.15.3-247"]
theorem accept_contents (p r : List Nat) (l e : List UInt8) :
    (makeAccept p r (some (false, false)) true l (some e)).addressConfig = some 4 ∧
    (makeAccept p r (some (false, false)) true l (some e)).linkLocalV6 = some l ∧
    (makeAccept p r none true l (some e)).mac = some e := ⟨rfl, rfl, rfl⟩

@[req "REQ-24554-8.2.15.3-248" "REQ-24554-8.2.15.3-249"]
def onAccept (s : State) : State := { s with t5201Running := false, securityContext := true }

/-! ## Rejection -/

structure Reject where
  cause : Nat
  backoff : Option Nat := none
  eap : Option (List UInt8) := none
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-250" "REQ-24554-8.2.15.3-251" "REQ-24554-8.2.15.3-252"
  "REQ-24554-8.2.15.3-253"]
def makeReject (t : Target) (backoff : Option Nat) (eap : Option (List UInt8)) :
    Option Reject :=
  match check t with
  | .accept => none
  | .reject c => some ⟨c, if c = causeCongestion then backoff else none, eap⟩

@[req "REQ-24554-8.2.15.3-254" "REQ-24554-8.2.15.3-257" "REQ-24554-8.2.15.3-258"
  "REQ-24554-8.2.15.3-259"]
theorem rejection_causes (t : Target) (h : t.isRelay = true) (n : t.networkAssisted = true)
    (c : t.inCoverage = false) : check t = .reject causeCannotTrigger := by
  simp [check, h, n, c]

/-- A relay that fails also rejects the pending end-to-end establishment. -/
@[req "REQ-24554-8.2.15.3-255" "REQ-24554-8.2.15.3-260" "REQ-24554-8.2.15.3-261"]
def endToEndCause (failureFromTargetEndUe : Bool) (cause : Nat) : Nat × Option Nat :=
  if failureFromTargetEndUe then (causeEndUeFailure, some cause) else (cause, none)

@[req "REQ-24554-8.2.15.3-256"]
def onReject (s : State) : State := { s with t5201Running := false, aborted := true }

/-- After a rejection both sides deactivate the security and delete its context. -/
@[req "REQ-24554-8.2.15.3-262" "REQ-24554-8.2.15.3-263" "REQ-24554-8.2.15.3-264"
  "REQ-24554-8.2.15.3-265"]
def deactivate (s : State) : State := { s with securityContext := false }

theorem rejected_has_no_context (s : State) : (deactivate (onReject s)).securityContext = false :=
  rfl

/-! ## Abnormal cases -/

@[req "REQ-24554-8.2.15.3-266" "REQ-24554-8.2.15.3-267"]
def onExpiry (s : State) : State × Bool :=
  if s.retransmissions < s.maximum then
    ({ s with retransmissions := s.retransmissions + 1 }, true)
  else ({ s with t5201Running := false, aborted := true }, false)

@[req "REQ-24554-8.2.15.3-268" "REQ-24554-8.2.15.3-269" "REQ-24554-8.2.15.3-270"]
def abort (s : State) : State :=
  deactivate { s with t5201Running := false, aborted := true }

/-- A target that decrypts the relay service code with the wrong materials discards the
request. -/
@[req "REQ-24554-8.2.15.3-271"]
def discardsUndecodable (decrypted : Option Nat) (configured : List Nat) : Bool :=
  decrypted.all (fun r => !configured.contains r)

end FiveGLean.TS24554.U2U.Security
