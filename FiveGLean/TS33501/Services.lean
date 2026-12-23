/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Features

/-!
# TS 33.501 clauses 14 to 18: security services, management, network slicing,
signalling monitoring and the forwarded mode of media related information

AES-CCM and the TLS exporter are abstract. The model covers the outputs of the
AUSF services, the slice specific authentication rules and, for the forwarded
mode, the nonce construction and replay protection.
-/

namespace FiveGLean.TS33501

/-! ## Services (clause 14) -/

/-- The expected UE acknowledgement MAC is returned exactly when the
acknowledgement is requested. -/
@[req "REQ-33501-14.1.3-001" "REQ-33501-14.1.3-002"]
def sorXmac {α : Type} (ackRequested : Bool) (compute : Unit → α) : Option α :=
  if ackRequested then some (compute ()) else none

@[req "REQ-33501-14.1.4-001" "REQ-33501-14.1.4-002"]
def upuXmac {α : Type} (ackRequested : Bool) (compute : Unit → α) : Option α :=
  sorXmac ackRequested compute

@[req "REQ-33501-14.3.2-001" "REQ-33501-14.3.2-002"]
def accessTokenOutput (t : AccessToken) : String × String × String × Option String × Option String :=
  (t.issuer, t.subject, t.audienceType, t.consumerPlmn, t.producerPlmn)

/-! ## Management interfaces (clause 15) -/

/-- A consumer outside the trust domain and its producer authenticate each other
over TLS with certificates or pre-shared keys. -/
@[req "REQ-33501-15.2-001" "REQ-33501-15.2-002" "REQ-33501-15.2-003"]
def managementMutualAuth (outsideTrustDomain tlsAuthenticated : Bool) : Bool :=
  !outsideTrustDomain || tlsAuthenticated

@[req "REQ-33501-15.3-001" "REQ-33501-15.3-002" "REQ-33501-15.3-003"]
def managementProtection : Mechanism × Protection := (.tls, .full)

inductive ManagementAuthorization where
  | oauth
  | localPolicy
  deriving DecidableEq, Repr

@[req "REQ-33501-15.4-001"]
def managementAllows (option : ManagementAuthorization) (tokenOk policyOk : Bool) : Bool :=
  match option with
  | .oauth => tokenOk
  | .localPolicy => policyOk

/-! ## Network slice access (clause 16) -/

/-- State of one S-NSSAI subject to slice specific authentication. -/
inductive NssaaStatus where
  | notRequired
  | pending
  | succeeded
  | failed
  deriving DecidableEq, Repr

/-- Allowed S-NSSAIs are granted only after primary authentication; those
pending or failed are left out. -/
@[req "REQ-33501-16.2-001" "REQ-33501-16.2-002" "REQ-33501-16.2-003" "REQ-33501-16.2-006"]
def allowedNssai (primaryDone : Bool) (slices : List (Nat × NssaaStatus)) : List Nat :=
  if primaryDone then
    (slices.filter fun s => s.2 == .notRequired || s.2 == .succeeded).map (·.1)
  else []

theorem nothing_before_primary (s : List (Nat × NssaaStatus)) : allowedNssai false s = [] := rfl

/-- Initial registration always authenticates; a later one may reuse a valid
context. NSSAA may be skipped by local information. -/
@[req "REQ-33501-16.2-004" "REQ-33501-16.2-005" "REQ-33501-16.2-007"]
def primaryNeeded (initial authenticatedWithContext : Bool) : Bool :=
  initial || !authenticatedWithContext

/-- The AMF is the EAP authenticator and reaches the AAA-S through the NSSAAF. -/
@[req "REQ-33501-16.3-001" "REQ-33501-16.3-002" "REQ-33501-16.3-003" "REQ-33501-16.3-004"]
def nssaaPath (aaaProxy : Bool) : List String :=
  if aaaProxy then ["UE", "AMF", "NSSAAF", "AAA-P", "AAA-S"]
  else ["UE", "AMF", "NSSAAF", "AAA-S"]

@[req "REQ-33501-16.3-005" "REQ-33501-16.3-006" "REQ-33501-16.3-007"]
def runNssaa (status : NssaaStatus) (skipByPolicy : Bool) : Bool :=
  match status with
  | .pending => true
  | .succeeded | .failed => !skipByPolicy
  | .notRequired => false

/-- The AMF asks for the EAP identity of the slice; the EAP exchange iterates. -/
@[req "REQ-33501-16.3-008" "REQ-33501-16.3-009"]
def nssaaFirstMessage (snssai : Nat) : Nat × String := (snssai, "EAP Identity Request")

@[req "REQ-33501-16.4-001" "REQ-33501-16.4-002" "REQ-33501-16.4-003"]
def onReauthRequest (snssai : Nat) (registered : Bool) (allowed : List Nat)
    (status : List (Nat × NssaaStatus)) : List (Nat × NssaaStatus) :=
  if registered && !allowed.contains snssai then status.filter (·.1 != snssai) else status

/-- Revocation removes the slice and its status; with nothing left the AMF uses
a default S-NSSAI that needs no NSSAA, else deregisters. -/
structure AfterRevocation where
  allowed : List Nat
  deregister : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-16.5-001" "REQ-33501-16.5-002" "REQ-33501-16.5-003" "REQ-33501-16.5-004"]
def revoke (snssai : Nat) (allowed : List Nat) (usableDefault : Option Nat) : AfterRevocation :=
  match allowed.filter (· != snssai), usableDefault with
  | [], some d => ⟨[d], false⟩
  | [], none => ⟨[], true⟩
  | l, _ => ⟨l, false⟩

theorem revoked_removed (s : Nat) (a : List Nat) (d : Option Nat) (h : d ≠ some s) :
    s ∉ (revoke s a d).allowed := by
  unfold revoke
  split
  · simp at h ⊢
    exact fun e => h e.symm
  · simp
  · simp

/-- The AMF also forgets the NSSAA status of the revoked S-NSSAI, so that NSSAA runs
again at the next registration with it. -/
@[req "REQ-33501-16.5-002"]
def revokeStatus (snssai : Nat) (status : List (Nat × NssaaStatus)) : List (Nat × NssaaStatus) :=
  status.filter (·.1 != snssai)

theorem revoked_status_forgotten (s : Nat) (st : List (Nat × NssaaStatus)) :
    ∀ x ∈ revokeStatus s st, x.1 ≠ s := by
  intro x hx
  simpa [revokeStatus] using (List.mem_filter.mp hx).2

/-- For an AF outside the operator domain the event filter is its AF service
identifier, which the NEF maps to an S-NSSAI and back. -/
@[req "REQ-33501-16.6.3-001" "REQ-33501-16.6.3-002" "REQ-33501-16.6.3-003" "REQ-33501-16.6.3-004"]
def nefFilter (mapping : List (Nat × String)) (afService : String) : Option Nat :=
  (mapping.find? (·.2 == afService)).map (·.1)

/-! ## Signalling traffic monitoring (clause 17) -/

@[req "REQ-33501-17.2-001" "REQ-33501-17.2-002" "REQ-33501-17.2-003"]
def stmManagementProtection : Mechanism × Protection := (.tls, .full)

@[req "REQ-33501-17.3-001" "REQ-33501-17.3-002" "REQ-33501-17.3-003" "REQ-33501-17.3-004"]
def stmStreamMechanism (udp : Bool) : Mechanism := if udp then .dtls else .tls

/-! ## Media related information in forwarded mode (clause 18) -/

/-- The QUIC connection between UPF and AS proxy: TLS 1.3 profile, certificate
matching the URL host. -/
@[req "REQ-33501-18.2.2-001" "REQ-33501-18.2.2-002" "REQ-33501-18.2.2-003" "REQ-33501-18.2.2-004"]
def upfAcceptsProxy (tls13Profile : Bool) (urlHost certificateName : String) : Bool :=
  tls13Profile && urlHost == certificateName

structure ForwardedPacket where
  mediaInfoLength : Nat
  counter : Option (BitVec 64)
  protectedInfo : List UInt8
  deriving DecidableEq, Repr

/-- Without media related information the length is 0 and no other field is
present. -/
@[req "REQ-33501-18.2.3-001" "REQ-33501-18.2.3-002"]
def transformPacket (encrypt : BitVec 64 → List UInt8 → List UInt8) (counter : BitVec 64)
    (info : Option (List UInt8)) : ForwardedPacket :=
  match info with
  | some i => ⟨i.length, some counter, encrypt counter i⟩
  | none => ⟨0, none, []⟩

/-- AES-128-CCM with a 64-bit tag and one key per direction. -/
structure ForwardedCipher where
  keyBits : Nat := 128
  tagBits : Nat := 64
  keyPerDirection : Bool := true
  deriving DecidableEq, Repr

@[req "REQ-33501-18.2.4-001" "REQ-33501-18.2.4-002" "REQ-33501-18.2.4-003"]
def forwardedCipher : ForwardedCipher := {}

/-- Keys come from the TLS 1.3 exporter of the QUIC connection, a new one every
2^24 invocations. -/
@[req "REQ-33501-18.2.5-001" "REQ-33501-18.2.5-002" "REQ-33501-18.2.5-003"]
def keyEpoch (invocations : Nat) : Nat := invocations / 2 ^ 24

theorem epoch_changes (n : Nat) : keyEpoch (n + 2 ^ 24) = keyEpoch n + 1 := by
  unfold keyEpoch
  omega

/-- The 96-bit nonce: the low 32 bits of the VCID followed by the counter. -/
@[req "REQ-33501-18.2.6-001"]
def forwardedNonce (vcid : BitVec 32) (counter : BitVec 64) : BitVec 96 := vcid ++ counter

theorem forwardedNonce_injective (v v' : BitVec 32) (c c' : BitVec 64)
    (h : forwardedNonce v c = forwardedNonce v' c') : v = v' ∧ c = c' := by
  unfold forwardedNonce at h
  constructor
  · apply BitVec.eq_of_getElem_eq
    intro i hi
    have := congrArg (fun x : BitVec 96 => x.getLsbD (64 + i)) h
    rw [BitVec.getLsbD_append, BitVec.getLsbD_append] at this
    have h64 : ¬ 64 + i < 64 := by omega
    have hsub : 64 + i - 64 = i := by omega
    simp only [h64, ite_false, hsub] at this
    rwa [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hi] at this
  · apply BitVec.eq_of_getElem_eq
    intro i hi
    have := congrArg (fun x : BitVec 96 => x.getLsbD i) h
    rw [BitVec.getLsbD_append, BitVec.getLsbD_append] at this
    simp only [hi, ite_true] at this
    rwa [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hi] at this

/-- Each counter is accepted once; a repeated one discards the packet. -/
@[req "REQ-33501-18.2.6-002" "REQ-33501-18.2.6-003"]
def acceptCounter (seen : List (BitVec 64)) (c : BitVec 64) : Option (List (BitVec 64)) :=
  if seen.contains c then none else some (c :: seen)

theorem counter_once (seen seen' : List (BitVec 64)) (c : BitVec 64)
    (h : acceptCounter seen c = some seen') : acceptCounter seen' c = none := by
  unfold acceptCounter at h ⊢
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    simp

/-- A VCID is never reused on a QUIC connection. -/
@[req "REQ-33501-18.2.7-001"]
def registerVcid (used : List (BitVec 32)) (v : BitVec 32) : Option (List (BitVec 32)) :=
  if used.contains v then none else some (v :: used)

end FiveGLean.TS33501
