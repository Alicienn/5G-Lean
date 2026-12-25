/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.KeyUpdates
import FiveGLean.TS33501.NasProtection
import FiveGLean.TS33501.StateTransitions

/-!
# TS 33.501 clauses 6.9.3 and 6.9.6: what an AMF does with a received request

The source AMF checks the Registration Request that the target AMF forwards with
the 5G NAS security context it holds for the UE, and only then answers as
`sourceContextRequest` does. An initial AMF that reroutes a UE forwards the
whole request in clear text.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf FiveGLean.TS24501.Security

/-- Whether the MAC of a Registration Request is the one that the integrity algorithm of a
held context gives, with its K_NASint, the access of the request and the uplink NAS COUNT. A
partial context holds no algorithm and verifies nothing. -/
def sourceIntegrityCheck (A : Algorithms) (mac : NasAlgInput → Octets → BitVec 32)
    (held : SecCtx) (a : Access) (uplinkCount : NasCount)
    (request : SentRegistrationRequest) : Bool :=
  held.algs.any fun algs =>
    mac (nasMacInput A algs held.kamf a .uplink uplinkCount) request.octets == request.mac

/-- The source AMF answers the context request of the target AMF. When it finds the UE and the
integrity check of the Registration Request succeeds with the context of that access, the
response includes the SUPI and, under a local policy that does not change K_AMF, the current
context. -/
@[req "REQ-33501-6.9.3-002" "REQ-33501-6.9.3-003" "REQ-33501-6.9.3-004"]
def sourceAnswersContextRequest (A : Algorithms) (mac : NasAlgInput → Octets → BitVec 32)
    (found : Option HeldContext) (a : Access) (uplinkCount : NasCount)
    (request : SentRegistrationRequest) (horizontal : Bool) (newKsi : Ksi)
    (caps : UeSecurityCapabilities) : ContextResponse :=
  match found with
  | none => .notRetrievable
  | some h =>
    if h.current.any (sourceIntegrityCheck A mac · a uplinkCount request) then
      sourceContextRequest (some h) (integrityOk := true) horizontal
        (UInt32.ofNat uplinkCount.toNat) newKsi caps
    else .notRetrievable

/-- A UE that the source AMF cannot find, or whose request fails the integrity check, gets the
answer that its 5G-GUTI cannot be retrieved. -/
@[req "REQ-33501-6.9.3-008"]
theorem unidentified_or_tampered_request (A : Algorithms)
    (mac : NasAlgInput → Octets → BitVec 32) (found : Option HeldContext) (a : Access)
    (n : NasCount) (request : SentRegistrationRequest) (horizontal : Bool) (k : Ksi)
    (c : UeSecurityCapabilities)
    (hf : found = none ∨ ∃ h, found = some h ∧
      ∀ x, h.current = some x → sourceIntegrityCheck A mac x a n request = false) :
    sourceAnswersContextRequest A mac found a n request horizontal k c = .notRetrievable := by
  rcases hf with rfl | ⟨h, rfl, failed⟩
  · rfl
  · cases hc : h.current with
    | none => simp [sourceAnswersContextRequest, hc]
    | some x => simp [sourceAnswersContextRequest, hc, failed x hc]

/-- With a found UE, a successful integrity check and a local policy that changes K_AMF, the
response includes the SUPI and a new security context derived from the current one, and
nothing of the old one. -/
@[req "REQ-33501-6.9.3-005" "REQ-33501-6.9.3-006" "REQ-33501-6.9.3-007"]
theorem horizontal_answer_sends_only_new (A : Algorithms)
    (mac : NasAlgInput → Octets → BitVec 32) (h : HeldContext) (x : SecCtx) (a : Access)
    (n : NasCount) (request : SentRegistrationRequest) (k : Ksi) (c : UeSecurityCapabilities)
    (hc : h.current = some x) (verified : sourceIntegrityCheck A mac x a n request = true) :
    sourceAnswersContextRequest A mac (some h) a n request (horizontal := true) k c =
      .derived h.supi (kamfPrime x.kamf (.idle (UInt32.ofNat n.toNat))) k c := by
  simp [sourceAnswersContextRequest, sourceContextRequest, hc, verified]

/-- The Registration Request that the initial AMF forwards to the target AMF on a reroute:
the whole message in clear text. When the UE sent it ciphered in a NAS container, that is the
deciphered content of the container, else the message as received. -/
def rerouteRequest (decipher : Octets → Option Octets)
    (decode : Octets → Option InitialMessage) (received : InitialPdu) : Option InitialMessage :=
  match received.container with
  | none => some ⟨received.cleartext⟩
  | some container => (decipher container).bind decode

/-- For a UE with a NAS security context, the request forwarded on a reroute is the complete
message that the UE built, with every IE, and not the ciphered container or the cleartext IEs
alone. -/
@[req "REQ-33501-6.9.6-001"]
theorem reroute_forwards_complete_request (cipher : Octets → Octets)
    (decipher : Octets → Option Octets) (encode : InitialMessage → Octets)
    (decode : Octets → Option InitialMessage) (m : InitialMessage)
    (inverse : decipher (cipher (encode m)) = some (encode m))
    (decoded : decode (encode m) = some m) :
    rerouteRequest decipher decode (initialNasPdu (some cipher) encode m) = some m := by
  simp [rerouteRequest, initialNasPdu, inverse, decoded]

end FiveGLean.TS33501
