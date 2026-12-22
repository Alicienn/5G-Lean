/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.EapAka
import FiveGLean.TS33501.Contexts

/-!
# TS 33.501 clauses 6.1 and 6.2: the messages and side conditions of the runs

The content of the service responses and NAS messages of 5G AKA and EAP-AKA',
what triggers a failure or a new run, and the remaining key handling rules.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf FiveGLean.TS24501.Security

/-- The Nudm_UEAuthentication_Get response: the vector, the method it is for, and
the AKMA indication with the Routing indicator for an AKMA subscriber. -/
structure UdmGetResponse (Av : Type) where
  av : Av
  method : AuthMethod
  akma : Option Octets
  deriving Repr

@[req "REQ-33501-6.1.3.2.0-004" "REQ-33501-6.1.3.2.0-005"]
def udmResponseAka (he : HeAv) (routingIndicator : Option Octets) : UdmGetResponse HeAv :=
  { av := he, method := .fiveGAka, akma := routingIndicator }

@[req "REQ-33501-6.1.3.1-004"]
def udmResponseEap (av : AvPrime) (routingIndicator : Option Octets) : UdmGetResponse AvPrime :=
  { av, method := .eapAkaPrime, akma := routingIndicator }

/-- The NAS Authentication Request of 5G AKA: RAND, AUTN, ngKSI and ABBA. -/
structure AkaAuthRequest where
  rand : Octets
  autn : Octets
  ngKsi : Nat
  abba : Octets
  deriving DecidableEq, Repr

@[req "REQ-33501-6.1.3.2.0-009" "REQ-33501-6.1.3.2.0-010" "REQ-33501-6.1.3.2.0-011"]
def seafAkaRequest (av : SeAv) (ngKsi : Nat) : AkaAuthRequest :=
  { rand := av.rand, autn := av.autn, ngKsi, abba := seafAbba }

/-- The request shows the USIM exactly the values of the SE AV. -/
theorem seafAkaRequest_challenge (av : SeAv) (k : Nat) :
    (seafAkaRequest av k).rand = av.rand ∧ (seafAkaRequest av k).autn = av.autn := ⟨rfl, rfl⟩

/-- The EAP-Success the SEAF sends to the UE also carries ngKSI and ABBA. -/
@[req "REQ-33501-6.1.3.1-025" "REQ-33501-6.1.3.1-026"]
def seafEapSuccess (s : SeafEapSession) (eapSuccess : Octets) : EapNas := seafForward s eapSuccess

/-- The EAP packets that pass the SEAF in either direction are not changed. -/
@[req "REQ-33501-6.1.3.1-005" "REQ-33501-6.1.3.1-018" "REQ-33501-6.1.3.1-022"]
def seafRelay (eap : Octets) : Octets := eap

/-- The USIM answer to a challenge it cannot accept (MAC or synchronisation
failure) is a failure for the whole run. -/
@[req "REQ-33501-6.1.3.1-016" "REQ-33501-6.1.3.2.0-014"]
theorem usim_rejection_fails (k : EapKeys) (usim : Usim) (rand autn snn : Octets)
    (h : usim rand autn = .macFailure) :
    uePeer k usim rand autn snn = .error .macFailure ∧
      ueAuthenticate usim rand autn snn = .failure .macFailure := by
  simp [uePeer, ueAuthenticate, h]

/-- What the ME keeps of the USIM answer: a GPRS Kc the USIM computed is ignored
and stored nowhere. -/
structure UsimReturn where
  res : Octets
  ck : Octets
  ik : Octets
  gprsKc : Option Octets
  deriving Repr

@[req "REQ-33501-6.1.3.1-014" "REQ-33501-6.1.3.2.0-016"]
def meAccept (r : UsimReturn) : Octets × Octets × Octets := (r.res, r.ck, r.ik)

theorem gprsKc_ignored (r : UsimReturn) (k : Option Octets) :
    meAccept { r with gprsKc := k } = meAccept r := rfl

/-- If the RES* never arrives, the SEAF considers the authentication failed and
tells the AUSF. -/
structure SeafWait where
  reportFailureToAusf : Bool
  action : FailureAction
  deriving DecidableEq, Repr

@[req "REQ-33501-6.1.3.2.0-024"]
def seafOnNoResponse (id : InitialIdentity) : SeafWait :=
  { reportFailureToAusf := true, action := onSeafFailure id }

/-- After an Authentication Failure from the UE the AMF/SEAF may authenticate
again, according to its policy. -/
@[req "REQ-33501-6.1.3.3.1-002"]
def amfMayReauthenticate (policy : FailureCause → Bool) (c : FailureCause) : Bool := policy c

/-- The AUSF reports every finished authentication to the UDM, with the SUPI,
time, method and serving network name. -/
@[req "REQ-33501-6.1.3.1-020" "REQ-33501-6.1.3.2.0-030" "REQ-33501-6.1.4.1-007" "REQ-33501-6.1.4.1-008"]
def ausfReport (supi : Octets) (success : Bool) (now : Nat) (m : AuthMethod) (snn : String) :
    ResultConfirmation :=
  { supi, success, timestamp := now, method := m, servingNetworkName := snn }

/-- The anchor key of a successful run is the K_SEAF the SEAF received. -/
@[req "REQ-33501-6.1.3.2.0-034"]
def anchorKey : Confirmation → Option Octets
  | .success k _ => some k
  | .failure => none

/-- Reasons for which the UDM asks for a new primary authentication. -/
inductive ReauthReason where
  | ueProcedure
  | towardsUeProcedure
  | nfRequest (supi : Octets)
  | operatorPolicy
  deriving DecidableEq, Repr

/-- The UDM's local authentication policy decides for each reason. -/
@[req "REQ-33501-6.1.5.2-001" "REQ-33501-6.1.5.2-002" "REQ-33501-6.1.5.2-004" "REQ-33501-6.1.5.2-005"]
def udmTriggersAuthentication (policy : ReauthReason → Bool) (r : ReauthReason) : Bool := policy r

/-- The ARPF derives K_AUSF for 5G AKA and CK', IK' for EAP-AKA'. -/
@[req "REQ-33501-6.2.2.1-003" "REQ-33501-6.2.2.1-006"]
def arpfOutput : AuthMethod → List KeyName
  | .fiveGAka => [.kausf]
  | .eapAkaPrime => [.ckPrime, .ikPrime]

theorem arpfOutput_derived (m : AuthMethod) : ∀ n ∈ arpfOutput m, n ∈ Entity.derives .arpf := by
  cases m <;> simp [arpfOutput, Entity.derives]

/-- The AUSF derives K_AUSF for EAP-AKA' (with 5G AKA it receives it from the
UDM/ARPF) and then K_SEAF. -/
@[req "REQ-33501-6.2.2.1-005" "REQ-33501-6.2.2.1-010"]
def ausfDerivesFor : AuthMethod → List KeyName
  | .eapAkaPrime => [.kausf, .kseaf]
  | .fiveGAka => [.kseaf]

/-- The AMF derives K_AMF' for another AMF when its policy says so, and the
receiving AMF uses it as its K_AMF. -/
@[req "REQ-33501-6.2.2.1-014" "REQ-33501-6.2.2.1-015"]
def amfKeyForTransfer (deriveNew : Bool) (m : Mobility) (kamf : Octets) : Octets :=
  if deriveNew then kamfPrime kamf m else kamf

/-- The AMF derives K_NASint and K_NASenc for its own use (Annex A.8). -/
@[req "REQ-33501-6.2.2.1-016"]
def amfNasKeys (kamf : Octets) (integrity ciphering : UInt8) : Octets × Octets :=
  (algKey kamf .nasInt integrity 128, algKey kamf .nasEnc ciphering 128)

/-- The access-network keys the AMF derives from K_AMF, received from the SEAF or
as K_AMF' from another AMF. -/
@[req "REQ-33501-6.2.2.1-017" "REQ-33501-6.2.2.1-021"]
def amfAccessKey (kamf : Octets) (ulCount : UInt32) (a : AccessType) : Octets :=
  kgnb kamf ulCount a

/-- The NH and its chaining counter that the AMF sends to a gNB or another AMF. -/
structure NhWithCounter where
  nh : Octets
  ncc : Fin 8
  deriving DecidableEq, Repr

@[req "REQ-33501-6.2.2.1-020"]
def amfNextHop (kamf sync : Octets) (previousNcc : Fin 8) : NhWithCounter :=
  { nh := nextHop kamf sync, ncc := previousNcc + 1 }

/-- K_N3IWF is the MSK of IKEv2 between UE and N3IWF. -/
@[req "REQ-33501-6.2.2.1-023"]
def n3iwfMsk (kN3iwf : Octets) : Octets := kN3iwf

/-- What the UE's USIM and ME do with the key material: the USIM holds K and
(if provisioned) the home network public key, the ME derives every later key. -/
structure UsimContent where
  k : Octets
  homeNetworkPublicKey : Option Octets
  deriving Repr

@[req "REQ-33501-6.2.2.2-002" "REQ-33501-6.2.2.2-003"]
def usimOutput (u : UsimContent) (usim : Usim) (rand autn : Octets) : UsimAnswer :=
  if validLongTermKey u.k then usim rand autn else .macFailure

/-- The ME derives K_AUSF, K_SEAF, K_AMF and the keys below K_AMF. -/
@[req "REQ-33501-6.2.2.2-004" "REQ-33501-6.2.2.2-011" "REQ-33501-6.2.2.2-014" "REQ-33501-6.2.2.2-017"]
def meKeys : List KeyName := Entity.derives .me

theorem me_has_all_below_kausf :
    [.kausf, .kseaf, .kamf, .knasInt, .kgnb, .krrcInt, .kupEnc].all (meKeys.contains ·) := by
  decide

/-- K_SEAF and K_AMF go where K_AUSF goes. -/
@[req "REQ-33501-6.2.2.2-013" "REQ-33501-6.2.2.2-016"]
def storageOfAll (usim5g : Bool) : List (KeyName × Storage) :=
  [.kausf, .kseaf, .kamf].map (·, keyStorage usim5g)

/-- The deletion of a stored K_AUSF at power up that the UE may do for a USIM
without the 5G parameters extended storage: the ngKSI becomes `111`. -/
structure UeStored where
  kausf : Option Octets
  ksi : Option Ksi
  deriving DecidableEq, Repr

@[req "REQ-33501-6.2.2.2-022"]
def mayDeleteAtPowerUp (usim5g extended : Bool) (delete : Bool) (s : UeStored) : UeStored :=
  if usim5g && !extended && delete && s.kausf.isSome then { kausf := none, ksi := none } else s

theorem deletion_gives_111 (s : UeStored) (k : Octets) (h : s.kausf = some k) :
    encodeNgKsi (mayDeleteAtPowerUp true false true s).ksi = (false, 7) := by
  simp [mayDeleteAtPowerUp, h, encodeNgKsi]

/-- The ngKSI is stored with K_AMF and the 5G-GUTI, in the UE and in the AMF. -/
structure StoredNasKey where
  ksi : Ksi
  kamf : Octets
  guti : Option Octets
  deriving DecidableEq, Repr

@[req "REQ-33501-6.2.3.2-002"]
def storeNasKey (ksi : Ksi) (kamf : Octets) (guti : Option Octets) : StoredNasKey :=
  { ksi, kamf, guti }

/-- A UE without a valid K_AMF sends ngKSI `111`; the network may then run
authentication again. -/
@[req "REQ-33501-6.2.3.3-005" "REQ-33501-6.2.3.3-006"]
def networkMustObtainKamf (sent : Bool × Fin 8) : Bool := (decodeNgKsi sent).isNone

theorem no_key_triggers : networkMustObtainKamf (encodeNgKsi none) = true := by decide

/-- The ME stores the context of each PLMN on the USIM when it has the 5G
parameters storage, else in non-volatile memory; the latest K_AUSF is used by UE
and home network whatever the access that produced it. -/
@[req "REQ-33501-6.3.2.1-003" "REQ-33501-6.3.2.1-004"]
def plmnContextStorage (usim5g : Bool) : Storage := keyStorage usim5g

@[req "REQ-33501-6.3.2.1-005"]
def latestKausf (produced : List (Access × Octets)) : Option Octets :=
  produced.getLast?.map (·.2)

theorem latestKausf_any_access (l : List (Access × Octets)) (a : Access) (k : Octets) :
    latestKausf (l ++ [(a, k)]) = some k := by
  simp [latestKausf]

end FiveGLean.TS33501
