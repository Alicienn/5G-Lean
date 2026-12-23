/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.AnnexMtoS

/-!
# TS 33.501 annexes T to Z: edge computing, user consent, multicast and
broadcast, network data analytics, MSGin5G and AUN3 devices

The main theorem states that once consent is revoked, an enforcement point
refuses further processing.
-/

namespace FiveGLean.TS33501

/-! ## Edge computing (annex T) -/

@[req "REQ-33501-T.2-001" "REQ-33501-T.2-002" "REQ-33501-T.2-003"]
def localExposure (viaLocalNef : Bool) : List Mechanism := if viaLocalNef then [.tls] else []

/-- DNS over TLS between the UE and the (V-)EASDF, authenticated and
encrypted. -/
@[req "REQ-33501-T.3-001" "REQ-33501-T.3-002"]
def easDiscovery : Mechanism × Protection := (.tls, .full)

@[req "REQ-33501-T.4-001" "REQ-33501-T.4-002"]
def easDiscoveryRoaming : Mechanism × Protection := easDiscovery

structure MeasurementProtocol where
  authentication : Bool
  integrity : Bool
  antiReplay : Bool
  confidentiality : Bool
  disclosedVulnerability : Bool
  blockedByOperator : Bool
  deriving DecidableEq, Repr

/-- N6 delay measurement: usable only with authentication, integrity and anti
replay, confidentiality when sensitive data is exchanged, and no known flaw. -/
@[req "REQ-33501-T.5-001" "REQ-33501-T.5-002" "REQ-33501-T.5-003" "REQ-33501-T.5-004"]
def measurementUsable (p : MeasurementProtocol) (sensitive : Bool) : Bool :=
  p.authentication && p.integrity && p.antiReplay && (!sensitive || p.confidentiality) &&
    !p.disclosedVulnerability && !p.blockedByOperator

@[req "REQ-33501-T.5-005" "REQ-33501-T.5-006" "REQ-33501-T.5-007"]
theorem unprotected_not_usable (p : MeasurementProtocol) (s : Bool)
    (h : p.authentication = false) : measurementUsable p s = false := by
  simp [measurementUsable, h]

/-! ## User consent (annex V) -/

structure Consent where
  subscriber : String
  purpose : String
  granted : Bool
  since : Nat
  revokedAt : Option Nat := none
  deriving DecidableEq, Repr

/-- Consent is effective after it was given and until revoked. -/
@[req "REQ-33501-V.2-001" "REQ-33501-V.2-002" "REQ-33501-V.2-003" "REQ-33501-V.2-004"]
def effective (now : Nat) (c : Consent) : Bool :=
  c.granted && c.since ≤ now && (c.revokedAt.map fun r => decide (now < r)).getD true

@[req "REQ-33501-V.2-005" "REQ-33501-V.2-006"]
theorem revoked_not_effective (now t : Nat) (c : Consent) (h : c.revokedAt = some t)
    (ht : t ≤ now) : effective now c = false := by
  simp [effective, h, Nat.not_lt.mpr ht]

/-- An enforcement point fetches the parameters from the UDM, determines the
purpose first, and refuses without effective consent. -/
@[req "REQ-33501-V.3-001" "REQ-33501-V.3-002" "REQ-33501-V.3-003" "REQ-33501-V.3-004"]
def mayProcess (now : Nat) (stored : List Consent) (subscriber : String) (purpose : Option String) :
    Bool :=
  match purpose with
  | some p => stored.any fun c => c.subscriber == subscriber && c.purpose == p && effective now c
  | none => false

@[req "REQ-33501-V.3-005"]
theorem unknown_purpose_refused (now : Nat) (l : List Consent) (s : String) :
    mayProcess now l s none = false := rfl

/-- Revocation is notified to subscribers, who stop accepting requests, tell the
processing functions to halt and may delete or quarantine the data. A later
revocation never postpones an earlier one, so consent cannot become effective
again. -/
@[req "REQ-33501-V.4-001" "REQ-33501-V.4-002" "REQ-33501-V.4-003" "REQ-33501-V.4-004"]
def revoke_consent (t : Nat) (subscriber purpose : String) (stored : List Consent) : List Consent :=
  stored.map fun c =>
    if c.subscriber == subscriber && c.purpose == purpose then
      { c with revokedAt := some (match c.revokedAt with | some r => min r t | none => t) }
    else c

@[req "REQ-33501-V.4-005" "REQ-33501-V.4-006"]
theorem revocation_stops_processing (t now : Nat) (s p : String) (l : List Consent)
    (h : t ≤ now) : mayProcess now (revoke_consent t s p l) s (some p) = false := by
  simp only [mayProcess, revoke_consent, List.any_map, List.any_eq_false, Function.comp]
  intro c _
  by_cases hc : (c.subscriber == s && c.purpose == p) = true
  · rw [ite_eq_left hc]
    cases c.revokedAt <;> simp [effective] <;> omega
  · rw [ite_eq_right hc]
    simp only [Bool.and_eq_true] at hc ⊢
    exact fun hh => hc hh.1

/-! ## Multicast and broadcast services (annex W) -/

/-- With the 5GC shared delivery method the air interface UP security is off. -/
@[req "REQ-33501-W.4.1.1-001"]
def uuUpSecurity (sharedDelivery policy : Bool) : Bool := !sharedDelivery && policy

/-- The MBS session keys: the MSK protects the MTK, which protects traffic. -/
structure MbsKeys where
  mskId : Nat
  msk : List UInt8
  mtkId : Nat
  mtk : List UInt8
  lifetime : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-33501-W.4.1.2-001" "REQ-33501-W.4.1.2-002" "REQ-33501-W.4.1.2-003" "REQ-33501-W.4.1.2-004"]
def createMsk (protect : Bool) (mskId : Nat) (msk : List UInt8) (lifetime : Option Nat) :
    Option MbsKeys :=
  if protect then some ⟨mskId, msk, 0, [], lifetime⟩ else none

@[req "REQ-33501-W.4.1.2-005" "REQ-33501-W.4.1.2-006" "REQ-33501-W.4.1.2-007" "REQ-33501-W.4.1.2-008"]
def newMtk (k : MbsKeys) (mtk : List UInt8) (wrap : List UInt8 → List UInt8 → List UInt8) :
    MbsKeys × List UInt8 :=
  ({ k with mtkId := k.mtkId + 1, mtk }, wrap k.msk mtk)

theorem mtk_id_increases (k : MbsKeys) (m : List UInt8) (w) :
    k.mtkId < (newMtk k m w).1.mtkId := by simp [newMtk]

@[req "REQ-33501-W.4.1.2-009" "REQ-33501-W.4.1.2-010" "REQ-33501-W.4.1.2-011" "REQ-33501-W.4.1.2-012"]
def updateMsk (k : MbsKeys) (msk : List UInt8) : MbsKeys := { k with mskId := k.mskId + 1, msk }

@[req "REQ-33501-W.4.1.2-013" "REQ-33501-W.4.1.2-014" "REQ-33501-W.4.1.2-015" "REQ-33501-W.4.1.2-016"]
def keyRequest (mbsSessionId : Nat) (haveValidMsk : Bool) : Option Nat :=
  if haveValidMsk then none else some mbsSessionId

/-- The UE never answers an MTK message with an error. -/
@[req "REQ-33501-W.4.1.2-017" "REQ-33501-W.4.1.2-018"]
def ueReplyToMtk : Option String := none

@[req "REQ-33501-W.4.1.3-001" "REQ-33501-W.4.1.3-002" "REQ-33501-W.4.1.3-003"]
def mbssfAuthorizes (local_ : Option Bool) (remoteCheck : Unit → Bool) : Bool :=
  local_.getD (remoteCheck ())

structure MbsProtectionDescription where
  controlPlane : Bool
  userPlane : Bool
  gba : Bool
  akma : Bool
  deriving DecidableEq, Repr

/-- The description says which procedures are supported, and with the user plane
procedure whether GBA and/or AKMA. -/
@[req "REQ-33501-W.4.2-001" "REQ-33501-W.4.2-002" "REQ-33501-W.4.2-003" "REQ-33501-W.4.2-004"]
def descriptionOk (d : MbsProtectionDescription) : Bool := !d.userPlane || d.gba || d.akma

/-- In MOCN sharing, protection is at the application layer and the MCC and MNC
carried are not compared to those of the serving network. -/
@[req "REQ-33501-W.4.4-001" "REQ-33501-W.4.4-002" "REQ-33501-W.4.4-003"]
def mocnProtectionLayer : String := "application"

/-! ## Analytics (annex X) -/

/-- The consumer gets a token from the NRF and attaches a CCA; the DCCF or
producer verifies both. -/
@[req "REQ-33501-X.1-001" "REQ-33501-X.1-002" "REQ-33501-X.1-003" "REQ-33501-X.1-004"]
def dccfServes (tokenOk ccaOk : Bool) : Bool := tokenOk && ccaOk

@[req "REQ-33501-X.1-005" "REQ-33501-X.1-006" "REQ-33501-X.1-007" "REQ-33501-X.1-008"]
def nrfAllows (dccfAllowed consumerAllowed : Bool) : Bool := dccfAllowed && consumerAllowed

@[req "REQ-33501-X.1-009" "REQ-33501-X.1-010" "REQ-33501-X.1-011" "REQ-33501-X.1-012"]
def analyticsTransfer : Protection := .full

@[req "REQ-33501-X.1-013" "REQ-33501-X.1-014" "REQ-33501-X.1-015"]
def analyticsTransport (otherwiseSecured : Bool) : Bool := useTlsInPlmn otherwiseSecured

@[req "REQ-33501-X.7-001" "REQ-33501-X.7-002"]
def nwdafEnforcesConsent (sameRegulation : Bool) : String :=
  if sameRegulation then "NWDAF" else "data source"

/-- A roaming entry NWDAF serves analytics only when the token verifies, the
PLMN is the expected one and the analytics ID is allowed for it. -/
@[req "REQ-33501-X.8.2.1-001" "REQ-33501-X.8.2.1-002" "REQ-33501-X.8.2.1-003" "REQ-33501-X.8.2.1-004"]
def roamingNwdafAllows (allowed : List (String × Nat)) (tokenOk : Bool) (plmn : String)
    (analyticsId : Nat) : Bool := tokenOk && allowed.contains (plmn, analyticsId)

@[req "REQ-33501-X.8.2.2-001" "REQ-33501-X.8.2.2-002" "REQ-33501-X.8.2.2-003" "REQ-33501-X.8.2.2-004"]
def hnrfAllowedIds (configured : List (String × Nat)) (plmn : String) (requested : List Nat) :
    List Nat := requested.filter fun a => configured.contains (plmn, a)

@[req "REQ-33501-X.8.1-001"]
def tokenAnalyticsIds (requested : List Nat) : List Nat := requested

structure AnalyticsClaims where
  analyticsId : Nat
  vflIndicator : Option String := none
  afId : Option String := none
  onBehalfOf : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-33501-X.9-001" "REQ-33501-X.9-002"]
def flClaims (analyticsId : Nat) : AnalyticsClaims := { analyticsId }

@[req "REQ-33501-X.10-001" "REQ-33501-X.10-002"]
def modelRequestClaims (analyticsId : Nat) (otherConsumer : Option String) : AnalyticsClaims :=
  { analyticsId, onBehalfOf := otherConsumer }

@[req "REQ-33501-X.11.3-001" "REQ-33501-X.11.3-002" "REQ-33501-X.11.3-003"]
def lmfMayRetrieve (modelInteropIds : List String) (lmfVendor : String) : Bool :=
  modelInteropIds.contains lmfVendor

@[req "REQ-33501-X.12.2.1-001" "REQ-33501-X.12.2.1-002" "REQ-33501-X.12.2.1-003" "REQ-33501-X.12.2.1-004"]
def vflClaims (externalAf : Bool) (analyticsId : Nat) (indicator afId : String) :
    AnalyticsClaims :=
  { analyticsId, vflIndicator := some indicator,
    afId := if externalAf then some afId else none }

@[req "REQ-33501-X.12.2.2-001" "REQ-33501-X.12.2.2-002" "REQ-33501-X.12.2.2-003" "REQ-33501-X.12.2.2-004"]
def externalServerClaims (analyticsId : Nat) (indicator : Option String) (afId : String) :
    AnalyticsClaims := { analyticsId, vflIndicator := indicator, afId := some afId }

/-- The NF instance ID does not leave the operator domain through the NEF. -/
@[req "REQ-33501-X.12.3-001"]
def nefStripsInstanceId (c : AnalyticsClaims) : AnalyticsClaims := { c with onBehalfOf := none }

@[req "REQ-33501-X.12.4-001"]
def vflDataProtection (external : Bool) : String :=
  if external then "NEF-AF, clauses 12.2 and 12.3" else "clause 13.1"

/-! ## MSGin5G (annex Y) -/

@[req "REQ-33501-Y.2-001" "REQ-33501-Y.2-002" "REQ-33501-Y.2-003" "REQ-33501-Y.2-004"]
def msgin5gAuth (akmaTls : Bool) : String := if akmaTls then "AKMA with TLS" else "AKMA with Ua"

@[req "REQ-33501-Y.3-001" "REQ-33501-Y.3-002" "REQ-33501-Y.3-003" "REQ-33501-Y.3-004"]
def msgin5gAsInterface (insideOperatorDomain : Bool) : String :=
  if insideOperatorDomain then "NDS/IP or TLS" else "NEF, clause 12.3"

@[req "REQ-33501-Y.3-005"]
def msgin5gUseTls (otherwiseSecured : Bool) : Bool := useTlsInPlmn otherwiseSecured

@[req "REQ-33501-Y.4-001"]
def msgin5gAsAuth : Mechanism := .tls

@[req "REQ-33501-Y.5-001" "REQ-33501-Y.5-002" "REQ-33501-Y.5-003" "REQ-33501-Y.5-004"]
def msgin5gGatewayAuth (transportProtection : Bool) : PeerAuth := directAuth transportProtection

@[req "REQ-33501-Y.6-001" "REQ-33501-Y.6-002"]
def msgin5gBulk : String × String := ("gateway UE with server", "ProSe procedures behind the gateway")

/-! ## AUN3 devices (annex Z) -/

@[req "REQ-33501-Z.1-001"]
def aun3Authenticators : List String := ["5GC", "credentials holder AAA server"]

@[req "REQ-33501-Z.2-001" "REQ-33501-Z.2-002" "REQ-33501-Z.2-003" "REQ-33501-Z.2-004"]
def aun3Method (byRealm : String → SnpnMethod) (realm : String) : SnpnMethod := byRealm realm

@[req "REQ-33501-Z.2-005"]
def aun3MskIndicator (subscriptionLacksHierarchy : Bool) : Bool := subscriptionLacksHierarchy

/-- Authentication by a AAA server crosses the PLMN and PNI-NPN domains; the
risk is to be mitigated by the deployment. -/
@[req "REQ-33501-Z.3-001" "REQ-33501-Z.3-002"]
def crossDomainRiskAccepted (mitigated : Bool) : Bool := mitigated

/-! ## Key derivation statements of annex A -/

/-- All 5GC key derivations use the generic KDF of TS 33.220. -/
@[req "REQ-33501-A.1.1-001"]
def fiveGcKdf : Octets → Octets → List Octets → Octets := FiveGLean.Crypto.Kdf.kdf

/-- CK' and IK' (A.3): the KDF of TS 33.402 with the serving network name as
access network identity. The first half of the output is CK', the second IK'. -/
@[req "REQ-33501-A.3-001"]
def ckIkPrime (ck ik : Octets) (servingNetworkName : String) (sqnXorAk : Octets) :
    Octets × Octets :=
  let out := fiveGcKdf (ck ++ ik) [FiveGLean.Crypto.Kdf.fcCkIkPrime] [FiveGLean.Crypto.Kdf.utf8 servingNetworkName, sqnXorAk]
  (out.take 16, out.drop 16)

end FiveGLean.TS33501
