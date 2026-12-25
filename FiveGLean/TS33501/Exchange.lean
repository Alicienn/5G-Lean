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

/-- The UDM returns the 5G HE AV to the AUSF, marked for 5G AKA; `akmaSubscription` is the
Routing indicator of a subscriber that has an AKMA subscription. -/
@[req "REQ-33501-6.1.3.2.0-004" "REQ-33501-6.1.3.2.0-005" "REQ-33501-6.2.2.1-004"]
def udmResponseAka (he : HeAv) (akmaSubscription : Option Octets) : UdmGetResponse HeAv :=
  { av := he, method := .fiveGAka, akma := akmaSubscription }

/-- The UDM sends AV' to the AUSF, marked for EAP-AKA'. -/
@[req "REQ-33501-6.1.3.1-003" "REQ-33501-6.1.3.1-004" "REQ-33501-6.2.2.1-004"]
def udmResponseEap (av : AvPrime) (akmaSubscription : Option Octets) : UdmGetResponse AvPrime :=
  { av, method := .eapAkaPrime, akma := akmaSubscription }

/-- The NAS Authentication Request of 5G AKA: RAND, AUTN, ngKSI and ABBA. -/
structure AkaAuthRequest where
  rand : Octets
  autn : Octets
  ngKsi : Nat
  abba : Octets
  deriving DecidableEq, Repr

@[req "REQ-33501-6.1.3.2.0-009" "REQ-33501-6.1.3.2.0-010" "REQ-33501-6.1.3.2.0-011"
  "REQ-33501-6.1.3.2.0-012"]
def seafAkaRequest (av : SeAv) (ngKsi : Nat) : AkaAuthRequest :=
  { rand := av.rand, autn := av.autn, ngKsi, abba := seafAbba }

/-- The SEAF sets ABBA to 0x0000, in 5G AKA and in EAP-AKA'. -/
@[req "REQ-33501-A.7.1-002"]
theorem seaf_sets_abba (av : SeAv) (ngKsi : Nat) :
    (seafAkaRequest av ngKsi).abba = [0x00, 0x00] ∧
      (seafEapSession ngKsi).abba = [0x00, 0x00] := ⟨rfl, rfl⟩

/-- The UE derives K_AMF with the ABBA of the Authentication Request it received. -/
@[req "REQ-33501-A.7.1-003"]
def ueKamfFromRequest (kseafUe supi : Octets) (request : AkaAuthRequest) : Octets :=
  ueKamf kseafUe supi request.abba

/-- The ABBA the UE puts in the K_AMF derivation is the one the SEAF provided. -/
@[req "REQ-33501-A.7.1-001"]
theorem abba_provided_by_seaf (kseafUe supi : Octets) (av : SeAv) (ngKsi : Nat) :
    ueKamfFromRequest kseafUe supi (seafAkaRequest av ngKsi) =
      FiveGLean.Crypto.Kdf.kamf kseafUe supi seafAbba :=
  rfl

/-- The request shows the USIM exactly the values of the SE AV. -/
theorem seafAkaRequest_challenge (av : SeAv) (k : Nat) :
    (seafAkaRequest av k).rand = av.rand ∧ (seafAkaRequest av k).autn = av.autn := ⟨rfl, rfl⟩

/-- If the USIM rejects AUTN, for a wrong MAC or a stale sequence number, the ME answers with
the failure of clause 6.1.3 and no keys are derived. -/
@[req "REQ-33501-6.1.3.1-016"]
theorem usim_rejection_fails (k : EapKeys) (usim : Usim) (rand autn snn : Octets) :
    (usim rand autn = .macFailure →
      uePeer k usim rand autn snn = .error .macFailure ∧
        ueAuthenticate usim rand autn snn = .failure .macFailure) ∧
    (∀ auts, usim rand autn = .syncFailure auts →
      uePeer k usim rand autn snn = .error (.syncFailure auts) ∧
        ueAuthenticate usim rand autn snn = .failure (.syncFailure auts)) := by
  constructor
  · intro h
    simp [uePeer, ueAuthenticate, h]
  · intro auts h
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

/-- What the SEAF sends to the AUSF about a challenge: the confirmation with RES*, or the
indication that the authentication failed. -/
inductive SeafToAusf where
  | confirmation (request : NausfConfirmRequest)
  | failureIndication
  deriving DecidableEq, Repr

/-- If the RES* never arrives, the SEAF considers the authentication failed and
tells the AUSF. -/
structure SeafWait where
  toAusf : SeafToAusf
  action : FailureAction
  deriving DecidableEq, Repr

@[req "REQ-33501-6.1.3.2.0-024"]
def seafOnNoResponse (id : InitialIdentity) : SeafWait :=
  { toAusf := .failureIndication, action := onSeafFailure id }

/-- What the AMF/SEAF can do after an Authentication Failure of the UE: nothing more, or
initiate a new authentication with a new Authentication Request. -/
inductive AfterAuthFailure : FailureCause → Option AkaAuthRequest → Prop where
  | stop (c : FailureCause) : AfterAuthFailure c none
  | again (c : FailureCause) (av : SeAv) (ngKsi : Nat) :
      AfterAuthFailure c (some (seafAkaRequest av ngKsi))

/-- Whatever the cause of the failure, a new authentication is allowed. -/
@[req "REQ-33501-6.1.3.3.1-002"]
theorem new_authentication_allowed (c : FailureCause) (av : SeAv) (ngKsi : Nat) :
    AfterAuthFailure c (some (seafAkaRequest av ngKsi)) := .again c av ngKsi

/-- The AUSF reports every finished authentication to the UDM, with the SUPI,
time, method and serving network name. -/
@[req "REQ-33501-6.1.3.1-020" "REQ-33501-6.1.3.2.0-030" "REQ-33501-6.1.4.1-007" "REQ-33501-6.1.4.1-008"]
def ausfReport (supi : Octets) (success : Bool) (now : Nat) (m : AuthMethod) (snn : String) :
    ResultConfirmation :=
  { supi, success, timestamp := now, method := m, servingNetworkName := snn }

/-- The report that the AUSF sends to the UDM upon the outcome of an authentication. -/
def ausfOnOutcome (supi : Octets) (c : Confirmation) (now : Nat) (m : AuthMethod)
    (snn : String) : ResultConfirmation :=
  ausfReport supi (match c with | .success _ _ => true | .failure => false) now m snn

/-- Whether the authentication succeeded or failed, the AUSF informs the UDM, which records
the outcome. -/
@[req "REQ-33501-5.8.2-009"]
theorem udm_informed_of_outcome (supi : Octets) (c : Confirmation) (now : Nat) (m : AuthMethod)
    (snn : String) (clearOld : Bool) (ausf : Nat) (s : UdmAuthStatus) :
    (udmConfirm clearOld ausf (ausfOnOutcome supi c now m snn) s).status.last =
        some (ausfOnOutcome supi c now m snn) ∧
      ((ausfOnOutcome supi c now m snn).success = true ↔ ∃ kseaf x, c = .success kseaf x) := by
  cases c <;> simp [ausfOnOutcome, ausfReport, udmConfirm]

/-- The anchor key of a successful run is the K_SEAF the SEAF received. -/
def anchorKey : Confirmation → Option Octets
  | .success k _ => some k
  | .failure => none

/-- The event for which the UDM may ask for a new primary authentication. -/
inductive ReauthReason where
  /-- A procedure initiated by the UE, such as a registration. -/
  | ueProcedure
  /-- A procedure towards the UE, such as SoR or UPU. -/
  | towardsUeProcedure
  /-- A request of another network function. -/
  | nfRequest
  deriving DecidableEq, Repr

/-- The operator authentication policy configured in the UDM. -/
structure UdmAuthPolicy where
  onUeProcedure : Bool
  onTowardsUeProcedure : Bool
  onNfRequest : Bool
  deriving DecidableEq, Repr

/-- The UDM initiates primary authentication on an event when its local policy says so. -/
@[req "REQ-33501-6.1.5.2-001" "REQ-33501-6.1.5.2-002"]
def udmTriggersAuthentication (p : UdmAuthPolicy) : ReauthReason → Bool
  | .ueProcedure => p.onUeProcedure
  | .towardsUeProcedure => p.onTowardsUeProcedure
  | .nfRequest => p.onNfRequest

/-- The Nudm_UECM_AuthTrigger Request of a network function. -/
structure AuthTriggerRequest where
  supi : Octets
  deriving DecidableEq, Repr

/-- The answer of the UDM to such a request, with the SUPI whose authentication it starts. -/
structure AuthTriggerResult where
  acknowledged : Bool
  reauthenticate : Option Octets
  deriving DecidableEq, Repr

/-- The request a network function builds, with the SUPI of the target UE. -/
@[req "REQ-33501-6.1.5.2-004"]
def nfAuthTriggerRequest (supi : Octets) : AuthTriggerRequest := { supi }

/-- The UDM takes such a request: it sends the response if it chooses to acknowledge and, if
its policy says so, authenticates that SUPI. -/
@[req "REQ-33501-6.1.5.2-005"]
def udmOnAuthTrigger (p : UdmAuthPolicy) (acknowledge : Bool) (r : AuthTriggerRequest) :
    AuthTriggerResult :=
  { acknowledged := acknowledge
    reauthenticate := if udmTriggersAuthentication p .nfRequest then some r.supi else none }

/-- The AMF derives K_AMF' for another AMF when its policy says so. -/
@[req "REQ-33501-6.2.2.1-014"]
def amfKeyForTransfer (deriveNew : Bool) (m : Mobility) (kamf : Octets) : Octets :=
  if deriveNew then kamfPrime kamf m else kamf

/-- The AMF derives K_NASint and K_NASenc for its own use (Annex A.8). -/
@[req "REQ-33501-6.2.2.1-016"]
def amfNasKeys (kamf : Octets) (integrity ciphering : UInt8) : Octets × Octets :=
  (algKey kamf .nasInt integrity 128, algKey kamf .nasEnc ciphering 128)

/-- The access-network key the AMF derives from K_AMF. -/
@[req "REQ-33501-6.2.2.1-017"]
def amfAccessKey (kamf : Octets) (ulCount : UInt32) (a : AccessType) : Octets :=
  kgnb kamf ulCount a

/-- The key that the Initial Context Setup Request carries to the gNB: K_gNB and no NH. -/
structure InitialContextSetupKey where
  kgnb : Octets
  deriving DecidableEq, Repr

/-- At the initial connection setup the AMF derives K_gNB and sends it to the gNB, without
any NH. -/
@[req "REQ-33501-6.2.2.1-018" "REQ-33501-6.8.1.2.2-003" "REQ-33501-6.9.2.1.1-002"]
def amfSendKgnb (kamf : Octets) (ulCount : UInt32) : InitialContextSetupKey :=
  { kgnb := amfAccessKey kamf ulCount .threeGpp }

/-- What the ME derives below K_AMF. -/
structure MeSubkeys where
  knasInt : Octets
  knasEnc : Octets
  kgnb : Octets
  kn3iwf : Octets
  deriving DecidableEq, Repr

/-- The ME derives the NAS keys and the access network keys from its K_AMF. -/
def meSubkeys (kamfUe : Octets) (integrity ciphering : UInt8) (ulCount : UInt32) : MeSubkeys :=
  { knasInt := algKey kamfUe .nasInt integrity 128
    knasEnc := algKey kamfUe .nasEnc ciphering 128
    kgnb := kgnb kamfUe ulCount .threeGpp
    kn3iwf := kgnb kamfUe ulCount .nonThreeGpp }

/-- A key that is derived from K_AMF, with what its derivation takes besides K_AMF. -/
inductive KamfChild where
  | knasInt (algorithm : UInt8)
  | knasEnc (algorithm : UInt8)
  | kgnb (ulCount : UInt32)
  /-- K_N3IWF; K_TNGF, K_TWIF and K_WAGF are derived in the same way. -/
  | kn3iwf (ulCount : UInt32)
  | nextHop (sync : Octets)
  | kamfPrime (mobility : Mobility)
  | kasmeIdle (ulCount : Octets)
  | kasmeHandover (dlCount : Octets)
  | kasmeSrvcc (dlCount : Octets)

/-- The ME generates every key that is derived from its K_AMF. -/
@[req "REQ-33501-6.2.2.2-017"]
def meDeriveFromKamf (kamfUe : Octets) : KamfChild → Octets
  | .knasInt algorithm => algKey kamfUe .nasInt algorithm 128
  | .knasEnc algorithm => algKey kamfUe .nasEnc algorithm 128
  | .kgnb count => kgnb kamfUe count .threeGpp
  | .kn3iwf count => kgnb kamfUe count .nonThreeGpp
  | .nextHop sync => nextHop kamfUe sync
  | .kamfPrime mobility => kamfPrime kamfUe mobility
  | .kasmeIdle count => kasmeIdle kamfUe count
  | .kasmeHandover count => kasmeHo kamfUe count
  | .kasmeSrvcc count => kasmeSrvcc kamfUe count

/-- The ME and the AMF agree on the keys when both use the same K_AMF. -/
theorem me_amf_subkeys_agree (kamf : Octets) (i c : UInt8) (n : UInt32) :
    ((meSubkeys kamf i c n).knasInt, (meSubkeys kamf i c n).knasEnc) = amfNasKeys kamf i c ∧
      (meSubkeys kamf i c n).kgnb = (amfSendKgnb kamf n).kgnb := ⟨rfl, rfl⟩

/-- What the USIM holds: K and, if provisioned by the home operator, the home network public
key used to conceal the SUPI. -/
structure UsimContent where
  k : Octets
  homeNetworkPublicKey : Option Octets
  deriving Repr

/-- The USIM stores K and the home network public key that the home operator provisions, if
it provisions one. -/
@[req "REQ-33501-6.2.2.2-003"]
def provisionUsim (k : Octets) (operatorKey : Option Octets) : UsimContent :=
  { k, homeNetworkPublicKey := operatorKey }

/-- K_NASint is derived from K_AMF, by the ME as by the AMF, for one integrity algorithm,
and serves NAS integrity only. -/
@[req "REQ-33501-6.2.1-001"]
theorem knasInt_from_kamf (kamf : Octets) (integrity ciphering : UInt8) (ulCount : UInt32) :
    (amfNasKeys kamf integrity ciphering).1 = algKey kamf .nasInt integrity 128 ∧
      (meSubkeys kamf integrity ciphering ulCount).knasInt = algKey kamf .nasInt integrity 128 ∧
      KeyName.parents .knasInt = [.kamf] ∧ KeyName.knasInt.purpose = some .nasIntegrity :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- K_NASenc is derived from K_AMF, by the ME as by the AMF, for one ciphering algorithm,
and serves NAS ciphering only. -/
@[req "REQ-33501-6.2.1-002"]
theorem knasEnc_from_kamf (kamf : Octets) (integrity ciphering : UInt8) (ulCount : UInt32) :
    (amfNasKeys kamf integrity ciphering).2 = algKey kamf .nasEnc ciphering 128 ∧
      (meSubkeys kamf integrity ciphering ulCount).knasEnc = algKey kamf .nasEnc ciphering 128 ∧
      KeyName.parents .knasEnc = [.kamf] ∧ KeyName.knasEnc.purpose = some .nasCiphering :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- K_SEAF and K_AMF go where K_AUSF goes. -/
def storageOfAll (usim5g : Bool) : List (KeyName × Storage) :=
  [.kausf, .kseaf, .kamf].map (·, keyStorage usim5g)

/-- What the ME has written to the USIM and to its own non-volatile memory. -/
structure UeKeyMemories where
  usim : List (KeyName × Octets) := []
  meNonVolatile : List (KeyName × Octets) := []
  deriving DecidableEq, Repr

/-- The ME writes K_AUSF, K_SEAF and K_AMF to the USIM when it has the 5G parameters storage,
otherwise to its non-volatile memory. -/
def storeUeKeys (usim5g : Bool) (kausf kseaf kamf : Octets) : UeKeyMemories :=
  let keys := [(KeyName.kausf, kausf), (.kseaf, kseaf), (.kamf, kamf)]
  if usim5g then { usim := keys } else { meNonVolatile := keys }

/-- With 5G parameters storage, the three keys are written to the USIM. -/
@[req "REQ-33501-6.2.2.2-007" "REQ-33501-6.2.2.2-012" "REQ-33501-6.2.2.2-015"]
theorem keys_stored_on_usim (kausf kseaf kamf : Octets) :
    storeUeKeys true kausf kseaf kamf =
      { usim := [(.kausf, kausf), (.kseaf, kseaf), (.kamf, kamf)] } :=
  rfl

/-- Otherwise the three keys are written to the non-volatile memory of the ME. -/
@[req "REQ-33501-6.2.2.2-008" "REQ-33501-6.2.2.2-013" "REQ-33501-6.2.2.2-016"]
theorem keys_stored_in_me (kausf kseaf kamf : Octets) :
    storeUeKeys false kausf kseaf kamf =
      { meNonVolatile := [(.kausf, kausf), (.kseaf, kseaf), (.kamf, kamf)] } :=
  rfl

/-- The deletion of a stored K_AUSF at power up that the UE may do for a USIM
without the 5G parameters extended storage: the ngKSI becomes `111`. -/
structure UeStored where
  kausf : Option Octets
  /-- The 5G security context that goes with K_AUSF. -/
  context : Option Octets
  ksi : Option Ksi
  deriving DecidableEq, Repr

@[req "REQ-33501-6.2.2.2-022"]
def mayDeleteAtPowerUp (usim5g extended : Bool) (delete : Bool) (s : UeStored) : UeStored :=
  if usim5g && !extended && delete && s.kausf.isSome then { kausf := none, context := none, ksi := none }
  else s

theorem deletion_gives_111 (s : UeStored) (k : Octets) (h : s.kausf = some k) :
    encodeNgKsi (mayDeleteAtPowerUp true false true s).ksi = (false, 7) := by
  simp [mayDeleteAtPowerUp, h, encodeNgKsi]

/-- The ngKSI is stored with K_AMF and the 5G-GUTI, in the UE and in the AMF. -/
structure StoredNasKey where
  ksi : Ksi
  kamf : Octets
  guti : Option Octets
  deriving DecidableEq, Repr

/-- The NAS key sets held at the two ends. -/
structure NasKeyStores where
  ue : Option StoredNasKey
  amf : Option StoredNasKey
  deriving DecidableEq, Repr

/-- Taking a new K_AMF into use, the UE and the AMF each store it with its ngKSI and the
5G-GUTI, if there is one. -/
@[req "REQ-33501-6.2.3.2-002"]
def storeNasKey (_old : NasKeyStores) (ksi : Ksi) (kamf : Octets) (guti : Option Octets) :
    NasKeyStores :=
  { ue := some { ksi, kamf, guti }, amf := some { ksi, kamf, guti } }

/-- The stored K_AMF is identified by its ngKSI, which is of type native or of type mapped. -/
@[req "REQ-33501-6.2.3.2-001"]
theorem kamf_identified_by_native_or_mapped_ngksi (old : NasKeyStores) (ksi : Ksi)
    (kamf : Octets) (guti : Option Octets) :
    (storeNasKey old ksi kamf guti).ue.map (·.ksi) = some ksi ∧
      (ksi.tsc = .native ∨ ksi.tsc = .mapped) := by
  refine ⟨rfl, ?_⟩
  cases ksi.tsc <;> simp

/-- One primary authentication run: the access it ran over, whether it succeeded, and the
K_AUSF it derived. -/
structure AuthOutcome where
  access : Access
  success : Bool
  kausf : Octets

/-- The latest K_AUSF is that of the latest successful primary authentication, whatever
access it ran over. -/
def latestKausf (runs : List AuthOutcome) : Option Octets :=
  (runs.filter (·.success)).getLast?.map (·.kausf)

/-- The UE and the HN both use the K_AUSF of the latest successful run, over either access,
here for the MAC of UE Parameters Update Data; a failed run changes nothing. -/
@[req "REQ-33501-6.3.2.1-005"]
theorem ue_and_hn_use_latest_kausf (ueRuns hnRuns : List AuthOutcome) (a : Access)
    (k data counter : Octets) :
    (latestKausf (ueRuns ++ [⟨a, true, k⟩])).map (upuMacIAusf · data counter) =
        some (upuMacIAusf k data counter) ∧
      (latestKausf (hnRuns ++ [⟨a, true, k⟩])).map (upuMacIAusf · data counter) =
        some (upuMacIAusf k data counter) ∧
      latestKausf (ueRuns ++ [⟨a, false, k⟩]) = latestKausf ueRuns ∧
      latestKausf (hnRuns ++ [⟨a, false, k⟩]) = latestKausf hnRuns := by
  simp [latestKausf]

/-- The AUSF stores the challenge with the identity it received at initiation, which also
records whether that identity was a SUCI. -/
def ausfChallengeFor (he : HeAv) (snn supi : Octets) : SubscriberId → SeAv × AusfPending
  | .suci c => ausfChallenge he snn supi true c
  | .supi s => ausfChallenge he snn supi false s

/-- A successful authentication that started with a SUCI returns the SUPI to the SEAF. -/
@[req "REQ-33501-6.1.3.2.0-033"]
theorem supi_included_for_received_suci (b : Bool) (he : HeAv)
    (snn supi concealed res k : Octets) (s : Option Octets)
    (h : ausfConfirm b (ausfChallengeFor he snn supi (.suci concealed)).2 res = .success k s) :
    s = some supi :=
  supi_returned_for_suci b _ res k s rfl h

/-- For an authentication request that carried a SUCI, the AUSF gives the SUPI only in the
answer to a confirmation whose RES* is the expected one. -/
@[req "REQ-33501-5.8.2-008"]
theorem supi_for_suci_only_after_confirmation (b : Bool) (he : HeAv)
    (snn supi concealed res k x : Octets)
    (h : ausfConfirm b (ausfChallengeFor he snn supi (.suci concealed)).2 res =
      .success k (some x)) :
    res = he.xresStar ∧ x = supi := by
  have := supi_released_only_on_success b _ res k x h
  exact ⟨this.1, this.2.2⟩

end FiveGLean.TS33501
