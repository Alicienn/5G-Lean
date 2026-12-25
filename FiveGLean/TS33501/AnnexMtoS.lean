/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Snpn
import FiveGLean.TS33501.HomeControl
import FiveGLean.TS33501.Non3gpp
import FiveGLean.Crypto.Ecies

/-!
# TS 33.501 annexes M, N, O and S: integrated access and backhaul, redundant
transmission, 5G capable devices behind wireline access and non-seamless WLAN
offload

The IAB-UE reuses the UE procedures of clause 6, which are modelled there.
The MSK derivation of RFC 5448 is a parameter.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf FiveGLean.TS23003.Subscriber

/-! ## IKEv2 with a pre-shared key on F1 of an IAB-node (clause M.3.3.2) -/

/-- The pre-shared key of the IAB-node: configured with its PSK ID, or computed
dynamically as K_IAB. -/
inductive IabPsk where
  | configured (pskId : String) (key : Octets)
  | dynamic (kgnb : Octets)
  deriving DecidableEq, Repr

/-- The identification payload (IDi) of IKEv2. -/
inductive IkeIdentity where
  | keyId (pskId : String)
  | ipAddress (du : Octets)
  deriving DecidableEq, Repr

/-- What the IAB-node uses in IKE_AUTH: its identity and the pre-shared key. -/
structure IabIkeAuth where
  idi : IkeIdentity
  psk : Octets
  deriving DecidableEq, Repr

/-- PSK authentication is supported: with a configured key the ID type is
ID_KEY-ID and its value the PSK ID; with the dynamic key the ID is the DU IP
address and the key is K_IAB (A.23). -/
@[req "REQ-33501-M.3.3.2-001" "REQ-33501-M.3.3.2-002" "REQ-33501-M.3.3.2-004"
  "REQ-33501-M.3.3.2-007"]
def iabIkeAuth (p : IabPsk) (cuIp duIp : Octets) : IabIkeAuth :=
  match p with
  | .configured id key => ⟨.keyId id, key⟩
  | .dynamic kgnb => ⟨.ipAddress duIp, kiab kgnb cuIp duIp⟩

/-- The IAB-donor identifies the K_gNB of the node's security context by the DU
IP address and uses the K_IAB derived from it as pre-shared key. -/
@[req "REQ-33501-M.3.3.2-005" "REQ-33501-M.3.3.2-006"]
def donorPsk (contexts : List (Octets × Octets)) (cuIp duIp : Octets) : Option Octets :=
  (contexts.lookup duIp).map fun kgnb => kiab kgnb cuIp duIp

theorem iab_donor_same_psk (contexts : List (Octets × Octets)) (kgnb cuIp duIp : Octets)
    (h : contexts.lookup duIp = some kgnb) :
    donorPsk contexts cuIp duIp = some (iabIkeAuth (.dynamic kgnb) cuIp duIp).psk := by
  simp [donorPsk, h, iabIkeAuth]

/-- With a separated donor CU, one key for the CU-CP and one for the CU-UP. -/
structure IabSplitKeys where
  cuCp : Octets
  cuUp : Octets
  deriving DecidableEq, Repr

/-- The IAB-node DU computes both keys. -/
def nodeSplitKeys (kgnb cuCpIp cuUpIp duIp : Octets) : IabSplitKeys :=
  ⟨kiabCuCp kgnb cuCpIp duIp, kiabCuUp kgnb cuUpIp duIp⟩

/-- The E1 message that gives the CU-UP its key. -/
structure E1KiabTransfer where
  kiabCuUp : Octets
  deriving DecidableEq, Repr

/-- The donor CU-CP computes both keys, keeps K_IAB-CU-CP for F1 with the node
and provides K_IAB-CU-UP to the CU-UP over E1. -/
def donorCuCpKeys (kgnb cuCpIp cuUpIp duIp : Octets) : Octets × E1KiabTransfer :=
  (kiabCuCp kgnb cuCpIp duIp, ⟨kiabCuUp kgnb cuUpIp duIp⟩)

/-- The IAB-node DU and the CU-CP generate the two keys of annex A.23. -/
@[req "REQ-33501-M.3.3.2-008"]
theorem split_cu_keys_generated (kgnb cuCpIp cuUpIp duIp : Octets) :
    nodeSplitKeys kgnb cuCpIp cuUpIp duIp =
        ⟨kiabCuCp kgnb cuCpIp duIp, kiabCuUp kgnb cuUpIp duIp⟩ ∧
      donorCuCpKeys kgnb cuCpIp cuUpIp duIp =
        (kiabCuCp kgnb cuCpIp duIp, ⟨kiabCuUp kgnb cuUpIp duIp⟩) := ⟨rfl, rfl⟩

/-- The two ends of the donor CU towards which the node DU sets up F1. -/
inductive IabCuPlane where
  | cuCp
  | cuUp
  deriving DecidableEq, Repr

/-- IKE_AUTH of the node DU with a separated donor CU: the pre-shared key is the one of
the plane it connects to. -/
def iabSplitIkeAuth (keys : IabSplitKeys) (peer : IabCuPlane) (duIp : Octets) : IabIkeAuth :=
  ⟨.ipAddress duIp, match peer with
    | .cuCp => keys.cuCp
    | .cuUp => keys.cuUp⟩

/-- F1 with the CU-CP is set up with K_IAB-CU-CP on both sides, and F1 with the CU-UP
with the K_IAB-CU-UP that the CU-CP provided over E1. -/
theorem split_cu_f1_psks (kgnb cuCpIp cuUpIp duIp : Octets) :
    (iabSplitIkeAuth (nodeSplitKeys kgnb cuCpIp cuUpIp duIp) .cuCp duIp).psk =
        (donorCuCpKeys kgnb cuCpIp cuUpIp duIp).1 ∧
      (iabSplitIkeAuth (nodeSplitKeys kgnb cuCpIp cuUpIp duIp) .cuUp duIp).psk =
        (donorCuCpKeys kgnb cuCpIp cuUpIp duIp).2.kiabCuUp := ⟨rfl, rfl⟩

/-- F1 with the CU-CP: the node DU and the donor CU-CP use K_IAB-CU-CP as pre-shared key. -/
@[req "REQ-33501-M.3.3.2-009"]
theorem cu_cp_f1_psk_is_kiab_cu_cp (kgnb cuCpIp cuUpIp duIp : Octets) :
    (iabSplitIkeAuth (nodeSplitKeys kgnb cuCpIp cuUpIp duIp) .cuCp duIp).psk =
        kiabCuCp kgnb cuCpIp duIp ∧
      (donorCuCpKeys kgnb cuCpIp cuUpIp duIp).1 = kiabCuCp kgnb cuCpIp duIp := ⟨rfl, rfl⟩

/-- The donor CU-CP provides K_IAB-CU-UP to the CU-UP in the E1 message, and F1 with the
CU-UP uses that key. -/
@[req "REQ-33501-M.3.3.2-010"]
theorem cu_cp_provides_kiab_cu_up_over_e1 (kgnb cuCpIp cuUpIp duIp : Octets) :
    (donorCuCpKeys kgnb cuCpIp cuUpIp duIp).2 =
        ({ kiabCuUp := kiabCuUp kgnb cuUpIp duIp } : E1KiabTransfer) ∧
      (iabSplitIkeAuth (nodeSplitKeys kgnb cuCpIp cuUpIp duIp) .cuUp duIp).psk =
        (donorCuCpKeys kgnb cuCpIp cuUpIp duIp).2.kiabCuUp := ⟨rfl, rfl⟩

/-- Both ends hold the same keys. -/
theorem split_cu_keys_agree (kgnb cuCpIp cuUpIp duIp : Octets) :
    (donorCuCpKeys kgnb cuCpIp cuUpIp duIp).1 = (nodeSplitKeys kgnb cuCpIp cuUpIp duIp).cuCp ∧
      (donorCuCpKeys kgnb cuCpIp cuUpIp duIp).2.kiabCuUp =
        (nodeSplitKeys kgnb cuCpIp cuUpIp duIp).cuUp := ⟨rfl, rfl⟩

/-- Migration with IPsec transport mode and dynamic PSK: the K_IAB stored for
the old IP address is the pre-shared key of the new IKEv2 procedure for the new
one. -/
@[req "REQ-33501-M.5-002"]
def migratedPsks (psks : List (Octets × Octets)) (oldIp newIp : Octets) :
    List (Octets × Octets) :=
  match psks.lookup oldIp with
  | some k => (newIp, k) :: psks
  | none => psks

theorem migrated_psk_kept (psks : List (Octets × Octets)) (a b k : Octets)
    (h : psks.lookup a = some k) : (migratedPsks psks a b).lookup b = some k := by
  simp [migratedPsks, h]

/-! ## Redundant user plane transmission with dual connectivity (annex N) -/

/-- What the SMF gives the MN at establishment, one entry per redundant PDU session
(session identity and UP security policy): every session gets the policy of the first
one, whatever policy its own subscription data holds. -/
def smfRedundantPolicies : List (Nat × UpPolicy) → List (Nat × UpPolicy)
  | [] => []
  | (s, p) :: rest => (s, p) :: rest.map fun x => (x.1, p)

/-- The MN receives a policy for each redundant session, and all of them have the same
setting for ciphering and for integrity protection. -/
@[req "REQ-33501-N.2.2.2-001" "REQ-33501-N.2.2.2-002" "REQ-33501-N.2.2.2-003"]
theorem redundant_sessions_same_policy (l : List (Nat × UpPolicy)) :
    (smfRedundantPolicies l).map Prod.fst = l.map Prod.fst ∧
      ∀ x ∈ smfRedundantPolicies l, ∀ y ∈ smfRedundantPolicies l, x.2 = y.2 := by
  cases l with
  | nil => simp [smfRedundantPolicies]
  | cons h t =>
    obtain ⟨s, p⟩ := h
    have all : ∀ x ∈ smfRedundantPolicies ((s, p) :: t), x.2 = p := by
      intro x hx
      simp only [smfRedundantPolicies, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨y, _, rfl⟩ <;> rfl
    exact ⟨by simp [smfRedundantPolicies, Function.comp_def], fun x hx y hy =>
      (all x hx).trans (all y hy).symm⟩

/-- What the MN knows about an available SN. -/
structure SnInfo where
  name : String
  supportsUpIntegrity : Bool
  deriving DecidableEq, Repr

/-- The MN looks up in what it is preconfigured with, or has access to, whether an
available SN supports UP integrity protection. -/
@[req "REQ-33501-N.2.2.2-004"]
def mnSnIntegritySupport (known : List SnInfo) (sn : String) : Option Bool :=
  (known.find? fun s => s.name == sn).map (·.supportsUpIntegrity)

/-- The MN takes the received policy into account when it selects the SN. -/
@[req "REQ-33501-N.2.2.2-005"]
def selectRedundantSn (p : UpPolicy) (sns : List SnInfo) : Option SnInfo :=
  sns.find? fun s => p.integrity != .required || s.supportsUpIntegrity

theorem selected_sn_capable (p : UpPolicy) (l : List SnInfo) (s : SnInfo)
    (hp : p.integrity = .required) (h : selectRedundantSn p l = some s) :
    s.supportsUpIntegrity = true := by
  have := List.find?_some h
  simpa [hp] using this

/-- What the MN keeps for the second session: the activation it decided by the
policy and applied to the DRBs of the first one. -/
structure RedundantMn where
  policy : UpPolicy
  applied : UpActivation
  deriving DecidableEq, Repr

@[req "REQ-33501-N.2.2.2-009"]
def mnEstablishFirst (p : UpPolicy) (c : UpCapability) (preferI preferC : Bool) :
    Option RedundantMn :=
  (admitSession p c preferI preferC).map fun a => ⟨p, a⟩

/-- The MN stores, as the applied UP security activation status of the first session, the one
that was decided for it. -/
@[req "REQ-33501-N.2.2.2-010"]
theorem mn_stores_applied_activation_of_first_session (policy : UpPolicy)
    (capability : UpCapability) (preferI preferC : Bool) (stored : RedundantMn)
    (established : mnEstablishFirst policy capability preferI preferC = some stored) :
    admitSession policy capability preferI preferC = some stored.applied := by
  obtain ⟨activation, admitted, rfl⟩ := Option.map_eq_some_iff.mp established
  exact admitted

/-- What the MN hands the SN when it offloads the DRBs of the second session. -/
inductive SnOffload where
  | policy (p : UpPolicy)
  | activationStatus (a : UpActivation)
  deriving DecidableEq, Repr

/-- When "Preferred" is not allowed for URLLC the MN forwards the policy as in
clause 6.10; else it provides the activation status of the first session. -/
@[req "REQ-33501-N.2.2.2-007" "REQ-33501-N.2.2.2-008" "REQ-33501-N.2.2.2-011"]
def mnToSn (preferredAllowed : Bool) (mn : RedundantMn) : SnOffload :=
  if preferredAllowed then .activationStatus mn.applied else .policy mn.policy

/-- The SN activates what it received. -/
@[req "REQ-33501-N.2.2.2-012"]
def snActivate (c : UpCapability) (preferI preferC : Bool) : SnOffload → Option UpActivation
  | .policy p => admitSession p c preferI preferC
  | .activationStatus a => some a

/-- Both redundant sessions have the same UP security activation status. -/
@[req "REQ-33501-N.2.2.2-006"]
theorem redundant_same_activation (allowed : Bool) (p : UpPolicy) (cm cs : UpCapability)
    (i j k l : Bool) (mn : RedundantMn) (a : UpActivation)
    (hm : mnEstablishFirst p cm i j = some mn)
    (hp : allowed = false → p.integrity ≠ .preferred ∧ p.confidentiality ≠ .preferred)
    (hs : snActivate cs k l (mnToSn allowed mn) = some a) : a = mn.applied := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hm
  cases allowed with
  | true => exact (Option.some.inj hs).symm
  | false =>
    obtain ⟨hi, hc⟩ := hp rfl
    change admitSession p cs k l = some a at hs
    show a = x
    have h1 := required_is_on p cm i j x hx
    have h2 := notNeeded_is_off p cm i j x hx
    have h3 := required_is_on p cs k l a hs
    have h4 := notNeeded_is_off p cs k l a hs
    have ei : a.integrity = x.integrity := by
      cases hpi : p.integrity with
      | required => rw [h3.1 hpi, h1.1 hpi]
      | notNeeded => rw [h4.1 hpi, h2.1 hpi]
      | preferred => exact absurd hpi hi
    have ec : a.confidentiality = x.confidentiality := by
      cases hpc : p.confidentiality with
      | required => rw [h3.2 hpc, h1.2 hpc]
      | notNeeded => rw [h4.2 hpc, h2.2 hpc]
      | preferred => exact absurd hpc hc
    cases a
    cases x
    simp_all

/-- The protection of the two tunnels of a redundant transmission on one interface, the
single path first and the added path second: each is protected as that interface is. -/
def redundantTunnels (i : Interface) (otherwiseProtected : Bool) : List (List Mechanism) :=
  [useMechanism i otherwiseProtected, useMechanism i otherwiseProtected]

/-- Redundant traffic on N3 reuses the mechanism of clause 9.3: without other means of
security both tunnels use IPsec, with integrity, confidentiality and replay protection. -/
@[req "REQ-33501-N.2.2-001"]
theorem redundant_n3_uses_clause_9_3 :
    ∀ p ∈ redundantTunnels .n3 false,
      p = [.ipsecEspIkev2] ∧ Mechanism.ipsecEspIkev2.gives = .full := by
  simp [redundantTunnels, useMechanism, mandatory, Mechanism.gives]

/-- The added path has the same security as the single path, on any interface. -/
@[req "REQ-33501-N.2.2-002"]
theorem added_path_same_security (i : Interface) (otherwiseProtected : Bool) :
    ∃ single added, redundantTunnels i otherwiseProtected = [single, added] ∧ added = single :=
  ⟨_, _, rfl, rfl⟩

/-- Two N9 tunnels for one NG-RAN use the mechanism of clause 9.9, the one of the
internal interfaces of the 5G core. -/
@[req "REQ-33501-N.2.2-003"]
theorem redundant_n9_uses_clause_9_9 :
    ∀ p ∈ redundantTunnels .internal5gc false,
      p = [.ipsecEspIkev2] ∧ Mechanism.ipsecEspIkev2.gives = .full := by
  simp [redundantTunnels, useMechanism, mandatory, Mechanism.gives]

/-! ## N5GC devices behind a 5G-CRG (annex O) -/

/-- Subscription data of an N5GC device. -/
structure N5gcSubscription where
  lacks5gKeyHierarchy : Bool
  deriving DecidableEq, Repr

/-- What the UDM tells the AUSF: the MSK indicator, set for a device that does
not support the 5G key hierarchy. -/
structure N5gcUdmIndication where
  mskIndicator : Bool
  deriving DecidableEq, Repr

def udmN5gcIndication (s : N5gcSubscription) : N5gcUdmIndication := ⟨s.lacks5gKeyHierarchy⟩

/-- The UDM sends the MSK indicator according to whether the N5GC device lacks the 5G key
hierarchy in its subscription data. -/
@[req "REQ-33501-O.3-002"]
theorem udm_msk_indicator_follows_subscription (subscription : N5gcSubscription) :
    udmN5gcIndication subscription =
      { mskIndicator := subscription.lacks5gKeyHierarchy } := rfl

theorem n5gc_gets_msk (s : N5gcSubscription) (h : s.lacks5gKeyHierarchy = true) :
    (aun3Keys (udmN5gcIndication s).mskIndicator).msk = true ∧
      (aun3Keys (udmN5gcIndication s).mskIndicator).kausf = false := by
  simp [udmN5gcIndication, h, aun3Keys]

/-- With an anonymous or omitted username the UDM may select the method from the realm part of
the SUPI, the N5GC device indicator, both, or its local policy. -/
@[req "REQ-33501-O.3-001"]
def udmN5gcMethod (username : String) (basis : MethodBasis) (byRealm : String → AuthMethod)
    (byIndicator : Bool → AuthMethod) (byBoth : String → Bool → AuthMethod)
    (localPolicy : AuthMethod) (realm : String) (n5gcIndicator : Bool) : Option AuthMethod :=
  if username = "anonymous" ∨ username = "" then
    some (udmSelectMethodBy basis byRealm byIndicator byBoth localPolicy realm n5gcIndicator)
  else none

/-! ## Non-seamless WLAN offload (annex S) -/

/-- Which NSWO the UE uses. -/
inductive NswoKind where
  | fiveG
  /-- 5G NSWO is not used; EPS NSWO of TS 23.402 is possible. -/
  | epsAllowed
  deriving DecidableEq, Repr

/-- A UE that supports 5G NSWO and is configured for it, on the USIM, which takes
precedence, or on the ME, always uses 5G NSWO. -/
@[req "REQ-33501-S.3.1-002" "REQ-33501-S.3.1-003" "REQ-33501-S.3.1-004"]
def nswoChoice (ueSupports : Bool) (usim me : Option Bool) : NswoKind :=
  if ueSupports && (usim.or me).getD false then .fiveG else .epsAllowed

theorem usim_takes_precedence (b : Bool) (m : Option Bool) :
    nswoChoice true (some b) m = if b then .fiveG else .epsAllowed := rfl

/-- A UE configured for 5G NSWO may try a WLAN that advertises the HPLMN, or a
VPLMN with which the HPLMN has an NSWO roaming agreement. -/
@[req "REQ-33501-S.4-002"]
def mayTryNswoWlan (configured5gNswo advertisesHome advertisedHasAgreement : Bool) : Bool :=
  configured5gNswo && (advertisesHome || advertisedHasAgreement)

/-! ### Authentication (clause S.3.2) -/

/-- The SUPI as configured on the USIM, of type IMSI or NAI, with the network of the
subscription: the MCC and MNC of the IMSI, and the NID of an SNPN. -/
inductive NswoSupi where
  | imsi (p : FiveGLean.TS23003.PlmnId) (nid : Option FiveGLean.TS23003.Nid)
  | nsi (n : FiveGLean.TS23003.Nai.SupiNai) (home : FiveGLean.TS23003.Nai.NetId)

/-- The network named in the realm of the NSWO identity. -/
def NswoSupi.net : NswoSupi → FiveGLean.TS23003.Nai.NetId
  | .imsi p nid => ⟨FiveGLean.TS23003.Nai.Plmn3.ofPlmnId p, nid⟩
  | .nsi _ home => home

/-- The SUPI type digit of the SUCI. -/
def NswoSupi.supiType : NswoSupi → FiveGLean.TS23003.Digit
  | .imsi .. => 0
  | .nsi .. => 1

/-- The identity of a UE that uses NSWO: the SUCI in NAI format whatever the SUPI type,
in the 5G NSWO realm `5gc-nswo.` of the network (TS 23.003 clause 28.7.12). -/
@[req "REQ-33501-S.3.2-001"]
def ueNswoIdentity (s : NswoSupi) (rid : FiveGLean.TS23003.DigitString 1 4)
    (schid : FiveGLean.TS23003.DigitString 1 2) (output : FiveGLean.TS23003.Nai.SchemeOutput) :
    List Char :=
  FiveGLean.TS23003.Nai.nswoNaiChars
    (FiveGLean.TS23003.Nai.SuciUsername.toChars ⟨s.supiType, rid, schid, output⟩) s.net

/-- For an IMSI the username holds the scheme output, the protected MSIN, and the realm
holds the MCC and MNC of the IMSI. -/
theorem imsi_nswo_identity (p : FiveGLean.TS23003.PlmnId) (nid : Option FiveGLean.TS23003.Nid)
    (rid schid output) :
    ueNswoIdentity (.imsi p nid) rid schid output =
      FiveGLean.TS23003.Nai.nswoNaiChars
        (FiveGLean.TS23003.Nai.SuciUsername.toChars ⟨0, rid, schid, output⟩)
        ⟨FiveGLean.TS23003.Nai.Plmn3.ofPlmnId p, nid⟩ := rfl

/-- An octet string as the hexadecimal digits of a SUCI. -/
def suciHexDigits (octets : Octets) : List FiveGLean.TS23003.HexDigit :=
  octets.flatMap fun b => [Fin.ofNat 16 (b.toNat / 16), Fin.ofNat 16 b.toNat]

/-- The NSWO identity of an IMSI subscriber: the MSIN is encrypted with the home network
public key, the username carries the ECIES scheme output of the MSIN and the realm the MCC
and MNC of the IMSI. -/
@[req "REQ-33501-S.3.2-002"]
def imsiNswoNai (plmn : FiveGLean.TS23003.PlmnId) (nid : Option FiveGLean.TS23003.Nid)
    (rid : FiveGLean.TS23003.DigitString 1 4) (schid : FiveGLean.TS23003.DigitString 1 2)
    (hnkey : FiveGLean.TS23003.DigitString 1 3) (profile : FiveGLean.Crypto.Ecies.Profile)
    (hnPub ephPriv msin : Octets) : Option (List Char) :=
  (FiveGLean.Crypto.Ecies.conceal profile hnPub ephPriv msin).bind fun sealedMsin =>
    (FiveGLean.Crypto.Ecies.splitOutput profile.pubLen sealedMsin).map
      fun (eccKey, encryptedMsin, mac) =>
        FiveGLean.TS23003.Nai.nswoNaiChars
          (FiveGLean.TS23003.Nai.SuciUsername.toChars
            ⟨0, rid, schid, .ecies hnkey (suciHexDigits eccKey) (suciHexDigits encryptedMsin)
              (suciHexDigits mac)⟩)
          ⟨FiveGLean.TS23003.Nai.Plmn3.ofPlmnId plmn, nid⟩

/-- The non-roaming example of TS 23.003 clause 28.7.9.2: IMSI 234150999999999, Routing
Indicator 678, null scheme. -/
example : String.ofList (ueNswoIdentity (.imsi ⟨⟨2, 3, 4⟩, .two 1 5⟩ none)
    (FiveGLean.TS23003.Nai.digs 1 4 "678") (FiveGLean.TS23003.Nai.digs 1 2 "0")
    (.null (FiveGLean.TS23003.Nai.Username.ofString "0999999999"))) =
    "type0.rid678.schid0.userid0999999999@5gc-nswo.mnc015.mcc234.3gppnetwork.org" := by decide

/-- The Nausf_UEAuthentication_Authenticate Request of the NSWOF, and the
Nudm_UEAuthentication_Get Request of the AUSF. -/
structure NswoAuthRequest where
  suci : String
  accessNetworkId : String
  nswoIndicator : Bool
  deriving DecidableEq, Repr

def nswofRequest (suci : String) : NswoAuthRequest := ⟨suci, "5G:NSWO", true⟩

/-- The request of the NSWOF to the AUSF carries the SUCI, the Access Network Identity
"5G:NSWO" and the NSWO indicator. -/
@[req "REQ-33501-S.3.2-004" "REQ-33501-S.3.2-005"]
theorem nswof_request_carries_suci_access_network_identity_and_indicator (suci : String) :
    nswofRequest suci =
      { suci := suci, accessNetworkId := "5G:NSWO", nswoIndicator := true } := rfl

/-- On the NSWO indicator the AUSF asks the UDM, with the SUCI, the access
network identity and the indicator. -/
def ausfNswoGet (r : NswoAuthRequest) : Option NswoAuthRequest :=
  if r.nswoIndicator then some ⟨r.suci, r.accessNetworkId, true⟩ else none

/-- On a request with the NSWO indicator the AUSF sends the UDM the SUCI, the Access Network
Identity and the NSWO indicator. -/
@[req "REQ-33501-S.3.2-006"]
theorem ausf_get_request_carries_suci_access_network_identity_and_indicator
    (request : NswoAuthRequest) (indicator : request.nswoIndicator = true) :
    ausfNswoGet request =
      some { suci := request.suci, accessNetworkId := request.accessNetworkId,
             nswoIndicator := true } := by
  simp [ausfNswoGet, indicator]

/-- What the ARPF generates for a subscriber. -/
structure NswoArpfAv where
  rand : Octets
  autn : Octets
  xres : Octets
  ck : Octets
  ik : Octets
  deriving DecidableEq, Repr

structure NswoUdmResponse where
  method : AuthMethod
  av : AvPrime
  supi : String
  deriving DecidableEq, Repr

/-- The UDM first has the SIDF de-conceal the SUCI; if the subscription allows
NSWO it selects EAP-AKA' and builds AV' with the access network identity as KDF
input. -/
@[req "REQ-33501-S.2-001" "REQ-33501-S.3.2-007" "REQ-33501-S.3.2-009" "REQ-33501-S.3.2-010"]
def udmNswo (sidf : String → Option String) (nswoAllowed : String → Bool)
    (arpf : String → NswoArpfAv) (r : NswoAuthRequest) : Option NswoUdmResponse :=
  if r.nswoIndicator then
    (sidf r.suci).bind fun supi =>
      if nswoAllowed supi then
        let v := arpf supi
        (udmAvPrime v.rand v.autn v.xres v.ck v.ik (utf8 r.accessNetworkId)).map fun av =>
          ⟨.eapAkaPrime, av, supi⟩
      else none
  else none

@[req "REQ-33501-S.3.2-008"]
theorem udm_deconceals_first (sidf : String → Option String) (allowed : String → Bool)
    (arpf : String → NswoArpfAv) (r : NswoAuthRequest) (o : NswoUdmResponse)
    (h : udmNswo sidf allowed arpf r = some o) :
    sidf r.suci = some o.supi ∧ allowed o.supi = true := by
  unfold udmNswo at h
  split at h
  · obtain ⟨supi, hs, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i ha
      obtain ⟨av, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨hs, ha⟩
    · simp at h
  · simp at h

/-- What the AUSF stores for the verification. -/
structure AusfNswoState where
  xres : Octets
  ck' : Octets
  ik' : Octets
  supi : String
  deriving DecidableEq, Repr

/-- The EAP packets of the exchange, between the AUSF and the NSWOF and between
the NSWOF and the WLAN access network (SWa). -/
inductive NswoMessage where
  | eapChallenge (packet : Octets)
  | eapResponse (res : Octets)
  | eapSuccess (msk : Octets)
  deriving DecidableEq, Repr

/-- The AUSF stores XRES and sends the EAP-Request/AKA'-Challenge to the NSWOF. -/
@[req "REQ-33501-S.3.2-011" "REQ-33501-S.3.2-012"]
def ausfNswoChallenge (packet : AvPrime → Octets) (o : NswoUdmResponse) :
    AusfNswoState × NswoMessage :=
  (⟨o.av.xres, o.av.ck', o.av.ik', o.supi⟩, .eapChallenge (packet o.av))

/-- The NSWOF sends the challenge of the AUSF, and later the EAP success with the
MSK, to the WLAN access network over SWa. -/
@[req "REQ-33501-S.3.2-013" "REQ-33501-S.3.2-028"]
def nswofToWlan : NswoMessage → Option NswoMessage
  | .eapChallenge p => some (.eapChallenge p)
  | .eapSuccess m => some (.eapSuccess m)
  | .eapResponse _ => none

/-- The NSWOF sends the response of the UE to the AUSF. -/
@[req "REQ-33501-S.3.2-021"]
def nswofToAusf : NswoMessage → Option NswoMessage
  | .eapResponse r => some (.eapResponse r)
  | _ => none

/-- The keys of the UE after NSWO authentication. -/
structure NswoUeKeys where
  ck' : Octets
  ik' : Octets
  msk : Octets
  kausf : Option Octets
  deriving DecidableEq, Repr

/-- The USIM checks AUTN and returns RES, CK and IK; the ME derives CK' and IK'
with the access network identity of the EAP signalling, may derive the MSK and
generates no K_AUSF. A failure of the USIM is reported as in clause 6.1.3.3. -/
@[req "REQ-33501-S.3.2-015" "REQ-33501-S.3.2-016" "REQ-33501-S.3.2-017"]
def ueNswoChallenge (usim : Usim) (mskOf : Octets → Octets → Octets) (accessNetworkId : String)
    (rand autn : Octets) : Except FailureCause (NswoUeKeys × NswoMessage) :=
  match usim rand autn with
  | .macFailure => .error .macFailure
  | .syncFailure a => .error (.syncFailure a)
  | .ok res ck ik =>
    let k := ckIkPrime ck ik (utf8 accessNetworkId) (sqnXorAk autn)
    .ok (⟨k.1, k.2, mskOf k.1 k.2, none⟩, .eapResponse res)

/-- What the EAP-Request/AKA'-Challenge signals to the UE: RAND, AUTN and the access
network identity (AT_KDF_INPUT). -/
structure NswoChallengeSignal where
  rand : Octets
  autn : Octets
  accessNetworkId : String
  deriving DecidableEq, Repr

/-- At receipt of the challenge, the ME takes the access network identity from the EAP
signalling and the USIM checks the received AUTN. -/
def ueOnNswoChallenge (usim : Usim) (mskOf : Octets → Octets → Octets)
    (s : NswoChallengeSignal) : Except FailureCause (NswoUeKeys × NswoMessage) :=
  ueNswoChallenge usim mskOf s.accessNetworkId s.rand s.autn

/-- The USIM checks whether the received AUTN can be accepted: a MAC or synchronisation
failure ends the procedure, and only an accepted AUTN yields a response and keys, bound to
the access network identity received in the EAP signalling. -/
@[req "REQ-33501-S.3.2-014"]
theorem nswo_usim_checks_autn (usim : Usim) (mskOf : Octets → Octets → Octets)
    (s : NswoChallengeSignal) :
    (usim s.rand s.autn = .macFailure → ueOnNswoChallenge usim mskOf s = .error .macFailure) ∧
      (∀ auts, usim s.rand s.autn = .syncFailure auts →
        ueOnNswoChallenge usim mskOf s = .error (.syncFailure auts)) ∧
      ∀ res ck ik, usim s.rand s.autn = .ok res ck ik →
        ∃ keys, ueOnNswoChallenge usim mskOf s = .ok (keys, .eapResponse res) ∧
          (keys.ck', keys.ik') = FiveGLean.Crypto.Kdf.ckIkPrime ck ik
            (FiveGLean.Crypto.Kdf.utf8 s.accessNetworkId) (sqnXorAk s.autn) := by
  refine ⟨fun h => ?_, fun auts h => ?_, fun res ck ik h => ?_⟩
  · simp [ueOnNswoChallenge, ueNswoChallenge, h]
  · simp [ueOnNswoChallenge, ueNswoChallenge, h]
  · simp [ueOnNswoChallenge, ueNswoChallenge, h]

/-- The UE sends the EAP-Response/AKA'-Challenge to the WLAN access network and
holds no K_AUSF. -/
@[req "REQ-33501-S.3.2-018" "REQ-33501-S.3.2-019" "REQ-33501-S.3.2-020"]
theorem nswo_ue_response (usim : Usim) (mskOf : Octets → Octets → Octets) (anid : String)
    (rand autn : Octets) (k : NswoUeKeys) (m : NswoMessage)
    (h : ueNswoChallenge usim mskOf anid rand autn = .ok (k, m)) :
    k.kausf = none ∧ k.msk = mskOf k.ck' k.ik' ∧ ∃ res, m = .eapResponse res := by
  unfold ueNswoChallenge at h
  split at h
  · cases h
  · cases h
  · cases h
    exact ⟨rfl, rfl, _, rfl⟩

structure NswoSuccess where
  message : NswoMessage
  supi : Option String
  kausf : Option Octets
  linksHomeControl : Bool
  deriving DecidableEq, Repr

/-- The AUSF compares RES with XRES, derives the MSK from CK' and IK' and no
K_AUSF, and answers with EAP-Success and the MSK, optionally with the SUPI; no
linking of home control to later procedures. -/
@[req "REQ-33501-S.3.2-022" "REQ-33501-S.3.2-023" "REQ-33501-S.3.2-024"
  "REQ-33501-S.3.2-025"]
def ausfNswoVerify (mskOf : Octets → Octets → Octets) (includeSupi : Bool) (s : AusfNswoState)
    (res : Octets) : Option NswoSuccess :=
  if res == s.xres then
    some ⟨.eapSuccess (mskOf s.ck' s.ik'), if includeSupi then some s.supi else none, none, false⟩
  else none

@[req "REQ-33501-S.3.2-026"]
theorem nswo_success_properties (mskOf : Octets → Octets → Octets) (b : Bool)
    (s : AusfNswoState) (res : Octets) (o : NswoSuccess)
    (h : ausfNswoVerify mskOf b s res = some o) :
    o.linksHomeControl = false ∧ o.kausf = none ∧ (o.supi = some s.supi ↔ b = true) := by
  unfold ausfNswoVerify at h
  split at h
  · cases h
    cases b <;> simp
  · simp at h

/-- The authentication confirmation the AUSF sends to the UDM for the linking of clause
6.1.4: none after an NSWO authentication. -/
def resultConfirmationAfter (nswo : Bool) (c : ResultConfirmation) : Option ResultConfirmation :=
  if nswo then none else some c

/-- After an NSWO authentication the AUSF sends no confirmation, so what the UDM holds for
the checks of later procedures is unchanged. -/
@[req "REQ-33501-S.3.2-027"]
theorem nswo_no_home_control_linking (clearOld : Bool) (ausf : Nat) (c : ResultConfirmation)
    (s : UdmAuthStatus) :
    resultConfirmationAfter true c = none ∧
      (resultConfirmationAfter true c).elim s (fun x => (udmConfirm clearOld ausf x s).status) = s :=
  ⟨rfl, rfl⟩

/-- An honest run: UE and AUSF end with the same MSK. -/
theorem nswo_same_msk (usim : Usim) (mskOf : Octets → Octets → Octets) (packet : AvPrime → Octets)
    (anid rand autn res ck ik supi : _) (av : AvPrime)
    (hu : usim rand autn = .ok res ck ik)
    (ha : udmAvPrime rand autn res ck ik (utf8 anid) = some av) :
    ∃ k o, ueNswoChallenge usim mskOf anid rand autn = .ok (k, .eapResponse res) ∧
      ausfNswoVerify mskOf false
        (ausfNswoChallenge packet ⟨.eapAkaPrime, av, supi⟩).1 res = some o ∧
      o.message = .eapSuccess k.msk := by
  unfold udmAvPrime at ha
  split at ha
  · obtain ⟨c, i, e⟩ : ∃ c i, ckIkPrime ck ik (utf8 anid) (sqnXorAk autn) = (c, i) :=
      ⟨_, _, rfl⟩
    simp only [e, Option.some.injEq] at ha
    subst ha
    refine ⟨⟨c, i, mskOf c i, none⟩, ⟨.eapSuccess (mskOf c i), none, none, false⟩, ?_, ?_, rfl⟩
    · simp [ueNswoChallenge, hu, e]
    · simp [ausfNswoVerify, ausfNswoChallenge]
  · simp at ha

end FiveGLean.TS33501
