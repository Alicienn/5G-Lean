/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24502.Maintenance
import FiveGLean.TS23003.Plmn

/-!
# TS 24.502 clauses 4.3 to 4.6 and 6: access, QoS, forbidden PLMNs and authentication
-/

namespace FiveGLean.TS24502.Access

open FiveGLean.Spec FiveGLean.TS24502
open FiveGLean.TS23003 (PlmnId)
open FiveGLean.TS24502.Establishment (Access)

/-! ## N3IWF FQDNs in access to PLMN services via an SNPN (4.3.2) -/

/-- Who configured an N3IWF FQDN. -/
inductive Configurer where
  | homeOperator | snpn
  deriving DecidableEq, Repr

/-- A UE registered to an SNPN that accesses PLMN services builds TAI based FQDNs only from
PLMN TAIs and ignores FQDNs configured by the SNPN. -/
@[req "REQ-24502-4.3.2-001"]
def usableTai (taiOfPlmn : Bool) : Bool := taiOfPlmn

@[req "REQ-24502-4.3.2-002"]
def considerFqdns {α : Type} (fqdns : List (Configurer × α)) : List α :=
  (fqdns.filter fun f => f.1 != .snpn).map (·.2)

theorem snpn_fqdn_ignored {α : Type} (a : α) (l : List (Configurer × α)) :
    considerFqdns ((.snpn, a) :: l) = considerFqdns l := rfl

/-! ## QoS (4.4) -/

/-- A W-UP resource of a 5G-RG with its association. -/
structure WupResource where
  pduSessionId : Nat
  qfis : List Nat
  isDefault : Bool
  deriving DecidableEq, Repr

/-- The W-AGF decides the number of W-UP resources and their QoS profiles (the grouping is
its choice) and creates them, each associated with a PDU session, QFIs and optionally the
default indication. -/
@[req "REQ-24502-4.4.2.2-003" "REQ-24502-4.4.2.2-004" "REQ-24502-4.4.2.2-005"]
def createWupResources (pdu : Nat) (groups : List (List Nat)) (defaultIndex : Option Nat) :
    List WupResource :=
  groups.mapIdx fun i qfis => ⟨pdu, qfis, defaultIndex == some i⟩

theorem wup_one_per_group (pdu : Nat) (g : List (List Nat)) (d : Option Nat) :
    (createWupResources pdu g d).length = g.length ∧
      ∀ r ∈ createWupResources pdu g d, r.pduSessionId = pdu := by
  refine ⟨by simp [createWupResources], ?_⟩
  intro r hr
  obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hr
  rfl

/-- The 5G-RG may use the authorized QoS flow descriptions and the N3QAI to reserve
resources behind it. -/
@[req "REQ-24502-4.4.2.2-006" "REQ-24502-4.4.2.3-010"]
def rgMayReserve (flowDescriptions n3qai : Bool) : Bool := flowDescriptions || n3qai

/-- Uplink handling: the UE puts the QFI in the GRE header and picks the child SA of the
session and QFI (clause 8.3); in trusted access it reserves the resources of the Additional
QoS Information, in untrusted access it may when received. -/
structure UplinkQos where
  greHeaderCarriesQfi : Bool
  selectByQfi : Bool
  mustReserve : Bool
  mayReserve : Bool
  deriving DecidableEq, Repr

@[req "REQ-24502-4.4.2.3-001" "REQ-24502-4.4.2.3-002" "REQ-24502-4.4.2.3-003" "REQ-24502-4.4.2.3-004"]
def uplinkQos (a : Access) (additionalReceived : Bool) : UplinkQos :=
  ⟨true, true, a == .trusted && additionalReceived, a == .untrusted && additionalReceived⟩

theorem uplink_reserve_exclusive (a : Access) (r : Bool) :
    ¬ ((uplinkQos a r).mustReserve ∧ (uplinkQos a r).mayReserve) := by
  cases a <;> cases r <;> decide

/-- Wireline uplink: the 5G-RG selects the W-UP resource of the session and QFI. -/
@[req "REQ-24502-4.4.2.3-005"]
def selectWup (rs : List WupResource) (pdu qfi : Nat) : Option WupResource :=
  match rs.find? fun r => r.pduSessionId == pdu && r.qfis.contains qfi with
  | some r => some r
  | none => rs.find? fun r => r.pduSessionId == pdu && r.isDefault

/-- Downlink: the gateway (or W-AGF) maps the QoS flow to the child SA (or W-UP resource)
by QFI and PDU session identity; a TNGF may reserve access resources. -/
@[req "REQ-24502-4.4.2.3-006" "REQ-24502-4.4.2.3-007" "REQ-24502-4.4.2.3-009"]
def selectDownlink (rs : List WupResource) (pdu qfi : Nat) : Option WupResource :=
  selectWup rs pdu qfi

theorem selectDownlink_session {rs : List WupResource} {pdu qfi : Nat} {r : WupResource}
    (h : selectDownlink rs pdu qfi = some r) : r.pduSessionId = pdu := by
  unfold selectDownlink selectWup at h
  split at h
  · rename_i r' h'
    cases h
    have := List.find?_some h'
    simp at this; exact this.1
  · have := List.find?_some h
    simp at this; exact this.1

@[req "REQ-24502-4.4.2.3-008"]
def tngfMayReserve (a : Access) : Bool := a == .trusted

/-- Reflective QoS: the gateway sets the RQI in the GRE header, the W-AGF carries it with
the packet. -/
@[req "REQ-24502-4.4.2.4-001" "REQ-24502-4.4.2.4-002"]
def forwardRqi (receivedRqi : Bool) (data : FiveGLean.Core.Bytes) (qfi : Fin 64) : GrePacket :=
  Transport.greFor .gateway qfi receivedRqi data

theorem rqi_preserved (r : Bool) (d : FiveGLean.Core.Bytes) (q : Fin 64) :
    (forwardRqi r d q).rqi = r := rfl

/-- QoS enforcement: an uplink rate within the MFBR when one is given (recommendation). -/
@[req "REQ-24502-4.4.2.5-001"]
def shapedRate (rate : Nat) (mfbr : Option Nat) : Nat :=
  match mfbr with
  | some m => min rate m
  | none => rate

theorem shaped_le (r m : Nat) : shapedRate r (some m) ≤ m := Nat.min_le_right _ _

/-! ## Forbidden PLMNs for non-3GPP access (4.6) -/

structure ForbiddenList where
  plmns : List PlmnId
  t3245Running : Bool := false
  deriving DecidableEq, Repr

/-- Adding a PLMN: never the HPLMN (or an equivalent HPLMN when that list is present); with
T3245 configured and not running it is started. -/
@[req "REQ-24502-4.6-001" "REQ-24502-4.6-002"]
def ForbiddenList.add (l : ForbiddenList) (hplmn : PlmnId) (ehplmns : List PlmnId)
    (usesT3245 : Bool) (p : PlmnId) : ForbiddenList :=
  let homes := if ehplmns.isEmpty then [hplmn] else ehplmns
  if homes.contains p then l
  else ⟨p :: l.plmns, l.t3245Running || usesT3245⟩

theorem home_never_forbidden (l : ForbiddenList) (h p : PlmnId) (e : List PlmnId) (t : Bool)
    (hp : (if e.isEmpty then [h] else e).contains p = true) : l.add h e t p = l := by
  unfold ForbiddenList.add
  exact ite_eq_left hp

/-- A stored list is used only with the SUPI it was stored for, otherwise it is deleted. -/
@[req "REQ-24502-4.6-003"]
def loadStored (stored : List PlmnId) (storedSupi usimSupi : Nat) : List PlmnId :=
  if storedSupi = usimSupi then stored else []

/-- For emergency services the listed PLMNs may be accessed, and no entry is removed by such
an access. -/
@[req "REQ-24502-4.6-004"]
def mayAccess (l : ForbiddenList) (emergency : Bool) (p : PlmnId) : Bool :=
  emergency || !l.plmns.contains p

/-- What happens to the list after a registration. -/
@[req "REQ-24502-4.6-005"]
def afterRegistration (l : ForbiddenList) (emergency manualSelection : Bool) (p : PlmnId) :
    ForbiddenList :=
  if !emergency && manualSelection then ⟨l.plmns.filter (· != p), l.t3245Running⟩ else l

theorem emergency_removes_nothing (l : ForbiddenList) (m : Bool) (p : PlmnId) :
    afterRegistration l true m p = l := rfl

/-! ## Untrusted, trusted and wireline access (6.3) -/

/-- The steps to register to 5GCN by kind of access. -/
inductive AccessStep where
  | localIpAddress | selectN3iwf | ikeSaEstablishment
  | linkLayerConnect | eapAuthentication | ipAddressFromTnan
  | wcpConnection
  deriving DecidableEq, Repr

/-- Untrusted access: with a local address, select an N3IWF and start IKEv2. -/
@[req "REQ-24502-6.3.1-001"]
def untrustedSteps : List AccessStep := [.localIpAddress, .selectN3iwf, .ikeSaEstablishment]

/-- Trusted access: link layer and EAP first; the TNAN then assigns the address and IKEv2
starts. -/
@[req "REQ-24502-6.3.1-002" "REQ-24502-6.3.1-003" "REQ-24502-6.3.1-004"]
def trustedSteps : List AccessStep :=
  [.linkLayerConnect, .eapAuthentication, .ipAddressFromTnan, .ikeSaEstablishment]

@[req "REQ-24502-6.3.1-005"]
def wirelineSteps : List AccessStep := [.wcpConnection]

/-! ### N5GC device behind a CRG (6.3.2) -/

/-- An NAI `username@realm` (RFC 7542). -/
structure Nai where
  username : List Char
  realm : List Char
  deriving DecidableEq, Repr

/-- On EAP-Request/Identity the N5GC device answers with its NAI, carried to the W-AGF, which
sends EAP-Success once the AMF reports successful authentication. -/
@[req "REQ-24502-6.3.2-001" "REQ-24502-6.3.2-002"]
def n5gcIdentity (n : Nai) : List Char := n.username ++ '@' :: n.realm

@[req "REQ-24502-6.3.2-003"]
def wagfSendsEapSuccess (authenticatedByAmf : Bool) : Bool := authenticatedByAmf

/-! ### 5G NSWO (6.3.2) -/

structure NswoConfig where
  /-- Configuration of 5G NSWO use on the USIM and on the ME. -/
  usim : Option Bool
  me : Option Bool
  snpnMode : Bool
  plmnSubscriptionSelected : Bool := false
  deriving DecidableEq, Repr

/-- The USIM configuration takes precedence over the ME. -/
@[req "REQ-24502-6.3.2-005"]
def nswoEnabled (c : NswoConfig) : Bool := (c.usim.or c.me).getD false

theorem usim_precedence (c : NswoConfig) (b : Bool) (h : c.usim = some b) : nswoEnabled c = b := by
  simp [nswoEnabled, h]

/-- A UE using 5G NSWO does not use EPS NSWO. -/
@[req "REQ-24502-6.3.2-004"]
def epsNswoAllowed (c : NswoConfig) : Bool := !nswoEnabled c

inductive NswoEap where
  | akaPrime
  /-- Any key generating EAP method (TS 33.501 clause I.10.5). -/
  | keyGenerating
  deriving DecidableEq, Repr

/-- When the WLAN needs 5GS based authentication: EAP-AKA' outside SNPN access mode, a key
generating method inside. -/
@[req "REQ-24502-6.3.2-006" "REQ-24502-6.3.2-007" "REQ-24502-6.3.2-008"]
def nswoMethod (snpnMode : Bool) : NswoEap := if snpnMode then .keyGenerating else .akaPrime

/-- The indication to use the SUPI configured with a subscriber data entry. -/
inductive SupiIndication where
  | supi | anonymousSupi
  deriving DecidableEq, Repr

inductive NswoIdentity where
  | suci | anonymousSuci | supi | anonymousSupi | decoratedSuciOrSupi
  deriving DecidableEq, Repr

structure IdentityInput where
  snpnMode : Bool
  plmnSubscriptionSelected : Bool
  nullScheme : Bool
  anonymousSuciIndication : Bool
  supiIndication : Option SupiIndication
  /-- Roaming, or a non-subscribed SNPN selected. -/
  decorated : Bool
  deriving DecidableEq, Repr

/-- The identity used for 5G NSWO (NAI formats of TS 23.003 clause 28.7). -/
@[req "REQ-24502-6.3.2-009" "REQ-24502-6.3.2-010" "REQ-24502-6.3.2-011" "REQ-24502-6.3.2-012"]
def nswoIdentity (i : IdentityInput) : NswoIdentity :=
  if i.decorated then .decoratedSuciOrSupi
  else if i.snpnMode && !i.plmnSubscriptionSelected then
    match i.supiIndication with
    | some .supi => .supi
    | some .anonymousSupi => .anonymousSupi
    | none => if i.nullScheme && i.anonymousSuciIndication then .anonymousSuci else .suci
  else .suci

@[req "REQ-24502-6.3.2-013" "REQ-24502-6.3.2-014" "REQ-24502-6.3.2-015" "REQ-24502-6.3.2-017"]
theorem identity_cases (i : IdentityInput) (h : i.decorated = false) (hs : i.snpnMode = true)
    (hp : i.plmnSubscriptionSelected = false) :
    (i.supiIndication = some .supi → nswoIdentity i = .supi) ∧
    (i.supiIndication = some .anonymousSupi → nswoIdentity i = .anonymousSupi) ∧
    (i.supiIndication = none → i.nullScheme = true → i.anonymousSuciIndication = true →
      nswoIdentity i = .anonymousSuci) := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp [nswoIdentity, *]

/-- The network name of AT_KDF_INPUT is compared with the local ANID `5G:NSWO`. -/
@[req "REQ-24502-6.3.2-016"]
def networkNameAccepted (atKdfInput : List Char) : Bool := atKdfInput == "5G:NSWO".toList

/-! ### 5G-RG as WLAN access network for NSWO -/

inductive RgNswoStep where
  | register5gc | handleEap | handleSwa
  deriving DecidableEq, Repr

/-- A 5G-RG may act as the WLAN access network: it registers first, then handles the EAP
messages of the UE behind it and the Swa' messages with the NSWOF as TS 33.501 clause S.3
specifies. -/
@[req "REQ-24502-6.3.2-018" "REQ-24502-6.3.2-019" "REQ-24502-6.3.2-020" "REQ-24502-6.3.2-021"]
def rgNswo (actsAsWlan : Bool) : List RgNswoStep :=
  if actsAsWlan then [.register5gc, .handleEap, .handleSwa] else []

@[req "REQ-24502-6.3.2-022" "REQ-24502-6.3.2-023"]
theorem rg_registers_before_eap :
    rgNswo true = [.register5gc, .handleEap, .handleSwa] := rfl

/-! ## ANDSP (6.4) -/

/-- What makes the UE re-evaluate the ANDSP. -/
inductive AndspTrigger where
  | modifiedByNetwork | periodicTimer | activeRuleInvalid | manufacturerSpecific
  deriving DecidableEq, Repr

/-- Re-evaluation on every trigger; receiving ANDSP does not affect PLMN selection. -/
@[req "REQ-24502-6.4.2.1-001" "REQ-24502-6.4.2.1-003"]
def reevaluates (_ : AndspTrigger) : Bool := true

@[req "REQ-24502-6.4.2.1-002"]
def plmnSelectionAfterAndsp {α : Type} (selection : α) (_andsp : List Nat) : α := selection

/-- WLANSP is used in automatic WLAN selection when the PCF provides it; the N3AN node
configuration information selects the node for IKEv2 when accessing over non-3GPP. -/
@[req "REQ-24502-6.4.2.2-001"]
def usesWlansp (automaticMode providedByPcf : Bool) : Bool := automaticMode && providedByPcf

@[req "REQ-24502-6.4.2.3-001"]
def usesN3anConfiguration (accessViaNon3gpp : Bool) : Bool := accessViaNon3gpp

end FiveGLean.TS24502.Access
