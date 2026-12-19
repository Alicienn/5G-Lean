/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24501.IE.SmA
import FiveGLean.TS24501.SM.GenBackoff

/-!
# TS 24.501 clauses 6.2.3, 6.2.9 to 6.2.11 and 6.2.13 to 6.2.20: other general aspects

* 6.2.3: PDU sessions are managed independently per access (`SessionKey`, `establish`);
* 6.2.9.2 and 6.2.9.3: interaction of the 5GSM entity with the upper layers (URSP, ProSeP):
  `upperRequest`, `indicateEstablished`, `indicateReleased`;
* 6.2.10: 3GPP PS data off: the exempt service list in use (`exemptListInUse`,
  `snpnExemptListInUse`), the status indication (`mustProvideStatus`) and the uplink filter
  (`psDataOffAllows`);
* 6.2.11: the multi-homed IPv6 PDU session indication (`indicateMultiHomed`);
* 6.2.13: small data rate control (`SdrcState`, `applicableRate`, `exceptionReportAllowed`, N1/S1 mode
  change);
* 6.2.14: serving PLMN rate control (`SplmnState`);
* 6.2.15: Reliable Data Service (`rdsUsage`);
* 6.2.16: header compression (`headerCompression`);
* 6.2.18: redundant PDU sessions, 6.2.19: maximum group data rate of a 5G VN group,
  6.2.20: PDU set based handling.

Clauses 6.2.1, 6.2.2, 6.2.4 to 6.2.8 and 6.2.12 are in the other `Gen*` modules. Clause 6.2.17 (edge
computing support: EAS discovery, EAS rediscovery, ECS configuration, EDC) and clause 6.2.9.1
contain no normative sentence of the form of the requirement extraction.
-/

namespace FiveGLean.TS24501.SM.Gen

open FiveGLean.TS24501.IE.Sm

/-! ## Clause 6.2.3: PDU sessions on both accesses -/

/-- A PDU session is identified by its PDU session identity and the access it is associated with
(the PDU session is managed independently between 3GPP access and non-3GPP access). -/
structure SessionKey where
  psi : Nat
  access : Access
  deriving DecidableEq, Repr

/-- A UE may establish multiple PDU sessions, to the same or to different data networks, via
3GPP and non-3GPP access at the same time; the establishment of a session on one access does not
require the release of the sessions of the other access. -/
@[req "REQ-24501-6.2.3-001"]
def establish (ss : List SessionKey) (k : SessionKey) : List SessionKey :=
  if k ∈ ss then ss else k :: ss

@[req "REQ-24501-6.2.3-001"]
theorem establish_keeps_other_access (ss : List SessionKey) (k : SessionKey) :
    (establish ss k).filter (fun x => x.access ≠ k.access) = ss.filter (fun x => x.access ≠ k.access) := by
  unfold establish
  split
  · rfl
  · simp [List.filter_cons]

theorem establish_keeps_all (ss : List SessionKey) (k : SessionKey) :
    ∀ x ∈ ss, x ∈ establish ss k := by
  intro x hx; unfold establish; split <;> simp [hx]

/-! ## Clauses 6.2.9.2 and 6.2.9.3: interaction with the upper layers -/

/-- The attributes of a PDU session indicated to the upper layers (clause 6.2.9.2). -/
structure SessionAttrs where
  psi : Nat
  sscMode : Option Nat
  snssai : Option Nat
  dnn : Option String
  sessionType : PduSessionType
  access : Access
  address : Option PduAddressInfo
  deriving DecidableEq, Repr

/-- Requests of the upper layers to a 5GSM entity (URSP, clause 6.2.9.2; ProSeP of a 5G ProSe
layer-3 UE-to-network relay UE, clause 6.2.9.3). `attrs` are the attributes the session should
have (any subset: they are carried as the request). -/
inductive UpperRequest where
  | establish (attrs : List String)
  | release (psi : Nat)
  | establishAndRelease (attrs : List String) (psi : Nat)
  deriving DecidableEq, Repr

/-- What the 5GSM entity starts. -/
inductive SmStart where
  | establishment (attrs : List String)
  | release (psi : Nat)
  deriving DecidableEq, Repr

/-- The procedures started on a request of the upper layers: the establishment with the requested
attributes, the release of the existing session, or both. -/
@[req "REQ-24501-6.2.9.2-003" "REQ-24501-6.2.9.2-004" "REQ-24501-6.2.9.2-005" "REQ-24501-6.2.9.2-006"
  "REQ-24501-6.2.9.3-001" "REQ-24501-6.2.9.3-002" "REQ-24501-6.2.9.3-003" "REQ-24501-6.2.9.3-004"]
def upperRequest : UpperRequest → List SmStart
  | .establish a => [.establishment a]
  | .release p => [.release p]
  | .establishAndRelease a p => [.establishment a, .release p]

/-- The indications to the upper layers. -/
inductive Indication where
  | established (a : SessionAttrs)
  | released (psi : Nat)
  deriving DecidableEq, Repr

/-- Each 5GSM entity indicates the attributes of a newly established PDU session. -/
@[req "REQ-24501-6.2.9.2-001" "REQ-24501-6.2.9.3-005"]
def indicateEstablished (a : SessionAttrs) : Indication := .established a

/-- When a PDU session is released the 5GSM entity informs the upper layers of its identity. -/
@[req "REQ-24501-6.2.9.2-002" "REQ-24501-6.2.9.3-006"]
def indicateReleased (psi : Nat) : Indication := .released psi

theorem upperRequest_both (a : List String) (p : Nat) :
    SmStart.establishment a ∈ upperRequest (.establishAndRelease a p) ∧
    SmStart.release p ∈ upperRequest (.establishAndRelease a p) := by simp [upperRequest]

/-! ## Clause 6.2.10: 3GPP PS data off -/

/-- The kinds of data off exempt services lists. -/
structure ExemptConfig where
  /-- The list to be used in the HPLMN or EHPLMN (or in the subscribed SNPN, for the selected entry
  of the "list of subscriber data"). -/
  home : Option (List Nat) := none
  /-- The list to be used in the VPLMN (or in a non-subscribed SNPN). -/
  visited : Option (List Nat) := none
  deriving DecidableEq, Repr

/-- The list used in the home network (HPLMN, EHPLMN or subscribed SNPN), or the visited one
(VPLMN, non-subscribed SNPN): "If only the list ... to be used in the HPLMN or EHPLMN is
configured at the UE, this list shall be also used in the VPLMN"; the same in an SNPN. -/
@[req "REQ-24501-6.2.10-001" "REQ-24501-6.2.10-002"]
def exemptListInUse (c : ExemptConfig) (inHome : Bool) : Option (List Nat) :=
  if inHome then c.home else (match c.visited with | some l => some l | none => c.home)

/-- In a non-subscribed SNPN with an access based on a PLMN subscription, the list is the one of
the PLMN subscription for the non-subscribed SNPN. -/
def snpnExemptListInUse (entry : ExemptConfig) (plmnSubscriptionList : Option (List Nat))
    (subscribed : Bool) (usesPlmnSubscription : Bool) : Option (List Nat) :=
  if usesPlmnSubscription then plmnSubscriptionList else exemptListInUse entry subscribed

/-- The PDU session establishment variants. -/
inductive EstKind where
  | initial
  /-- Transfer of a PDU session from non-3GPP access to 3GPP access. -/
  | transferToGpp
  /-- User plane resources on the other access of an MA PDU session. -/
  | maOtherAccess
  deriving DecidableEq, Repr

/-- The procedure in which the status is sent. -/
inductive DataOffProc where
  | establishment (k : EstKind)
  | modification
  deriving DecidableEq, Repr

/-- Must the UE provide the 3GPP PS data off UE status in the Extended protocol configuration
options IE? A UE that supports 3GPP PS data off always provides it in the establishment (except
for the transfer to 3GPP access and the MA user plane on the other access), and in the
modification; for the two exceptions it provides it if the status changed since it was last
provided, and need not otherwise. -/
@[req "REQ-24501-6.2.10-003" "REQ-24501-6.2.10-004"]
def mustProvideStatus (supported : Bool) (p : DataOffProc) (changedSinceLast : Bool) : Bool :=
  supported &&
    match p with
    | .establishment .initial => true
    | .establishment _ => changedSinceLast
    | .modification => true

/-- A UE that supports 3GPP PS data off indicates a change of the status with the UE-requested
PDU session modification procedure. -/
@[req "REQ-24501-6.2.10-006"]
def indicateChangeViaModification (supported changed : Bool) : Option DataOffProc :=
  if supported && changed then some .modification else none

/-- The network shall support 3GPP PS data off. -/
@[req "REQ-24501-6.2.10-005"]
def networkSupportsDataOff : Bool := true

/-- The uplink traffic. -/
inductive UlTraffic where
  /-- An IP packet of a service identified by an identifier of the exempt lists. -/
  | ip (service : Nat)
  | ethernet
  | unstructured
  deriving DecidableEq, Repr

/-- Does 3GPP PS data off allow the UE to send the uplink packet? When the status is "activated",
no uplink IP packets are sent via 3GPP access except those of the exempt services in the list
in use, those of the EF3GPPPSDATAOFF USIM file, and the traffic of the procedures of TS 24.229 and
TS 24.623 (`imsProcedure`); no Ethernet and no Unstructured user data packet is sent via 3GPP
access. Otherwise, and via non-3GPP access, without restriction. -/
@[req "REQ-24501-6.2.10-001" "REQ-24501-6.2.10-002"]
def psDataOffAllows (activated : Bool) (access : Access) (t : UlTraffic)
    (inUse usim : List Nat) (imsProcedure : Bool) : Bool :=
  if !activated || access == .non3gpp then true
  else match t with
    | .ip s => inUse.contains s || usim.contains s || imsProcedure
    | .ethernet | .unstructured => false

theorem psDataOffAllows_inactive (a : Access) (t : UlTraffic) (i u : List Nat) (b : Bool) :
    psDataOffAllows false a t i u b = true := by simp [psDataOffAllows]

theorem psDataOffAllows_non3gpp (t : UlTraffic) (i u : List Nat) (b act : Bool) :
    psDataOffAllows act .non3gpp t i u b = true := by simp [psDataOffAllows]

theorem psDataOffAllows_ethernet (i u : List Nat) (b : Bool) :
    psDataOffAllows true .gpp3 .ethernet i u b = false ∧
    psDataOffAllows true .gpp3 .unstructured i u b = false := ⟨rfl, rfl⟩

/-! ## Clause 6.2.11: multi-homed IPv6 PDU session -/

/-- The events in which the UE indicates support of the multi-homed IPv6 PDU session. -/
inductive MultiHomedEvent where
  | establishment
  /-- UE-requested modification after an inter-system change from S1 mode to N1 mode, for a PDU
  session associated with a PDN connection established in S1 mode. -/
  | modificationAfterS1ToN1 (singleRegistration n26 alreadyIndicated : Bool)
  deriving DecidableEq, Repr

/-- The indication of support (a UE that supports the multi-homed IPv6 PDU session acts as a type C
host, IETF RFC 4191): in the establishment of a PDU session of IPv6 or IPv4v6 type, and in the
modification after S1 to N1 mode change if the UE is in single-registration mode, the network
supports N26, the session is of IPv6 or IPv4v6 type, and the UE has not yet indicated it
successfully. -/
@[req "REQ-24501-6.2.11-001" "REQ-24501-6.2.11-002"]
def indicateMultiHomed (supports : Bool) (t : PduSessionType) (ev : MultiHomedEvent) : Bool :=
  supports && (t == .ipv6 || t == .ipv4v6) &&
    match ev with
    | .establishment => true
    | .modificationAfterS1ToN1 sr n26 done => sr && n26 && !done

/-! ## Clause 6.2.13: small data rate control -/

/-- Small data rate control parameters: the maximum number of uplink user data messages in an
interval of `interval` ticks. -/
structure SdrcRate where
  maxMessages : Nat
  interval : Nat
  deriving DecidableEq, Repr

/-- The state of the small data rate control of a PDU session in the UE. `initial` are the initial
parameters (with the end of their validity period, in ticks), `regular` the parameters of the
policy, `exception` those for exception data and `allowAdditional` the allowed indication of
additional exception reports. -/
structure SdrcState where
  regular : Option SdrcRate := none
  exception : Option SdrcRate := none
  initial : Option (SdrcRate × Nat) := none
  allowAdditional : Bool := false
  deriving DecidableEq, Repr

/-- The rate in force at time `now`: the initial parameters during their validity period, the
regular parameters afterwards (and the parameters for exception data in the same way). -/
@[req "REQ-24501-6.2.13-006" "REQ-24501-6.2.13-007"]
def applicableRate (s : SdrcState) (now : Nat) : Option SdrcRate :=
  match s.initial with
  | some (r, endT) => if now < endT then some r else s.regular
  | none => s.regular

/-- The UE is allowed to send an uplink exception report even when the limit is reached if the
allowed indication of additional exception reports was provided, and either additional
parameters for exception data were provided and their limit is not reached, or none were. -/
@[req "REQ-24501-6.2.13-001"]
def exceptionReportAllowed (allowedIndication : Bool) (additionalProvided additionalLimitReached : Bool) : Bool :=
  allowedIndication && (!additionalProvided || !additionalLimitReached)

/-- The UE may send a user data message when the number sent in the interval is below the maximum
(no restriction when no rate applies). The NAS provides the indicated rates to the upper layers
for enforcement. -/
@[req "REQ-24501-6.2.13-001" "REQ-24501-6.2.13-002"]
def maySendUserData (r : Option SdrcRate) (sentInInterval : Nat) : Bool :=
  match r with
  | none => true
  | some r => sentInInterval < r.maxMessages

/-- The network may provide small data rate control parameters if the UE indicates support for CIoT
5GS optimizations, and the parameters for exception data if and only if the parameters are
provided. -/
@[req "REQ-24501-6.2.13-003"]
def sdrcProvisionOk (ueCiot : Bool) (params exceptionParams : Bool) : Bool :=
  !(params || exceptionParams) || (ueCiot && (!exceptionParams || params))

/-- The remaining small data rate control status may be provided as initial parameters at the next
establishment if the UE supports CIoT 5GS optimizations and the stored status is still valid. -/
@[req "REQ-24501-6.2.13-004" "REQ-24501-6.2.13-005"]
def mayProvideInitial (ueCiot : Bool) (stored : Option Nat) (now : Nat) : Bool :=
  ueCiot && match stored with | some validUntil => now < validUntil | none => false

/-- Inter-system change N1 mode to S1 mode: the UE stores the current status of the sessions to be
transferred; S1 to N1: it uses the stored status, if any, while its validity has not expired. -/
@[req "REQ-24501-6.2.13-008" "REQ-24501-6.2.13-009"]
def storedStatus (stored : Option (Nat × Nat)) (now : Nat) : Option Nat :=
  match stored with
  | some (count, validUntil) => if now < validUntil then some count else none
  | none => none

theorem applicableRate_expired (s : SdrcState) (r : SdrcRate) (u now : Nat) (h : s.initial = some (r, u))
    (hn : u ≤ now) : applicableRate s now = s.regular := by
  simp [applicableRate, h, Nat.not_lt.mpr hn]

theorem applicableRate_initial (s : SdrcState) (r : SdrcRate) (u now : Nat) (h : s.initial = some (r, u))
    (hn : now < u) : applicableRate s now = some r := by
  simp [applicableRate, h, hn]

/-! ## Clause 6.2.14: serving PLMN rate control -/

/-- The serving PLMN rate control of a PDU session established for control plane CIoT 5GS
optimization: the information given by the network (valid for the PLMN that provided it) and
whether the SMF has started the control. -/
structure SplmnState where
  plmn : Option Nat := none
  rate : Option Nat := none
  started : Bool := false
  deriving DecidableEq, Repr

/-- The SMF starts the serving PLMN rate control when the first control plane user data is
received, if the control is enabled. -/
@[req "REQ-24501-6.2.14-001"]
def onFirstControlPlaneData (enabled : Bool) (s : SplmnState) : SplmnState :=
  if enabled then { s with started := true } else s

/-- The information is discarded when the UE successfully registers to another PLMN. -/
@[req "REQ-24501-6.2.14-002"]
def onRegistered (s : SplmnState) (plmn : Nat) : SplmnState :=
  if s.plmn == some plmn then s else {}

theorem onRegistered_other (s : SplmnState) (p : Nat) (h : s.plmn ≠ some p) : (onRegistered s p).rate = none := by
  simp [onRegistered, h]

/-! ## Clause 6.2.15: Reliable Data Service -/

/-- The UE may request Reliable Data Service in the Extended protocol configuration options IE of
the establishment, only for a session with the "Control Plane CIoT 5GS Optimisation" indicator,
or using the control plane CIoT 5GS optimization when the AMF does not move it to the user plane;
when the network accepts, the UE uses the session exclusively for Reliable Data Service, otherwise
never. -/
@[req "REQ-24501-6.2.15-001" "REQ-24501-6.2.15-002" "REQ-24501-6.2.15-003" "REQ-24501-6.2.15-004"]
def rdsUsage (ueSupports controlPlaneSession : Bool) (requested networkAccepted : Bool) : Option Bool :=
  if ueSupports && controlPlaneSession && requested then some networkAccepted else none

/-- Whether the UE may send a request for Reliable Data Service. -/
@[req "REQ-24501-6.2.15-001" "REQ-24501-6.2.15-002"]
def mayRequestRds (ueSupports controlPlaneSession : Bool) : Bool := ueSupports && controlPlaneSession

/-! ## Clause 6.2.16: header compression -/

inductive HcKind where
  | ip | ethernet
  deriving DecidableEq, Repr

/-- IP header compression (ROHC) for IPv4, IPv6 and IPv4v6 sessions, Ethernet header compression
for Ethernet sessions; it is configured only when both the UE and the AMF support header
compression for control plane CIoT 5GS optimization. -/
@[req "REQ-24501-6.2.16-001" "REQ-24501-6.2.16-002" "REQ-24501-6.2.16-003"]
def headerCompression (ueSupports amfSupports : Bool) (t : PduSessionType) : Option HcKind :=
  if ueSupports && amfSupports then
    match t with
    | .ipv4 | .ipv6 | .ipv4v6 => some .ip
    | .ethernet => some .ethernet
    | _ => none
  else none

/-! ## Clauses 6.2.18 to 6.2.20 -/

/-- Redundant PDU sessions: a UE can include a PDU session pair ID, an RSN, or both, for each of
the two sessions; the SMF may treat two sessions as redundant even when neither is provided. -/
structure RedundantRequest where
  pairId : Option Nat
  rsn : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-24501-6.2.18-001"]
def redundantSupported (sublayerSupports : Bool) (r : RedundantRequest) : Bool :=
  sublayerSupports || (r.pairId.isNone && r.rsn.isNone)

/-- Maximum group data rate of a 5G VN group exceeded: the SMF may reject the establishment using
S-NSSAI based congestion control (cause #67 or #69), except for emergency services and a UE
configured for high priority access. -/
@[req "REQ-24501-6.2.19-001"]
def vnGroupRejectCauses (exceeded emergency highPriority : Bool) : List Nat :=
  if exceeded && !emergency && !highPriority then [67, 69] else []

/-- Messages that can carry the protocol description for UL PDU set based handling. -/
inductive PduSetMsg where
  | establishmentAccept | modificationCommand | other
  deriving DecidableEq, Repr

/-- The SMF may provide the protocol description in the PDU SESSION ESTABLISHMENT ACCEPT or the
PDU SESSION MODIFICATION COMMAND if the network supports PDU set based handling and the operator
policy allows it. The UE can store it. -/
@[req "REQ-24501-6.2.20-001" "REQ-24501-6.2.20-002"]
def mayProvidePduSetDescription (networkSupports policy : Bool) (m : PduSetMsg) : Bool :=
  networkSupports && policy && m != .other

/-! ## Tests -/

#guard establish [⟨1, .gpp3⟩] ⟨1, .non3gpp⟩ = [⟨1, .non3gpp⟩, ⟨1, .gpp3⟩]
#guard establish [⟨1, .gpp3⟩] ⟨1, .gpp3⟩ = [⟨1, .gpp3⟩]
#guard upperRequest (.establishAndRelease ["dnn"] 3) = [.establishment ["dnn"], .release 3]
#guard indicateReleased 5 = .released 5
#guard exemptListInUse ⟨some [1], none⟩ false = some [1]
#guard exemptListInUse ⟨some [1], some [2]⟩ false = some [2]
#guard exemptListInUse ⟨some [1], some [2]⟩ true = some [1]
#guard exemptListInUse ⟨none, some [2]⟩ true = none
#guard snpnExemptListInUse ⟨some [1], none⟩ (some [9]) false true = some [9]
#guard mustProvideStatus true (.establishment .initial) false
#guard !mustProvideStatus true (.establishment .transferToGpp) false
#guard mustProvideStatus true (.establishment .maOtherAccess) true
#guard mustProvideStatus true .modification false && !mustProvideStatus false .modification true
#guard indicateChangeViaModification true true = some .modification
#guard psDataOffAllows true .gpp3 (.ip 7) [7] [] false && !psDataOffAllows true .gpp3 (.ip 8) [7] [] false
#guard psDataOffAllows true .gpp3 (.ip 8) [7] [8] false && psDataOffAllows true .gpp3 (.ip 8) [] [] true
#guard !psDataOffAllows true .gpp3 .ethernet [7] [] true && psDataOffAllows true .non3gpp .ethernet [] [] false
#guard indicateMultiHomed true .ipv6 .establishment && !indicateMultiHomed true .ipv4 .establishment
#guard indicateMultiHomed true .ipv4v6 (.modificationAfterS1ToN1 true true false)
#guard !indicateMultiHomed true .ipv4v6 (.modificationAfterS1ToN1 true true true)
#guard !indicateMultiHomed true .ipv6 (.modificationAfterS1ToN1 false true false)
#guard applicableRate { initial := some (⟨1, 10⟩, 100), regular := some ⟨5, 10⟩ } 99 = some ⟨1, 10⟩
#guard applicableRate { initial := some (⟨1, 10⟩, 100), regular := some ⟨5, 10⟩ } 100 = some ⟨5, 10⟩
#guard exceptionReportAllowed true false false && exceptionReportAllowed true true false
#guard !exceptionReportAllowed true true true && !exceptionReportAllowed false false false
#guard maySendUserData (some ⟨2, 10⟩) 1 && !maySendUserData (some ⟨2, 10⟩) 2 && maySendUserData none 99
#guard sdrcProvisionOk true true true && !sdrcProvisionOk true false true && !sdrcProvisionOk false true false
#guard sdrcProvisionOk false false false
#guard mayProvideInitial true (some 50) 49 && !mayProvideInitial true (some 50) 50
#guard storedStatus (some (4, 50)) 10 = some 4 && storedStatus (some (4, 50)) 60 = none
#guard (onFirstControlPlaneData true {}).started && !(onFirstControlPlaneData false {}).started
#guard (onRegistered ⟨some 1, some 5, true⟩ 2) = {} && (onRegistered ⟨some 1, some 5, true⟩ 1).rate = some 5
#guard rdsUsage true true true true = some true && rdsUsage true false true true = none
#guard rdsUsage true true true false = some false
#guard headerCompression true true .ipv4v6 = some .ip && headerCompression true true .ethernet = some .ethernet
#guard headerCompression true false .ipv4 = none && headerCompression true true .unstructured = none
#guard vnGroupRejectCauses true false false = [67, 69] && vnGroupRejectCauses true true false = []
#guard mayProvidePduSetDescription true true .modificationCommand && !mayProvidePduSetDescription true true .other

end FiveGLean.TS24501.SM.Gen
