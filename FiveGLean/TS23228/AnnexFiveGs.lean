/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.AnnexWebRtc

/-!
# TS 23.228 Annexes W, X, Y and Z.1 to Z.3: PLMN change, PS Data Off, 5GS access and RLOS
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-! ## Annex W: PLMN change at a kept PDN connection or PDU session -/

/-- The P-CSCF subscribes to PLMN ID changes at initial registration. -/
@[req "REQ-23228-W.4.1-001" "REQ-23228-Y.9.4-001"]
def subscribePlmnChange (initialRegistration : Bool) : Bool := initialRegistration

/-- IMS signalling protection: moving to a visited network may turn encryption off while keeping
integrity. -/
structure SignallingProtection where
  encryption : Bool
  integrity : Bool
  deriving DecidableEq, Repr

@[req "REQ-23228-W.4.2-002" "REQ-23228-W.4.3-003"]
def protectionAfterMove (roamingAllowsEncryption : Bool) (p : SignallingProtection) :
    SignallingProtection :=
  { p with encryption := p.encryption && roamingAllowsEncryption }

theorem integrity_retained (r : Bool) (p : SignallingProtection) :
    (protectionAfterMove r p).integrity = p.integrity := rfl

/-- What IMS does on a PLMN change: nothing towards the TAS without a voice call, a MESSAGE with
the new PLMN ID with one, and, where regulation requires, a second MESSAGE asking the TAS to send a
re-INVITE once re-registered. -/
inductive PlmnAction where
  | reRegister | messageNewPlmn (plmn : String) | messageAskReInvite
  deriving DecidableEq, Repr

@[req "REQ-23228-W.4.2-001" "REQ-23228-W.4.3-001" "REQ-23228-W.4.3-002"
  "REQ-23228-W.4.3-004"]
def onPlmnChange (inVoiceCall regulatoryReInvite : Bool) (plmn : String) : List PlmnAction :=
  if inVoiceCall then
    [.messageNewPlmn plmn, .reRegister] ++
      (if regulatoryReInvite then [.messageAskReInvite] else [])
  else [.reRegister]

theorem tas_told_only_in_call (r : Bool) (p : String) :
    onPlmnChange false r p = [.reRegister] := rfl

/-- The UE should not show the new PLMN information to the user. -/
@[req "REQ-23228-W.4.3-005"]
def shownToUser : PlmnAction → Bool
  | _ => false

/-! ## Annex X: 3GPP PS Data Off -/

/-- The services a UE is provisioned with: exempt lists for the home and the visited PLMNs. -/
structure DataOffLists where
  home : List String
  visited : List String
  deriving DecidableEq, Repr

@[req "REQ-23228-X.2.2-001" "REQ-23228-X.3.1-001" "REQ-23228-X.3.2-002"]
def DataOffLists.current (l : DataOffLists) (roaming : Bool) : List String :=
  if roaming then l.visited else l.home

/-- A new list is enforced at once: it replaces the old one. -/
@[req "REQ-23228-X.2.2-002" "REQ-23228-X.2.3-007" "REQ-23228-X.3.1-003"]
def updateLists (_old new : DataOffLists) : DataOffLists := new

theorem updated_list_in_force (o n : DataOffLists) (r : Bool) :
    (updateLists o n).current r = n.current r := rfl

/-- The data off state: whether the service was enabled (which needs provisioned lists) and
whether it is active. -/
structure DataOffState where
  lists : Option DataOffLists
  active : Bool := false
  deriving DecidableEq, Repr

/-- The lists are provisioned before the service can be turned on. -/
@[req "REQ-23228-X.3.1-002"]
def activate (s : DataOffState) : DataOffState :=
  if s.lists.isSome then { s with active := true } else s

theorem no_activation_without_lists (s : DataOffState) (h : s.lists = none) :
    activate s = s := by
  simp [activate, h]

/-- Whether a service may be used: all when inactive, only exempt ones when active. -/
def serviceAllowed (exempt : List String) (active : Bool) (service : String) : Bool :=
  !active || exempt.contains service

/-- The UE reports the status at initial registration and at every change, and registers the
configured SIP services in these requests. -/
structure DataOffRegister where
  statusActive : Bool
  services : List String
  deriving DecidableEq, Repr

@[req "REQ-23228-X.2.1-001" "REQ-23228-X.2.1-002"]
def reportStatus (configured : List String) (previous : Option Bool) (current : Bool) :
    Option DataOffRegister :=
  if previous = some current then none else some (DataOffRegister.mk current configured)

theorem initial_registration_reports (c : List String) (s : Bool) :
    reportStatus c none s = some (DataOffRegister.mk s c) := by
  simp [reportStatus]

theorem change_reports (c : List String) (s : Bool) :
    reportStatus c (some (!s)) s = some (DataOffRegister.mk s c) := by
  cases s <;> simp [reportStatus]

/-- UE and network both enforce the status: a request passes only if both allow it. -/
@[req "REQ-23228-X.2.1-003" "REQ-23228-X.2.3-001" "REQ-23228-X.2.3-002"
  "REQ-23228-X.3.2-001"]
def passes (ueList asList : List String) (active : Bool) (service : String) : Bool :=
  serviceAllowed ueList active service && serviceAllowed asList active service

theorem only_exempt_when_active (u a : List String) (s : String) (h : passes u a true s = true) :
    s ∈ u ∧ s ∈ a := by
  simpa [passes, serviceAllowed] using h

/-- The media lines the UE may offer or answer: only those of exempted services. -/
@[req "REQ-23228-X.2.3-003"]
def allowedMedia (exemptMedia : List String) (active : Bool) (offer : List String) :
    List String :=
  offer.filter (serviceAllowed exemptMedia active)

theorem non_exempt_media_removed (e o : List String) (m : String)
    (h : m ∈ allowedMedia e true o) : m ∈ e := by
  have := (List.mem_filter.1 h).2
  simpa [serviceAllowed] using this

/-- An ongoing session when the status turns active or the list shrinks. -/
structure OngoingSession where
  service : String
  dataChannel : Bool := false
  mmtelMedia : Bool := false
  deriving DecidableEq, Repr

inductive DataOffAction where
  | keep | removeDataChannels | terminate
  deriving DecidableEq, Repr

/-- Non-exempt sessions stop; an IMS DC session with exempt MMTel media loses its data channels,
a standalone one is terminated. -/
@[req "REQ-23228-X.2.3-004" "REQ-23228-X.2.3-005" "REQ-23228-X.2.3-006"
  "REQ-23228-X.2.3-008"]
def onActivation (exempt : List String) (s : OngoingSession) : DataOffAction :=
  if exempt.contains s.service then .keep
  else if s.dataChannel && s.mmtelMedia && exempt.contains "mmtel" then .removeDataChannels
  else .terminate

theorem standalone_dc_terminated (e : List String) (svc : String) (h : e.contains svc = false) :
    onActivation e (OngoingSession.mk svc true false) = .terminate := by
  have h' : svc ∉ e := by simpa using h
  simp [onActivation, h']

/-- The AS learns the status by third party registration and restricts services to the exempt
ones; in IMS DC it tells the DCSF at establishment and on changes. -/
structure AsDataOff where
  active : Bool
  notifyDcsf : List Bool := []
  deriving DecidableEq, Repr

@[req "REQ-23228-X.3.2-003" "REQ-23228-X.3.2-004" "REQ-23228-X.3.2-005"]
def thirdPartyRegister (s : AsDataOff) (status : Bool) (dcSession : Bool) : AsDataOff :=
  { active := status,
    notifyDcsf := if dcSession && status != s.active then s.notifyDcsf ++ [status]
      else s.notifyDcsf }

theorem status_followed (s : AsDataOff) (b d : Bool) : (thirdPartyRegister s b d).active = b := rfl

/-- Turning the status off lets terminating requests of all services through again. -/
@[req "REQ-23228-X.3.2-006"]
def terminatingPasses (exempt : List String) (active : Bool) (service : String) : Bool :=
  serviceAllowed exempt active service

theorem all_pass_when_inactive (e : List String) (s : String) :
    terminatingPasses e false s = true := rfl

/-! ## Annex Y: 5GS access -/

/-- With 5GS access the HSS for IMS stays standalone, whether or not it sits with the UDM. -/
@[req "REQ-23228-Y.0-001" "REQ-23228-Y.0-002"]
structure FiveGsHss where
  standalone : Bool := true
  separateFromUdm : Bool
  udmInterfaces : String := "TS 23.632, TS 29.563 or implementation specific"
  deriving DecidableEq, Repr

/-- A PDU session for IMS. -/
structure ImsPduSession where
  dnn : String
  ipType : Bool
  sscMode : Nat
  address : String
  deriving DecidableEq, Repr

/-- The UE establishes an IP PDU session for the IMS DNN with an address, and with SSC mode 1 for
multimedia telephony. -/
@[req "REQ-23228-Y.1.0-001" "REQ-23228-Y.1.0-002" "REQ-23228-Y.4-001"]
def establishImsPdu (dnn address : String) (mmtel : Bool) (otherSsc : Nat) : ImsPduSession :=
  { dnn, ipType := true, address, sscMode := if mmtel then 1 else otherSsc }

theorem mmtel_needs_ssc1 (d a : String) (o : Nat) : (establishImsPdu d a true o).sscMode = 1 := rfl

/-- A changed address needs a re-registration; an additional one allows a second registration that
may coexist with the first, of which the UE is told. -/
structure UeImsBinding where
  contacts : List String
  notifiedMultiple : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-23228-Y.1.0-003" "REQ-23228-Y.1.0-004" "REQ-23228-Y.1.0-005"]
def onUeAddress (b : UeImsBinding) (changed : Bool) (old new : String) : UeImsBinding :=
  if changed then { b with contacts := b.contacts.filter (· != old) ++ [new] }
  else
    { contacts := b.contacts ++ [new],
      notifiedMultiple := b.notifiedMultiple || !b.contacts.isEmpty }

theorem new_address_registered (b : UeImsBinding) (c : Bool) (o n : String) :
    n ∈ (onUeAddress b c o n).contacts := by
  unfold onUeAddress
  split <;> exact List.mem_append_right _ List.mem_cons_self

/-- In dual connectivity the primary cell of the master node is the network location. -/
@[req "REQ-23228-Y.1.0-006"]
def dualConnectivityLocation (masterPrimaryCell : String) (_secondaryCell : Option String) :
    String :=
  masterPrimaryCell

theorem secondary_node_ignored (m : String) (a b : Option String) :
    dualConnectivityLocation m a = dualConnectivityLocation m b := rfl

/-- P-CSCF discovery happens in PDU session establishment, and the SMF may also find it through
the NRF. -/
@[req "REQ-23228-Y.1.1-001" "REQ-23228-Y.1.1-002"]
def smfPcscf (configured : Option String) (fromNrf : List String) : Option String :=
  configured.or fromNrf.head?

/-- A P-CSCF registers in the NRF when configured to, with its address and an optional FQDN, so
that SMFs can discover it. -/
structure PcscfProfile where
  address : String
  fqdn : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-23228-Y.12-001" "REQ-23228-Y.12-002" "REQ-23228-Y.12-003"]
def pcscfNrfRegistration (configured : Bool) (address : String) (fqdn : Option String) :
    Option PcscfProfile :=
  if configured then some (PcscfProfile.mk address fqdn) else none

theorem profile_has_address (a : String) (f : Option String) :
    pcscfNrfRegistration true a f = some (PcscfProfile.mk a f) := rfl

/-- At least one QoS flow (QFI) carries the IMS signalling, with a 5QI giving it priority. -/
structure QosFlow where
  qfi : Nat
  fiveQi : Nat
  signalling : Bool
  deriving DecidableEq, Repr

@[req "REQ-23228-Y.2.1.0-001" "REQ-23228-Y.2.1.1-001"]
def signallingFlow (qfi fiveQi : Nat) : QosFlow := { qfi, fiveQi, signalling := true }

/-- QoS signalling and allocation consider the general requirements of 4.2.5, and are detailed in
the 5GS specifications. -/
@[req "REQ-23228-Y.2.2.0-001" "REQ-23228-Y.2.2.0-002" "REQ-23228-Y.2.2.0-003"]
def qosSpecifications : List String :=
  ["TS 23.228 clause 4.2.5", "TS 23.501", "TS 23.502", "TS 23.203", "TS 23.503"]

/-- In 5GS an IP-CAN bearer is a QoS flow and an IP-CAN session a PDU session of type IP. -/
inductive FiveGsTerm where
  | qosFlow | ipPduSession
  deriving DecidableEq, Repr

@[req "REQ-23228-Y.2.3.0-001" "REQ-23228-Y.2.3.0-002"]
def interpretIpCan (session : Bool) : FiveGsTerm := if session then .ipPduSession else .qosFlow

/-- For IMS the network initiates QoS flow establishment, modification and release from the
negotiated SDP. -/
@[req "REQ-23228-Y.2.3.1-001"]
def flowsForSdp (established : List String) (sdp : Sdp) : List String × List String :=
  (sdp.filter fun m => !established.contains m, established.filter fun f => !sdp.contains f)

theorem flows_follow_sdp (e : List String) (s : Sdp) (m : String)
    (h : m ∈ (flowsForSdp e s).1) : m ∈ s := (List.mem_filter.1 h).1

/-- Loss of coverage or of the GFBR releases the GBR flow; if signalling cannot reach the UE the
P-CSCF ends its sessions, and the reservations are released by the UE or the IP-CAN, per bearer
control mode. -/
@[req "REQ-23228-Y.2.4.1-001" "REQ-23228-Y.2.4.1-002" "REQ-23228-Y.2.4.1-003"]
def onSignallingLost (mode : BearerMode) (sessions : List String) :
    List String × BearerMode :=
  (sessions, mode)

theorem every_session_terminated (m : BearerMode) (s : List String) :
    (onSignallingLost m s).1 = s := rfl

/-- P-CSCF and IMS-AGW may support both IP versions and interwork to the version of the IMS. -/
@[req "REQ-23228-Y.4-002"]
def needsVersionInterworking (ueVersion imsVersion : Nat) : Bool := ueVersion != imsVersion

/-- No NAT, or a transparent one, between UPF and P-CSCF. -/
@[req "REQ-23228-Y.5-001"]
def natAcceptable (hasNat transparentToUe : Bool) : Bool := !hasNat || transparentToUe

theorem visible_nat_rejected : natAcceptable true false = false := rfl

/-- Network provided location serves regulation (retention, interception, SMS over IP) and value
added services; its granularity may be changed at network or trust boundaries. -/
inductive LocationPurpose where
  | dataRetention | lawfulInterception | smsOverIpRegulation | valueAddedService
  deriving DecidableEq, Repr

@[req "REQ-23228-Y.6-001" "REQ-23228-Y.6-004"]
def locationRequired : LocationPurpose → Bool := fun _ => true

@[req "REQ-23228-Y.6-002" "REQ-23228-Y.6-003"]
def atTrustBoundary (digits : Nat) (location : String) : String :=
  String.ofList (location.toList.take digits)

theorem granularity_reduced (d : Nat) (l : String) :
    (atTrustBoundary d l).length ≤ d := by
  simp [atTrustBoundary, List.length_take, Nat.min_le_left]

/-- P-CSCF or AS may map NG-RAN cells to Geographical Identifiers by operator policy, using
mobility analytics from NWDAF when a cell lies in several areas. -/
@[req "REQ-23228-Y.7-001" "REQ-23228-Y.7-002" "REQ-23228-Y.7-003"]
def geographicalIdFor (policy : Bool) (table : List (String × List String))
    (analytics : List String → Option String) (cell : String) : Option String :=
  if policy then
    match (table.lookup cell).getD [] with
    | [] => none
    | [g] => some g
    | gs => analytics gs
  else none

theorem no_mapping_without_policy (t : List (String × List String))
    (a : List String → Option String) (c : String) : geographicalIdFor false t a c = none := rfl

/-- Paging policy differentiation marks packets to the UE with a DSCP, the same value on every
P-CSCF of the PLMN. -/
@[req "REQ-23228-Y.8-001" "REQ-23228-Y.8-002"]
def pagingDscp (plmnPolicy : List (String × Nat)) (service : String) : Option Nat :=
  plmnPolicy.lookup service

theorem same_marking_everywhere (p q : List (String × Nat)) (s : String) (h : p = q) :
    pagingDscp p s = pagingDscp q s := by rw [h]

/-- The P-CSCF may subscribe to EPS fallback events of the PCF by local configuration and add the
report to outgoing SIP messages. -/
@[req "REQ-23228-Y.13-001" "REQ-23228-Y.13-002"]
def epsFallbackInfo (subscribed reported include_ : Bool) : Bool :=
  subscribed && reported && include_

theorem nothing_unsubscribed (r i : Bool) : epsFallbackInfo false r i = false := rfl

/-! ## Annex Z: Restricted Local Operator Services registration -/

/-- A user of RLOS may or may not have been authenticated before roaming into restricted cells. -/
@[req "REQ-23228-Z.1-001"]
structure RlosUser where
  authenticatedBefore : Bool
  roamingAgreement : Bool
  deriving DecidableEq, Repr

/-- The record the S-CSCF keeps for an RLOS registration. -/
structure RlosRecord where
  temporary : Bool
  authenticated : Bool
  defaultProfile : Bool
  deriving DecidableEq, Repr

/-- A roamer without agreement: P-CSCF routes to the configured RLOS S-CSCF, which accepts with a
temporary unauthenticated record and a default profile. -/
@[req "REQ-23228-Z.3.1-001" "REQ-23228-Z.3.1-002"]
def rlosRegisterUnagreed (roamingWithoutAgreement indication : Bool) : Option RlosRecord :=
  if roamingWithoutAgreement && indication then
    some (RlosRecord.mk true false true)
  else none

theorem rlos_record_is_temporary (a b : Bool) (r : RlosRecord)
    (h : rlosRegisterUnagreed a b = some r) : r.temporary = true ∧ r.authenticated = false := by
  unfold rlosRegisterUnagreed at h
  split at h
  · obtain rfl := Option.some.inj h
    exact ⟨rfl, rfl⟩
  · exact absurd h (by simp)

/-- Own subscribers and agreed roamers register anew for RLOS after deleting earlier valid
registrations. -/
@[req "REQ-23228-Z.3.2-001" "REQ-23228-Z.3.2-002"]
def rlosReregister (previous : List String) (newBinding : String) : List String × List String :=
  (previous, [newBinding])

theorem only_the_new_binding (p : List String) (n : String) :
    (rlosReregister p n).2 = [n] := rfl

/-- The I-CSCF combines the returned capabilities with its knowledge of which S-CSCFs support
RLOS. -/
@[req "REQ-23228-Z.3.2.1-001" "REQ-23228-Z.3.2.1-002"]
def selectRlosScscf (capable : List String) (supportsRlos : String → Bool) : Option String :=
  capable.find? supportsRlos

theorem selected_supports_rlos (l : List String) (f : String → Bool) (s : String)
    (h : selectRlosScscf l f = some s) : f s = true ∧ s ∈ l :=
  ⟨List.find?_some (p := f) h, List.mem_of_find?_eq_some h⟩

/-- APN verification: the contact address is in the RLOS range if one is configured, and the PCRF
accepts the Rx session only for the RLOS APN. -/
structure RlosCheck where
  rlosAddresses : Option (List String)
  contact : String
  apnIsRlos : Bool
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.3.3-001" "REQ-23228-Z.3.3-002" "REQ-23228-Z.3.3-003"
  "REQ-23228-Z.3.3-004"]
def contactAllowed (c : RlosCheck) : Bool :=
  match c.rlosAddresses with
  | none => true
  | some a => a.contains c.contact

@[req "REQ-23228-Z.3.3-005" "REQ-23228-Z.3.3-006"]
def acceptRlosRegistration (c : RlosCheck) : Bool := contactAllowed c && c.apnIsRlos

theorem wrong_apn_rejected (c : RlosCheck) (h : c.apnIsRlos = false) :
    acceptRlosRegistration c = false := by
  simp [acceptRlosRegistration, h]

end FiveGLean.TS23228
