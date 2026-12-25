/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: idle mode mobility and EPS procedures with N26 (clauses 4.11.1.3 to 4.11.1.5)
-/

namespace FiveGLean.TS23502.EpsN26Idle

open FiveGLean.Spec

/-- EPS bearer context mapped from QoS flows of a PDU session. -/
structure Bearer where
  ebi : Nat
  isDefault : Bool
  upIntegrityRequired : Bool
  deriving DecidableEq, Repr

/-- In idle mode mobility to EPS no context is returned when the default bearer
is not to be transferred, else the listed bearers are dropped. -/
@[req "REQ-23502-4.11.1.3.2-001"]
def contextForEps (notToTransfer : List Nat) (bearers : List Bearer) : Option (List Bearer) :=
  if bearers.any (fun b => b.isDefault && notToTransfer.contains b.ebi) then none
  else some (bearers.filter fun b => !notToTransfer.contains b.ebi)

/-- With UP integrity Required the context needs MME and UE support. -/
@[req "REQ-23502-4.11.1.3.2-002"]
def integrityFilter (mme ue : Bool) (bearers : List Bearer) : List Bearer :=
  bearers.filter fun b => !b.upIntegrityRequired || (mme && ue)

/-- UE context held by the AMF after moving to EPS. -/
structure AmfContext where
  held : Bool
  guardExpired : Bool
  keepSecurity : Bool
  deriving DecidableEq, Repr

/-- The AMF may run a guard timer and remove the context when it expires, or keep
it for the native security context. -/
@[req "REQ-23502-4.11.1.3.2-005" "REQ-23502-4.11.1.3.2-006"]
def onTimer (c : AmfContext) : AmfContext :=
  if c.guardExpired && !c.keepSecurity then { c with held := false } else c

/-- The AMF may start a guard timer for a UE context: the context and the time
at which the timer expires. -/
@[req "REQ-23502-4.11.1.3.2-003"]
def startGuardTimer (start : Bool) (context now duration : Nat) : Option (Nat × Nat) :=
  if start then some (context, now + duration) else none

/-- Message of the SMF+PGW-C towards the PCF. -/
inductive ToPcf where
  | smfInitiatedPolicyModification (events : List Nat)
  deriving DecidableEq, Repr

/-- In the bearer modification step the SMF+PGW-C reports the subscribed events
that occurred by an SMF initiated SM Policy Association Modification. -/
@[req "REQ-23502-4.11.1.3.2-004"]
def reportToPcf (subscribed occurred : List Nat) : Option ToPcf :=
  let events := occurred.filter subscribed.contains
  if events.isEmpty then none else some (.smfInitiatedPolicyModification events)

/-- When QoS flows of an EPS bearer were marked deleted the SMF+PGW-C may start a
bearer modification that removes the TFT filters of their packet filter sets.
`filters` pairs a QoS flow with a TFT filter of the bearer. -/
@[req "REQ-23502-4.11.1.3.2-009"]
def removeDeletedFilters (initiate : Bool) (deletedFlows : List Nat)
    (filters : List (Nat × Nat)) : Option (List Nat) :=
  let removed := (filters.filter fun f => deletedFlows.contains f.1).map (·.2)
  if initiate && !removed.isEmpty then some removed else none

/-- The MME may give a PLMN list in the Handover Restriction List using the last
used 5GS PLMN and Return Preferred, and may keep the signalling connection when
the UE moves from 5GC. -/
@[req "REQ-23502-4.11.1.3.2-008"]
def mmeOptions (returnPreferred : Bool) (last5gs : Option Nat) (keep fromFiveGc : Bool) :
    List Nat × Bool :=
  (if returnPreferred then last5gs.toList else [], fromFiveGc && keep)

/-- Registration Request content of a UE moving from EPS. -/
structure Registration where
  epsBearerStatus : Option (List Nat)
  requestedNssaiMapping : List Nat
  deriving DecidableEq, Repr

/-- A UE that locally deleted a bearer with 5GS parameters reports the EPS bearer
status; without Configured or Allowed NSSAI it gives the HPLMN S-NSSAIs. -/
@[req "REQ-23502-4.11.1.3.3-001" "REQ-23502-4.11.1.3.3-002"]
def registrationRequest (deletedUnsynced : Bool) (status : List Nat)
    (hasNssai : Bool) (hplmnSlices : List Nat) : Registration :=
  ⟨if deletedUnsynced then some status else none, if hasNssai then [] else hplmnSlices⟩

/-- In idle mode mobility the AMF derives the serving PLMN S-NSSAIs from the
HPLMN ones of the established PDN connections, itself or by asking the NSSF with
Nnssf_NSSelection_Get. -/
@[req "REQ-23502-4.11.1.3.3-003"]
def idleServingSlices (idle askNssf : Bool) (hplmnOfPdnConnections : List Nat)
    (amfMapping : Nat → Nat) (nssfSelectionGet : List Nat → List Nat) : Option (List Nat) :=
  if idle then
    some (if askNssf then nssfSelectionGet hplmnOfPdnConnections
      else hplmnOfPdnConnections.map amfMapping)
  else none

/-- EPS UE context received by the AMF. -/
structure EpsContext where
  imsi : Nat
  imei : Nat
  security : Nat
  capability : Nat
  bearers : List Nat
  lteM : Bool
  returnPreferred : Bool
  deriving DecidableEq, Repr

/-- Based on Return Preferred the AMF may store the last used EPS PLMN. -/
@[req "REQ-23502-4.11.1.3.3-006"]
def storedPlmn (c : EpsContext) (lastEps : Nat) (store : Bool) : Option Nat :=
  if c.returnPreferred && store then some lastEps else none

/-- How the new AMF obtains the old AMF's context. -/
inductive ContextSource where
  | ueContextTransfer
  | udsfQuery
  | sharedImplementation
  deriving DecidableEq, Repr

/-- Which ways of obtaining the old context the AMF may use: the context transfer
from the old AMF of the additional 5G-GUTI, a UDSF query when both AMFs are in
one AMF Set with a UDSF, or implementation specific sharing within the Set. -/
@[req "REQ-23502-4.11.1.3.3-008" "REQ-23502-4.11.1.3.3-009"]
def mayObtainContext (source : ContextSource) (sameAmfSet udsfDeployed : Bool) : Bool :=
  match source with
  | .ueContextTransfer => true
  | .udsfQuery => sameAmfSet && udsfDeployed
  | .sharedImplementation => sameAmfSet

/-- The AMF may invoke `Namf_Communication_UEContextTransfer` on the old AMF that the
additional 5G-GUTI identifies, in the step performed only if that AMF is another AMF than this one
and is in the same PLMN: (old AMF, operation, GUTI). -/
@[req "REQ-23502-4.11.1.3.3-007"]
def transferFromOldAmf (chooses : Bool) (thisAmf : Nat) (samePlmn : Nat → Bool)
    (additionalGuti : Option Nat) (amfOf : Nat → Nat) : Option (Nat × String × Nat) :=
  if chooses then
    additionalGuti.bind fun g =>
      if amfOf g != thisAmf && samePlmn (amfOf g) then
        some (amfOf g, "Namf_Communication_UEContextTransfer", g)
      else none
  else none

/-- Security handling after context retrieval. -/
inductive Security where
  | native
  | mapped
  | authenticate
  | skip
  deriving DecidableEq, Repr

/-- A native 5G context may be reused; otherwise a mapped context is derived or
the UE is authenticated; with only an emergency session authentication may be
skipped. -/
@[req "REQ-23502-4.11.1.3.3-010" "REQ-23502-4.11.1.3.3-011"]
def securityChoice (native emergencyOnly preferMapped : Bool) : Security :=
  if emergencyOnly then .skip
  else if native then .native
  else if preferMapped then .mapped
  else .authenticate

/-- With only an emergency PDU session, where unauthenticated emergency service is
allowed, the AMF may skip authentication and security (`skip`), or run them and
go on even if they fail. Returns whether they run and whether the mobility
registration continues. -/
@[req "REQ-23502-4.11.1.3.3-012"]
def emergencyOnlySecurity (emergencyOnly unauthenticatedAllowed skip authSucceeds : Bool) :
    Bool × Bool :=
  if emergencyOnly && unauthenticatedAllowed then (!skip, true) else (true, authSucceeds)

/-- A new I-SMF reuses the NG-RAN N3 tunnel information received from the old
I-SMF or SMF, else takes the one from NG-RAN. -/
@[req "REQ-23502-4.11.1.3.3-013"]
def ismfRanTunnel (fromOldSmf : Option Nat) (fromNgRan : Nat) : Nat := fromOldSmf.getD fromNgRan

/-- PDU session type. -/
inductive PduType where
  | ip
  | ethernet
  | unstructured
  deriving DecidableEq, Repr

/-- UE and SMF restore the PDU session type of a non-IP PDN connection from local
context. -/
@[req "REQ-23502-4.11.1.3.3-015" "REQ-23502-4.11.1.3.3-016"]
def restoreType (nonIp : Bool) (local_ : Option PduType) : PduType :=
  if nonIp then local_.getD .unstructured else .ip

/-- The SMF+PGW-C checks which bearers the UE deleted without the network
knowing: the pair of kept and deleted bearers. -/
@[req "REQ-23502-4.11.1.3.3-018"]
def syncBearers (status : Option (List Nat)) (bearers : List Nat) : List Nat × List Nat :=
  match status with
  | some s => (bearers.filter s.contains, bearers.filter fun b => !s.contains b)
  | none => (bearers, [])

/-- A received EPS Bearer Status is sent by the AMF to every corresponding
SMF+PGW-C. -/
@[req "REQ-23502-4.11.1.3.3-017"]
def forwardBearerStatus (received : Option (List Nat)) (smfs : List Nat) :
    List (Nat × List Nat) :=
  match received with
  | some status => smfs.map (·, status)
  | none => []

/-- An EPS bearer with the 5G QoS rules and flow level parameters mapped to it. -/
structure MappedBearer where
  ebi : Nat
  qosRules : List Nat
  flowParameters : List Nat
  deriving DecidableEq, Repr

/-- The SMF+PGW-C releases locally the bearers the UE deleted, together with
their QoS rules and QoS flow parameters; the others remain. -/
@[req "REQ-23502-4.11.1.3.3-019"]
def releaseDeletedBearers (status : List Nat) (bearers : List MappedBearer) :
    List MappedBearer :=
  bearers.filter fun b => status.contains b.ebi

/-- Every bearer is either kept or released. -/
theorem syncBearers_complete (s : Option (List Nat)) (bs : List Nat) (b : Nat) (h : b ∈ bs) :
    b ∈ (syncBearers s bs).1 ∨ b ∈ (syncBearers s bs).2 := by
  unfold syncBearers
  cases s with
  | none => exact .inl h
  | some st =>
    by_cases hc : st.contains b = true
    · exact .inl (List.mem_filter.mpr ⟨h, hc⟩)
    · exact .inr (List.mem_filter.mpr ⟨h, by simp at hc ⊢; exact hc⟩)

/-- Without the UDM's continuity value the SMF uses local policy. -/
@[req "REQ-23502-4.11.1.3.3-020"]
def continuityPolicy (fromUdm : Option Bool) (localPolicy : Bool) : Bool :=
  fromUdm.getD localPolicy

/-- Content of the Registration Accept after EPS mobility. -/
structure Accept where
  guti : Nat
  allowedNssai : List (Nat × Nat)
  epsBearerStatus : List Nat
  restrictionPlmns : List Nat
  deriving DecidableEq, Repr

/-- The accept carries the new 5G-GUTI, the S-NSSAIs of the active PDN
connections with their HPLMN mapping and the EPS bearer status. -/
@[req "REQ-23502-4.11.1.3.3-021" "REQ-23502-4.11.1.3.3-023" "REQ-23502-4.11.1.3.3-024"]
def accept (guti : Nat) (active : List (Nat × Nat)) (status : List Nat)
    (activeFlag : Bool) (lastEps : Option Nat) : Accept :=
  ⟨guti, active, status, if activeFlag then lastEps.toList else []⟩

/-- With the active flag the AMF may give NG-RAN a Mobility Restriction List
that takes the last used EPS PLMN and Return Preferred into account: the
preferred PLMN comes first among the allowed ones. -/
@[req "REQ-23502-4.11.1.3.3-022"]
def mobilityRestriction (activeFlag provide returnPreferred : Bool) (lastEps : Option Nat)
    (allowed : List Nat) : Option (List Nat) :=
  if activeFlag && provide then
    some (if returnPreferred then lastEps.toList ++ allowed.filter (some · != lastEps)
      else allowed)
  else none

/-- The UE locally deletes the QoS rules of flows without a bearer in the received
status. -/
@[req "REQ-23502-4.11.1.3.3-025" "REQ-23502-4.11.1.3.3-026"]
def ueKeeps (status : List Nat) (rules : List (Nat × Nat)) : List (Nat × Nat) :=
  rules.filter fun r => status.contains r.2

/-- With Control Plane CIoT the old MME discards buffered data whose expiration
time has not passed. -/
@[req "REQ-23502-4.11.1.3.3A-001"]
def discardBuffered (cpCiot : Bool) (now expiry : Nat) : Bool := cpCiot && now < expiry

/-- With waiting downlink data the SMF sets up data forwarding and may pick
another UPF than the serving one. -/
@[req "REQ-23502-4.11.1.3.3A-003"]
def forwardingSetup (waiting : Bool) (serving : Nat) (other : Option Nat) :
    Option (Nat × Bool) :=
  if waiting then some (other.getD serving, false) else none

/-- N2 SM information with the CN tunnel of the (V-)UPF. -/
structure N2SmInformation where
  vCnTunnel : Nat
  deriving DecidableEq, Repr

/-- With Buffered DL Data Waiting a CN tunnel is allocated and returned as N2 SM
information in the Nsmf_PDUSession_CreateSMContext Response. -/
@[req "REQ-23502-4.11.1.3.3A-002"]
def createSmContextResponse (bufferedDataWaiting : Bool) (usedTunnels : List Nat) :
    Option N2SmInformation :=
  if bufferedDataWaiting then some ⟨usedTunnels.foldl max 0 + 1⟩ else none

/-- Kind of rule the SMF can give a UPF. -/
inductive UpfRule where
  | forwarding
  | chargingEnforcement
  | qosEnforcement
  deriving DecidableEq, Repr

/-- The (V-)SMF gives no charging or QoS enforcement rule for downlink packets
received through the forwarding tunnel. -/
@[req "REQ-23502-4.11.1.3.3A-004"]
def mayProvideRule (fromForwardingTunnel : Bool) (rule : UpfRule) : Bool :=
  !(fromForwardingTunnel && (rule == .chargingEnforcement || rule == .qosEnforcement))

/-- The initial AMF may select a new AMF that serves the S-NSSAIs of the
established PDU sessions, as requested in the Registration Request. -/
@[req "REQ-23502-4.11.1.3.4-001"]
def selectNewAmf (reselect : Bool) (requested : List Nat) (serves : Nat → Nat → Bool)
    (candidates : List Nat) : Option Nat :=
  if reselect then candidates.find? (fun amf => requested.all (serves amf)) else none

/-- State of the MME once it receives the Context Acknowledge: with a failure
cause it is the state from before the Context Request. -/
@[req "REQ-23502-4.11.1.3.4-002"]
def mmeAfterAcknowledge (beforeRequest afterRequest : Nat) (success : Bool) : Nat :=
  if success then afterRequest else beforeRequest

/-- Session properties used for EBI allocation. -/
structure EbiSession where
  viaNon3gpp : Bool
  sscMode : Nat
  n26 : Bool
  eps : Bool
  deriving DecidableEq, Repr

/-- EBIs are allocated to 3GPP sessions in SSC mode 1 with N26 interworking, not
without N26, not via non-3GPP and not in SSC mode 2 or 3, and the SMF+PGW-C does
not trigger allocation for non-3GPP establishment. -/
@[req "REQ-23502-4.11.1.4.1-001" "REQ-23502-4.11.1.4.1-002" "REQ-23502-4.11.1.4.1-003"
  "REQ-23502-4.11.1.4.1-005"]
def allocates (s : EbiSession) : Bool := s.eps && s.n26 && !s.viaNon3gpp && s.sscMode == 1

/-- Non-3GPP and SSC mode 2 or 3 sessions never get an EBI. -/
theorem allocates_false (s : EbiSession) (h : s.viaNon3gpp = true ∨ s.sscMode ≠ 1) :
    allocates s = false := by
  unfold allocates
  rcases h with h | h
  · simp [h]
  · simp [h]

/-- With several sessions of a DNN and different slices, EBIs are asked only for
sessions on a common PSA UPF. -/
@[req "REQ-23502-4.11.1.4.1-004"]
def commonUpfSessions (upf : Nat) (sessions : List (Nat × Nat)) : List Nat :=
  (sessions.filter (·.2 == upf)).map (·.1)

/-- A candidate EBI holder for revocation. -/
structure Holder where
  ebi : Nat
  arpPriority : Nat
  isDefault : Bool
  session : Nat
  deriving DecidableEq, Repr

/-- Without free EBIs the AMF may revoke one by ARP and slice. A higher ARP
priority value is less important. -/
def revoke (free : List Nat) (holders : List Holder) : Option Holder :=
  if free.isEmpty then
    holders.foldl (fun best h =>
      match best with
      | none => some h
      | some b => if b.arpPriority < h.arpPriority then some h else some b) none
  else none

/-- Without a free EBI the AMF may revoke one, chosen by ARP among the holders
whose ARP, S-NSSAI and context the local policies allow. -/
@[req "REQ-23502-4.11.1.4.1-006"]
def revokeByPolicy (free : List Nat) (holders : List (Holder × Nat))
    (localPolicy : Holder → Nat → Bool) : Option Holder :=
  revoke free ((holders.filter fun h => localPolicy h.1 h.2).map (·.1))

/-- The SMF evaluates whether the revoked EBI is the default flow's, which makes
every EBI of the session affected. -/
@[req "REQ-23502-4.11.1.4.1-007"]
def releasedWith (revoked : Holder) (holders : List Holder) : List Nat :=
  if revoked.isDefault then
    (holders.filter fun h => h.session == revoked.session).map (·.ebi)
  else [revoked.ebi]

/-- Namf_Communication_EBIAssignment Request with the Released EBI List. -/
structure EbiReleaseRequest where
  pduSession : Nat
  releasedEbis : List Nat
  deriving DecidableEq, Repr

/-- When the revoked EBI is the default flow's, the SMF releases the EBIs of all
other flows of the session and tells the AMF. -/
@[req "REQ-23502-4.11.1.4.1-008"]
def releaseOthers (revoked : Holder) (holders : List Holder) : Option EbiReleaseRequest :=
  if revoked.isDefault then
    some ⟨revoked.session,
      (holders.filter fun h => h.session == revoked.session && h.ebi != revoked.ebi).map (·.ebi)⟩
  else none

/-- Content of the Namf_Communication_N1N2MessageTransfer that removes EPS QoS
parameters: N2 SM information for the RAN and a PDU Session Modification Command
for the UE. -/
structure RevocationTransfer where
  n2SmInformation : Nat × List Nat
  n1ModificationCommand : Nat × List Nat
  deriving DecidableEq, Repr

/-- The SMF informs the RAN and the UE of the EBIs to be revoked. -/
@[req "REQ-23502-4.11.1.4.1-009"]
def revocationTransfer (session : Nat) (ebis : List Nat) : RevocationTransfer :=
  ⟨(session, ebis), (session, ebis)⟩

/-- A slice subject to NSSAA gets an EBI assignment failure. A successful
assignment prepares the CN tunnel per bearer in home routed roaming, and may do
so in non roaming or LBO. -/
@[req "REQ-23502-4.11.1.4.1-010" "REQ-23502-4.11.1.4.1-011"]
def assignment (nssaa homeRouted prepare : Bool) (ebi : Nat) : Option (Nat × Bool) :=
  if nssaa then none else some (ebi, homeRouted || prepare)

/-- When all sessions with EBIs are released the AMF may revoke the SMF+PGW-C
registration in the UDM. -/
@[req "REQ-23502-4.11.1.4.3-001"]
def revokeUdmEntry (remainingWithEbi : Nat) (revokeIt : Bool) : Bool :=
  remainingWithEbi == 0 && revokeIt

/-- Nsmf_PDUSession_UpdateSMContext Request with the EBI list to be revoked. -/
structure RevocationUpdate where
  pduSession : Nat
  ebisToRevoke : List Nat
  deriving DecidableEq, Repr

/-- The AMF may revoke EBIs of another PDU session than the requesting one and
then asks for a PDU Session Modification with the EBI list. -/
@[req "REQ-23502-4.11.1.4.3-002"]
def revokeForRequest (decide_ : Bool) (requesting : Nat) (sessions : List (Nat × List Nat)) :
    Option RevocationUpdate :=
  if decide_ then
    (sessions.find? (·.1 != requesting)).map fun s => ⟨s.1, s.2⟩
  else none

/-- GUMMEI mapped from a 5G-GUTI with its indications. -/
structure Gummei where
  value : Nat
  native : Bool
  mappedFrom5gGuti : Bool
  deriving DecidableEq, Repr

/-- A UE previously registered in 5GS presents a mapped GUMMEI marked native and
mapped from 5G-GUTI, both at attach and TAU. -/
@[req "REQ-23502-4.11.1.5.3-001"]
def mappedGummei (v : Nat) (mark : Bool) : Gummei := ⟨v, true, mark⟩

/-- At attach a UE that was registered in 5GS gives the GUMMEI mapped from its
5G-GUTI, marked native, and should mark it as mapped from 5G-GUTI. -/
@[req "REQ-23502-4.11.1.5.2-001"]
def attachGummei (wasIn5gs : Bool) (guti5g : Nat) (gummeiOf : Nat → Nat) (markMapped : Bool) :
    Option Gummei :=
  if wasIn5gs then some (mappedGummei (gummeiOf guti5g) markMapped) else none

/-- Entry of the UE Core Network Capability IE. -/
inductive CoreCapability where
  | fiveGNas
  | other (code : Nat)
  deriving DecidableEq, Repr

/-- A UE that supports 5GC NAS indicates it in its UE Core Network Capability. -/
@[req "REQ-23502-4.11.1.5.2-002"]
def coreNetworkCapability (supports5gcNas : Bool) (others : List Nat) : List CoreCapability :=
  if supports5gcNas then .fiveGNas :: others.map .other else others.map .other

/-- With a PDN connectivity request of type initial the UE allocates a unique PDU
Session ID and puts it in the PCO. -/
@[req "REQ-23502-4.11.1.5.2-003" "REQ-23502-4.11.1.5.2-004"]
def attachSessionId (initialRequest : Bool) (used : List Nat) : Option Nat :=
  if initialRequest then some ((used.foldl max 0) + 1) else none

/-- Before steering a UE away from EPC the MME takes into account 5GC
availability and the preferred and supported network behaviour. -/
@[req "REQ-23502-4.11.1.5.2-007" "REQ-23502-4.11.1.5.3-005"]
def steer (fiveGcAvailable behaviourSupported choose : Bool) : Bool :=
  fiveGcAvailable && behaviourSupported && choose

/-- The same steering for service requests and control plane service requests. -/
@[req "REQ-23502-4.11.1.5.6-002" "REQ-23502-4.11.1.5.7-002"]
def steerService (fiveGcAvailable behaviourSupported choose : Bool) : Bool :=
  steer fiveGcAvailable behaviourSupported choose

/-- NAS requests by which the MME can steer a UE from EPC. -/
inductive EpsRequest where
  | attach
  | trackingAreaUpdate
  | serviceRequest
  | controlPlaneServiceRequest
  deriving DecidableEq, Repr

/-- Answer of the MME. -/
inductive MmeAnswer where
  | proceed
  | reject (cause : Nat)
  deriving DecidableEq, Repr

/-- To steer the UE from EPC the MME may reject the Attach, TAU, Service or
Control Plane Service Request with an appropriate cause value. -/
@[req "REQ-23502-4.11.1.5.2-005" "REQ-23502-4.11.1.5.3-004"
  "REQ-23502-4.11.1.5.6-001" "REQ-23502-4.11.1.5.7-001"]
def steeringAnswer (request : EpsRequest) (steerAway : Bool) (causeFor : EpsRequest → Nat) :
    MmeAnswer :=
  if steerAway then .reject (causeFor request) else .proceed

/-- A UE supporting a CIoT optimisation of the 5GC preferred behaviour includes
its 5GC preferred behaviour whenever it includes the EPC one. -/
@[req "REQ-23502-4.11.1.5.2-006" "REQ-23502-4.11.1.5.3-003"]
def includeFiveGcBehaviour (supportsCiot includesEpc : Bool) : Bool :=
  supportsCiot && includesEpc

/-- TAU Request of a UE coming from 5GS. -/
structure TauRequest where
  oldEpsGuti : Nat
  deriving DecidableEq, Repr

/-- The UE puts in the TAU Request the EPS GUTI mapped from its 5G-GUTI. -/
@[req "REQ-23502-4.11.1.5.3-002" "REQ-23502-4.11.2.2-001"]
def tauRequest (guti5g : Nat) (epsGutiOf : Nat → Nat) : TauRequest := ⟨epsGutiOf guti5g⟩

/-- Part of the MM context of the MME. -/
structure MmeMmContext where
  last5gsPlmn : Option Nat
  deriving DecidableEq, Repr

/-- The MME may store the last used 5GS PLMN ID in the UE's MM context. -/
@[req "REQ-23502-4.11.1.5.3-007" "REQ-23502-4.11.1.5.5-002"]
def storeLastPlmn (store : Bool) (context : MmeMmContext) (plmn : Nat) : MmeMmContext :=
  if store then ⟨some plmn⟩ else context

/-- The MME may restrict the PLMN list of the eNB using the last used 5GS PLMN and
Return Preferred. -/
@[req "REQ-23502-4.11.1.5.3-008" "REQ-23502-4.11.1.5.3-009" "REQ-23502-4.11.1.5.3-010"
  "REQ-23502-4.11.1.3.2-007"]
def mmePlmnList (returnPreferred : Bool) (last5gs : Option Nat) (plmns : List Nat) :
    List Nat :=
  if returnPreferred then last5gs.toList ++ plmns else plmns

/-- At handover to EPS the MME may likewise give E-UTRAN a Handover Restriction
List built from the last used 5GS PLMN and Return Preferred. -/
@[req "REQ-23502-4.11.1.5.5-003"]
def handoverRestriction (provide returnPreferred : Bool) (last5gs : Option Nat)
    (plmns : List Nat) : Option (List Nat) :=
  if provide then some (mmePlmnList returnPreferred last5gs plmns) else none

/-- A 5G NAS capable UE allocates a unique PDU Session ID on an initial PDN
connectivity request. -/
@[req "REQ-23502-4.11.1.5.4.1-001" "REQ-23502-4.11.1.5.4.1-002"]
def pdnSessionId (capable initialRequest : Bool) (used : List Nat) : Option Nat :=
  if capable && initialRequest then some ((used.foldl max 0) + 1) else none

/-- 5G parameters returned in the PCO by an interworking SMF+PGW-C. -/
structure Pco where
  qos : Option (List Nat)
  snssai : Option (Nat × Nat)
  smallDataRate : Option Nat
  deriving DecidableEq, Repr

/-- On accepting interworking the SMF+PGW-C sends 5G QoS parameters and the
S-NSSAI with its PLMN. -/
@[req "REQ-23502-4.11.1.5.4.1-003" "REQ-23502-4.11.1.5.4.1-004"]
def interworkingPco (accepts : Bool) (qos : List Nat) (snssai plmn : Nat) : Pco :=
  if accepts then ⟨some qos, some (snssai, plmn), none⟩ else ⟨none, none, none⟩

/-- Without 5G QoS parameters in the PCO the UE notes that the network provides no
session continuity to 5G. -/
@[req "REQ-23502-4.11.1.5.4.1-006"]
def ueStores (p : Pco) : Pco × Bool := (p, p.qos.isSome)

/-- The UE stores the 5G QoS parameters, the S-NSSAI with its PLMN and the Small
Data Rate Control parameters that the PCO includes. -/
@[req "REQ-23502-4.11.1.5.4.1-005" "REQ-23502-4.11.1.5.4.1-007"
  "REQ-23502-4.11.1.5.4.1-008"]
def ueStoreFromPco (stored received : Pco) : Pco :=
  ⟨received.qos.or stored.qos, received.snssai.or stored.snssai,
    received.smallDataRate.or stored.smallDataRate⟩

/-- The MME does not re-evaluate the RFSP index before its validity time
expires. -/
@[req "REQ-23502-4.11.1.5.8-001"]
def reevaluateRfsp (now validUntil : Nat) : Bool := validUntil ≤ now

end FiveGLean.TS23502.EpsN26Idle
