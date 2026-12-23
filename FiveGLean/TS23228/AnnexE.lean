/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.TransitPriority

/-!
# TS 23.228 Annex E: IMS access over GPRS and EPS

P-CSCF discovery, the signalling bearer and its flags, QoS and policy control, identities derived
from the USIM, location information and paging policy differentiation.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-! ## E.1: addresses, mobility and discovery -/

/-- GPRS/EPS procedures give the UE its address (PDP context activation or attach/PDN
connectivity). -/
@[req "REQ-23228-E.1.0-001"]
inductive PsAccess where
  | geranUtran | eutran
  deriving DecidableEq, Repr

/-- The movements of the UE and whether they trigger an IMS re-registration. -/
inductive Movement where
  | ipChanged | extraIp | areaUpdateSkippedByIsr | sameRai | plmnChangeFailed
  deriving DecidableEq, Repr

/-- A re-registration happens on an address change; not because idle mode signalling reduction
skipped an area update, nor when moving between GERAN and UTRAN cells of the same routeing
area. -/
@[req "REQ-23228-E.1.0-002" "REQ-23228-E.1.0-005" "REQ-23228-E.1.0-006"]
def mustReRegister : Movement → Bool
  | .ipChanged => true
  | _ => false

theorem isr_movement_no_reregistration :
    mustReRegister .areaUpdateSkippedByIsr = false ∧ mustReRegister .sameRai = false := ⟨rfl, rfl⟩

/-- An extra address may be registered, coexisting with the previous registration, with the UE
told of the multiple registrations. -/
@[req "REQ-23228-E.1.0-003" "REQ-23228-E.1.0-004"]
def onExtraAddress (u : MobileUe) (a : String) : MobileUe × Bool :=
  let u' := (onBearerEvent u (.extraAddress a)).1
  (u', notifyMultiple u')

/-- When an inter-PLMN area update fails after a PLMN change the UE should re-attach and register
again. -/
@[req "REQ-23228-E.1.0-007"]
def onFailedPlmnChange : List String := ["re-attach", "IMS register"]

/-- In Dual Connectivity the location information given to IMS comes from the primary cell of
the master RAN node, wherever the traffic is carried. -/
@[req "REQ-23228-E.1.0-008"]
def imsAccessInfo (masterPrimaryCell : String) (_viaSecondary : Bool) : String :=
  masterPrimaryCell

theorem location_from_master (c : String) (a b : Bool) :
    imsAccessInfo c a = imsAccessInfo c b := rfl

/-- P-CSCF discovery happens after attach and after or as part of the PDP context / EPS bearer
activation for signalling. -/
@[req "REQ-23228-E.1.1.0-001"]
def discoveryAllowed (attached signallingBearer : Bool) : Bool := attached && signallingBearer

/-- The UE asks for the P-CSCF address when activating the PDP context or at EPS attach / PDN
connectivity, and the GGSN or P-GW returns it, transparently through SGSN/S-GW or MME. -/
structure PcscfExchange where
  requested : Bool
  addresses : List String
  deriving DecidableEq, Repr

@[req "REQ-23228-E.1.1.0-002" "REQ-23228-E.1.1.0-003" "REQ-23228-E.1.1.0-005"
  "REQ-23228-E.1.1.0-006"]
def gatewayAccept (configured : List String) (x : PcscfExchange) : PcscfExchange :=
  if x.requested then { x with addresses := configured } else x

@[req "REQ-23228-E.1.1.0-004" "REQ-23228-E.1.1.0-007"]
def throughIntermediate (x : PcscfExchange) : PcscfExchange := x

theorem transparent_exchange (c : List String) (x : PcscfExchange) (h : x.requested = true) :
    (throughIntermediate (gatewayAccept c (throughIntermediate x))).addresses = c := by
  simp [throughIntermediate, gatewayAccept, h]

/-- That procedure is the one for UEs without DHCP, and may serve DHCP capable ones; once it has
a P-CSCF address the UE may talk to the IM CN subsystem. -/
@[req "REQ-23228-E.1.1.1-001" "REQ-23228-E.1.1.1-002" "REQ-23228-E.1.1.1-003"
  "REQ-23228-E.1.1.1-004"]
def usesPsDiscovery (supportsDhcp prefersPs : Bool) : Bool := !supportsDhcp || prefersPs

theorem no_dhcp_uses_ps (p : Bool) : usesPsDiscovery false p = true := rfl

/-- A data centric UE in CE mode B rejects invitations to voice and video and may deregister from
them; with suitable radio conditions (normal coverage or CE mode A) it may register again. -/
inductive Coverage where
  | normal | ceModeA | ceModeB
  deriving DecidableEq, Repr

@[req "REQ-23228-E.1.2-001" "REQ-23228-E.1.2-002" "REQ-23228-E.1.2-003"
  "REQ-23228-5.2.1-023"]
def voiceVideoAllowed (dataCentric : Bool) (c : Coverage) : Bool :=
  !(dataCentric && c == .ceModeB)

theorem data_centric_ce_b_rejects : voiceVideoAllowed true .ceModeB = false := rfl

/-! ## E.2.1: the signalling bearer -/

/-- What a UE includes in a PDP context or EPS bearer request for IMS signalling. -/
structure BearerRequest where
  access : PsAccess
  imsSignallingFlag : Bool := false
  signallingIndication : Bool := false
  signallingQci : Bool := false
  dedicated : Bool := false
  deriving DecidableEq, Repr

/-- The UE can establish a dedicated bearer for IMS signalling or use a general purpose one (in
E-UTRAN, default or dedicated). -/
@[req "REQ-23228-E.2.1.0-001" "REQ-23228-E.2.1.0-002"]
def bearerOptions : PsAccess → List Bool
  | .geranUtran => [true, false]
  | .eutran => [true, false]

theorem both_bearers_possible (a : PsAccess) : bearerOptions a = [true, false] := by
  cases a <;> rfl

/-- Prioritised radio handling is requested with the Signalling Indication (GERAN/UTRAN) or with
the signalling QCI (E-UTRAN). -/
@[req "REQ-23228-E.2.1.1-001" "REQ-23228-E.2.1.1-002"]
def requestsPriority (r : BearerRequest) : Bool :=
  match r.access with
  | .geranUtran => r.signallingIndication
  | .eutran => r.signallingQci

/-- A dedicated bearer follows the rules of clause 4.2.6; a network initiated one may carry a set
of uplink filters, and the gateway may add the IM CN subsystem signalling flag. -/
structure NetworkBearer where
  dedicated : Bool
  ulFilters : List String := []
  signallingFlag : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-23228-E.2.1.2-001" "REQ-23228-E.2.1.2-002" "REQ-23228-E.2.1.2-003"]
def networkAllows (b : NetworkBearer) (p : SignallingPeer) (candidates : List String) : Bool :=
  if b.dedicated then bearerAllows true candidates (.dedicated false) p else true

theorem dedicated_network_bearer_restricted (f : List String) :
    networkAllows { dedicated := true, ulFilters := f } .other [] = false := rfl

/-- The request options: both flag and indication, or a general purpose context with negotiated
QoS. -/
@[req "REQ-23228-E.2.1.3-001" "REQ-23228-E.2.1.3-002" "REQ-23228-E.2.1.3-024"
  "REQ-23228-E.2.1.3-026"]
def ueRequestOptions (a : PsAccess) : List BearerRequest :=
  [{ access := a, imsSignallingFlag := true, signallingIndication := a == .geranUtran,
     signallingQci := a == .eutran, dedicated := true },
   { access := a, signallingIndication := a == .geranUtran, signallingQci := a == .eutran }]

theorem first_option_conveys_intent (a : PsAccess) :
    ∃ r ∈ ueRequestOptions a, r.imsSignallingFlag = true :=
  ⟨_, List.mem_cons_self, rfl⟩

/-- Both together indicate the use for application level signalling after negotiation, with
prioritised handling and the restrictions of the dedicated bearer; the flag also says restricted
handling. -/
@[req "REQ-23228-E.2.1.3-003" "REQ-23228-E.2.1.3-005" "REQ-23228-E.2.1.3-025"]
def handlingOf (r : BearerRequest) (negotiated : Bool) : Bool × Bool :=
  (negotiated && requestsPriority r, negotiated && r.imsSignallingFlag)

/-- The UE can include the flag when activating or modifying, and set the Signalling Indication in
activation and secondary activation. -/
@[req "REQ-23228-E.2.1.3-006" "REQ-23228-E.2.1.3-007" "REQ-23228-E.2.1.3-012"]
def buildRequest (access : PsAccess) (flag priority : Bool) : BearerRequest :=
  { access, imsSignallingFlag := flag, signallingIndication := priority && access == .geranUtran,
    signallingQci := priority && access == .eutran }

theorem flag_carried (a : PsAccess) (p : Bool) : (buildRequest a true p).imsSignallingFlag = true :=
  rfl

/-- The flag and the indication or QCI are independent; operator policy may still require the
flag before allowing the indication or QCI, and allow only some combinations. -/
@[req "REQ-23228-E.2.1.3-004" "REQ-23228-E.2.1.3-014" "REQ-23228-E.2.1.3-015"]
def policyAccepts (flagRequired : Bool) (r : BearerRequest) : Bool :=
  !(flagRequired && requestsPriority r && !r.imsSignallingFlag)

theorem flagless_priority_refused (a : PsAccess) :
    policyAccepts true (buildRequest a false true) = false := by
  cases a <;> rfl

theorem independent_without_policy (r : BearerRequest) : policyAccepts false r = true := rfl

/-- A general purpose request with the indication is accepted or downgraded by QoS negotiation in
GPRS; EPS has no negotiation, the request is accepted or rejected. -/
inductive BearerOutcome where
  | accepted | downgraded | rejected
  deriving DecidableEq, Repr

@[req "REQ-23228-E.2.1.3-008" "REQ-23228-E.2.1.3-011"]
def bearerOutcome (a : PsAccess) (operatorAllows : Bool) : BearerOutcome :=
  match a, operatorAllows with
  | _, true => .accepted
  | .geranUtran, false => .downgraded
  | .eutran, false => .rejected

theorem eps_never_downgrades (b : Bool) : bearerOutcome .eutran b ≠ .downgraded := by
  cases b <;> decide

/-- A general purpose context cannot become a dedicated one or vice versa, for PDP contexts and
EPS bearers. -/
@[req "REQ-23228-E.2.1.3-009" "REQ-23228-E.2.1.3-013"]
def modifyBearer (old new : NetworkBearer) : NetworkBearer :=
  if old.dedicated == new.dedicated then new else old

theorem kind_is_immutable (o n : NetworkBearer) : (modifyBearer o n).dedicated = o.dedicated := by
  unfold modifyBearer
  split
  · rename_i h
    exact (beq_iff_eq.1 h).symm
  · rfl

/-- The network may set up the signalling bearer at attach or PDN connectivity, with the
signalling QCI and packet filters. -/
@[req "REQ-23228-E.2.1.3-010"]
def bearerAtAttach (filters : List String) : NetworkBearer :=
  { dedicated := true, ulFilters := filters, signallingFlag := true }

/-- The procedure that re-establishes a deleted signalling bearer: a secondary PDP context when
other IMS contexts exist; in EPS the UE Requested Bearer Resource Modification or the dedicated
bearer activation. -/
@[req "REQ-23228-E.2.1.3-016" "REQ-23228-E.2.1.3-017" "REQ-23228-E.2.1.3-018"
  "REQ-23228-E.2.1.3-019"]
def reestablish (a : PsAccess) (byUe otherImsBearers : Bool) : String :=
  match a, byUe with
  | .geranUtran, true =>
    if otherImsBearers then "Secondary PDP Context Activation" else "PDP Context Activation"
  | .geranUtran, false => "Network Requested Secondary PDP Context Activation"
  | .eutran, true => "UE Requested Bearer Resource Modification"
  | .eutran, false => "Dedicated bearer activation"

theorem secondary_when_others_active :
    reestablish .geranUtran true true = "Secondary PDP Context Activation" := rfl

/-- If signalling to the UE cannot be restored, sessions are released through the P-CSCF, which
rejects new ones until the registration expires or a new Register shows the bearer is back
(as in clause 5.10.3.0). -/
@[req "REQ-23228-E.2.1.3-020" "REQ-23228-E.2.1.3-021" "REQ-23228-E.2.1.3-022"
  "REQ-23228-E.2.1.3-023"]
def epsLossHandling (r : Reachability) (e : PcscfEvent) : Reachability × Bool :=
  let r' := onPcscfEvent r e
  (r', rejectsIncoming r')

theorem loss_rejects_until_register (r : Reachability) (h : r.registrationExpired = false) :
    (epsLossHandling r .signallingLost).2 = true ∧
    (epsLossHandling (epsLossHandling r .signallingLost).1 .registerReceived).2 = false := by
  simp [epsLossHandling, onPcscfEvent, rejectsIncoming, h]

/-! ## E.2.2 and E.2.3: QoS and policy control -/

/-- QoS signalling and allocation follow the general requirements of clause 4.2.5, with two
levels, the GPRS/EPS bearer service and the IP bearer service, each with its own mechanisms. -/
inductive QosLevel where
  | bearerService | ipBearerService
  deriving DecidableEq, Repr

@[req "REQ-23228-E.2.2.0-001" "REQ-23228-E.2.2.0-002" "REQ-23228-E.2.2.0-003"]
def qosLevels : List QosLevel := [.bearerService, .ipBearerService]

theorem two_levels : qosLevels.length = 2 := rfl

/-- UMTS mechanisms (RAB negotiation, PDP contexts) act at UMTS level, RSVP only at the IP level,
and the GGSN translation function coordinates the two. -/
@[req "REQ-23228-E.2.2.0-004" "REQ-23228-E.2.2.0-005" "REQ-23228-E.2.2.0-006"]
def mechanismsFor : QosLevel → List String
  | .bearerService => ["RAB QoS negotiation", "PDP Context set-up"]
  | .ipBearerService => ["RSVP"]

theorem rsvp_only_at_ip_level (l : QosLevel) (h : "RSVP" ∈ mechanismsFor l) :
    l = .ipBearerService := by
  cases l
  · simp [mechanismsFor] at h
  · rfl

/-- One allocation at the UMTS bearer service level serves several IP bearer sessions. -/
@[req "REQ-23228-E.2.2.0-007"]
def sharedAllocation (bearer : Nat) (sessions : List Nat) : Bool := decide (sessions.sum ≤ bearer)

/-- A user has GPRS/EPS with or without policy and charging control; the gateway decides the need
from provisioning or the APN. -/
@[req "REQ-23228-E.2.3.0-001" "REQ-23228-E.2.3.0-002"]
def needsPcc (provisioned : List String) (apn : String) : Bool := provisioned.contains apn

/-- Reservation is started by the UE or the IP-CAN by the bearer control mode, possibly
independently from the IP QoS request; the UE signals it with PDP context activation or bearer
resource modification, and RSVP may be used at the IP level. -/
@[req "REQ-23228-E.2.3.1-001" "REQ-23228-E.2.3.1-002" "REQ-23228-E.2.3.1-003"
  "REQ-23228-E.2.3.1-004"]
def psReservation (mode : BearerMode) (access : PsAccess) : String × String :=
  (releaser mode, match access with
    | .geranUtran => "PDP Context activation"
    | .eutran => "UE Requested Bearer Resource Modification")

/-! ## E.2.4: loss of coverage -/

/-- On notification that signalling to the UE is impossible the P-CSCF ends every session with it,
resources are released by the UE or the IP-CAN by bearer mode, and the last steps may run in
parallel. -/
@[req "REQ-23228-E.2.4.1-001" "REQ-23228-E.2.4.1-002" "REQ-23228-E.2.4.1-003"]
def coverageLost (mode : BearerMode) (ongoing : List Nat) : List Nat × String × Ordering :=
  (pcscfRelease false true ongoing, releaser mode, { parallel := [(11, 12), (11, 13)] })

theorem coverage_loss_releases_all (m : BearerMode) (l : List Nat) : (coverageLost m l).1 = l :=
  lost_signalling_releases_all false l

/-! ## E.3: identities from the USIM -/

/-- The identities derived from the USIM IMSI. -/
structure UsimIdentities where
  privateId : PrivateId
  temporaryId : PublicId
  deriving DecidableEq, Repr

/-- The Private User Identity and a Temporary Public User Identity come from the IMSI, which also
serves pre-Rel-5 UICCs. -/
@[req "REQ-23228-E.3.1-001" "REQ-23228-E.3.1-002" "REQ-23228-E.3.1-007"]
def fromUsim (imsi mnc mcc : String) : UsimIdentities :=
  let p := privateIdFromImsi imsi mnc mcc
  { privateId := p, temporaryId := { scheme := .sip, value := p.nai } }

theorem usim_identity_from_imsi (i n c : String) : (fromUsim i n c).privateId.user = i := rfl

/-- The temporary identity is only for registration procedures; never shown to the user or used
publicly, and visible only to CSCF and HSS. Implicitly registered identities handle sessions. -/
@[req "REQ-23228-E.3.1-003" "REQ-23228-E.3.1-004" "REQ-23228-E.3.1-006"
  "REQ-23228-E.3.1-005"]
def temporaryUsable (use : String) : Bool :=
  ["initial registration", "re-registration", "de-registration", "CSCF", "HSS"].contains use

theorem temporary_not_displayed : temporaryUsable "display" = false := by decide

theorem temporary_not_for_sessions : temporaryUsable "session" = false := by decide

/-! ## E.5 to E.10 -/

/-- The user may be connected to a home or a visited GGSN/P-GW, by configuration. -/
@[req "REQ-23228-E.5-001"]
def gatewayNetwork (localBreakout : Bool) (home visited : String) : String :=
  if localBreakout then visited else home

/-- There should be no NAT, or one hidden from the UE, between the gateway and the P-CSCF: same
private network, or global addresses. -/
@[req "REQ-23228-E.6-001"]
def natFreeBetween (samePrivateNetwork globalAddresses natTransparent : Bool) : Bool :=
  samePrivateNetwork || globalAddresses || natTransparent

/-- Location from the access network: needed for regulation (retention, interception, SMS over
IP) and added value services; its retriever can pass it on, network provided information is
distinct from the UE's and does not disturb it, and granularity may change at boundaries. -/
structure LocationInfo where
  networkProvided : Option String := none
  ueProvided : Option String := none
  timeZone : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-23228-E.7-001" "REQ-23228-E.7-002" "REQ-23228-E.7-003"
  "REQ-23228-E.7-004"]
def addNetworkLocation (info : LocationInfo) (location : String) : LocationInfo :=
  { info with networkProvided := some location }

theorem ue_location_untouched (i : LocationInfo) (l : String) :
    (addNetworkLocation i l).ueProvided = i.ueProvided := rfl

theorem network_location_distinct (i : LocationInfo) (l : String) :
    (addNetworkLocation i l).networkProvided = some l := rfl

/-- At a trust boundary the granularity may change. -/
@[req "REQ-23228-E.7-005" "REQ-23228-E.7-006"]
def atBoundary (coarsen : String → String) (trusted : Bool) (info : LocationInfo) : LocationInfo :=
  if trusted then info else { info with networkProvided := info.networkProvided.map coarsen }

/-- A geographical identifier is geospatial, civic or operator specific; a network may map an
(E)CGI to it at the P-CSCF or an AS, inserting it for downstream routing. -/
inductive GeographicalId where
  | geodetic (lat lon : Int) | civic (code : String) | operatorSpecific (value : String)
  deriving DecidableEq, Repr

@[req "REQ-23228-E.8-001" "REQ-23228-E.8-002" "REQ-23228-E.8-003"]
def toGeographicalId (table : List (String × GeographicalId)) (operatorPolicy : Bool)
    (ecgi : String) : Option GeographicalId :=
  if operatorPolicy then table.lookup ecgi else none

theorem no_identifier_without_policy (t : List (String × GeographicalId)) (c : String) :
    toGeographicalId t false c = none := rfl

/-- With P-CSCF and P-GW in one PLMN, the P-CSCF identifies conversational voice for terminating
signalling and marks its packets with a DSCP; all P-CSCFs of the PLMN use the same policy. -/
@[req "REQ-23228-E.9-001" "REQ-23228-E.9-002"]
def pagingMark (samePlmn : Bool) (service : String) (dscp : Nat) : Option Nat :=
  if samePlmn && service == "conversational voice" then some dscp else none

@[req "REQ-23228-E.9-003"]
def homogeneous (configs : List Nat) : Bool :=
  configs.all fun a => configs.all fun b => a == b

theorem homogeneous_same_dscp (c : List Nat) (h : homogeneous c = true) (a b : Nat) (ha : a ∈ c)
    (hb : b ∈ c) : a = b := by
  have h1 := List.all_eq_true.1 h a ha
  simpa using List.all_eq_true.1 h1 b hb

/-- A UE with RAN assisted codec adaptation follows TS 26.114. -/
@[req "REQ-23228-E.10-001"]
def ranAssistedAdaptation (multimediaTelephony supported : Bool) : Bool :=
  multimediaTelephony && supported

end FiveGLean.TS23228
