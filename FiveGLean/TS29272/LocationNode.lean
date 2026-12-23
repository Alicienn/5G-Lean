/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29272.LocationHss

/-!
# TS 29.272 clause 5.2.1.1: the Update Location procedure in the MME and SGSN

What the node puts in the request (table 5.2.1.1.1/1 and clause 5.2.1.1.2), and how it applies
the subscription data of the answer: replacement, permissions of local breakout and of local
IP access, restrictions.
-/

namespace FiveGLean.TS29272

open FiveGLean.Spec

/-! ## The procedure -/

/-- The situations in which the node invokes Update Location. -/
inductive UlrTrigger where
  | initialAttach | interNodeUpdate | radioContactAfterReset | smsRequest
  deriving DecidableEq, Repr

/-- The procedure updates the serving node identity in the HSS and may fetch the subscription
data; it is used between MME or SGSN and HSS. -/
@[req "REQ-29272-5.2.1.1.1-001" "REQ-29272-5.2.1.1.1-002" "REQ-29272-5.2.1.1.1-003"
  "REQ-29272-5.2.1.1.1-004"]
def ulrPurposes (nodeGetsData : Bool) : List String :=
  "tell the HSS the serving node" :: (if nodeGetsData then ["update the subscription data"] else [])

/-- The MME and SGSN use it at attach, at inter node update and after an HSS reset; the MME also
to request SMS data and register for SMS, the SGSN to register for SMS. -/
@[req "REQ-29272-5.2.1.1.2-001" "REQ-29272-5.2.1.1.2-002" "REQ-29272-5.2.1.1.2-003"
  "REQ-29272-5.2.1.1.2-004"]
def ulrUsedFor : NodeKind → UlrTrigger → Bool
  | _, .initialAttach | _, .interNodeUpdate | _, .radioContactAfterReset => true
  | _, .smsRequest => true

/-- It also carries other data about the user, such as Terminal Information and SRVCC
capability. -/
@[req "REQ-29272-5.2.1.1.1-005"]
def otherUserData : List String := ["Terminal-Information", "UE-SRVCC-Capability"]

/-- No Update Location for an unauthenticated UE receiving emergency services. -/
@[req "REQ-29272-5.2.1.1.2-006"]
def mayInvokeUlr (emergencyUnauthenticated : Bool) : Bool := !emergencyUnauthenticated

/-- A combined node with different identities for its parts does not send a second ULR when the
first ULA had no "Separation Indication". -/
@[req "REQ-29272-5.2.1.1.2-005"]
def maySendSecondUlr (differentIdentities firstUlaHadSeparation : Bool) : Bool :=
  !(differentIdentities && !firstUlaHadSeparation)

/-! ## The request -/

/-- What the sending node knows when it builds a ULR. -/
structure NodeContext where
  kind : NodeKind
  interface : Interface
  interNodeFromGnGpSgsn : Bool := false
  initialAttach : Bool := false
  previousIdenticalUpdateData : Bool := false
  intraPlmnMmeHandover : Bool := false
  interPlmnMmeHandover : Bool := false
  smsOnlyIndicatedByUe : Bool := false
  disasterRoaming : Bool := false
  psLcsUnsupportedByUe : Bool := false
  deriving Repr

/-- The flags the node sets in ULR-Flags: single registration after an inter node update from a
Gn/Gp SGSN, initial attach, "Skip Subscriber Data" only when the data are already available, the
handover flags (optional, omitted here unless asked), SMS only and disaster roaming. -/
@[req "REQ-29272-5.2.1.1.2-007" "REQ-29272-5.2.1.1.2-008" "REQ-29272-5.2.1.1.2-012"
  "REQ-29272-5.2.1.1.2-013"]
def ulrFlagsOf (c : NodeContext) : List UlrFlag :=
  (if c.interNodeFromGnGpSgsn && c.kind != .sgsn then [.singleRegistration] else []) ++
  (if c.initialAttach then [.initialAttach] else []) ++
  (if c.kind == .combined && c.previousIdenticalUpdateData then [.skipSubscriberData] else []) ++
  (if c.intraPlmnMmeHandover then [.intraPlmnHandover] else []) ++
  (if c.interPlmnMmeHandover then [.interPlmnHandover] else []) ++
  (if c.interface == .s6a then [.s6aIndicator] else []) ++
  (if c.kind == .combined then [.nodeType] else []) ++
  (if c.smsOnlyIndicatedByUe then [.smsOnly] else []) ++
  (if c.disasterRoaming then [.disasterRoaming] else []) ++
  (if c.psLcsUnsupportedByUe then [.psLcsNotSupported] else [])

/-- A node that is not combined and has no identical previous update never asks to skip the
data. -/
theorem skip_only_combined (c : NodeContext) (h : UlrFlag.skipSubscriberData ∈ ulrFlagsOf c) :
    c.kind = .combined ∧ c.previousIdenticalUpdateData = true := by
  simp only [ulrFlagsOf, List.mem_append] at h
  cases c with
  | mk k i a b p d e f g l =>
    cases k <;> cases a <;> cases b <;> cases p <;> cases d <;> cases e <;> cases f <;>
      cases g <;> cases l <;> cases i <;> simp_all

/-- The single registration flag is for the MME; an SGSN never sets it. -/
@[req "REQ-29272-7.3.7-004" "REQ-29272-7.3.7-009" "REQ-29272-7.3.7-015"]
def ulrFlagAllowed (n : NodeKind) : UlrFlag → Bool
  | .singleRegistration => n != .sgsn
  | .gprsSubscriptionDataIndicator => n != .mme
  | .dualRegistration5G => n != .sgsn
  | _ => true

/-- The intra and inter PLMN handover indications may be set on a tracking area update after an
MME or AMF to MME handover. -/
@[req "REQ-29272-5.2.1.1.2-009" "REQ-29272-5.2.1.1.2-010"]
def handoverFlag (interPlmn : Bool) : UlrFlag :=
  if interPlmn then .interPlmnHandover else .intraPlmnHandover

/-- The PS-LCS flag is set from the UE capability, and by the SGSN also from the access
technology it supports. -/
@[req "REQ-29272-7.3.7-012" "REQ-29272-7.3.7-013"]
def psLcsNotSupported (ueSupports accessSupports : Bool) (n : NodeKind) : Bool :=
  !ueSupports || (n == .sgsn && !accessSupports)

/-- With the dual registration 5G bit the HSS+UDM does not send a deregistration
notification to the AMF; without it, it does. -/
@[req "REQ-29272-7.3.7-014"]
def udmNotifiesAmf (dualRegistration5G : Bool) : Bool := !dualRegistration5G

/-- The Node-Type-Indicator cleared means a single node; the HSS may then skip SGSN only feature
checks on S6a, and SMS data for an MME not asking to be registered for SMS. -/
@[req "REQ-29272-7.3.7-010"]
def hssMaySkipSmsData (u : Ulr) (asksSms : Bool) : Bool :=
  !u.flag .nodeType && u.flag .s6aIndicator && !asksSms

/-- The UE "SMS only" indication is passed with the SMS-Only-Indication flag. -/
@[req "REQ-29272-5.2.1.1.2-071"]
def smsOnlyFlag (ueSaidSmsOnly : Bool) : Option UlrFlag :=
  if ueSaidSmsOnly then some .smsOnly else none

/-- Attaching for disaster roaming: the flag is set in the ULR. -/
@[req "REQ-29272-5.2.1.1.2-095"]
theorem disaster_flag (c : NodeContext) (h : c.disasterRoaming = true) :
    UlrFlag.disasterRoaming ∈ ulrFlagsOf c := by simp [ulrFlagsOf, h]

/-- The initial attach flag is set on initial attach. -/
theorem initialAttach_flag (c : NodeContext) (h : c.initialAttach = true) :
    UlrFlag.initialAttach ∈ ulrFlagsOf c := by simp [ulrFlagsOf, h]

/-- The single registration flag is set for an inter node update from a Gn/Gp SGSN, never by an
SGSN. -/
theorem singleRegistration_flag (c : NodeContext) (h : c.interNodeFromGnGpSgsn = true)
    (hk : c.kind ≠ .sgsn) : UlrFlag.singleRegistration ∈ ulrFlagsOf c := by
  have : (c.kind != .sgsn) = true := by simpa using hk
  simp [ulrFlagsOf, h, this]

/-! ### Presence of the information elements (table 5.2.1.1.1/1) -/

/-- IMSI in User-Name (TS 23.003 2.2), supported features when the node has any, and Terminal
Information with only IMEI and Software-Version. -/
@[req "REQ-29272-5.2.1.1.1-006" "REQ-29272-5.2.1.1.1-007" "REQ-29272-5.2.1.1.1-008"
  "REQ-29272-5.2.1.1.1-009"]
def ulrTerminalInfoAvps (imei : String) (svn : Option String) : List (String × String) :=
  ("IMEI", imei) :: (svn.map fun v => ("Software-Version", v)).toList

theorem terminalInfo_only_two (imei : String) (svn : Option String) :
    ∀ x ∈ ulrTerminalInfoAvps imei svn, x.1 = "IMEI" ∨ x.1 = "Software-Version" := by
  intro x hx
  cases svn <;> simp [ulrTerminalInfoAvps] at hx <;> rcases hx with rfl | rfl <;> simp

/-- Visited-PLMN-Id holds MCC and MNC and may drive roaming based features; the equivalent PLMN
list asks for the CSG data of those PLMNs. -/
@[req "REQ-29272-5.2.1.1.1-010" "REQ-29272-5.2.1.1.1-011" "REQ-29272-5.2.1.1.1-012"
  "REQ-29272-5.2.1.1.2-017"]
def ulrPlmns (visited : String) (equivalentWanted : List String) : String × List String :=
  (visited, equivalentWanted)

/-- SGSN-Number: on S6d when the SGSN does LCS over MAP, SMS or Gs; on S6a optionally for a
combined node. -/
@[req "REQ-29272-5.2.1.1.1-013" "REQ-29272-5.2.1.1.1-014"]
def sgsnNumberPresent (i : Interface) (combined lcsOrSmsOrGs : Bool) : Option Bool :=
  match i with
  | .s6d => some lcsOrSmsOrGs
  | .s6a => if combined then none else some false

/-- GMLC-Address carries the V-GMLC address when available. -/
@[req "REQ-29272-5.2.1.1.1-015" "REQ-29272-7.3.109-001"]
def gmlcAddress (vGmlc : Option String) : Option String := vGmlc

/-- Active-APN: for explicitly subscribed APNs Context-Identifier and PDN GW identity, for
the wild card APN also the specific APN name; present to restore data after a reset. -/
@[req "REQ-29272-5.2.1.1.1-016" "REQ-29272-5.2.1.1.1-017" "REQ-29272-5.2.1.1.1-018"
  "REQ-29272-5.2.1.1.2-016"]
def activeApnEntry (explicit : Bool) (contextId : Nat) (apn pgw : String) : List String :=
  if explicit then [toString contextId, pgw] else [toString contextId, apn, pgw]

/-- UE SRVCC capability: present when the node supports SRVCC and knows it. -/
@[req "REQ-29272-5.2.1.1.1-019" "REQ-29272-5.2.5.1.1-031"]
def srvccElement (nodeSupports : Bool) (capability : Option Bool) : Option Bool :=
  if nodeSupports then capability else none

/-- The SMS related elements: MME number for SMS when the MME wants to provide SMS in MME,
SMS-Register-Request when it asks to be registered, or for an SGSN with "SMS in SGSN". -/
@[req "REQ-29272-5.2.1.1.1-020" "REQ-29272-5.2.1.1.1-021" "REQ-29272-5.2.1.1.1-022"
  "REQ-29272-5.2.1.1.1-023"]
def smsElements (supportsAndWants requestsRegistration : Bool) (number : String) :
    Option String × Option Bool :=
  (if supportsAndWants then some number else none,
   if requestsRegistration then some true else none)

/-- Leaving SMS-Register-Request out keeps a registration. -/
theorem absent_request_keeps (w : Bool) (n : String) : (smsElements w false n).2 = none := rfl

/-- SGs-MME-Identity: present when supported and different from the S6a identity;
Coupled-Node-Diameter-ID may be present for a combined node. -/
@[req "REQ-29272-5.2.1.1.1-024" "REQ-29272-5.2.1.1.1-025" "REQ-29272-7.3.175-001"]
def sgsMmeIdentity (supported : Bool) (sgs s6a : String) : Option String :=
  if supported && sgs != s6a then some sgs else none

/-- Adjacent-PLMNs lists likely handover targets; Supported-Services the monitoring
services. -/
@[req "REQ-29272-5.2.1.1.1-026" "REQ-29272-5.2.1.1.1-030" "REQ-29272-5.2.1.1.1-031"
  "REQ-29272-5.2.1.1.2-083"]
def adjacentAndServices (adjacent : List String) (monitoring : Bool) :
    List String × Option String :=
  (adjacent, if monitoring then some "Supported-Monitoring-Events" else none)

/-- Satellite store and forward: the SF timestamp (UTC) when the on board MME received the NAS
request; SF-Provisional-Indication only with it. -/
@[req "REQ-29272-5.2.1.1.1-027" "REQ-29272-5.2.1.1.1-028" "REQ-29272-5.2.1.1.1-029"
  "REQ-29272-5.2.1.1.2-092"]
def satelliteElements (inSfMode : Bool) (timestamp : Option Nat) (provisional : Bool) :
    Option Nat × Bool :=
  let ts := if inSfMode then timestamp else none
  (ts, ts.isSome && provisional)

theorem provisional_needs_timestamp (m : Bool) (t : Option Nat) (p : Bool)
    (h : (satelliteElements m t p).2 = true) : (satelliteElements m t p).1.isSome := by
  simp only [satelliteElements, Bool.and_eq_true] at h
  exact h.1

/-- The MME may mark a satellite Update Location as provisional. -/
@[req "REQ-29272-5.2.1.1.2-093"]
def satelliteProvisionalAllowed : Bool := true

/-- A standalone MME asks for no SGSN feature, no GPRS data, and without "SMS in MME" no SMS
related item. -/
@[req "REQ-29272-5.2.1.1.2-018" "REQ-29272-5.2.1.1.2-019"]
def standaloneMmeFeatures (smsInMme : Bool) (features : List String) : List String :=
  features.filter fun f => !(f ∈ ["SGSN CAMEL Capability", "GPRS-Subscription-Data-Indicator"])
    && (smsInMme || !(f ∈ ["SMS in MME", "MME Number for MT SMS", "SMS only"]))

theorem standaloneMme_no_sms (l : List String) : "SMS in MME" ∉ standaloneMmeFeatures false l := by
  simp [standaloneMmeFeatures, List.mem_filter]

/-- An SGSN receiving the CAMEL error falls back to the MAP update location over Gr. -/
@[req "REQ-29272-5.2.1.1.2-020"]
def fallbackToGr (result : ResultCode) : Bool := result == .camelSubscriptionPresent

/-- A combined node that advertised the capability must accept one IDR or DSR for both
parts. -/
@[req "REQ-29272-5.2.1.1.2-014"]
def combinedCapabilityAdvertised (sgsnNumberInUlr coupledIdInUlr sameDiameterIdentity : Bool) :
    Bool := sgsnNumberInUlr || coupledIdInUlr || sameDiameterIdentity

/-- The IMS voice homogeneity indication is included when the node knows it. -/
@[req "REQ-29272-5.2.1.1.2-015"]
def homogeneityElement (allSupported noneSupported : Bool) : Option Bool :=
  if allSupported then some true else if noneSupported then some false else none

/-- The Coupled-Node-Diameter-ID names the other part's Diameter identity. -/
@[req "REQ-29272-5.2.1.1.2-065" "REQ-29272-5.2.1.1.2-066" "REQ-29272-5.2.1.1.2-067"]
def coupledNodeId (combined : Bool) (i : Interface) (mmeId sgsnId : String) : Option String :=
  if !combined then none
  else match i with | .s6a => some sgsnId | .s6d => some mmeId

/-- SMS in SGSN: the SGSN sets the feature and includes SMS-Register-Request; with the Gdd
interface it also sets "Gdd-in-SGSN". -/
@[req "REQ-29272-5.2.1.1.2-069" "REQ-29272-5.2.1.1.2-070"]
def sgsnSmsFeatures (smsInSgsn gdd : Bool) : List String :=
  (if smsInSgsn then ["SMS in SGSN"] else []) ++ (if gdd then ["Gdd-in-SGSN"] else [])

/-! ## Handling the answer -/

/-- What the MME or SGSN keeps about a user. -/
structure NodeStore where
  subscription : Option SubscriptionData := none
  hssIdentity : Option String := none
  resetIds : List String := []
  restoreNeeded : Bool := false
  deriving Repr

/-- The received subscription replaces the stored one: everything not received is deleted. A
success also stores the HSS identity (Origin-Host) and replaces the Reset-IDs. -/
@[req "REQ-29272-5.2.1.1.2-027" "REQ-29272-5.2.1.1.2-028" "REQ-29272-5.2.1.1.2-011"]
def applyUla (s : NodeStore) (result : ResultCode) (originHost : String)
    (data : Option SubscriptionData) (resetIds : List String) : NodeStore :=
  if result == .success then
    { subscription := data.or s.subscription
      hssIdentity := some originHost
      resetIds := if resetIds.isEmpty then s.resetIds else resetIds
      restoreNeeded := false }
  else s

/-- A standalone or combined node replaces all of the EPS or GPRS data it receives: optional data
not received are deleted. -/
@[req "REQ-29272-5.2.1.1.2-021" "REQ-29272-5.2.1.1.2-022" "REQ-29272-5.2.1.1.2-023"
  "REQ-29272-5.2.1.1.2-024"]
def replaceData {α : Type} (stored received : Option α) : Option α := received.or stored

theorem replaceData_received {α : Type} (s : Option α) (r : α) :
    replaceData s (some r) = some r := rfl

/-- The GPRS data of a combined node likewise, and the PDP contexts and APN configurations of an
answer replace all stored ones. -/
@[req "REQ-29272-5.2.1.1.2-025" "REQ-29272-5.2.1.1.2-026" "REQ-29272-5.2.1.1.2-031"
  "REQ-29272-5.2.1.1.2-032"]
def replaceAll {α : Type} (stored : List α) (received : Option (List α)) : List α :=
  received.getD stored

theorem replaceAll_some {α : Type} (s r : List α) : replaceAll s (some r) = r := rfl

/-- A rejected update changes nothing. -/
theorem applyUla_failure (s : NodeStore) (r : ResultCode) (o d ids) (h : r ≠ .success) :
    applyUla s r o d ids = s := by
  have h' : (r == ResultCode.success) = false := by simpa using h
  simp [applyUla, h']

/-- The additional MSISDN is the C-MSISDN when the node supports the feature. -/
@[req "REQ-29272-5.2.1.1.2-029"]
def cMsisdn (supports : Bool) (msisdn additional : Option String) : Option String :=
  if supports then additional.or msisdn else msisdn

/-- Emergency services proceed even when Update Location fails. -/
@[req "REQ-29272-5.2.1.1.2-030"]
def proceedAfterFailure (supportsEmergencyLimited emergencyUser : Bool) : Bool :=
  supportsEmergencyLimited && emergencyUser

/-- PGW selection is local when the APN has neither MIP6-Agent-Info nor allocation type and the
node holds no PGW data. -/
@[req "REQ-29272-5.2.1.1.2-033" "REQ-29272-5.2.2.1.2-011"]
def localPgwSelection (a : ApnConfig) (knowsPgw : Bool) : Bool :=
  a.mip6.isNone && a.allocation.isNone && !knowsPgw

/-- When the node holds PGW data for an APN that the answer does not describe, and non-3GPP
handover is allowed and supported, a Notify restores it in the HSS (after a reset). -/
@[req "REQ-29272-5.2.1.1.2-035"]
def notifyToRestorePgw (a : ApnConfig) (knowsPgw handoverForbidden wlanHoSupported tauOrRau : Bool) :
    Bool := tauOrRau && a.mip6.isNone && a.allocation.isNone && knowsPgw && !handoverForbidden &&
  wlanHoSupported

/-- The PGW PLMN identity is taken from the MIP-Home-Agent-Host of an FQDN MIP6-Agent-Info. -/
@[req "REQ-29272-5.2.1.1.2-034"]
def pgwHost (m : Mip6AgentInfo) : Option String := m.fqdn

/-- Without a MIP6-Agent-Info the served party address is not present. -/
theorem mip6_from_valid (a : ApnConfig) (h : a.valid = true) (hh : a.allocation.isSome) :
    a.mip6.isSome := by
  simp only [ApnConfig.valid, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h2 | h2
  · simp [Option.isNone_iff_eq_none] at h2; simp [h2] at hh
  · exact h2

/-! ### Breakout and local IP access permissions -/

/-- Where the UE is and what the node would select. -/
structure Breakout where
  roaming : Bool
  vplmnAddressAllowed : Bool
  selectsGatewayInVplmn : Bool
  deriving DecidableEq, Repr

/-- SIPTO (above RAN, or at the local network with a local gateway): not roaming, the permission
decides when present and the node may allow otherwise; roaming, only an explicit permission with
VPLMN dynamic address allowed and a gateway in the visited PLMN. `none` means "may". -/
@[req "REQ-29272-5.2.1.1.2-037" "REQ-29272-5.2.1.1.2-038" "REQ-29272-5.2.1.1.2-039"
  "REQ-29272-5.2.1.1.2-040"]
def siptoAllowed (b : Breakout) (permission : Option SiptoPermission) : Option Bool :=
  if !b.roaming then permission.map SiptoPermission.permits
  else match permission with
    | none => some false
    | some p => some (p.permits && b.vplmnAddressAllowed && b.selectsGatewayInVplmn)

/-- The same rule applies to SIPTO at the local network. -/
@[req "REQ-29272-5.2.1.1.2-041" "REQ-29272-5.2.1.1.2-042" "REQ-29272-5.2.1.1.2-043"
  "REQ-29272-5.2.1.1.2-044"]
def siptoLocalAllowed (b : Breakout) (permission : Option SiptoPermission) : Option Bool :=
  siptoAllowed b permission

theorem sipto_roaming_needs_permission (b : Breakout) (h : b.roaming = true) :
    siptoAllowed b none = some false := by simp [siptoAllowed, h]

theorem sipto_roaming_needs_vplmn (b : Breakout) (h : b.roaming = true)
    (p : Option SiptoPermission) (ha : siptoAllowed b p = some true) :
    b.vplmnAddressAllowed = true ∧ b.selectsGatewayInVplmn = true := by
  cases p with
  | none => simp [siptoAllowed, h] at ha
  | some q => simp_all [siptoAllowed]

/-- The node may still allow SIPTO for an APN that carries no permission when not roaming. -/
theorem sipto_home_free (b : Breakout) (h : b.roaming = false) : siptoAllowed b none = none := by
  simp [siptoAllowed, h]

/-- LIPA for an APN: a roaming UE that the VPLMN may not serve with LIPA gets none, whatever the
APN says; without a LIPA permission LIPA is not allowed; "only" and "conditional" go through the
authorised CSGs, "prohibited" refuses. Home, the node may allow or prohibit: `none` when
absent. -/
@[req "REQ-29272-5.2.1.1.2-047" "REQ-29272-5.2.1.1.2-048" "REQ-29272-5.2.1.1.2-049"
  "REQ-29272-5.2.1.1.2-054"]
def lipaAllowed (roaming vplmnLipaAllowed : Bool) (permission : Option LipaPermission) : Bool :=
  if roaming && !vplmnLipaAllowed then false
  else match permission with
    | some .only | some .conditional => true
    | _ => false

/-- Whether an APN may also be used without LIPA: "only" forbids it. -/
@[req "REQ-29272-5.2.1.1.2-051" "REQ-29272-5.2.1.1.2-052" "REQ-29272-5.2.1.1.2-053"]
def nonLipaAllowed (permission : Option LipaPermission) : Bool := permission != some .only

theorem lipa_absent_refused (r v : Bool) : lipaAllowed r v none = false := by
  cases r <;> cases v <;> rfl

theorem lipa_prohibited_refused (r v : Bool) : lipaAllowed r v (some .prohibited) = false := by
  cases r <;> cases v <;> rfl

/-- VPLMN-Dynamic-Address-Allowed does not apply to a LIPA connection, and the CSG APN lists
are those of the authorised CSGs. -/
@[req "REQ-29272-5.2.1.1.2-050"]
def vplmnAddressConsidered (lipa : Bool) : Bool := !lipa

/-- Wild card APN permissions apply to every APN not explicitly subscribed. -/
@[req "REQ-29272-5.2.1.1.2-055" "REQ-29272-5.2.1.1.2-056" "REQ-29272-5.2.1.1.2-057"]
def permissionFor {α : Type} (p : ApnProfile) (apn : String) (of : ApnConfig → Option α) :
    Option α :=
  match p.apns.find? (·.serviceSelection == apn) with
  | some a => of a
  | none => (p.apns.find? (·.serviceSelection == wildcardApn)).bind of

theorem permissionFor_explicit {α : Type} (p : ApnProfile) (apn : String) (of : ApnConfig → Option α)
    (a : ApnConfig) (h : p.apns.find? (·.serviceSelection == apn) = some a) :
    permissionFor p apn of = of a := by simp [permissionFor, h]

/-- APN data authorised through the wild card do not outlive the UE session. -/
@[req "REQ-29272-5.2.1.1.2-058" "REQ-29272-5.2.1.1.3-054" "REQ-29272-5.2.1.1.3-055"]
def storedApnLifetime (viaWildcard : Bool) : String :=
  if viaWildcard then "until the UE disconnects" else "with the subscription"

/-! ### Other consequences of the subscription -/

/-- A relay node not subscribed as relay is rejected when it attaches as relay; a device
attaching as a UE goes on whatever the indicator says. -/
@[req "REQ-29272-5.2.1.1.2-059" "REQ-29272-5.2.1.1.2-060" "REQ-29272-7.3.147-001"]
def attachAllowed (attachesAsRelay subscriberIsRelay mmeSupportsRelay : Bool) : Bool :=
  !(mmeSupportsRelay && attachesAsRelay && !subscriberIsRelay)

theorem ue_attach_unaffected (r m : Bool) : attachAllowed false r m = true := by
  simp [attachAllowed]

/-- Trace data start a Trace Session. -/
@[req "REQ-29272-5.2.1.1.2-061" "REQ-29272-5.2.2.1.2-043"]
def traceStarts (d : SubscriptionData) : Bool := d.traceData.isSome

/-- With Ext-PDP-Type the SGSN ignores PDP-Type. -/
@[req "REQ-29272-5.2.1.1.2-062" "REQ-29272-5.2.2.1.2-044"]
def effectivePdpType (pdpType : String) (ext : Option String) : String := ext.getD pdpType

/-- The subscribed periodic RAU/TAU timer: allocated at home, a hint when roaming. -/
@[req "REQ-29272-5.2.1.1.2-063" "REQ-29272-5.2.1.1.2-064"]
def periodicTimer (roaming : Bool) (subscribed local_ : Nat) : Nat :=
  if roaming then local_ else subscribed

/-- MPS priority: the CS bit for CS fallback, the EPS bit for EPS priority give the UE the high
RRC establishment priority. -/
@[req "REQ-29272-5.2.1.1.2-045" "REQ-29272-5.2.1.1.2-046"]
def highRrcPriority (mps : Nat) (csEmlppSubscribed epsSubscribed csFallback : Bool) : Bool :=
  (csFallback && mps.testBit MpsBit.cs.bit && csEmlppSubscribed) ||
    (mps.testBit MpsBit.eps.bit && epsSubscribed)

/-- The SMS data of the answer with "MME Registered for SMS" are stored and the MME counts
itself registered. -/
@[req "REQ-29272-5.2.1.1.2-068" "REQ-29272-5.2.1.1.2-072"]
def smsRegisteredFrom (ulaFlags : Nat) : Bool := ulaFlags.testBit UlaFlag.mmeRegisteredForSms.bit

/-- The restoration priority of an APN: subscribed at home; a roamer's value or a local default
otherwise. -/
@[req "REQ-29272-5.2.1.1.2-073" "REQ-29272-5.2.1.1.2-074" "REQ-29272-5.2.1.1.2-075"]
def restorationPriority (roaming agreed : Bool) (subscribed : Option Nat) (local_ : Nat) : Nat :=
  match subscribed with
  | some v => if !roaming || agreed then v else local_
  | none => local_

theorem restorationPriority_home (v d : Nat) (a : Bool) :
    restorationPriority false a (some v) d = v := rfl

/-- Offload to WLAN, extended buffering and preferred data mode follow subscription data and
local policy. -/
@[req "REQ-29272-5.2.1.1.2-076" "REQ-29272-5.2.1.1.2-077" "REQ-29272-5.2.1.1.2-078"
  "REQ-29272-5.2.1.1.2-085"]
def subscriptionPlusPolicy {α : Type} (subscribed : Option α) (policy : α) (combine : α → α → α) :
    α := match subscribed with
  | some s => combine s policy
  | none => policy

/-- Without the item the node decides from local policies only. -/
theorem subscriptionPlusPolicy_none {α : Type} (p : α) (f : α → α → α) :
    subscriptionPlusPolicy none p f = p := rfl

/-- The same combination for the WLAN offloadability of an APN and the downlink buffering packet
count received in an Insert Subscriber Data request. -/
@[req "REQ-29272-5.2.2.1.2-046" "REQ-29272-5.2.2.1.2-048" "REQ-29272-5.2.2.1.2-049"]
def onInsertedPreference {α : Type} (received : Option α) (localPolicy : α)
    (combine : α → α → α) : α := subscriptionPlusPolicy received localPolicy combine

/-- IMSI-Group identifiers received replace the stored ones. -/
@[req "REQ-29272-5.2.1.1.2-079" "REQ-29272-5.2.2.1.2-050"]
def replaceGroups (stored received : List (Nat × Nat)) : List (Nat × Nat) :=
  if received.isEmpty then stored else received

/-- Monitoring configurations in a ULA: start the new ones, stop and delete those no longer
listed; a Subscription-Data without any stops them all. -/
@[req "REQ-29272-5.2.1.1.2-080" "REQ-29272-5.2.1.1.2-082"]
def monitoringAfter (received : Option (List Nat)) (stored : List Nat) : List Nat :=
  match received with
  | none => stored
  | some r => r

theorem monitoring_cleared (s : List Nat) : monitoringAfter (some []) s = [] := rfl

/-- A configuration whose detection cannot start is not stored and is reported. -/
@[req "REQ-29272-5.2.1.1.2-081"]
def monitoringStart (canStart : Nat → Bool) (received : List Nat) : List Nat × List Nat :=
  (received.filter canStart, received.filter (!canStart ·))

theorem monitoringStart_partition (f : Nat → Bool) (l : List Nat) (x : Nat) (h : x ∈ l) :
    x ∈ (monitoringStart f l).1 ∨ x ∈ (monitoringStart f l).2 := by
  cases hx : f x <;> simp [monitoringStart, List.mem_filter, h, hx]

/-- With "PDN-Connection-Restricted" the MME also releases existing non-emergency PDN
connections. -/
@[req "REQ-29272-5.2.1.1.2-084" "REQ-29272-5.2.2.1.2-061"]
def releasedConnections (restricted support : Bool) (connections : List (String × Bool)) :
    List (String × Bool) :=
  if restricted && support then connections.filter (·.2) else connections

/-- The connections kept are emergency ones. -/
theorem releasedConnections_emergency (l : List (String × Bool)) :
    ∀ c ∈ releasedConnections true true l, c.2 = true := by
  intro c hc; simp [releasedConnections, List.mem_filter] at hc; exact hc.2

/-- Emergency-Info names the PGW for emergency PDN connections of non-roaming authenticated
UEs handing over, if the MME is set to use a dynamic PGW. -/
@[req "REQ-29272-5.2.1.1.2-086" "REQ-29272-5.2.2.1.2-064"]
def emergencyPgw (info : Option String) (roaming authenticated dynamicConfigured : Bool) :
    Option String := if !roaming && authenticated && dynamicConfigured then info else none

/-- V2X subscription and UE capability authorise PC5; the authorisation is stored with the
UE-PC5-AMBR and given to the eNodeB. -/
@[req "REQ-29272-5.2.1.1.2-087" "REQ-29272-5.2.1.1.2-088" "REQ-29272-5.2.2.1.2-065"
  "REQ-29272-5.2.2.1.2-066"]
def v2xAuthorized (permission : Option Nat) (ueCapable : Bool) : Bool :=
  (permission.map (· != 0)).getD false && ueCapable

/-- Without the "NR as Secondary RAT" bit from the HSS the node may restrict NR dual
connectivity by local policy. -/
@[req "REQ-29272-5.2.1.1.2-089" "REQ-29272-5.2.2.1.2-067"]
def nrSecondaryMayBeRestricted (hssSetsBit allOthersSupport localPolicy : Bool) : Bool :=
  !hssSetsBit && allOthersSupport && localPolicy

/-- "5GC not allowed" restricts mobility to 5GC. -/
@[req "REQ-29272-5.2.1.1.2-090" "REQ-29272-5.2.2.1.2-068"]
def mobilityTo5gc (restrictions : Option Nat) : Bool := (restrictions.map fiveGcAllowed).getD true

theorem mobility_default : mobilityTo5gc none = true := rfl

/-- The PLMN RAT restrictions may be passed to the UE for cell selection (TS 24.301). -/
@[req "REQ-29272-5.2.1.1.2-091" "REQ-29272-5.2.2.1.2-070"]
def ratRestrictionToUe (localPolicy : Bool) (usage : Option Nat) : Option Nat :=
  if localPolicy then usage else none

/-- In S&F mode, without the allowed flag the MME rejects the attach or tracking area
update. -/
@[req "REQ-29272-5.2.1.1.2-094"]
def satelliteAttachAccepted (sfMode : Bool) (flags : Nat) : Bool :=
  !sfMode || flags.testBit SubDataFlag.storeForwardAllowed.bit

/-- The flag the HSS sets when allowed is the one the MME requires. -/
theorem hss_allows_satellite (f : Nat) :
    satelliteAttachAccepted true (storeForwardFlags true f) = true := by
  simp [satelliteAttachAccepted, storeForwardFlags_set]

/-- The Context-Identifier sent over GTPv1 stays within 1 to 255. -/
theorem gtpv1_context_zero : gtpv1ContextValid 0 = false := rfl

/-- Only the data of the node type are sent: MME data not to a plain SGSN, SGSN data not to a
plain MME, unless the node is combined. -/
@[req "REQ-29272-5.2.1.1.1-004" "REQ-29272-5.2.2.1.1-002"]
def dataRelevant (receiver : NodeKind) (forMme forSgsn : Bool) : Bool :=
  match receiver with
  | .mme => forMme
  | .sgsn => forSgsn
  | .combined => forMme || forSgsn

end FiveGLean.TS29272
