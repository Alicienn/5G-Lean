/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29272.Profile
import FiveGLean.TS29272.Protocol

/-!
# TS 29.272 clause 5.2.1: Update Location and Cancel Location in the HSS

The HSS keeps one record per IMSI. `updateLocation` is the processing of an Update Location
Request: it either refuses with a result code and leaves the record unchanged, or registers the
new serving node and returns the Cancel Location Requests to send and the data of the answer.
-/

namespace FiveGLean.TS29272

open FiveGLean.Spec

/-- The reference point of a request. -/
inductive Interface where | s6a | s6d
  deriving DecidableEq, Repr

/-- Cancellation-Type values (clause 7.3.24). -/
inductive CancellationType where
  | mmeUpdate | sgsnUpdate | subscriptionWithdrawal | updateProcedureIwf | initialAttach
  | disasterConditionTerminated
  deriving DecidableEq, Repr

/-- Value on the wire. -/
def CancellationType.value : CancellationType → Nat
  | .mmeUpdate => 0 | .sgsnUpdate => 1 | .subscriptionWithdrawal => 2 | .updateProcedureIwf => 3
  | .initialAttach => 4 | .disasterConditionTerminated => 5

/-- Error-Diagnostic values (clause 7.3.128). -/
inductive ErrorDiagnostic where
  | gprsDataSubscribed | noGprsDataSubscribed | odbAllApn | odbHplmnApn | odbVplmnApn
  deriving DecidableEq, Repr

/-- Value on the wire. -/
def ErrorDiagnostic.value : ErrorDiagnostic → Nat
  | .gprsDataSubscribed => 0 | .noGprsDataSubscribed => 1 | .odbAllApn => 2 | .odbHplmnApn => 3
  | .odbVplmnApn => 4

/-- The diagnostic of "unknown EPS subscription": whether GPRS data are subscribed, that is
whether the Network Access Mode allows more than circuit service. -/
@[req "REQ-29272-7.3.128-001" "REQ-29272-7.3.128-002"]
def epsDiagnostic (gprsSubscribed : Bool) : ErrorDiagnostic :=
  if gprsSubscribed then .gprsDataSubscribed else .noGprsDataSubscribed

/-- The diagnostic of "roaming not allowed" for a given ODB category. -/
@[req "REQ-29272-7.3.128-003" "REQ-29272-7.3.128-004" "REQ-29272-7.3.128-005"]
def odbDiagnostic : OdbBit → Option ErrorDiagnostic
  | .allPacketServices => some .odbAllApn
  | .roamerHplmnAp => some .odbHplmnApn
  | .roamerVplmnAp => some .odbVplmnApn
  | _ => none

/-- The record of one subscriber in the HSS. -/
structure HssRecord where
  /-- Any EPS, GPRS or CS subscription. -/
  anySubscription : Bool := true
  apnProfile : Option ApnProfile := none
  gprsData : Option (List PdpContext) := none
  mmeIdentity : Option String := none
  sgsnIdentity : Option String := none
  sgsnAddressAndNumber : Option String := none
  purgedMme : Bool := false
  purgedSgsn : Bool := false
  lastMmeLocation : Option String := none
  lastSgsnLocation : Option String := none
  /-- RAT types for which access is restricted. -/
  forbiddenRats : List String := []
  /-- Core Network Restrictions forbid access to EPC. -/
  epcRestricted : Bool := false
  /-- Operator determined barring of roaming itself. -/
  roamingBarred : Bool := false
  /-- ODB categories of the subscriber that the HSS only enforces through a node supporting
  them: a node without the feature is refused roaming. -/
  odbCategories : List OdbBit := []
  camelSgsnData : Bool := false
  urrpMme : Bool := false
  urrpSgsn : Bool := false
  terminalInfo : Option String := none
  /-- `none`: the HSS has no knowledge of the UE SRVCC capability. -/
  srvccCapability : Option Bool := none
  /-- Dynamic PDN GW data by APN. -/
  dynamicPgw : List (String × String) := []
  sgsnAreaRestricted : Bool := false
  gprsIndicatorStored : Bool := false
  nodeTypeCombined : Bool := false
  sgsnCamelSupported : Bool := true
  deriving Repr

/-- An Update Location Request. -/
structure Ulr where
  interface : Interface
  originHost : String
  ratType : String
  flags : Nat := 0
  /-- The node advertises the "Non-IP PDN Type APNs" feature. -/
  supportsNonIp : Bool := true
  camelCapable : Bool := false
  activeApns : Option (List (String × String)) := none
  terminalInfo : Option String := none
  srvccCapability : Option Bool := none
  sgsnNumber : Option String := none
  /-- The node's ODB categories that it supports. -/
  supportedOdb : List OdbBit := []
  deriving Repr

/-- The ULR flag `f` of a request. -/
def Ulr.flag (u : Ulr) (f : UlrFlag) : Bool := ulrFlagSet u.flags f

/-- The outcome of an Update Location Request. -/
structure UlrOutcome where
  result : ResultCode
  diagnostic : Option ErrorDiagnostic := none
  /-- Cancel Location Requests to send: destination node and cancellation type. -/
  cancels : List (String × CancellationType) := []
  record : HssRecord
  deriving Repr

/-- The APN profile holds only Non-IP APNs. -/
def onlyNonIp (p : ApnProfile) : Bool := p.apns.all (·.category == .nonIp)

/-- "Unknown EPS subscription": on S6a no APN configuration, or only Non-IP ones for an MME
without that feature; on S6d neither an APN profile nor GPRS data. -/
@[req "REQ-29272-5.2.1.1.3-003" "REQ-29272-5.2.1.1.3-004" "REQ-29272-5.2.1.1.3-005"]
def unknownEps (r : HssRecord) (u : Ulr) : Bool :=
  match u.interface with
  | .s6a => match r.apnProfile with
    | none => true
    | some p => !u.supportsNonIp && onlyNonIp p
  | .s6d => r.apnProfile.isNone && r.gprsData.isNone

/-- The result of the checks, in the order of the specification; `none` means accepted. -/
@[req "REQ-29272-5.2.1.1.3-001" "REQ-29272-5.2.1.1.3-002" "REQ-29272-5.2.1.1.3-006"
  "REQ-29272-5.2.1.1.3-007"]
def ulrCheck (r : HssRecord) (u : Ulr) : Option (ResultCode × Option ErrorDiagnostic) :=
  if !r.anySubscription then some (.userUnknown, none)
  else if unknownEps r u then some (.unknownEpsSubscription, some (epsDiagnostic r.gprsData.isSome))
  else if u.ratType ∈ r.forbiddenRats then some (.ratNotAllowed, none)
  else if r.epcRestricted then some (.unknownEpsSubscription, none)
  else if r.roamingBarred then some (.roamingNotAllowed, none)
  else match r.odbCategories.find? (· ∉ u.supportedOdb) with
    -- The diagnostic only reports a category the node does not support; never barring of
    -- roaming itself.
    | some o => some (.roamingNotAllowed, odbDiagnostic o)
    | none =>
      if u.interface == .s6d && u.camelCapable && r.sgsnCamelSupported && r.camelSgsnData then
        some (.camelSubscriptionPresent, none)
      else none

/-- Cancel Location Requests after an accepted S6a update: to the previous MME with
MME_UPDATE_PROCEDURE; to the SGSN with SGSN_UPDATE_PROCEDURE for single registration, else with
INITIAL_ATTACH_PROCEDURE on an initial attach. -/
@[req "REQ-29272-5.2.1.1.3-016" "REQ-29272-5.2.1.1.3-018" "REQ-29272-5.2.1.1.3-019"]
def cancelsS6a (r : HssRecord) (u : Ulr) : List (String × CancellationType) :=
  (match r.mmeIdentity with
    | some m => if m == u.originHost then [] else [(m, .mmeUpdate)]
    | none => []) ++
  (match r.sgsnIdentity with
    | some s =>
      if u.flag .singleRegistration then [(s, .sgsnUpdate)]
      else if u.flag .initialAttach then [(s, .initialAttach)]
      else []
    | none => [])

/-- Cancel Location Requests after an accepted S6d update: to the previous SGSN with
SGSN_UPDATE_PROCEDURE, and to the MME with INITIAL_ATTACH_PROCEDURE on an initial attach. -/
@[req "REQ-29272-5.2.1.1.3-020" "REQ-29272-5.2.1.1.3-022"]
def cancelsS6d (r : HssRecord) (u : Ulr) : List (String × CancellationType) :=
  (match r.sgsnIdentity with
    | some s => if s == u.originHost then [] else [(s, .sgsnUpdate)]
    | none => []) ++
  (match r.mmeIdentity with
    | some m => if u.flag .initialAttach then [(m, .initialAttach)] else []
    | none => [])

/-- A 15th digit of the IMEI may be discarded. -/
@[req "REQ-29272-5.2.1.1.3-023"]
def storedImei (imei : String) : String := (imei.take 14).toString

/-- Record updates common to both interfaces: new terminal information and SRVCC capability
(forgotten when absent), URRP cleared by the node that registers, dynamic PDN GW data replaced
by the list of active APNs. -/
@[req "REQ-29272-5.2.1.1.3-035" "REQ-29272-5.2.1.1.3-036" "REQ-29272-5.2.1.1.3-025"
  "REQ-29272-5.2.1.1.3-033"]
def recordAfterCommon (r : HssRecord) (u : Ulr) : HssRecord :=
  { r with
    terminalInfo := (u.terminalInfo.map storedImei).or r.terminalInfo
    srvccCapability := u.srvccCapability
    dynamicPgw := u.activeApns.getD r.dynamicPgw
    gprsIndicatorStored := u.flag .gprsSubscriptionDataIndicator
    nodeTypeCombined := u.flag .nodeType }

/-- Registration of the MME: stored identity, purge flag and last location reset, URRP-MME
cleared, and on single registration the SGSN identity and number deleted. -/
@[req "REQ-29272-5.2.1.1.3-017" "REQ-29272-5.2.1.1.3-028" "REQ-29272-7.3.7-003"
  "REQ-29272-7.3.7-011"]
def recordAfterS6a (r : HssRecord) (u : Ulr) : HssRecord :=
  { recordAfterCommon r u with
    mmeIdentity := some u.originHost
    purgedMme := false
    lastMmeLocation := none
    urrpMme := false
    sgsnIdentity := if u.flag .singleRegistration then none else r.sgsnIdentity
    sgsnAddressAndNumber :=
      if u.flag .singleRegistration then none else r.sgsnAddressAndNumber }

/-- Registration of the SGSN, symmetrically. -/
@[req "REQ-29272-5.2.1.1.3-021" "REQ-29272-5.2.1.1.3-029"]
def recordAfterS6d (r : HssRecord) (u : Ulr) : HssRecord :=
  { recordAfterCommon r u with
    sgsnIdentity := some u.originHost
    purgedSgsn := false
    lastSgsnLocation := none
    urrpSgsn := false
    sgsnAddressAndNumber := u.sgsnNumber.or r.sgsnAddressAndNumber }

/-- The processing of an Update Location Request. -/
def updateLocation (r : HssRecord) (u : Ulr) : UlrOutcome :=
  match ulrCheck r u with
  | some (c, d) => { result := c, diagnostic := d, record := r }
  | none =>
    match u.interface with
    | .s6a => { result := .success, cancels := cancelsS6a r u, record := recordAfterS6a r u }
    | .s6d => { result := .success, cancels := cancelsS6d r u, record := recordAfterS6d r u }

/-- A rejected request changes nothing and cancels nobody. -/
theorem updateLocation_reject (r : HssRecord) (u : Ulr)
    (h : (updateLocation r u).result ≠ .success) :
    (updateLocation r u).record = r ∧ (updateLocation r u).cancels = [] := by
  unfold updateLocation at *
  split at h
  · simp
  · split at h <;> simp at h

/-- A refusal is never "success". -/
theorem ulrCheck_ne_success (r : HssRecord) (u : Ulr) (c : ResultCode) (d : Option ErrorDiagnostic)
    (h : ulrCheck r u = some (c, d)) : c ≠ .success := by
  intro e; subst e
  unfold ulrCheck at h
  repeat' split at h
  all_goals simp at h

/-- Success is exactly the absence of a refusal. -/
theorem updateLocation_success_iff (r : HssRecord) (u : Ulr) :
    (updateLocation r u).result = .success ↔ ulrCheck r u = none := by
  unfold updateLocation
  split
  · rename_i c d hc
    simp [hc, ulrCheck_ne_success r u c d hc]
  · rename_i h
    split <;> simp [h]

/-- An accepted update has a subscription, an allowed RAT, EPC access and no roaming bar. -/
theorem ulrCheck_none (r : HssRecord) (u : Ulr) (h : ulrCheck r u = none) :
    r.anySubscription = true ∧ unknownEps r u = false ∧ u.ratType ∉ r.forbiddenRats ∧
      r.epcRestricted = false ∧ r.roamingBarred = false ∧
      ∀ o ∈ r.odbCategories, o ∈ u.supportedOdb := by
  unfold ulrCheck at h
  repeat' split at h
  all_goals simp_all

/-- After an accepted S6a update the HSS holds exactly the new MME, and the previous one, when
different, is told to cancel. -/
theorem updateLocation_s6a_registers (r : HssRecord) (u : Ulr) (hi : u.interface = .s6a)
    (h : (updateLocation r u).result = .success) :
    (updateLocation r u).record.mmeIdentity = some u.originHost ∧
      ∀ m, r.mmeIdentity = some m → m ≠ u.originHost →
        (m, CancellationType.mmeUpdate) ∈ (updateLocation r u).cancels := by
  have hc := (updateLocation_success_iff r u).mp h
  refine ⟨?_, ?_⟩
  · simp [updateLocation, hc, hi, recordAfterS6a]
  · intro m hm hne
    simp [updateLocation, hc, hi, cancelsS6a, hm, hne]

/-- A combined MME/SGSN whose HSS keeps both numbers apart never cancels itself on S6a. -/
theorem cancelsS6a_no_self_mme (r : HssRecord) (u : Ulr) :
    (u.originHost, CancellationType.mmeUpdate) ∉ cancelsS6a r u := by
  unfold cancelsS6a
  rw [List.mem_append]
  rintro (h | h)
  · split at h
    · split at h
      · simp at h
      · rename_i hne
        simp only [List.mem_singleton, Prod.mk.injEq, and_true] at h
        exact hne (by simp [h])
    · simp at h
  · repeat' split at h
    all_goals simp at h

/-! ## Contents of the answer -/

/-- When the answer may omit the subscription data: the node asked to skip it and nothing
changed since its last successful update. -/
@[req "REQ-29272-7.3.7-005" "REQ-29272-7.3.7-006" "REQ-29272-5.2.1.1.3-030"]
def ulaCarriesData (u : Ulr) (changedSinceLastUpdate : Bool) : Bool :=
  !u.flag .skipSubscriberData || changedSinceLastUpdate

theorem changed_data_always_sent (u : Ulr) : ulaCarriesData u true = true := by
  simp [ulaCarriesData]

/-- Result-Code is DIAMETER_SUCCESS and the ULA carries the Subscription-Data exactly when it is
not skipped; the Separation Indication is set on success. -/
@[req "REQ-29272-5.2.1.1.3-056" "REQ-29272-5.2.1.1.1-038" "REQ-29272-5.2.1.1.1-039"
  "REQ-29272-5.2.1.1.1-040"]
def ulaContents (c : ResultCode) (u : Ulr) (changed : Bool) : Bool × Bool :=
  (c == .success && ulaCarriesData u changed, c == .success)

/-- GPRS data go in the ULA only when the node asked for them, or on S6d when the subscriber has
no APN configuration profile (or the data come from a pre Rel-8 HSS through an IWF). -/
@[req "REQ-29272-5.2.1.1.3-033" "REQ-29272-7.3.7-007" "REQ-29272-7.3.7-008"]
def ulaIncludesGprs (r : HssRecord) (u : Ulr) (fromPreRel8 : Bool) : Bool :=
  r.gprsData.isSome && (u.flag .gprsSubscriptionDataIndicator || fromPreRel8 ||
    (u.interface == .s6d && r.apnProfile.isNone))

/-- On S6a, without the indication and without a pre Rel-8 source, no GPRS data. -/
theorem no_gprs_for_mme (r : HssRecord) (u : Ulr) (hi : u.interface = .s6a)
    (hf : u.flag .gprsSubscriptionDataIndicator = false) :
    ulaIncludesGprs r u false = false := by
  simp [ulaIncludesGprs, hi, hf]

/-- The indication is remembered for the later subscriber data updates. -/
@[req "REQ-29272-5.2.1.1.3-034"]
def gprsIndicatorKept (r : HssRecord) (u : Ulr) : Bool := (recordAfterCommon r u).gprsIndicatorStored

/-- The HSS may remember the node type for the later updates. -/
@[req "REQ-29272-5.2.1.1.3-048" "REQ-29272-5.2.1.1.3-024"]
def nodeTypeKept (r : HssRecord) (u : Ulr) : Bool := (recordAfterCommon r u).nodeTypeCombined

/-- MSISDN and A-MSISDN: with the feature both are sent; without it, one of them as MSISDN,
chosen by operator policy. -/
@[req "REQ-29272-5.2.1.1.3-037" "REQ-29272-5.2.1.1.3-038"]
def msisdnAvps (supportsAdditional preferAdditional : Bool) (msisdn : String)
    (additional : Option String) : String × Option String :=
  if supportsAdditional then (msisdn, additional)
  else (if preferAdditional then additional.getD msisdn else msisdn, none)

theorem msisdn_without_feature (p : Bool) (m : String) (a : Option String) :
    (msisdnAvps false p m a).2 = none := rfl

/-- LCS, teleservice and barring data follow the features the node indicated. -/
@[req "REQ-29272-5.2.1.1.3-039"]
def ulaServiceData (supported : List String) (available : List (String × String)) :
    List (String × String) := available.filter (·.1 ∈ supported)

/-- The CSG data of the registered PLMN, or of every equivalent PLMN listed, each tagged with
its Visited-PLMN-Id (optional when no list was given). -/
@[req "REQ-29272-5.2.1.1.3-026" "REQ-29272-5.2.1.1.3-027"]
def ulaCsg (registered : String) (equivalent : List String) (all : List CsgSubscription) :
    List CsgSubscription :=
  if equivalent.isEmpty then all.filter (·.visitedPlmn.all (· == registered))
  else all.filter (fun c => c.visitedPlmn.any (· ∈ equivalent))

/-- Context identifier and specific APN names of the wild card authorisations are placed inside
the APN context of the wild card APN, which tells the MME not to cache them. -/
@[req "REQ-29272-5.2.1.1.3-054" "REQ-29272-5.2.1.1.3-055" "REQ-29272-5.2.2.1.3-027"]
def attachSpecificApns (p : ApnProfile) (dynamic : List (String × String)) : ApnProfile :=
  { p with apns := p.apns.map fun a =>
      if a.serviceSelection == wildcardApn then
        { a with specificApnInfo :=
          dynamic.filter fun d => p.apns.all (·.serviceSelection != d.1) }
      else a }

theorem attachSpecificApns_contexts (p : ApnProfile) (d : List (String × String)) :
    (attachSpecificApns p d).apns.map (·.contextId) = p.apns.map (·.contextId) := by
  simp only [attachSpecificApns, List.map_map]
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply]
  split <;> rfl

/-- Items sent only when the user has them and the node or the visited PLMN allows them:
vSRVCC, ProSe, V2X and Aerial UE information. -/
@[req "REQ-29272-5.2.1.1.3-058" "REQ-29272-5.2.1.1.3-059" "REQ-29272-5.2.1.1.3-065"
  "REQ-29272-5.2.1.1.3-068"]
def sendIfSubscribed (subscribed allowed : Bool) : Bool := subscribed && allowed

/-- The PDN GW for emergency calls received over SWx is passed to the MME in Emergency-Info. -/
@[req "REQ-29272-5.2.1.1.3-064" "REQ-29272-5.2.2.1.3-039"]
def emergencyInfo (pgwFromSwx : Option String) : Option String := pgwFromSwx

/-- External identifiers: a default one, plus the specific one of a monitoring event when it
differs; sent with the feature only. -/
@[req "REQ-29272-5.2.1.1.3-066" "REQ-29272-5.2.1.1.3-067" "REQ-29272-7.3.2-004"
  "REQ-29272-5.2.2.1.3-041"]
def externalIdentifiers (feature : Bool) (default_ : String) (specific : Option String) :
    Option String × Option String :=
  if feature then
    (some default_, specific.filter (· != default_))
  else (none, none)

theorem external_needs_feature (d : String) (s : Option String) :
    externalIdentifiers false d s = (none, none) := rfl

/-- Adjacent access restrictions for a list of adjacent PLMNs, never for the serving PLMN. -/
@[req "REQ-29272-5.2.1.1.3-061" "REQ-29272-5.2.1.1.3-062"]
def adjacentRestrictions (serving : String) (adjacent : List String)
    (restriction : String → Option Nat) : List (String × Nat) :=
  (adjacent.filter (· != serving)).filterMap fun p => (restriction p).map (p, ·)

theorem adjacent_excludes_serving (s : String) (l : List String) (f : String → Option Nat) :
    ∀ x ∈ adjacentRestrictions s l f, x.1 ≠ s := by
  intro x hx
  simp only [adjacentRestrictions, List.mem_filterMap, List.mem_filter, Option.map_eq_some_iff] at hx
  obtain ⟨p, ⟨_, hp⟩, n, _, rfl⟩ := hx
  simpa using hp

/-- A monitoring service is triggered only if the node supports it. -/
@[req "REQ-29272-5.2.1.1.3-063" "REQ-29272-5.2.2.1.3-038"]
def triggeredServices (requested supported : List Nat) : List Nat :=
  requested.filter (· ∈ supported)

theorem triggered_supported (r s : List Nat) : ∀ x ∈ triggeredServices r s, x ∈ s := by
  simp [triggeredServices, List.mem_filter]

/-- The SGs MME identity is stored for VLR restoration when the HSS supports it, and the
homogeneous IMS voice indication may be kept to skip T-ADS retrieval. -/
@[req "REQ-29272-5.2.1.1.3-057" "REQ-29272-5.2.1.1.3-060"]
def storedSgsIdentity (hssSupports : Bool) (identity : Option String) : Option String :=
  if hssSupports then identity else none

/-- With MPS for Messaging enabled, an MPS subscription and local policy, the ULR from S6a is
handled with priority, with MPS-Priority and DRMP in the answer. -/
@[req "REQ-29272-5.2.1.1.3-069" "REQ-29272-5.2.2.1.3-045"]
def mpsPriority (i : Interface) (messagingEnabled subscribed policy : Bool) : Bool :=
  i == .s6a && messagingEnabled && subscribed && policy

/-- Store and Forward satellite operation allowed: the flag is set in Subscription-Data-Flags. -/
@[req "REQ-29272-5.2.1.1.3-070"]
def storeForwardFlags (allowed : Bool) (flags : Nat) : Nat :=
  if allowed then flags ||| bitValue SubDataFlag.storeForwardAllowed.bit else flags

theorem storeForwardFlags_set (f : Nat) :
    (storeForwardFlags true f).testBit SubDataFlag.storeForwardAllowed.bit = true := by
  have h : Nat.testBit 64 6 = true := by decide
  simp [storeForwardFlags, bitValue, SubDataFlag.bit, h]

/-- With the disaster roaming indication the HSS may allow the service and send the data. -/
@[req "REQ-29272-5.2.1.1.3-071"]
def disasterRoamingAllowed (u : Ulr) (localPolicy : Bool) : Bool :=
  u.flag .disasterRoaming && localPolicy

/-! ## SMS registration -/

/-- The HSS registers the MME for SMS when it supports the feature, the node does and asked for
it (MME number, SMS-Register-Request or the SMS only flag), and SMS can be provided. -/
@[req "REQ-29272-5.2.1.1.3-040" "REQ-29272-5.2.1.1.3-041"]
def mmeSmsRegistered (hssSupports nodeSupports asked smsProvidable : Bool) : Bool :=
  hssSupports && nodeSupports && asked && smsProvidable

/-- After registration the HSS downloads the SMS related data of the supported features. -/
@[req "REQ-29272-5.2.1.1.3-042"]
def smsDownload (registered : Bool) (supported : List String) : List String :=
  if registered then
    ["SMS teleservice", "MSISDN", "ODB", "barring services for SMS"].filter (· ∈ supported)
  else []

/-- An unreachable user with free memory (MNRF/MNRG set, MCEF clear) causes an alert of the
SMS-IWMSC. -/
@[req "REQ-29272-5.2.1.1.3-043" "REQ-29272-5.2.1.1.3-047"]
def alertServiceCentre (notReachableFlag memoryFullFlag : Bool) : Bool :=
  notReachableFlag && !memoryFullFlag

/-- "SMS in SGSN" needs HSS and SGSN support, a request or "SMS only" from the UE, and PS
subscriber data allowing SMS. -/
@[req "REQ-29272-5.2.1.1.3-044" "REQ-29272-5.2.1.1.3-045"]
def smsInSgsnAccepted (hss sgsn requested psAllowsSms : Bool) : Bool :=
  hss && sgsn && requested && psAllowsSms

/-- The HSS remembers that the SGSN supports the Gdd interface. -/
@[req "REQ-29272-5.2.1.1.3-046"]
def storesGdd (hss sgsn : Bool) : Bool := hss && sgsn

/-- URRP parameters set in the HSS are cleared by the registration of the matching node, and the
service related entities are told. -/
@[req "REQ-29272-5.2.1.1.3-028" "REQ-29272-5.2.1.1.3-029"]
def reachabilityToNotify (r : HssRecord) (u : Ulr) : Bool :=
  match u.interface with | .s6a => r.urrpMme | .s6d => r.urrpSgsn

/-- The CAMEL subscription check happens on S6d only. -/
@[req "REQ-29272-5.2.1.1.3-014" "REQ-29272-5.2.1.1.3-015"]
def camelError (r : HssRecord) (u : Ulr) : Bool :=
  u.interface == .s6d && u.camelCapable && r.sgsnCamelSupported && r.camelSgsnData

/-- RAT type not allowed, EPC access restricted and roaming barred are refused with their
codes. -/
@[req "REQ-29272-5.2.1.1.3-008" "REQ-29272-5.2.1.1.3-009" "REQ-29272-5.2.1.1.3-010"]
theorem ulrCheck_rat (r : HssRecord) (u : Ulr) (h1 : r.anySubscription = true)
    (h2 : unknownEps r u = false) (h3 : u.ratType ∈ r.forbiddenRats) :
    ulrCheck r u = some (.ratNotAllowed, none) := by
  simp [ulrCheck, h1, h2, h3]

/-- Barring of roaming gives DIAMETER_ERROR_ROAMING_NOT_ALLOWED without Error-Diagnostic. -/
@[req "REQ-29272-5.2.1.1.3-011" "REQ-29272-5.2.1.1.3-013"]
theorem ulrCheck_barred (r : HssRecord) (u : Ulr) (h1 : r.anySubscription = true)
    (h2 : unknownEps r u = false) (h3 : u.ratType ∉ r.forbiddenRats) (h4 : r.epcRestricted = false)
    (h5 : r.roamingBarred = true) : ulrCheck r u = some (.roamingNotAllowed, none) := by
  simp [ulrCheck, h1, h2, h3, h4, h5]

/-- A node lacking an ODB category of the subscriber is refused, and the diagnostic names a
category it does not support. -/
@[req "REQ-29272-5.2.1.1.3-012"]
theorem ulrCheck_unsupportedOdb (r : HssRecord) (u : Ulr) (o : OdbBit)
    (h1 : r.anySubscription = true) (h2 : unknownEps r u = false) (h3 : u.ratType ∉ r.forbiddenRats)
    (h4 : r.epcRestricted = false) (h5 : r.roamingBarred = false) (h6 : o ∈ r.odbCategories)
    (h7 : o ∉ u.supportedOdb) :
    ∃ c ∈ r.odbCategories, c ∉ u.supportedOdb ∧
      ulrCheck r u = some (.roamingNotAllowed, odbDiagnostic c) := by
  cases hf : r.odbCategories.find? (· ∉ u.supportedOdb) with
  | none => exact absurd (List.find?_eq_none.mp hf o h6) (by simp [h7])
  | some c =>
    refine ⟨c, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, ?_⟩
    simp only [ulrCheck, h1, h2, h3, h4, h5, hf]
    simp

end FiveGLean.TS29272
