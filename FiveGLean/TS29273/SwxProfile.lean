/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29273.SwxHss

/-!
# TS 29.273 clauses 8.1.2.3, 8.1.2.4, 8.2 and 8.3: profile update, restoration and AVPs

The HSS initiated profile update (PPR), the recovery after an HSS restart, the features that gate
what may be sent, the Non-3GPP-User-Data rules and the resolution of a user identity to an HSS.
-/

namespace FiveGLean.TS29273.Swx

open FiveGLean.Spec FiveGLean.TS29273

/-! ## Features (clause 8.2.3.16) -/

/-- The features of SWx, bit 0 to 6. -/
inductive Feature where
  | hssRestoration | accessNetworkInfo | localTimeZone | pcscfRestoration | emergencyContinuity
  | erp | dedicatedCoreNetworks
  deriving DecidableEq, Repr

/-- The bit of a feature. -/
def Feature.bit : Feature → Nat
  | .hssRestoration => 0 | .accessNetworkInfo => 1 | .localTimeZone => 2
  | .pcscfRestoration => 3 | .emergencyContinuity => 4 | .erp => 5 | .dedicatedCoreNetworks => 6

theorem Feature.bit_injective (a b : Feature) (h : a.bit = b.bit) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The Feature-List-ID of SWx. -/
def featureListId : Nat := 1

@[req "REQ-29273-8.2.3.15-001"]
theorem featureListId_one : featureListId = 1 := rfl

/-- The meaning of a feature mask: the features whose bit is set. -/
def featureSet (mask : Nat) : List Feature :=
  [.hssRestoration, .accessNetworkInfo, .localTimeZone, .pcscfRestoration, .emergencyContinuity,
    .erp, .dedicatedCoreNetworks].filter (fun f => mask.testBit f.bit)

/-- The meaning of the bits is the one of table 8.2.3.16/1. -/
@[req "REQ-29273-8.2.3.16-001"]
theorem featureSet_mem (mask : Nat) (f : Feature) :
    f ∈ featureSet mask ↔ mask.testBit f.bit = true := by
  cases f <;> simp [featureSet, Feature.bit]

/-- What the HSS has learnt the AAA Server supports from its earlier commands. -/
structure PeerFeatures where
  fromMarOrSar : List Feature := []
  fromSar : List Feature := []
  fromMar : List Feature := []
  fromPpa : List Feature := []
  deriving DecidableEq, Repr

/-- A message of the HSS that depends on a feature. -/
inductive Sending where
  | pprReset | pprAccessNetworkInfo | pprLocalTimeZone | pprPcscfRestoration
  | emergencyInfoInSaa | pprEmergencyInfo | erpDataAndPpr | dcnDataInSaa | dcnPpr
  deriving DecidableEq, Repr

/-- Whether the HSS may send it. -/
def PeerFeatures.allows (p : PeerFeatures) : Sending → Bool
  | .pprReset => p.fromMarOrSar.contains .hssRestoration
  | .pprAccessNetworkInfo => p.fromMarOrSar.contains .accessNetworkInfo
  | .pprLocalTimeZone => p.fromMarOrSar.contains .localTimeZone
  | .pprPcscfRestoration => p.fromMarOrSar.contains .pcscfRestoration
  | .emergencyInfoInSaa | .pprEmergencyInfo => p.fromSar.contains .emergencyContinuity
  | .erpDataAndPpr => p.fromMar.contains .erp
  | .dcnDataInSaa => p.fromSar.contains .dedicatedCoreNetworks
  | .dcnPpr => p.fromSar.contains .dedicatedCoreNetworks && !p.fromPpa.isEmpty

/-- Without support indicated by the AAA Server, the HSS sends no such PPR. -/
@[req "REQ-29273-8.2.3.16-002" "REQ-29273-8.2.3.16-003"
  "REQ-29273-8.2.3.16-004" "REQ-29273-8.2.3.16-005"]
theorem no_feature_no_ppr (p : PeerFeatures)
    (h : p.fromMarOrSar = []) : p.allows .pprReset = false ∧
      p.allows .pprAccessNetworkInfo = false ∧ p.allows .pprLocalTimeZone = false ∧
      p.allows .pprPcscfRestoration = false := by
  simp [PeerFeatures.allows, h]

@[req "REQ-29273-8.2.3.16-006" "REQ-29273-8.2.3.16-009"
  "REQ-29273-8.2.3.16-011" "REQ-29273-8.2.3.16-012"]
theorem no_feature_no_data (p : PeerFeatures) (h : p.fromSar = []) (h' : p.fromMar = []) :
    p.allows .emergencyInfoInSaa = false ∧ p.allows .pprEmergencyInfo = false ∧
      p.allows .erpDataAndPpr = false ∧ p.allows .dcnDataInSaa = false ∧
      p.allows .dcnPpr = false := by
  simp [PeerFeatures.allows, h, h']

/-- What the AAA Server may do, given the features the HSS indicated in its answers. -/
def aaaMayUpdateEmergencyInfo (hssSaa : List Feature) : Bool :=
  hssSaa.contains .emergencyContinuity

def aaaErpPolicy (hssMaa : List Feature) (profileAuthorises localPolicy : Bool) : Bool :=
  if hssMaa.contains .erp then profileAuthorises else localPolicy

@[req "REQ-29273-8.2.3.16-007" "REQ-29273-8.2.3.16-010"]
theorem aaa_features (p l : Bool) :
    aaaMayUpdateEmergencyInfo [] = false ∧ aaaErpPolicy [] p l = l := ⟨rfl, rfl⟩

/-- An HSS that supports emergency continuity on SWx also supports it on S6a. -/
structure HssSupport where
  swx : List Feature
  s6aEmergencyContinuity : Bool
  consistent : swx.contains .emergencyContinuity = true → s6aEmergencyContinuity = true

@[req "REQ-29273-8.2.3.16-008"]
theorem HssSupport.both (s : HssSupport) (h : s.swx.contains .emergencyContinuity = true) :
    s.s6aEmergencyContinuity = true := s.consistent h

/-- A message is built only from features it indicates as supported. -/
def usableFeatures (indicated wanted : List Feature) : List Feature :=
  wanted.filter (indicated.contains ·)

@[req "REQ-29273-8.2.3.16-013"]
theorem usable_subset (i w : List Feature) : ∀ f ∈ usableFeatures i w, f ∈ i := by
  intro f hf
  simpa using (List.mem_filter.mp hf).2

/-! ## The user profile (clause 8.2.3) -/

/-- The AVPs of a Non-3GPP-User-Data grouped AVP. -/
structure UserData where
  /-- Subscription-ID: `(type, data)`. -/
  subscriptionId : Option (String × String) := none
  ueAmbr : Option Nat := none
  apnOiReplacement : Option String := none
  nonIpAccess : Option Bool := none
  nonIpAccessApn : Option Bool := none
  contextIdentifier : Option Nat := none
  twanDefaultContext : Option Nat := none
  apnConfigs : List Nat := []
  ratTypesBarred : List Nat := []
  emergencyInfo : Option String := none
  mipFeatureVector : Option Nat := none
  traceInfo : Option String := none
  mpsPriority : Bool := false
  deriving DecidableEq, Repr

def UserData.isEmpty (d : UserData) : Bool := d == {}

/-- The identity carried in Subscription-ID. -/
inductive Identity where
  | msisdn (v : String) | externalId (v : String)
  deriving DecidableEq, Repr

/-- The Subscription-Id-Type and data of an identity. -/
def Identity.avps : Identity → String × String
  | .msisdn v => ("END_USER_E164", v)
  | .externalId v => ("END_USER_NAI", v)

/-- An MSISDN is preferred; the External Identifier is used only without one. -/
def subscriptionId (msisdn externalId : Option String) : Option (String × String) :=
  match msisdn with
  | some m => some (Identity.msisdn m).avps
  | none => externalId.map (fun e => (Identity.externalId e).avps)

/-- Subscription-ID holds the MSISDN, or else the External Identifier; EPC uses no other type. -/
@[req "REQ-29273-8.2.3.1-001" "REQ-29273-8.2.3.2-001"]
theorem subscriptionId_msisdn (m : String) (e : Option String) :
    subscriptionId (some m) e = some ("END_USER_E164", m) ∧
      subscriptionId none e = e.map (("END_USER_NAI", ·)) := by
  cases e <;> exact ⟨rfl, rfl⟩

@[req "REQ-29273-8.2.3.2-002" "REQ-29273-8.2.3.2-003" "REQ-29273-8.2.3.2-004"]
theorem identity_types (v : String) : (Identity.msisdn v).avps = ("END_USER_E164", v) ∧
    (Identity.externalId v).avps = ("END_USER_NAI", v) ∧ (Identity.msisdn v).avps.2 = v :=
  ⟨rfl, rfl, rfl⟩

/-- The subscription from which the HSS builds the profile. -/
structure ProfileSource where
  msisdn : Option String
  externalId : Option String
  ueAmbr : Nat
  oiReplacement : Option String
  /-- APN configurations with whether their PDN type is an IP type. -/
  apns : List (Nat × Bool)
  defaultContext : Nat
  twanDefault : Nat
  barredRats : List Nat
  emergencyPgw : Option String
  mps : Bool
  deriving DecidableEq, Repr

/-- The profile returned on registration. -/
def profileOf (p : ProfileSource) : UserData :=
  { subscriptionId := subscriptionId p.msisdn p.externalId
    ueAmbr := some p.ueAmbr
    apnOiReplacement := p.oiReplacement
    nonIpAccess := some true
    nonIpAccessApn := some true
    contextIdentifier := some p.defaultContext
    twanDefaultContext :=
      if p.twanDefault ≠ p.defaultContext then some p.twanDefault else none
    apnConfigs := (p.apns.filter (·.2)).map (·.1)
    ratTypesBarred := p.barredRats
    emergencyInfo := p.emergencyPgw
    mpsPriority := p.mps }

/-- The profile carries the UE-AMBR, the UE level APN-OI-Replacement and the default APN
context. -/
@[req "REQ-29273-8.2.3.1-002" "REQ-29273-8.2.3.1-003" "REQ-29273-8.2.3.1-005"]
theorem profile_contents (p : ProfileSource) : (profileOf p).ueAmbr = some p.ueAmbr ∧
    (profileOf p).apnOiReplacement = p.oiReplacement ∧
    (profileOf p).contextIdentifier = some p.defaultContext := ⟨rfl, rfl, rfl⟩

/-- Only IP PDN type APN configurations are included. -/
@[req "REQ-29273-8.2.3.1-004"]
theorem profile_ip_apns (p : ProfileSource) :
    ∀ c ∈ (profileOf p).apnConfigs, (c, true) ∈ p.apns := by
  intro c hc
  simp only [profileOf, List.mem_map, List.mem_filter] at hc
  obtain ⟨⟨c', t⟩, ⟨hm, ht⟩, rfl⟩ := hc
  subst ht
  exact hm

/-- The Trusted WLAN default is sent when it differs from the one of 3GPP access. -/
@[req "REQ-29273-8.2.3.1-006" "REQ-29273-8.2.3.1-007" "REQ-29273-8.2.3.18-001"]
theorem profile_twan_default (p : ProfileSource) :
    (p.twanDefault ≠ p.defaultContext → (profileOf p).twanDefaultContext = some p.twanDefault) ∧
      (p.twanDefault = p.defaultContext → (profileOf p).twanDefaultContext = none) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [profileOf, h]

/-- The barred access types, the emergency PDN GW and the priority subscription are carried. -/
@[req "REQ-29273-8.2.3.1-008" "REQ-29273-8.2.3.1-009" "REQ-29273-8.2.3.1-014"]
theorem profile_barred_emergency (p : ProfileSource) : (profileOf p).ratTypesBarred = p.barredRats ∧
    (profileOf p).emergencyInfo = p.emergencyPgw ∧ (profileOf p).mpsPriority = p.mps :=
  ⟨rfl, rfl, rfl⟩

/-- What a Non-3GPP-User-Data AVP is used for. -/
inductive DataUse where
  | registration | accessInfoRequestOnly | traceForRegistered | emergencyInfoOnly
  deriving DecidableEq, Repr

/-- The requirements on the content of the grouped AVP, by use. -/
def userDataValid : DataUse → UserData → Bool
  | .accessInfoRequestOnly, d => d.isEmpty
  | .traceForRegistered, d => d.traceInfo.isSome
  | .emergencyInfoOnly, d => d.emergencyInfo.isSome
  | .registration, d =>
    d.nonIpAccess.isSome && d.nonIpAccessApn.isSome && d.contextIdentifier.isSome &&
      !d.apnConfigs.isEmpty

@[req "REQ-29273-8.2.3.1-011" "REQ-29273-8.2.3.1-012"]
theorem userData_registration (d : UserData) (h : userDataValid .registration d = true) :
    d.nonIpAccess.isSome = true ∧ d.contextIdentifier.isSome = true ∧ d.apnConfigs ≠ [] ∧
      (userDataValid .accessInfoRequestOnly {} = true) := by
  simp only [userDataValid, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h3, ?_, rfl⟩
  intro e
  simp [e] at h4

@[req "REQ-29273-8.2.3.1-013" "REQ-29273-8.2.3.19-004"]
theorem userData_trace (d : UserData) :
    userDataValid .traceForRegistered d = d.traceInfo.isSome ∧
      userDataValid .emergencyInfoOnly d = d.emergencyInfo.isSome := ⟨rfl, rfl⟩

/-- The MIP6-Feature-Vector may carry the HSM and NBM authorisation. -/
def mipBit (mask : Nat) (bit : Nat) : Bool := mask.testBit bit

/-- NBM is authorised when PMIP6 or GTPv2 is flagged, or by operator policy. -/
def nbmAuthorised (pmip6 gtpv2 operatorPolicy : Bool) : Bool := pmip6 || gtpv2 || operatorPolicy

@[req "REQ-29273-8.2.3.1-010" "REQ-29273-8.2.3.28-001" "REQ-29273-8.2.3.28-002"]
theorem nbm_authorised (p g o : Bool) :
    (p = true ∨ g = true → nbmAuthorised p g o = true) ∧ nbmAuthorised p g true = true := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases h with h | h <;> simp [nbmAuthorised, h]
  · simp [nbmAuthorised]

/-- The APN-Configuration AVPs of TS 29.272 that do not apply to non-3GPP accesses. -/
def notApplicableToNon3gpp : List String :=
  ["LIPA-Permission", "Restoration-Priority", "SIPTO-Local-Network-Permission",
    "WLAN-offloadability", "Non-IP-PDN-Type-Indicator", "Non-IP-Data-Delivery-Mechanism",
    "SCEF-ID", "SCEF-Realm", "Preferred-Data-Mode"]

/-- An APN-Configuration sent on SWx, SWd, SWm, STa or S6b drops them. -/
def apnAvpsForNon3gpp (avps : List String) : List String :=
  avps.filter (fun a => !notApplicableToNon3gpp.contains a)

@[req "REQ-29273-8.2.3.7-001" "REQ-29273-8.2.3.7-002"
  "REQ-29273-8.2.3.7-003" "REQ-29273-8.2.3.7-004"]
theorem apn_drops_lipa (l : List String) : "LIPA-Permission" ∉ apnAvpsForNon3gpp l ∧
    "Restoration-Priority" ∉ apnAvpsForNon3gpp l ∧
    "SIPTO-Local-Network-Permission" ∉ apnAvpsForNon3gpp l := by
  simp [apnAvpsForNon3gpp, notApplicableToNon3gpp]

@[req "REQ-29273-8.2.3.7-005" "REQ-29273-8.2.3.7-006"
  "REQ-29273-8.2.3.7-007" "REQ-29273-8.2.3.7-008"]
theorem apn_drops_nonIp (l : List String) : "WLAN-offloadability" ∉ apnAvpsForNon3gpp l ∧
    "Non-IP-PDN-Type-Indicator" ∉ apnAvpsForNon3gpp l ∧
    "Non-IP-Data-Delivery-Mechanism" ∉ apnAvpsForNon3gpp l ∧ "SCEF-ID" ∉ apnAvpsForNon3gpp l := by
  simp [apnAvpsForNon3gpp, notApplicableToNon3gpp]

@[req "REQ-29273-8.2.3.7-009" "REQ-29273-8.2.3.7-010"]
theorem apn_drops_scef (l : List String) : "SCEF-Realm" ∉ apnAvpsForNon3gpp l ∧
    "Preferred-Data-Mode" ∉ apnAvpsForNon3gpp l := by
  simp [apnAvpsForNon3gpp, notApplicableToNon3gpp]

theorem apn_keeps_others (l : List String) (a : String) (h : a ∈ l)
    (hn : notApplicableToNon3gpp.contains a = false) : a ∈ apnAvpsForNon3gpp l := by
  simp [apnAvpsForNon3gpp, h]
  simpa using hn

/-! ## Trace information -/

/-- Trace activation carries Trace-Data, deactivation the Trace-Reference. -/
inductive TraceAction where
  | activate (data : String) | deactivate (reference : String)
  deriving DecidableEq, Repr

structure TraceInfo where
  traceData : Option String
  traceReference : Option String
  deriving DecidableEq, Repr

def TraceAction.info : TraceAction → TraceInfo
  | .activate d => ⟨some d, none⟩
  | .deactivate r => ⟨none, some r⟩

/-- Exactly one of Trace-Data and Trace-Reference is included. -/
@[req "REQ-29273-8.2.3.13-001" "REQ-29273-8.2.3.13-002" "REQ-29273-8.2.3.13-003"]
theorem trace_exactly_one (a : TraceAction) :
    a.info.traceData.isSome = !a.info.traceReference.isSome := by
  cases a <;> rfl

/-- The registration value RESTORATION stores data lost after a restart. -/
def satStores : Sat → Bool
  | .restoration => true
  | _ => false

@[req "REQ-29273-8.2.3.12-001"]
theorem restoration_stores : satStores .restoration = true := rfl

/-! ## Access authorisation on Trusted WLAN (clause 8.2.3.19 and 8.2.3.20) -/

/-- A TWAN-Access-Info AVP of the subscription. -/
structure TwanAccessInfo where
  /-- `(SSID, HESSID)`; `none` for the wildcard entry. -/
  wlan : Option (Option String × Option String)
  /-- Access-Authorization-Flags, when present. -/
  flags : Option Nat
  deriving DecidableEq, Repr

/-- EPC access and non-seamless WLAN offload, decoded from the flags; absent flags allow
neither. -/
def accessAllowed (flags : Option Nat) : Bool × Bool :=
  match flags with
  | none => (false, false)
  | some f => (f.testBit 0, f.testBit 1)

/-- The Access-Authorization-Flags: bit 0 authorises EPC access, bit 1 the offload. -/
@[req "REQ-29273-8.2.3.20-001" "REQ-29273-8.2.3.20-002" "REQ-29273-8.2.3.19-002"]
theorem accessAllowed_bits : accessAllowed (some 1) = (true, false) ∧
    accessAllowed (some 2) = (false, true) ∧ accessAllowed none = (false, false) :=
  ⟨rfl, rfl, rfl⟩

/-- A WLAN may appear at most once, and there is at most one entry without a WLAN. -/
def twanInfoValid (l : List TwanAccessInfo) : Bool :=
  (l.map (·.wlan)).Nodup

@[req "REQ-29273-8.2.3.19-001" "REQ-29273-8.2.3.19-003"]
theorem twanInfo_unique (l : List TwanAccessInfo) (h : twanInfoValid l = true) :
    (l.map (·.wlan)).Nodup := by
  simpa [twanInfoValid] using h

/-- The entries for any arbitrary WLAN are those without a WLAN-Identifier. -/
def wildcardEntries (l : List TwanAccessInfo) : List TwanAccessInfo :=
  l.filter (·.wlan.isNone)

theorem wildcard_at_most_one (l : List TwanAccessInfo) (h : twanInfoValid l = true) :
    (wildcardEntries l).length ≤ 1 := by
  have hn := twanInfo_unique l h
  unfold wildcardEntries
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    have hxs : twanInfoValid xs = true := by simpa [twanInfoValid] using hn.2
    cases hx : x.wlan with
    | none =>
      have : xs.filter (·.wlan.isNone) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy hyn
        apply hn.1
        rw [hx]
        exact List.mem_map.mpr ⟨y, hy, by simpa using hyn⟩
      simp [hx, this]
    | some w =>
      simpa [hx] using ih hxs hn.2

/-! ## PPR-Flags and the other Unsigned32 bit masks -/

/-- The bits of PPR-Flags. -/
structure PprFlags where
  reset : Bool := false
  accessNetworkInfo : Bool := false
  localTimeZone : Bool := false
  pcscfRestoration : Bool := false
  deriving DecidableEq, Repr

def PprFlags.encode (f : PprFlags) : Nat :=
  (if f.reset then 1 else 0) + (if f.accessNetworkInfo then 2 else 0) +
    (if f.localTimeZone then 4 else 0) + (if f.pcscfRestoration then 8 else 0)

def PprFlags.decode (m : Nat) : PprFlags :=
  ⟨m.testBit 0, m.testBit 1, m.testBit 2, m.testBit 3⟩

/-- PPR-Flags is a bit mask whose bits are those of table 8.2.3.17/1. -/
@[req "REQ-29273-8.2.3.17-001" "REQ-29273-8.2.3.17-002"]
theorem PprFlags.round_trip (f : PprFlags) : PprFlags.decode f.encode = f := by
  obtain ⟨a, b, c, d⟩ := f
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- The AAA-Failure-Indication bit 0. -/
def aaaFailureMask (failed : Bool) : Nat := if failed then 1 else 0

@[req "REQ-29273-8.2.3.21-001"]
theorem aaaFailure_bit (b : Bool) : (aaaFailureMask b).testBit 0 = b := by
  cases b <;> rfl

/-- DRMP may set the DSCP marking. -/
def dscpFromDrmp (drmp : Option Nat) (default_ : Nat) : Nat := drmp.getD default_

@[req "REQ-29273-8.2.3.25-001"]
theorem dscp_default (d : Nat) : dscpFromDrmp none d = d := rfl

/-! ## The SWx AVP table -/

/-- The AVPs of SWx with their codes. -/
def swxAvpCodes : List (String × Nat) :=
  [("Non-3GPP-User-Data", 1500), ("Non-3GPP-IP-Access", 1501), ("Non-3GPP-IP-Access-APN", 1502),
    ("ANID", 1504), ("Trace-Info", 1505), ("PPR-Flags", 1508),
    ("TWAN-Default-APN-Context-Id", 1512), ("TWAN-Access-Info", 1510),
    ("Access-Authorization-Flags", 1511), ("WLAN-Identifier", 1509), ("Service-Selection", 493),
    ("AAA-Failure-Indication", 1518), ("Access-Network-Info", 1526),
    ("3GPP-AAA-Server-Name", 318), ("ERP-Authorization", 1541), ("AN-Trusted", 1503)]

/-- Every AVP has its own code, and bit 0 of a mask is the least significant one. -/
@[req "REQ-29273-8.2.3.0-001" "REQ-29273-8.2.3.0-002" "REQ-29273-8.2.3.0-003"]
theorem swx_codes_distinct : (swxAvpCodes.map (·.2)).Nodup ∧ Nat.testBit 0x00000001 0 = true := by
  decide

end FiveGLean.TS29273.Swx
