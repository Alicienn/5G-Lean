/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.Create

/-!
# TS 29.512 clauses 4.2.2.3 to 4.2.2.6: charging, revalidation and session QoS

What the PCF puts in the decision of the Create response, and how the SMF applies it.
-/

namespace FiveGLean.TS29512

/-! ## Charging related information (4.2.2.3.1) -/

/-- Where the PCF may obtain the CHF information. -/
inductive ChfSource where
  | udr | localConfiguration | nrfDiscovery
  deriving DecidableEq, Repr

/-- The candidate CHF information of each source. -/
@[req "REQ-29512-4.2.2.3.1-002" "REQ-29512-4.2.2.3.1-003" "REQ-29512-4.2.2.3.1-004"
  "REQ-29512-4.2.2.3.1-005"]
def retrieveChargingInfo (udr localCfg nrf : Option ChargingInformation) :
    ChfSource → Option ChargingInformation
  | .udr => udr
  | .localConfiguration => localCfg
  | .nrfDiscovery => nrf

/-- Addresses that a provisioned "ChargingInformation" must carry: without
"CHFsetSupport", the primary and the secondary CHF address together. -/
@[req "REQ-29512-4.2.2.3.1-007"]
def chargingInfoValid (f : Features) (ci : ChargingInformation) : Bool :=
  f.has "CHFsetSupport" || ci.secondaryChfAddress.isSome

/-- With "CHFsetSupport", the secondary address is included when the PCF has one. -/
@[req "REQ-29512-4.2.2.3.1-008" "REQ-29512-4.2.2.3.1-009"]
def withSecondary (f : Features) (ci : ChargingInformation) (secondary : Option String) :
    ChargingInformation :=
  if f.has "CHFsetSupport" then
    { ci with secondaryChfAddress := secondary.or ci.secondaryChfAddress }
  else ci

/-- The PCF puts the CHF information, and the CHF group identifier when
"CHFGroup" is supported, in the decision. -/
@[req "REQ-29512-4.2.2.3.1-001" "REQ-29512-4.2.2.3.1-006" "REQ-29512-4.2.2.3.1-011"]
def addChargingInfo (f : Features) (info : Option ChargingInformation)
    (secondary : Option String) (group : Option String) (d : SmPolicyDecision) :
    SmPolicyDecision :=
  { d with
    chargingInfo := (info.map fun ci => withSecondary f ci secondary).filter
      (chargingInfoValid f)
    chfGroupId := if f.has "CHFGroup" then group else none }

/-- Charging information provisioned by the PCF overwrites the predefined one. -/
@[req "REQ-29512-4.2.2.3.1-010"]
def smfChargingInfo (predefined : Option ChargingInformation) (d : SmPolicyDecision) :
    Option ChargingInformation :=
  d.chargingInfo.or predefined

/-- Charging information obtained by the SMF itself. -/
structure SmfChargingSources where
  udmCharacteristics : Option ChargingInformation := none
  nrfDiscovery : Option ChargingInformation := none
  localCharacteristics : Option ChargingInformation := none

/-- Without information from the PCF, the SMF takes the UDM charging
characteristics, then NRF discovery, then its local configuration. -/
@[req "REQ-29512-4.2.2.3.1-015" "REQ-29512-4.2.2.3.1-016" "REQ-29512-4.2.2.3.1-017"
  "REQ-29512-4.2.2.3.1-018"]
def smfFallbackCharging (s : SmfChargingSources) : Option ChargingInformation :=
  s.udmCharacteristics.or (s.nrfDiscovery.or s.localCharacteristics)

/-- The CHF group identifier received by the SMF can be used for NRF discovery. -/
@[req "REQ-29512-4.2.2.3.1-012"]
def smfChfDiscoveryGroup (d : SmPolicyDecision) : Option String := d.chfGroupId

/-- Charging information with no PCC rule is not an error: whether the SMF
accepts a decision does not depend on its charging information. -/
@[req "REQ-29512-4.2.2.3.1-013"]
def smfAcceptsDecision (rulesError : List PccRule → Bool) (d : SmPolicyDecision) : Bool :=
  !rulesError d.pccRules

theorem smfAcceptsDecision_charging (rulesError : List PccRule → Bool) (d : SmPolicyDecision)
    (ci : Option ChargingInformation) :
    smfAcceptsDecision rulesError { d with chargingInfo := ci } =
      smfAcceptsDecision rulesError d := rfl

/-- A later decision cannot modify the charging information or default charging
method provided at establishment. -/
@[req "REQ-29512-4.2.2.3.1-014" "REQ-29512-4.2.2.3.2-007"]
def keepInitialCharging (initial update : SmPolicyDecision) : SmPolicyDecision :=
  { update with
    chargingInfo := initial.chargingInfo.or update.chargingInfo
    chfGroupId := initial.chfGroupId.or update.chfGroupId
    offlineChOnly := initial.offlineChOnly
    online := if initial.offlineChOnly then none
      else if initial.online.isSome || initial.offline.isSome then initial.online
      else update.online
    offline := if initial.offlineChOnly then none
      else if initial.online.isSome || initial.offline.isSome then initial.offline
      else update.offline }

theorem keepInitialCharging_info {initial update : SmPolicyDecision} {ci}
    (h : initial.chargingInfo = some ci) :
    (keepInitialCharging initial update).chargingInfo = some ci := by
  simp [keepInitialCharging, h]

/-! ## Default charging method (4.2.2.3.2 and 4.2.2.3.3) -/

/-- Charging method. -/
inductive ChargingMethod where
  | online | offline
  deriving DecidableEq, Repr

/-- A rule omits the charging method when neither attribute is true; the default
method of the PDU session then applies. -/
@[req "REQ-29512-4.2.2.3.2-001"]
def effectiveMethods (ruleOnline ruleOffline : Option Bool) (dflt : ChargingMethod) :
    List ChargingMethod :=
  let omitted := (ruleOnline.isNone && ruleOffline.isNone) ||
    (ruleOnline == some false && ruleOffline.isNone) ||
    (ruleOnline.isNone && ruleOffline == some false)
  if omitted then [dflt]
  else (if ruleOnline == some true then [ChargingMethod.online] else []) ++
    (if ruleOffline == some true then [ChargingMethod.offline] else [])

/-- The SMF sends its pre-configured default charging method, if it has one. -/
@[req "REQ-29512-4.2.2.3.2-002" "REQ-29512-4.2.2.3.2-003"]
def addSmfDefaultMethod (configured : Option ChargingMethod) (c : SmPolicyContextData) :
    SmPolicyContextData :=
  { c with
    online := if configured == some .online then some true else c.online
    offline := if configured == some .offline then some true else c.offline }

/-- The PCF provides the default method as "online" or "offline" set to true. -/
@[req "REQ-29512-4.2.2.3.2-004" "REQ-29512-4.2.2.3.2-005"]
def addDefaultMethod (m : Option ChargingMethod) (d : SmPolicyDecision) : SmPolicyDecision :=
  { d with
    online := if m == some .online then some true else d.online
    offline := if m == some .offline then some true else d.offline }

/-- The default method of the PCF overwrites the one of the SMF. -/
@[req "REQ-29512-4.2.2.3.2-006"]
def smfDefaultMethod (configured : Option ChargingMethod) (d : SmPolicyDecision) :
    Option ChargingMethod :=
  if d.offlineChOnly then some .offline
  else if d.online == some true then some .online
  else if d.offline == some true then some .offline
  else configured

/-- With "OfflineChOnly" the PCF may signal offline charging only; it then
provisions neither "online" nor "offline". -/
@[req "REQ-29512-4.2.2.3.2-008" "REQ-29512-4.2.2.3.3-001" "REQ-29512-4.2.2.3.3-002"]
def addOfflineOnly (f : Features) (offlineOnly : Bool) (d : SmPolicyDecision) :
    SmPolicyDecision :=
  if f.has "OfflineChOnly" && offlineOnly then
    { d with offlineChOnly := true, online := none, offline := none }
  else d

theorem addOfflineOnly_clears {f d} (h : f.has "OfflineChOnly" = true) :
    (addOfflineOnly f true d).online = none ∧ (addOfflineOnly f true d).offline = none := by
  simp [addOfflineOnly, h]

/-! ## Revalidation time (4.2.2.4) -/

/-- The revalidation time comes with the "RE_TIMEOUT" trigger. -/
@[req "REQ-29512-4.2.2.4-001"]
def addRevalidation (time : Option Nat) (d : SmPolicyDecision) : SmPolicyDecision :=
  match time with
  | none => d
  | some t =>
    { d with revalidationTime := some t,
             policyCtrlReqTriggers := d.policyCtrlReqTriggers ++ ["RE_TIMEOUT"] }

/-- The time at which the SMF sends its PCC rule request: before the
revalidation time, `margin` time units early when the clock allows it. -/
@[req "REQ-29512-4.2.2.4-002"]
def smfRevalidationInstant (now margin : Nat) (d : SmPolicyDecision) : Option Nat :=
  d.revalidationTime.map fun t => max now (t - (margin + 1))

theorem smfRevalidationInstant_before {now margin t : Nat} {d : SmPolicyDecision}
    (h : d.revalidationTime = some t) (hn : now < t) :
    ∃ r, smfRevalidationInstant now margin d = some r ∧ r < t := by
  refine ⟨max now (t - (margin + 1)), by simp [smfRevalidationInstant, h], ?_⟩
  omega

/-! ## Authorized Session-AMBR and default QoS (4.2.2.5 and 4.2.2.6) -/

/-- Session level operator policy of the PCF. -/
structure SessionPolicy where
  /-- Session-AMBR authorized from the subscribed one. -/
  ambr : Ambr → Ambr
  /-- Default QoS authorized from the subscribed one. -/
  qos : DefaultQos → DefaultQos
  /-- Cap from network slice data rate control (clause 4.2.6.8), when it applies. -/
  sliceCap : Option Ambr := none
  /-- Whether the VPLMN, which supports the second QoS, supports the first. -/
  vplmnSupports : DefaultQos → DefaultQos → Bool := fun a b => a == b

/-- Authorization of the Session-AMBR: operator policy, then the VPLMN
constraint in the home routed case, then network slice data rate control. -/
@[req "REQ-29512-4.2.2.5-004" "REQ-29512-4.2.2.5-006"]
def authorizeSessAmbr (p : SessionPolicy) (vplmn : Option Ambr) (subscribed : Ambr) : Ambr :=
  let a := p.ambr subscribed
  let b := match vplmn with
    | some v => a.cap v
    | none => a
  match p.sliceCap with
  | some s => b.cap s
  | none => b

theorem authorizeSessAmbr_le_vplmn (p : SessionPolicy) (v subscribed : Ambr) :
    (authorizeSessAmbr p (some v) subscribed).le v := by
  unfold authorizeSessAmbr Ambr.le Ambr.cap
  cases p.sliceCap <;> simp <;> omega

/-- The default QoS authorized by operator policy, kept only when the VPLMN
supports it; otherwise the values of the VPLMN are used. The 5QI priority level
is signalled only with "VPLMN-5QIPrioLevel". -/
@[req "REQ-29512-4.2.2.6-003"]
def authorizeDefQos (p : SessionPolicy) (f : Features) (vplmn : Option DefaultQos)
    (subscribed : DefaultQos) : DefaultQos :=
  let authorized := p.qos subscribed
  match vplmn with
  | some v =>
    let q := if p.vplmnSupports authorized v then authorized else v
    { q with priorityLevel :=
        if f.has "VPLMN-5QIPrioLevel" then q.priorityLevel else none }
  | none => authorized

/-- Session-AMBR and default QoS provisioned in the Create response. For an
emergency session the values of the emergency policy (clause 4.2.2.9) replace
the authorized subscribed ones. -/
@[req "REQ-29512-4.2.2.5-007" "REQ-29512-4.2.2.6-005" "REQ-29512-4.2.2.5-005"
  "REQ-29512-4.2.2.6-004"]
def addSessionQos (p : SessionPolicy) (f : Features) (emergency : Option SmPolicyDecision)
    (c : SmPolicyContextData) (d : SmPolicyDecision) : SmPolicyDecision :=
  match emergency with
  | some e => { d with sessAmbr := e.sessAmbr, authDefQos := e.authDefQos }
  | none =>
    { d with
      sessAmbr := c.subsSessAmbr.map (authorizeSessAmbr p (c.vplmnQos.bind (·.1)))
      authDefQos := c.subsDefQos.map (authorizeDefQos p f (c.vplmnQos.bind (·.2))) }

/-- Network element towards which the SMF applies an enforcement procedure. -/
inductive EnforcementTarget where
  | accessNetwork | ue | upf
  deriving DecidableEq, Repr

/-- The SMF enforces the authorized Session-AMBR towards the access network, the
UE and the UPF. -/
@[req "REQ-29512-4.2.2.5-008"]
def smfEnforceAmbr (d : SmPolicyDecision) : List (EnforcementTarget × Ambr) :=
  match d.sessAmbr with
  | some a => [(.accessNetwork, a), (.ue, a), (.upf, a)]
  | none => []

/-- The SMF enforces the authorized default QoS, which replaces the subscribed
one, towards the access network, the UE and the UPF. -/
@[req "REQ-29512-4.2.2.6-006" "REQ-29512-4.2.2.6-007"]
def smfEnforceDefQos (subscribed : Option DefaultQos) (d : SmPolicyDecision) :
    Option DefaultQos × List (EnforcementTarget × DefaultQos) :=
  match d.authDefQos with
  | some q => (some q, [(.accessNetwork, q), (.ue, q), (.upf, q)])
  | none => (subscribed, [])

end FiveGLean.TS29512
