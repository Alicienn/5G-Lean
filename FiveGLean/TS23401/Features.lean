/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.Mtc

/-!
# TS 23.401 clauses 4.3.23 to 4.3.34: WLAN interworking, DCNs and device features

RAN assistance for WLAN interworking, user plane congestion management, Dedicated Core
Networks, CE mode B, Enhanced Coverage, PS Data Off, unlicensed spectrum, Aerial UEs, IAB,
Multi-USIM and time reference distribution.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## WLAN interworking (clause 4.3.23) -/

/-- RAN assistance parameters given to the UE by RRC. -/
structure RanAssistance where
  rsrpThreshold : Nat
  utilisationThreshold : Nat
  backhaulThreshold : Nat
  wlanIds : List Nat
  opi : Nat
  deriving DecidableEq, Repr

/-- UTRAN and E-UTRAN may give assistance parameters such as thresholds, WLAN identifiers and
the Offload Preference Indicator. -/
@[req "REQ-23401-4.3.23-001" "REQ-23401-4.3.23-002"]
def assistanceProvided (p : Option RanAssistance) : Bool := p.isSome

/-- The MME indicates per PDN connection, maybe per RAT, whether it may be offloaded; a single
value applies to both RATs. -/
structure OffloadIndication where
  eutra : Bool
  utra : Option Bool
  deriving DecidableEq, Repr

@[req "REQ-23401-4.3.23-003" "REQ-23401-4.3.23-004" "REQ-23401-4.3.23-005"]
def offloadFor (i : OffloadIndication) (eutraRat : Bool) : Bool :=
  if eutraRat then i.eutra else i.utra.getD i.eutra

theorem single_applies_to_both (b r : Bool) : offloadFor ⟨b, none⟩ r = b := by
  cases r <;> rfl

/-- The HSS may permit or forbid offload per user and APN, which the MME indicates at
connection set up, and may update, also on HSS Insert Subscriber Data. -/
@[req "REQ-23401-4.3.23-006" "REQ-23401-4.3.23-007" "REQ-23401-4.3.23-008" "REQ-23401-4.3.23-009"]
def offloadUpdate (old new : Option Bool) : Option Bool := new.orElse fun _ => old

/-- No signalling towards an idle UE just for this update; the UE applies the latest value. -/
@[req "REQ-23401-4.3.23-010" "REQ-23401-4.3.23-013"]
def signalNow (connected : Bool) : Bool := connected

/-- LOEI prevails over the RAN rule when it says WLAN is unacceptable for non radio reasons. -/
@[req "REQ-23401-4.3.23-011" "REQ-23401-4.3.23-012"]
def moveToWlan (ranRuleSaysMove loeiAcceptable : Bool) : Bool := ranRuleSaysMove && loeiAcceptable

theorem loei_prevails (r : Bool) : moveToWlan r false = false := by
  cases r <;> rfl

/-- The indication follows the connection from MME to MME or SGSN. -/
@[req "REQ-23401-4.3.23-014"]
def offloadInContext (i : Option Bool) : Option Bool := i

/-- E-UTRAN may control interworking; on an offload command the UE moves only authorised
connections. -/
@[req "REQ-23401-4.3.23-015" "REQ-23401-4.3.23-016"]
def offloadCommand (conns : List (Nat × Bool)) : List Nat := (conns.filter (·.2)).map (·.1)

/-! ## User plane congestion management (clause 4.3.24) -/

/-- Measures prioritise, reduce or limit traffic by subscription, application and content, with
operator policy and IP-CAN session information. -/
@[req "REQ-23401-4.3.24.1-001" "REQ-23401-4.3.24.3-001"]
def mitigate (premium : Bool) (app : String) (limited : List String) : String :=
  if premium then "prioritise" else if limited.contains app then "limit" else "forward"

/-! ## Dedicated Core Networks (clause 4.3.25) -/

/-- A Dedicated Core Network: the usage types it serves, its nodes and RATs. -/
structure Dcn where
  id : Nat
  usageTypes : List Nat
  mmes : List Nat
  sgws : List Nat
  rats : List String
  deriving DecidableEq, Repr

/-- A DCN serves given subscriber types with one or more CN nodes, pooled, and possibly
gateways, for one, several or all RATs; a default DCN manages the other UEs. -/
@[req "REQ-23401-4.3.25.1-001" "REQ-23401-4.3.25.1-002" "REQ-23401-4.3.25.1-003"
  "REQ-23401-4.3.25.1-004"]
def dcnFor (dcns : List Dcn) (dflt : Dcn) (usage : Option Nat) : Dcn :=
  match usage with
  | some u => (dcns.find? fun d => d.usageTypes.contains u).getD dflt
  | none => dflt

theorem unknown_usage_gets_default (l : List Dcn) (d : Dcn) : dcnFor l d none = d := rfl

/-- DCNs may share the RAN; outside a DCN's area or RAT the service may differ, though its PDN
GW may still serve the UE. -/
@[req "REQ-23401-4.3.25.1-005" "REQ-23401-4.3.25.1-006" "REQ-23401-4.3.25.1-007"]
def servingPgwOfDcn (dcnDeployedHere : Bool) (dcnPgw normalPgw : Nat) (dcnPgwUsable : Bool) : Nat :=
  if dcnDeployedHere || dcnPgwUsable then dcnPgw else normalPgw

/-- Several usage types may share a DCN and one type may span several; without a usage type the
node applies local policy. -/
@[req "REQ-23401-4.3.25.1-008" "REQ-23401-4.3.25.1-009" "REQ-23401-4.3.25.1-010"
  "REQ-23401-4.3.25.1-011"]
def dcnByPolicy (dcns : List Dcn) (dflt : Dcn) (usage : Option Nat) (policy : Option Nat) : Dcn :=
  dcnFor dcns dflt (usage.orElse fun _ => policy)

/-- Nodes of a DCN form pools; the identifier for the SGSN side is a Null-NRI or an SGSN Group
ID; without information the RAN picks the default DCN and redirection may follow. -/
@[req "REQ-23401-4.3.25.1-012" "REQ-23401-4.3.25.1-013" "REQ-23401-4.3.25.1-014"
  "REQ-23401-4.3.25.1-015"]
def ranInitialDcn (info : Option Nat) (dflt : Nat) : Nat := info.getD dflt

/-- DCN-IDs: assigned by the serving PLMN and stored per PLMN; the PLMN specific one has
priority over the default standardised one, and a new default deletes the stored ones. -/
structure DcnIds where
  perPlmn : List (Nat × Nat)
  dflt : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-23401-4.3.25.1-016" "REQ-23401-4.3.25.1-017" "REQ-23401-4.3.25.1-018"]
def dcnIdFor (s : DcnIds) (plmn : Nat) : Option Nat := (s.perPlmn.lookup plmn).orElse fun _ => s.dflt

@[req "REQ-23401-4.3.25.1-019"]
def newDefaultDcnId (_s : DcnIds) (d : Nat) : DcnIds := ⟨[], some d⟩

theorem new_default_forgets (s : DcnIds) (d p : Nat) : dcnIdFor (newDefaultDcnId s d) p = some d := rfl

/-- The node found from GUTI or NRI takes precedence over DCN-ID selection; at registration the
MME may check the DCN. -/
@[req "REQ-23401-4.3.25.1-020" "REQ-23401-4.3.25.1-021"]
def ranSelect (byIdentity : Option Nat) (byDcnId : Nat) : Nat := byIdentity.getD byDcnId

/-- Roaming without HPLMN usage type the node applies its own policy; the UE sends the VPLMN
DCN-ID, else the default one. -/
@[req "REQ-23401-4.3.25.2-001" "REQ-23401-4.3.25.2-002" "REQ-23401-4.3.25.2-003"]
def roamingDcnId (s : DcnIds) (vplmn : Nat) : Option Nat := dcnIdFor s vplmn

/-- In network sharing each operator may have DCNs: the RAN picks the operator by Selected
PLMN, else the network redirects (MOCN) and may return the chosen PLMN ID. -/
@[req "REQ-23401-4.3.25.3-001" "REQ-23401-4.3.25.3-002" "REQ-23401-4.3.25.3-003"
  "REQ-23401-4.3.25.3-004"]
def sharingOperator (selected : Option Nat) (able : List Nat) : Option Nat :=
  selected.orElse fun _ => able.head?

/-! ## CE mode B and Enhanced Coverage (clauses 4.3.27 and 4.3.28) -/

/-- Voice centric UEs do not use CE mode B and the MME restricts it; data centric UEs are
unrestricted per policy and the Enhanced Coverage Restricted parameter. -/
@[req "REQ-23401-4.3.27.1-001" "REQ-23401-4.3.27.1-002" "REQ-23401-4.3.27.1-003"]
def ceModeBRestricted (voiceCentric policyRestricts : Bool) : Bool := voiceCentric || policyRestricts

theorem voice_centric_restricted (p : Bool) : ceModeBRestricted true p = true := rfl

/-- The MME sends the restriction in S1 messages and uses extended NAS timers when not
restricted. -/
@[req "REQ-23401-4.3.27.1-004"]
def ceModeBMessages : List String :=
  ["PAGING", "INITIAL CONTEXT SETUP REQUEST", "HANDOVER REQUEST",
    "PATH SWITCH REQUEST ACKNOWLEDGE", "CONNECTION ESTABLISHMENT INDICATION",
    "DOWNLINK NAS TRANSPORT"]

@[req "REQ-23401-4.3.27.1-005"]
def useExtendedNasTimers (supportsCeB restricted : Bool) : Bool := supportsCeB && !restricted

/-- Enhanced coverage costs resources; the restriction holds in equivalent PLMNs and the UE
follows the parameter. -/
@[req "REQ-23401-4.3.28-001" "REQ-23401-4.3.28-002" "REQ-23401-4.3.28-003"]
def enhancedCoverageAllowed (restrictedPlmns : List Nat) (plmn : Nat) (equivalents : List Nat) :
    Bool := !(plmn :: equivalents).any restrictedPlmns.contains

/-! ## PS Data Off (clause 4.3.29) -/

/-- Up to two exempt service lists from the HPLMN. -/
@[req "REQ-23401-4.3.29.1-001"]
def exemptLists (lists : List (List Nat)) : List (List Nat) := lists.take 2

/-- The status is reported in PCO at attach and PDN connectivity; changes are reported at once
to PDN GWs that indicated support (also on inter RAT moves and during back-off), else not. -/
@[req "REQ-23401-4.3.29.1-002" "REQ-23401-4.3.29.1-003" "REQ-23401-4.3.29.1-004"]
def reportDataOffChange (pgwSupports changed : Bool) : Bool := pgwSupports && changed

theorem no_report_without_support (c : Bool) : reportDataOffChange false c = false := rfl

/-! ## Unlicensed spectrum, Aerial UEs and IAB (clauses 4.3.30 to 4.3.32) -/

/-- A UE not allowed unlicensed spectrum gets neither LAA nor LWA/LWIP nor NR-U. -/
@[req "REQ-23401-4.3.30-001"]
def unlicensedSecondaries (allowed : Bool) (offered : List String) : List String :=
  if allowed then offered else []

/-- The home operator may revoke Aerial UE authorisation; the information goes in the X2
Handover Request and Path Switch Request Acknowledge. -/
@[req "REQ-23401-4.3.31-001" "REQ-23401-4.3.31-002" "REQ-23401-4.3.31-003"]
def aerialInfo (subscribed revoked supports : Bool) : Option Bool :=
  if supports then some (subscribed && !revoked) else none

/-- An unauthorised IAB-UE may be rejected, detached or marked "not authorized" while
registered; backhaul may be updated in mobility and dual connectivity. -/
@[req "REQ-23401-4.3.32.2-001" "REQ-23401-4.3.32.4-001"]
def iabUnauthorised (reject : Bool) : String :=
  if reject then "reject or detach" else "IAB authorized = not authorized"

/-! ## Multi-USIM (clause 4.3.33) -/

/-- A UE and network may support each feature; the MME indicates support from the UE's features,
the network's and its policy, Paging Restriction only with release or reject. -/
@[req "REQ-23401-4.3.33.1-001" "REQ-23401-4.3.33.1-002" "REQ-23401-4.3.33.1-003"
  "REQ-23401-4.3.33.1-004"]
def commonFeatures (ue network : List MusimFeature) : List MusimFeature :=
  ue.filter network.contains

@[req "REQ-23401-4.3.33.1-005" "REQ-23401-4.3.33.1-006" "REQ-23401-4.3.33.1-007"
  "REQ-23401-4.3.33.1-009"]
def mmeIndicates (ue network : List MusimFeature) : List MusimFeature :=
  let f := commonFeatures ue network
  if f.contains .connectionRelease || f.contains .rejectPaging then f
  else f.filter (· != .pagingRestriction)

theorem restriction_needs_release_or_reject (u n : List MusimFeature)
    (h : MusimFeature.pagingRestriction ∈ mmeIndicates u n) :
    MusimFeature.connectionRelease ∈ mmeIndicates u n ∨
      MusimFeature.rejectPaging ∈ mmeIndicates u n := by
  unfold mmeIndicates at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hc
    rw [ite_eq_left hc]
    simpa using hc
  · simp at h

/-- A UE going back to one USIM says it supports none; emergency attach indicates none, and each
USIM has its own IMEI. -/
@[req "REQ-23401-4.3.33.1-008" "REQ-23401-4.3.33.1-010" "REQ-23401-4.3.33.1-011"]
def indicatedToUe (emergency : Bool) (features : List MusimFeature) : List MusimFeature :=
  if emergency then [] else features

/-- Connection Release, with optional paging restriction information. -/
@[req "REQ-23401-4.3.33.2-001" "REQ-23401-4.3.33.2-002"]
def releaseRequest (bothSupport : Bool) (restriction : Option Nat) : Option (Option Nat) :=
  if bothSupport then some restriction else none

/-- Paging cause for MMTel voice passes from the MME through the eNodeB to the UE. -/
@[req "REQ-23401-4.3.33.3-001" "REQ-23401-4.3.33.3-002" "REQ-23401-4.3.33.3-003"]
def voiceServiceIndication (ueSupports mmtelVoice : Bool) : Bool := ueSupports && mmtelVoice

/-- A UE may reject a page and ask to be released, with restriction information. -/
@[req "REQ-23401-4.3.33.4-001" "REQ-23401-4.3.33.4-002"]
def rejectPage (bothSupport : Bool) (restriction : Option Nat) : Option (String × Option Nat) :=
  if bothSupport then some ("Reject Paging Indication", restriction) else none

/-- A requested IMSI offset for paging occasions, which the MME may change. -/
@[req "REQ-23401-4.3.33.5-001" "REQ-23401-4.3.33.5-002"]
def acceptedImsiOffset (requested : Option Nat) (chosen : Option Nat) : Option Nat :=
  chosen.orElse fun _ => requested

/-- What a paging restriction allows. -/
inductive PagingAllow where
  | none_ | voice | pdns (ids : List Nat) | pdnsAndVoice (ids : List Nat)
  deriving DecidableEq, Repr

/-- Whether a page passes the restriction. -/
def pagePasses : PagingAllow → Bool → Option Nat → Bool
  | .none_, _, _ => false
  | .voice, v, _ => v
  | .pdns ids, _, p => p.any ids.contains
  | .pdnsAndVoice ids, v, p => v || p.any ids.contains

/-- The UE may send restriction information in Extended Service Request or TAU, the MME
accepts or rejects it. -/
@[req "REQ-23401-4.3.33.6-001" "REQ-23401-4.3.33.6-002" "REQ-23401-4.3.33.6-003"
  "REQ-23401-4.3.33.6-004"]
def acceptRestriction (accept : Bool) (r : PagingAllow) : Option PagingAllow :=
  if accept then some r else none

@[req "REQ-23401-4.3.33.6-005" "REQ-23401-4.3.33.6-006" "REQ-23401-4.3.33.6-007"
  "REQ-23401-4.3.33.6-008"]
theorem restriction_kinds (p : Option Nat) (i : List Nat) :
    pagePasses .none_ true p = false ∧ pagePasses .voice true p = true ∧
      pagePasses (.pdnsAndVoice i) true p = true ∧ pagePasses (.pdns []) true p = false := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  cases p <;> rfl

/-! ## Time reference information (clause 4.3.34) -/

/-- On indication a supporting eNodeB gives the time reference by unicast RRC, and the UE may
pass it on. -/
@[req "REQ-23401-4.3.34-001" "REQ-23401-4.3.34-002"]
def timeReference (indicated enbSupports : Bool) (time : Nat) : Option Nat :=
  if indicated && enbSupports then some time else none

end FiveGLean.TS23401
