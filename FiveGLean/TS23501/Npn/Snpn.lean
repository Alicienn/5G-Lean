/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Slicing.Selection

/-!
# TS 23.501: Stand-alone Non-Public Networks (clause 5.30.2)

Network identifiers, Credentials Holders, UE onboarding and remote
provisioning, equivalent SNPNs, network selection, rejection and interworking
with PLMN services.
-/

namespace FiveGLean.TS23501.Npn

open FiveGLean.Spec

/-! ## Clauses 5.30.2.0 and 5.30.2.1: identifiers -/

/-- NID assignment models. -/
@[req "REQ-23501-5.30.2.1-001" "REQ-23501-5.30.2.1-002" "REQ-23501-5.30.2.1-003"
  "REQ-23501-5.30.2.1-004"]
inductive Assignment where
  /-- Chosen by the SNPN, maybe not unique, in its own numbering space. -/
  | selfAssigned
  /-- Unique independently of the PLMN ID. -/
  | globallyUnique
  /-- Unique together with the PLMN ID. -/
  | uniqueWithPlmn
  deriving DecidableEq, Repr

/-- An SNPN: a PLMN ID with a NID. -/
structure Snpn where
  plmn : Nat
  nid : Nat
  assignment : Assignment
  deriving DecidableEq, Repr

/-- GINs follow the same three models. -/
@[req "REQ-23501-5.30.2.1-005" "REQ-23501-5.30.2.1-006" "REQ-23501-5.30.2.1-007"
  "REQ-23501-5.30.2.1-008"]
structure Gin where
  plmn : Nat
  nid : Nat
  assignment : Assignment
  deriving DecidableEq, Repr

@[req "REQ-23501-5.30.2.1-009"]
def sameNetwork (a b : Snpn) : Bool :=
  match a.assignment with
  | .globallyUnique => a.nid == b.nid
  | _ => a.plmn == b.plmn && a.nid == b.nid

theorem sameNetwork_self (a : Snpn) : sameNetwork a a = true := by
  cases h : a.assignment <;> simp [sameNetwork, h]

/-- A Credentials Holder may authenticate access to an SNPN other than itself; a
UE with several subscriptions uses Multi-USIM procedures with one PEI per
subscription. -/
@[req "REQ-23501-5.30.2.0-001" "REQ-23501-5.30.2.0-002" "REQ-23501-5.30.2.0-003"]
def peiPerSubscription (peis : List Nat) : Bool := peis.Nodup

/-! ## Clause 5.30.2.9: Credentials Holders -/

inductive Holder where
  | snpn (s : Snpn)
  | plmn (id : Nat)
  | aaaServer (id : Nat)
  deriving DecidableEq, Repr

/-- How primary authentication of a UE with external credentials runs: with a
AAA server the UDM tells the AUSF to use an NSSAAF relaying EAP; subscription
data are read by SUPI. -/
@[req "REQ-23501-5.30.2.9.2-001" "REQ-23501-5.30.2.9.2-002" "REQ-23501-5.30.2.9.2-003"
  "REQ-23501-5.30.2.9.1-001"]
def authenticationPath : Holder → List String
  | .aaaServer _ => ["AUSF", "UDM", "NSSAAF", "AAA"]
  | _ => ["AUSF", "UDM"]

/-- An SNPN may use AUSF and UDM with an SNPN or PLMN Credentials Holder and
support slicing for such UEs. -/
@[req "REQ-23501-5.30.2.9.3-001" "REQ-23501-5.30.2.9.3-002" "REQ-23501-5.30.2.9.3-003"]
def slicingForExternalCredentials (supported : Bool) : Bool := supported

/-- A SUPI for credentials from a Credentials Holder identifies the holder: the
realm of a network specific identifier, or MCC and MNC of an IMSI. -/
@[req "REQ-23501-5.30.2.3-003" "REQ-23501-5.30.2.3-004"]
inductive Supi where
  | nai (user : Nat) (realm : Nat)
  | imsi (mcc mnc msin : Nat)
  deriving DecidableEq, Repr

def holderOf : Supi → Nat × Nat
  | .nai _ r => (r, 0)
  | .imsi mcc mnc _ => (mcc, mnc)

/-! ## Clause 5.30.2.3: lists for selection -/

/-- An entry of a prioritized list: an SNPN or a GIN with validity information
and optional location assistance. -/
@[req "REQ-23501-5.30.2.3-009" "REQ-23501-5.30.2.3-010" "REQ-23501-5.30.2.3-011"
  "REQ-23501-5.30.2.3-012"]
structure Entry where
  id : Nat
  validity : Option (Nat × Nat) := none
  location : Option Nat := none
  deriving DecidableEq, Repr

/-- The UE's configuration with a PLMN subscription in SNPN access mode. -/
@[req "REQ-23501-5.30.2.3-005" "REQ-23501-5.30.2.3-006" "REQ-23501-5.30.2.3-007"
  "REQ-23501-5.30.2.3-008"]
structure UeLists where
  userPreferred : List Nat := []
  chPreferred : List Entry := []
  chGins : List Entry := []
  localized : List Entry := []
  localizedGins : List Entry := []
  deriving DecidableEq, Repr

@[req "REQ-23501-5.30.2.3-013" "REQ-23501-5.30.2.3-014"]
def valid (e : Entry) (t : Nat) : Bool := e.validity.all fun p => p.1 ≤ t && t < p.2

/-- Location assistance only says where to search, it restricts no area. -/
@[req "REQ-23501-5.30.2.3-001" "REQ-23501-5.30.2.3-015"]
def searchArea (e : Entry) (anywhere : List Nat) : List Nat :=
  match e.location with
  | some a => a :: anywhere.filter (· != a)
  | none => anywhere

theorem searchArea_no_restriction (e anywhere) (x : Nat) (h : x ∈ anywhere) :
    x ∈ searchArea e anywhere := by
  unfold searchArea
  cases e.location with
  | none => exact h
  | some a =>
    by_cases hx : x = a
    · simp [hx]
    · simp [hx, h]

/-- The Credentials Holder updates the lists by Steering of Roaming, after which
the UE may select again. -/
@[req "REQ-23501-5.30.2.3-002" "REQ-23501-5.30.2.3-016" "REQ-23501-5.30.2.3-017"]
def sorUpdate (_ : UeLists) (new : UeLists) : UeLists × Bool := (new, true)

/-! ## Clause 5.30.2.4: network selection -/

/-- Where a candidate SNPN stands, in selection order (smaller first). -/
structure Candidate where
  snpn : Nat
  allowed : Bool
  /-- Last registered or equivalent SNPN. -/
  lastRegistered : Bool
  subscribed : Bool
  broadcastsGins : List Nat
  deriving DecidableEq, Repr

/-- Selection order without localized services: last registered, subscribed,
user list, holder list, broadcast GIN of the holder list. -/
@[req "REQ-23501-5.30.2.4.2-005" "REQ-23501-5.30.2.4.2-006" "REQ-23501-5.30.2.4.2-007"
  "REQ-23501-5.30.2.4.2-008"]
def rank (l : UeLists) (c : Candidate) : Nat :=
  if c.lastRegistered then 0
  else if c.subscribed then 1
  else if l.userPreferred.contains c.snpn then 2
  else if (l.chPreferred.map Entry.id).contains c.snpn then 3
  else if c.broadcastsGins.any (l.chGins.map Entry.id).contains then 4
  else 5

@[req "REQ-23501-5.30.2.4.2-009" "REQ-23501-5.30.2.4.2-010"]
def select (l : UeLists) (cs : List Candidate) : Option Candidate :=
  Slicing.chooseByLoad (fun c => rank l c) (cs.filter (·.allowed))

/-- With localized services enabled they come first. -/
@[req "REQ-23501-5.30.2.4.1-001" "REQ-23501-5.30.2.4.2-001"]
def selectLocalized (l : UeLists) (cs : List Candidate) (t : Nat) : Option Candidate :=
  let loc := (l.localized.filter (valid · t)).map Entry.id
  (cs.find? fun c => c.allowed && loc.contains c.snpn).orElse fun _ => select l cs

/-- Reselection to a higher priority SNPN, periodically, and when a validity
condition changes. -/
@[req "REQ-23501-5.30.2.4.2-002" "REQ-23501-5.30.2.4.2-003" "REQ-23501-5.30.2.4.2-004"]
def shouldReselect (currentRank bestRank : Nat) (validityChanged : Bool) : Bool :=
  decide (bestRank < currentRank) || validityChanged

/-- At initial registration and Service Request the UE indicates the broadcast
PLMN ID and NID, which NG-RAN passes to the AMF. -/
@[req "REQ-23501-5.30.2.4.2-011" "REQ-23501-5.30.2.4.2-012" "REQ-23501-5.30.2.4.3-001"
  "REQ-23501-5.30.2.4.3-002"]
def forwardSelected (s : Snpn) : Nat × Nat := (s.plmn, s.nid)

/-! ## Clause 5.30.2.5: no subscription -/

inductive Rejection where
  | temporary
  | permanent
  deriving DecidableEq, Repr

/-- Without a subscription the UE is rejected so that it does not select the
SNPN again: temporarily for a self-assigned NID, else permanently. -/
@[req "REQ-23501-5.30.2.5-001" "REQ-23501-5.30.2.5-002"]
def rejectUnsubscribed : Assignment → Rejection
  | .selfAssigned => .temporary
  | _ => .permanent

theorem permanent_iff_coordinated (a) : rejectUnsubscribed a = .permanent ↔ a ≠ .selfAssigned := by
  cases a <;> simp [rejectUnsubscribed]

/-! ## Clauses 5.30.2.7, 5.30.2.8 and 5.30.2.11 to 5.30.2.13 -/

/-- Access to one network over the user plane of another, which takes the role
of untrusted non-3GPP access; the AMF indicates IMS voice support. -/
@[req "REQ-23501-5.30.2.7-001" "REQ-23501-5.30.2.7-002" "REQ-23501-5.30.2.8-001"
  "REQ-23501-5.30.2.8-002"]
structure Overlay where
  underlay : Nat
  overlay : Nat
  imsVoice : Bool
  deriving DecidableEq, Repr

/-- Equivalent SNPNs: the UE moves between them without network selection. -/
@[req "REQ-23501-5.30.2.11-001" "REQ-23501-5.30.2.11-002"]
def moveWithoutSelection (equivalent : List Nat) (target : Nat) : Bool := equivalent.contains target

/-- N3IWF selection in a visited country: each DNS record names a supporting
SNPN; no answer or no usable record stops the selection; emergency
registration failure tries another. -/
@[req "REQ-23501-5.30.2.12-001" "REQ-23501-5.30.2.12-005" "REQ-23501-5.30.2.12-004"
  "REQ-23501-5.30.2.12-007"]
def selectFromDns (records : Option (List Nat)) (usable : Nat → Bool) : Option Nat :=
  records.bind (List.find? usable)

theorem selectFromDns_no_answer (u) : selectFromDns none u = none := rfl

@[req "REQ-23501-5.30.2.12-002" "REQ-23501-5.30.2.12-006"]
def nextAfterFailure (records failed : List Nat) : Option Nat :=
  records.find? fun r => !failed.contains r

theorem nextAfterFailure_new (r f x) (h : nextAfterFailure r f = some x) : x ∉ f := by
  have := List.find?_some h
  simpa using this

/-- Onboarding N3IWF: the configured one in the UE's country, or direct access
to a reachable PVS. -/
@[req "REQ-23501-5.30.2.12-003" "REQ-23501-5.30.2.12-008"]
def onboardingAccess (inN3iwfCountry pvsReachable : Bool) : String :=
  if pvsReachable then "direct" else if inN3iwfCountry then "configured-n3iwf" else "dns"

/-- WLAN networks may advertise SNPNs with the related parameters; priorities
come from WLANSP rules. -/
@[req "REQ-23501-5.30.2.13-001" "REQ-23501-5.30.2.13-002" "REQ-23501-5.30.2.15-002"
  "REQ-23501-5.30.2.15-003"]
def wlanPriority (wlansp : List Nat) (network : Nat) : Nat := wlansp.idxOf network

/-- Non-5G-capable devices reach an SNPN through a trusted WLAN with a TWIF. -/
@[req "REQ-23501-5.30.2.15-001"]
def n5cwReachable (twif : Bool) : Bool := twif

end FiveGLean.TS23501.Npn
