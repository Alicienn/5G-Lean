/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.554 clauses 10.5 to 10.8 and 11.4 to 11.7: XML bodies and their parameters

The XML encoding itself (W3C XML Schema) is outside the model. What is modelled is which
documents a body may carry and the rules on their parameters.
-/

namespace FiveGLean.TS24554.Xml

/-! ## PC3a, PC8 and PC3ach documents -/

/-- Documents of `application/vnd.3gpp-prose-pc3a+xml`. -/
inductive Pc3a where
  | discoveryRequest | discoveryResponse | matchReport | matchReportAck
  | discoveryUpdateRequest | discoveryUpdateResponse | announcingAlertRequest
  | announcingAlertResponse | pkmfAddressRequest | pkmfAddressResponse
  | securityMaterialRequest | securityMaterialResponse
  deriving Repr, DecidableEq

def Pc3a.name : Pc3a → String
  | .discoveryRequest => "DISCOVERY_REQUEST" | .discoveryResponse => "DISCOVERY_RESPONSE"
  | .matchReport => "MATCH_REPORT" | .matchReportAck => "MATCH_REPORT_ACK"
  | .discoveryUpdateRequest => "DISCOVERY_UPDATE_REQUEST"
  | .discoveryUpdateResponse => "DISCOVERY_UPDATE_RESPONSE"
  | .announcingAlertRequest => "ANNOUNCING_ALERT_REQUEST"
  | .announcingAlertResponse => "ANNOUNCING_ALERT_RESPONSE"
  | .pkmfAddressRequest => "PROSE_5GPKMF_ADDRESS_REQUEST"
  | .pkmfAddressResponse => "PROSE_5GPKMF_ADDRESS_RESPONSE"
  | .securityMaterialRequest => "PROSE_SECURITY_MATERIAL_REQUEST"
  | .securityMaterialResponse => "PROSE_SECURITY_MATERIAL_RESPONSE"

@[req "REQ-24554-10.5.2-001" "REQ-24554-10.5.2-002" "REQ-24554-10.5.2-003"
  "REQ-24554-10.5.2-004"]
def pc3aDiscovery : List Pc3a :=
  [.discoveryRequest, .discoveryResponse, .matchReport]

@[req "REQ-24554-10.5.2-005" "REQ-24554-10.5.2-006" "REQ-24554-10.5.2-007"
  "REQ-24554-10.5.2-008"]
def pc3aUpdates : List Pc3a :=
  [.matchReportAck, .discoveryUpdateRequest, .discoveryUpdateResponse, .announcingAlertRequest]

@[req "REQ-24554-10.5.2-009" "REQ-24554-10.5.2-010" "REQ-24554-10.5.2-011"
  "REQ-24554-10.5.2-012"]
def pc3aKeys : List Pc3a :=
  [.announcingAlertResponse, .pkmfAddressRequest, .pkmfAddressResponse, .securityMaterialRequest]

/-- Every document the body of a PC3a message may carry. -/
@[req "REQ-24554-10.5.2-013" "REQ-24554-10.5.3-001"]
def pc3aDocuments : List Pc3a :=
  pc3aDiscovery ++ pc3aUpdates ++ pc3aKeys ++ [.securityMaterialResponse]

theorem pc3aDocuments_complete (d : Pc3a) : d ∈ pc3aDocuments := by cases d <;> decide

inductive Pc8 where
  | securityParamRequest | securityParamResponse | prukRequest | prukResponse
  | keyRequest | keyResponse
  deriving Repr, DecidableEq

@[req "REQ-24554-10.6.2-001" "REQ-24554-10.6.2-002" "REQ-24554-10.6.2-003"
  "REQ-24554-10.6.2-004"]
def pc8Parameters : List Pc8 := [.securityParamRequest, .securityParamResponse, .prukRequest]

@[req "REQ-24554-10.6.2-005" "REQ-24554-10.6.2-006" "REQ-24554-10.6.2-007"
  "REQ-24554-10.6.3-001"]
def pc8Documents : List Pc8 := pc8Parameters ++ [.prukResponse, .keyRequest, .keyResponse]

theorem pc8Documents_complete (d : Pc8) : d ∈ pc8Documents := by cases d <;> decide

inductive Pc3ach where
  | usageReportList | usageReportListResponse
  deriving Repr, DecidableEq

@[req "REQ-24554-10.7.2-001" "REQ-24554-10.7.2-002" "REQ-24554-10.7.2-003"]
def pc3achDocuments : List Pc3ach := [.usageReportList, .usageReportListResponse]

/-! ## MANET message header (10.8) -/

/-- The header of the MANET message, following RFC 5444 with the 3GPP adaptations: the
`<msg-hop-limit>` and `<msg-hop-count>` fields are absent. -/
structure ManetHeader where
  msgType : UInt8
  hasHopLimit : Bool
  hasHopCount : Bool
  deriving Repr, DecidableEq

@[req "REQ-24554-10.8.2.1-001" "REQ-24554-10.8.2.1-002" "REQ-24554-10.8.2.1-003"]
def ManetHeader.Ok (h : ManetHeader) : Bool :=
  h.msgType == 240 && !h.hasHopLimit && !h.hasHopCount

/-- Security TLVs and address blocks follow NHDP and OLSRv2 (RFC 6130, RFC 7181): they are
left to the parameter `rfcBody`. -/
@[req "REQ-24554-10.8.1-001"]
structure ManetMessage where
  header : ManetHeader
  rfcBody : List UInt8

/-! ## Parameters (11.1, 11.4 to 11.7) -/

/-- The value part of a type 6 IE container should be used when the optional type 6 IEs
would exhaust the IEI values. -/
@[req "REQ-24554-11.1-001"]
def useContainer (type6Count freeIeis : Nat) : Bool := decide (freeIeis < type6Count)

/-- Documents conform to W3C XML Schema datatypes; validation is external. -/
@[req "REQ-24554-11.4.1-001" "REQ-24554-11.6.1-001" "REQ-24554-11.7.1-001"]
structure SchemaValidator where
  valid : String → Bool

/-- A counter from which each new request takes a new transaction identifier. -/
structure TransactionCounter where
  next : Nat
  issued : List Nat
  fresh : ∀ n ∈ issued, n < next

@[req "REQ-24554-11.4.2.1-001" "REQ-24554-11.4.2.21-001" "REQ-24554-11.6.2.1-001"
  "REQ-24554-11.7.2.1-001"]
def TransactionCounter.allocate (c : TransactionCounter) : Nat × TransactionCounter :=
  (c.next, ⟨c.next + 1, c.next :: c.issued, by
    intro n hn
    rcases List.mem_cons.1 hn with rfl | h
    · omega
    · have := c.fresh n h; omega⟩)

theorem TransactionCounter.allocate_new (c : TransactionCounter) : c.allocate.1 ∉ c.issued := by
  intro h
  exact absurd (c.fresh _ h) (Nat.lt_irrefl _)

/-- A PLMN ID, qualified by a NID in the case of a stand-alone non-public network. -/
@[req "REQ-24554-11.4.2.4-001" "REQ-24554-11.4.2.6-001"]
structure NetworkId where
  plmn : List UInt8
  nid : Option (List UInt8)
  deriving Repr, DecidableEq

/-- A filter with its masks and time to live (T5064, T5066); several masks are allowed. -/
structure DiscoveryFilter where
  masks : List (List UInt8)
  expiresAt : Nat
  deriving Repr, DecidableEq

@[req "REQ-24554-11.4.2.9-001" "REQ-24554-11.4.2.9-002" "REQ-24554-11.4.2.30-001"
  "REQ-24554-11.4.2.30-002"]
def DiscoveryFilter.usable (f : DiscoveryFilter) (now : Nat) : Bool :=
  !f.masks.isEmpty && decide (now < f.expiresAt)

theorem DiscoveryFilter.expired (f : DiscoveryFilter) (now : Nat) (h : f.expiresAt ≤ now) :
    f.usable now = false := by
  simp [DiscoveryFilter.usable]; omega

@[req "REQ-24554-11.4.2.36-001"]
structure QueryFilter where
  masks : List (List UInt8)

/-- The requested timer is zero when the UE wants to stop announcing before the timer
expires. -/
@[req "REQ-24554-11.4.2.20-001" "REQ-24554-11.4.2.20-002"]
def requestedTimer (stopAnnouncing : Bool) (minutes : Nat) : Nat :=
  if stopAnnouncing then 0 else minutes

/-- The contents of an update info parameter. -/
inductive UpdateInfo where
  | restrictedCode (code : List UInt8) (validityT5062 : Nat)
  | restrictedFilters (filters : List DiscoveryFilter)
  | applicationCode (code : List UInt8) (validityT5060 : Nat)
  | openFilters (filters : List DiscoveryFilter)

@[req "REQ-24554-11.4.2.22-001" "REQ-24554-11.4.2.22-002" "REQ-24554-11.4.2.22-003"
  "REQ-24554-11.4.2.22-004"]
def restrictedUpdate (code : List UInt8) (t : Nat) : UpdateInfo := .restrictedCode code t

@[req "REQ-24554-11.4.2.22-005" "REQ-24554-11.4.2.22-006" "REQ-24554-11.4.2.22-007"
  "REQ-24554-11.4.2.22-008"]
def openUpdate (code : List UInt8) (t : Nat) : UpdateInfo := .applicationCode code t

/-- Filter updates carry one or more filters. -/
@[req "REQ-24554-11.4.2.22-009" "REQ-24554-11.4.2.22-010" "REQ-24554-11.4.2.22-011"]
def UpdateInfo.Ok : UpdateInfo → Bool
  | .restrictedFilters fs | .openFilters fs => !fs.isEmpty
  | _ => true

/-- A suffix range: both ends have the same length. -/
@[req "REQ-24554-11.4.2.28-001" "REQ-24554-11.4.2.47-001"]
structure SuffixRange where
  first : List UInt8
  last : List UInt8
  sameLength : first.length = last.length

/-- With the DUIK provided separately, the restricted code security material carries no
DUIK. -/
@[req "REQ-24554-11.4.2.33-001"]
def securityMaterialOk (separateDuik materialHasDuik : Bool) : Bool :=
  !(separateDuik && materialHasDuik)

/-- PKMF address lists: the IPv4 and IPv6 addresses and the FQDN coded as in TS 23.003
clause 28.3.2.1. -/
@[req "REQ-24554-11.4.2.53-001" "REQ-24554-11.4.2.53-002" "REQ-24554-11.4.2.53-003"]
structure PkmfAddress where
  ipv4 : List { l : List UInt8 // l.length = 4 }
  ipv6 : List { l : List UInt8 // l.length = 16 }
  fqdn : Option String

end FiveGLean.TS24554.Xml
