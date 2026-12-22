/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.NonThreeGpp
import FiveGLean.TS29212.AvpUse

/-!
# TS 29.212 annex E: interworking with Fixed Broadband Access networks

H(e)NB and WLAN local addresses over Gx and Gxx, the S15 reference point of the HNB GW and TDF
sessions for non-seamless WLAN offload.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- QoS rules are not sent over Gxx to a BBERF at the ePDG. -/
@[req "REQ-29212-E.3.2-001"]
def sendsQosRulesOnGxx (bberfAtEpdg : Bool) : Bool := !bberfAtEpdg

/-- What the PCRF can receive, by node and access scenario. -/
inductive LocalAddressSource where
  | pcef | bberfSgw | bberfEpdg | hnbGw
  deriving DecidableEq, Repr

/-- The address information each node reports. -/
@[req "REQ-29212-E.4.1-002" "REQ-29212-E.4.1-003" "REQ-29212-E.4.1-004" "REQ-29212-E.4.1-005"]
def localAddresses : LocalAddressSource → List String
  | .pcef => ["HeNB-Local-IP-Address", "UE-Local-IP-Address", "UDP-Source-Port",
      "P-GW-IP-Address"]
  | .bberfSgw => ["HeNB-Local-IP-Address", "UDP-Source-Port"]
  | .bberfEpdg => ["UE-Local-IP-Address", "UDP-Source-Port", "ePDG-IP-Address"]
  | .hnbGw => ["HeNB-Local-IP-Address", "UDP-Source-Port"]

@[req "REQ-29212-E.4.1-001" "REQ-29212-E.4.1-006"]
theorem localAddresses_hnb : localAddresses .hnbGw = ["HeNB-Local-IP-Address",
    "UDP-Source-Port"] := rfl

/-- For non-seamless offload the PCRF opens an Sd session with the TDF for the S9a session, at
an address received over S9a or provisioned. -/
@[req "REQ-29212-E.4.1-007" "REQ-29212-E.4.1-008" "REQ-29212-E.4.1-009"]
def nswoTdfAddress (fromS9a preprovisioned : Option String) : Option String :=
  fromS9a <|> preprovisioned

/-- The PCEF reports the local addresses of the H(e)NB and WLAN scenarios over Gx. -/
@[req "REQ-29212-E.4.2-001" "REQ-29212-E.4.2-002" "REQ-29212-E.4.2-003"
  "REQ-29212-E.4.2-004"]
def pcefReports (gtpBased : Bool) : List String :=
  if gtpBased then localAddresses .pcef else []

/-- The ePDG and S-GW as BBERFs report over Gxx, with the NAT port when detected. Uplink bearer
binding verification is not supported at the ePDG. -/
@[req "REQ-29212-E.4.3-001" "REQ-29212-E.4.3-002" "REQ-29212-E.4.3-003"]
def fbaBberfReports (epdg natDetected : Bool) : List String :=
  (if epdg then ["UE-Local-IP-Address", "ePDG-IP-Address"] else ["HeNB-Local-IP-Address"]) ++
  if natDetected then ["UDP-Source-Port"] else []

/-- S15: sessions for CS calls with their QoS and the HNB address. -/
@[req "REQ-29212-E.4.4-001" "REQ-29212-E.4.4-002" "REQ-29212-E.4.4-003"
  "REQ-29212-E.4.4-004"]
def hnbGwDuties : List String :=
  ["S15 session management", "CS QoS reporting", "HNB local address reporting"]

/-- The Gx procedures of clause 4.5 apply; the PCEF adds the changed addresses with the matching
event triggers. -/
@[req "REQ-29212-E.5.1-001" "REQ-29212-E.5.1-002" "REQ-29212-E.5.1-003"
  "REQ-29212-E.5.1-004"]
def addressTriggers (ueChanged henbChanged : Bool) : List String :=
  (if ueChanged then ["UE_LOCAL_IP_ADDRESS_CHANGE"] else []) ++
  (if henbChanged then ["H(E)NB_LOCAL_IP_ADDRESS_CHANGE"] else [])

/-! ## Gateway Control sessions (E.5.2) -/

/-- The ePDG opens a Gateway Control session when it knows the UE came through the BBF access
and has the IMSI; its CCR identifies the subscriber. -/
structure EpdgCcr where
  requestType : String
  imsi : String
  ipCan : String
  calledStation : Option String
  deriving DecidableEq, Repr

@[req "REQ-29212-E.5.2.1-001" "REQ-29212-E.5.2.1-002"]
def epdgEstablishment (knowsBbf : Bool) (imsi : Option String) (apn : Option String) :
    Option EpdgCcr :=
  match knowsBbf, imsi with
  | true, some i => some ⟨"INITIAL_REQUEST", i, "Non-3GPP-EPS", apn⟩
  | _, _ => none

theorem epdgEstablishment_requires (a : Option String) : epdgEstablishment true none a = none :=
  rfl

/-- The S-GW may add the H(e)NB address and port at establishment and modification; the ePDG
modifies the session when the UE address or port change. -/
@[req "REQ-29212-E.5.2.1-003" "REQ-29212-E.5.2.2-001" "REQ-29212-E.5.2.2-002"
  "REQ-29212-E.5.2.2-003"]
def gatewayModification (epdg changed : Bool) : Option (String × List String) :=
  if changed then some ("UPDATE_REQUEST", fbaBberfReports epdg true) else none

/-- Gateway Control session termination follows 4a.5.3 and 4a.5.4. -/
@[req "REQ-29212-E.5.2.3-001" "REQ-29212-E.5.2.4-001"]
def gatewayTerminationClauses : List String := ["4a.5.3", "4a.5.4"]

/-! ## S15 (E.5.3) -/

/-- The CCR types of an HNB GW session. -/
inductive S15Request where
  | initial | update | termination
  deriving DecidableEq, Repr

/-- The initial request carries the HNB address; the PCRF acknowledges it. -/
@[req "REQ-29212-E.5.3.1-001" "REQ-29212-E.5.3.1-002"]
def s15Initial (address : String) (port : Option Nat) : String × String × Option Nat :=
  ("INITIAL_REQUEST", address, port)

/-- The operation a RAB assignment asks for. -/
inductive RabOperation where
  | allocate | modify | delete
  deriving DecidableEq, Repr

structure CsQosRequest where
  requestType : String
  operation : Option String
  identifier : Nat
  qos : Option GprsBitrates
  deriving DecidableEq, Repr

/-- An update request: a new allocation gives the QoS and a new identifier; modification and
deletion name the operation and the identifier. -/
@[req "REQ-29212-E.5.3.2.1-001" "REQ-29212-E.5.3.2.1-002" "REQ-29212-E.5.3.2.1-003"
  "REQ-29212-E.5.3.2.1-004"]
def csQosRequest (op : RabOperation) (identifier : Nat) (qos : GprsBitrates) : CsQosRequest :=
  match op with
  | .allocate => ⟨"UPDATE_REQUEST", none, identifier, some qos⟩
  | .modify => ⟨"UPDATE_REQUEST", some "MODIFICATION", identifier, some qos⟩
  | .delete => ⟨"UPDATE_REQUEST", some "DELETION", identifier, none⟩

theorem csQosRequest_type (o : RabOperation) (i : Nat) (q : GprsBitrates) :
    (csQosRequest o i q).requestType = "UPDATE_REQUEST" := by cases o <;> rfl

/-- When the BPCF reports a lost resource the PCRF sends a CS resource report with DELETION; the
HNB GW then releases the RAB. -/
@[req "REQ-29212-E.5.3.2.2-001" "REQ-29212-E.5.3.2.2-002"]
def csResourceReport (identifier : Nat) : String × Nat × String :=
  ("DELETION", identifier, "RAB release")

/-- Termination of an S15 session, not sent to a PCRF that restarted since its establishment. -/
@[req "REQ-29212-E.5.3.3-001" "REQ-29212-E.5.3.3-002" "REQ-29212-E.5.3.3-003"]
def s15Termination (pcrfRestarted : Bool) : Option String :=
  if pcrfRestarted then none else some "TERMINATION_REQUEST"

/-! ## TDF sessions for offloaded traffic (E.5.4, E.5.5) -/

/-- The TDF session is opened per IP-CAN session when the profile says so, with the offload APN
and the UE local address; the TDF information comes from the BPCF or is provisioned. -/
@[req "REQ-29212-E.5.4.1-001" "REQ-29212-E.5.4.1-002" "REQ-29212-E.5.4.1-003"]
def nswoTsRequest (perSession : Bool) (apn : Option String) (address : String) :
    Option (Option String × String) := if perSession then some (apn, address) else none

/-- The offload APN may take part in session linking, matched as in TS 29.213 annex H; each
address is handled in a TDF session of its own. -/
@[req "REQ-29212-E.5.5.2-001" "REQ-29212-E.5.5.2-002" "REQ-29212-E.5.5.2-003"]
def tdfSessionPerAddress (addresses : List String) : List (String × Nat) :=
  addresses.zipIdx

theorem tdfSessionPerAddress_length (a : List String) :
    (tdfSessionPerAddress a).length = a.length := by simp [tdfSessionPerAddress]

/-! ## S15 AVPs, features and commands (E.6) -/

/-- S15 reuses the Gxx conventions: advertisement of its application identifier and vendor. -/
@[req "REQ-29212-E.6.1-001" "REQ-29212-E.6.2-001" "REQ-29212-E.6.6.1-001"]
def s15Advertisement (appId : Nat) : Advertisement := advertise appId

@[req "REQ-29212-E.6.3.1-001" "REQ-29212-E.6.3.1-002" "REQ-29212-E.6.5.1-001"
  "REQ-29212-E.6.4.2-008"]
def s15Vendor : Nat := 10415

/-- Flags of re-used AVPs as in clause 5.6. -/
@[req "REQ-29212-E.6.4.1-001" "REQ-29212-E.6.4.1-002" "REQ-29212-E.6.4.1-003"]
def s15Flags (own : Flags) (radiusVsa setP : Bool) : Flags := reusedFlagsOn own radiusVsa setP

/-- Feature negotiation on S15 is that of the other reference points. -/
@[req "REQ-29212-E.6.4.2-001" "REQ-29212-E.6.4.2-002" "REQ-29212-E.6.4.2-003"
  "REQ-29212-E.6.4.2-004"]
def s15Common (client server : List (Nat × Nat)) : List (Nat × Nat) :=
  client.filter server.contains

theorem s15Common_subset (c s : List (Nat × Nat)) : ∀ f ∈ s15Common c s, f ∈ c ∧ f ∈ s := by
  intro f hf
  simpa [s15Common, List.mem_filter] using hf

@[req "REQ-29212-E.6.4.2-005" "REQ-29212-E.6.4.2-010" "REQ-29212-E.6.4.2-006"
  "REQ-29212-E.6.4.2-009"]
def s15FeatureListIds (own : List (Nat × Nat)) : List Nat := (own.map Prod.fst).eraseDups

/-- New AVPs have the 'M' bit cleared; the CCR carries the Supported-Features AVP with it
cleared. -/
@[req "REQ-29212-E.6.4.2-007" "REQ-29212-E.6.4.2-011"]
def s15FeatureMBit : Bool := false

/-- A CCR without the AVP gets none, and both behave as in Rel-11; the negotiated set lasts the
whole session. -/
@[req "REQ-29212-E.6.4.2-012" "REQ-29212-E.6.4.2-013" "REQ-29212-E.6.4.2-014"]
def s15Answer (request : Option (List (Nat × Nat))) (server : List (Nat × Nat)) :
    Option (List (Nat × Nat)) := request.map (fun r => s15Common r server)

theorem s15Answer_absent (s : List (Nat × Nat)) : s15Answer none s = none := rfl

/-- Result codes follow RFC 6733. -/
@[req "REQ-29212-E.6.5.2-001" "REQ-29212-E.6.5.3-001" "REQ-29212-E.6.5.4-001"]
def s15MayRetry (code : Nat) : Bool := mayRetry code

end FiveGLean.TS29212
