/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29561.DnAuth

/-!
# TS 29.561 clauses 12.1, 12.4, 12.6, 17.1 and 17.4: Diameter on N6

The capabilities the two peers advertise, the negotiation of supported features
(`only_common_features`: whatever is sent after the negotiation only uses features both peers
have) and the N6 specific AVPs of each command.
-/

namespace FiveGLean.TS29561

open FiveGLean.Spec

/-! ## Capabilities exchange -/

/-- A Vendor-Specific-Application-Id AVP. -/
structure VendorApp where
  vendorId : Nat
  authApp : Option Nat
  acctApp : Option Nat
  deriving DecidableEq, Repr

/-- The applications advertised in the Capabilities-Exchange-Request and Answer: NASREQ (1) and
EAP (5) for authentication, with the 3GPP Vendor-Id. -/
@[req "REQ-29561-12.1.1-004" "REQ-29561-12.1.1-036" "REQ-29561-17.1.2-004"]
def authCapabilities : List VendorApp := [⟨10415, some 1, none⟩, ⟨10415, some 5, none⟩]

/-- The Diameter base accounting application is 3. -/
@[req "REQ-29561-12.1.2-002"]
def acctCapabilities (advertise : Bool) : List VendorApp :=
  if advertise then [⟨10415, none, some 3⟩] else []

theorem auth_capabilities_are_3gpp : ∀ a ∈ authCapabilities, a.vendorId = 10415 := by
  simp [authCapabilities]

/-- Both peers must advertise the applications. -/
def commonAuthApps (a b : List VendorApp) : List Nat :=
  (a.filterMap (·.authApp)).filter (fun x => (b.filterMap (·.authApp)).contains x)

theorem capabilities_interwork : commonAuthApps authCapabilities authCapabilities = [1, 5] := rfl

/-! ## Supported features -/

/-- A feature in a feature list: the Vendor-Id, the Feature-List-ID and the bit. -/
structure Feature where
  vendor : Nat
  listId : Nat
  bit : Nat
  deriving DecidableEq, Repr

/-- Features defined by 3GPP carry the 3GPP vendor id, and the Feature-List-ID tells the lists
apart. -/
@[req "REQ-29561-12.4.1-008" "REQ-29561-12.4.1-009" "REQ-29561-17.4.2-008"
  "REQ-29561-17.4.2-009"]
def feature (listId bit : Nat) : Feature := ⟨10415, listId, bit⟩

theorem lists_differ (l1 l2 b : Nat) (h : l1 ≠ l2) : feature l1 b ≠ feature l2 b := by
  simp [feature, h]

/-- The first request of a session says what the client supports. A client with no feature
beyond the base may leave the AVP out. -/
@[req "REQ-29561-12.4.1-001" "REQ-29561-17.4.2-001" "REQ-29561-12.4.1-006"
  "REQ-29561-17.4.2-006"]
def firstRequest (client : List Feature) : Option (List Feature) :=
  if client.isEmpty then none else some client

/-- The first answer holds what the server has in common with the client, which it then
supports for the whole session. -/
@[req "REQ-29561-12.4.1-002" "REQ-29561-17.4.2-002"]
def negotiate (client server : List Feature) : List Feature := client.filter (server.contains ·)

theorem negotiated_common (c s : List Feature) (f : Feature) (h : f ∈ negotiate c s) :
    f ∈ c ∧ f ∈ s := by
  simp [negotiate] at h
  exact h

/-- The session state after the first exchange: it keeps the common set for its lifetime. -/
structure FeatureSession where
  common : List Feature
  deriving DecidableEq, Repr

@[req "REQ-29561-12.4.1-011" "REQ-29561-17.4.2-011"]
def openSession (client server : List Feature) : FeatureSession := ⟨negotiate client server⟩

/-- A later message is built with the features of the session only. -/
@[req "REQ-29561-12.4.1-003" "REQ-29561-12.4.1-004" "REQ-29561-17.4.2-003"
  "REQ-29561-17.4.2-004"]
def buildMessage (s : FeatureSession) (wanted : List Feature) : List Feature :=
  wanted.filter (s.common.contains ·)

/-- **No unadvertised feature** is ever used in a command of the session. -/
theorem only_common_features (c s wanted : List Feature) (f : Feature)
    (h : f ∈ buildMessage (openSession c s) wanted) : f ∈ c ∧ f ∈ s := by
  simp [buildMessage] at h
  exact negotiated_common c s f (by simpa [openSession] using h.2)

/-- The discovery of features and its errors follow clause 7.2.1 of TS 29.229, as on Cx. -/
@[req "REQ-29561-12.4.1-005" "REQ-29561-12.4.1-010" "REQ-29561-17.4.2-005"
  "REQ-29561-17.4.2-010"]
def discoveryReference (initialRequest : Bool) : Option String :=
  if initialRequest then some "TS 29.229 clause 7.2.1" else none

/-- An AVP added for a feature has the M bit cleared and is not mandatory in the command
ABNF. -/
structure FeatureAvp where
  mBit : Bool
  mandatoryInAbnf : Bool
  deriving DecidableEq, Repr

@[req "REQ-29561-12.4.1-007" "REQ-29561-17.4.2-007"]
def FeatureAvp.valid (a : FeatureAvp) : Bool := !a.mBit && !a.mandatoryInAbnf

/-! ## N6 commands -/

inductive Command where
  | aar
  | aaa
  | acr
  | aca
  | der
  | dea
  | other
  deriving DecidableEq, Repr

/-- The N6 specific AVPs and the commands they may be in. -/
inductive N6Avp where
  | nai
  | nid
  | sessionSnssai
  | sessionId
  | dnai
  | rsn
  | sessionPairId
  | poolInfo
  | ueMac
  | twanId
  | tnapId
  | hfcNodeId
  | gli
  | lineType
  | ueLocalIp
  | sourcePort
  | acctApplicationId
  | supportedFeatures
  deriving DecidableEq, Repr

/-- Which AVPs a command may hold. -/
@[req "REQ-29561-12.6.1-001" "REQ-29561-12.6.1-002" "REQ-29561-12.6.1-003"
  "REQ-29561-12.6.1-004"]
def allowedIn (a : N6Avp) (c : Command) : Bool :=
  match a with
  | .nai | .nid | .sessionSnssai | .sessionId => c == .aar || c == .acr
  | .dnai | .rsn | .sessionPairId => c == .acr
  | .poolInfo => c == .aar || c == .aaa || c == .acr
  | .ueMac => c == .aar || c == .acr
  | .twanId | .tnapId | .hfcNodeId | .gli | .lineType | .ueLocalIp | .sourcePort =>
    c == .aar || c == .acr
  | .acctApplicationId => c == .acr || c == .aca
  | .supportedFeatures => c == .acr || c == .aca || c == .aar || c == .aaa

/-- How many instances of an AVP a command may hold (`none`: any number). -/
@[req "REQ-29561-12.6.1-005" "REQ-29561-12.6.1-006" "REQ-29561-12.6.1-009"]
def maxInstances (a : N6Avp) (c : Command) : Option Nat :=
  if a = .poolInfo ∧ (c = .aaa ∨ c = .acr) then some 2
  else if a = .poolInfo ∨ a = .ueMac ∨ a = .supportedFeatures then none
  else some 1

theorem pool_bounds :
    maxInstances .poolInfo .aar = none ∧ maxInstances .poolInfo .aaa = some 2 ∧
      maxInstances .poolInfo .acr = some 2 := by decide

/-- Accounting requests and answers carry the Acct-Application-Id. -/
@[req "REQ-29561-12.6.1-007" "REQ-29561-12.6.1-008"]
theorem acct_app_in_accounting :
    allowedIn .acctApplicationId .acr = true ∧ allowedIn .acctApplicationId .aca = true ∧
      allowedIn .nid .acr = true ∧ allowedIn .gli .aar = true := ⟨rfl, rfl, rfl, rfl⟩

/-- Other valid AVPs of the DER, DEA, ACR and ACA commands are ignored for N6 (or handled as
their own specifications say). -/
@[req "REQ-29561-12.6.2-001" "REQ-29561-12.6.3-001" "REQ-29561-12.6.4-001"
  "REQ-29561-12.6.5-001"]
def relevantAvps (n6 : List Nat) (received : List (Nat × List UInt8)) :
    List (Nat × List UInt8) :=
  received.filter (fun a => n6.contains a.1)

theorem irrelevant_ignored (n6 : List Nat) (l : List (Nat × List UInt8)) (x : Nat × List UInt8)
    (h : x.1 ∉ n6) : x ∉ relevantAvps n6 l := by
  simp [relevantAvps, h]

/-- The one N6 specific Experimental-Result-Code, in an Experimental-Result AVP with the 3GPP
vendor id: the QoS flow or PDU session has been deleted. -/
def qosFlowDeletionIndication : Nat × Nat := (10415, 2421)

end FiveGLean.TS29561
