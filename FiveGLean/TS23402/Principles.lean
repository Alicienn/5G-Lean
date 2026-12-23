/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23402.Basic

/-!
# TS 23.402 clauses 4.1, 4.3, 4.4, 6.1 and 7.1: mobility mechanisms and reference points

The protocols of the S2 and S5 reference points, the choice of the mobility
management mechanism and the principles of the S5 reference point.
-/

namespace FiveGLean.TS23402

open FiveGLean.Spec

/-! ## Reference points and protocols -/

/-- The non-3GPP and core reference points of this specification. -/
inductive RefPoint where
  | s2a | s2b | s2c | s5 | s8
  deriving DecidableEq, Repr

/-- The protocols supported on each reference point: PMIPv6, MIPv4 FA mode and GTP (trusted
WLAN) on S2a, PMIPv6 or GTP on S2b, DSMIPv6 on S2c. -/
@[req "REQ-23402-6.1.1-001" "REQ-23402-6.1.1-002" "REQ-23402-6.1.1-003" "REQ-23402-6.1.1-004"]
def s2aProtocols : List MobilityProtocol := [.pmipv6, .mipv4Fa, .gtp]

@[req "REQ-23402-6.1.2-001" "REQ-23402-6.1.2-002" "REQ-23402-7.1.2-001" "REQ-23402-7.1.2-002"]
def s2cProtocols : List MobilityProtocol := [.dsmipv6]

@[req "REQ-23402-7.1.1-001" "REQ-23402-7.1.1-002" "REQ-23402-7.1.1-003" "REQ-23402-4.4.1-004"]
def s2bProtocols : List MobilityProtocol := [.pmipv6, .gtp]

theorem s2c_is_dsmip_only : .pmipv6 ∉ s2cProtocols ∧ .gtp ∉ s2cProtocols := by decide

/-- Protocols of a reference point. -/
def protocolsOf : RefPoint → List MobilityProtocol
  | .s2a => s2aProtocols
  | .s2b => s2bProtocols
  | .s2c => s2cProtocols
  | .s5 | .s8 => [.pmipv6, .gtp]

/-- The GRE Key of each packet header identifies the UE's PDN connection, so that keys given to
two connections differ. -/
@[req "REQ-23402-4.4.1-007"]
def greKeyFor (assigned : List Nat) : Nat := assigned.foldr max 0 + 1

theorem greKey_unique (l : List Nat) : greKeyFor l ∉ l := by
  have key : ∀ x ∈ l, x ≤ l.foldr max 0 := by
    induction l with
    | nil => simp
    | cons a t ih =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih x hx) (Nat.le_max_right _ _)
  intro h
  have := key _ h
  simp [greKeyFor] at this
  omega

/-- An operator can configure a type of access, 3GPP or not, as the home link for client
Mobile IP. -/
@[req "REQ-23402-4.4.1-008"]
def isHomeLink (configured : Access) (current : Access) : Bool :=
  configured.is3gpp == current.is3gpp

/-! ## S5 principles (clause 4.4.2.1) -/

/-- S5 accepts a set of connections of one UE, given by APN and identity, when the identities
differ: several PDNs, and several connections to one APN, are all allowed. -/
@[req "REQ-23402-4.4.2.1-009" "REQ-23402-4.4.2.1-010" "REQ-23402-4.4.2.1-011"
  "REQ-23402-4.4.2.1-012"]
def s5Accepts (connections : List (Apn × Nat)) : Bool :=
  decide (connections.map (·.2)).Nodup

theorem same_apn_allowed : s5Accepts [("internet", 5), ("internet", 6), ("ims", 7)] = true := by
  decide

/-- S5 handles faults, and faults of large groups of mobiles can be identified and signalled
together. -/
@[req "REQ-23402-4.4.2.1-014" "REQ-23402-4.4.2.1-015"]
def faultedMobiles (mobiles : List (Nat × String)) (failedNode : String) : List Nat :=
  (mobiles.filter fun m => m.2 == failedNode).map (·.1)

theorem all_of_failed_node (ms : List (Nat × String)) (n : String) (i : Nat)
    (h : (i, n) ∈ ms) : i ∈ faultedMobiles ms n :=
  List.mem_map.2 ⟨(i, n), List.mem_filter.2 ⟨h, by simp⟩, rfl⟩

/-! ## The mobility management mechanism (clause 4.1.3) -/

/-- The mobility mechanisms a UE supports, as far as the network knows. -/
structure UeMobility where
  networkBased : Bool
  dsmipv6 : Bool
  mipv4 : Bool
  deriving DecidableEq, Repr

/-- The mechanism of inter access mobility. -/
inductive Mechanism where
  | networkBased | dsmipv6 | mipv4
  deriving DecidableEq, Repr

/-- IP address preservation uses network based mobility if the UE is known to support it, else
host based mobility with DSMIPv6 or MIPv4. -/
@[req "REQ-23402-4.1.3.2-001" "REQ-23402-4.1.3.2-002" "REQ-23402-4.1.3.2-004"]
def selectMechanism (ue : UeMobility) : Option Mechanism :=
  if ue.networkBased then some .networkBased
  else if ue.dsmipv6 then some .dsmipv6
  else if ue.mipv4 then some .mipv4
  else none

theorem selected_is_supported (u : UeMobility) (m : Mechanism) (h : selectMechanism u = some m) :
    (m = .networkBased → u.networkBased) ∧ (m = .dsmipv6 → u.dsmipv6) ∧
      (m = .mipv4 → u.mipv4) := by
  rcases u with ⟨n, d, v⟩
  cases n <;> cases d <;> cases v <;> cases m <;> simp_all [selectMechanism]

/-- Knowledge of the UE capability may be explicit at handover, or implicit, for DSMIPv6 from a
security association bootstrapped over the old access. -/
@[req "REQ-23402-4.1.3.2-003" "REQ-23402-4.1.3.2-005" "REQ-23402-4.1.3.2.3-001"]
def knownCapabilities (explicit_ : UeMobility) (bootstrappedS2c : Bool) : UeMobility :=
  { explicit_ with dsmipv6 := explicit_.dsmipv6 || bootstrappedS2c }

theorem bootstrap_implies_dsmip (u : UeMobility) : (knownCapabilities u true).dsmipv6 = true := by
  simp [knownCapabilities]

/-- The AAA server tells the trusted access or ePDG whether to give the UE a local address
(DSMIPv6 with care of address), use network based mobility, or give the MIPv4 FA address,
and the network tells an explicitly asking UE which mechanism was chosen. -/
inductive AaaIndication where
  | localAddress | networkBased | foreignAgentAddress
  deriving DecidableEq, Repr

@[req "REQ-23402-4.1.3.2-009"]
def aaaIndication : Mechanism → AaaIndication
  | .networkBased => .networkBased
  | .dsmipv6 => .localAddress
  | .mipv4 => .foreignAgentAddress

@[req "REQ-23402-4.1.3.2-006" "REQ-23402-4.1.3.2-007"]
theorem dsmip_uses_local_address : aaaIndication .dsmipv6 = .localAddress := rfl

@[req "REQ-23402-4.1.3.2-008"]
def notifyUe (explicitIndication : Bool) (m : Mechanism) : Option Mechanism :=
  if explicitIndication then some m else none

/-- On handover to 3GPP access the UE asks for address preservation by the request type
"handover". -/
@[req "REQ-23402-4.1.3.2.2-001"]
def attachRequestType (preserveAddress : Bool) : RequestType :=
  if preserveAddress then .handover else .initial

/-- Session continuity may be impossible when UE and network expect different IP mobility
mechanisms. -/
@[req "REQ-23402-4.1.3.1-001" "REQ-23402-4.1.3.1-002"]
def continuityPossible (ue network : List Mechanism) : Bool := ue.any network.contains

theorem mismatch_no_continuity : continuityPossible [.mipv4] [.dsmipv6] = false := by decide

/-- PDN GWs that connect to the same PDN support the same mobility protocols. -/
@[req "REQ-23402-4.1.0-002"]
def sameProtocols (gateways : List (List MobilityProtocol)) : Bool :=
  gateways.all fun g => gateways.all fun h => g.all h.contains

/-- The HSS indicator in the Charging Characteristics tells the BBERF in the HSGW not to
establish a gateway control session. -/
@[req "REQ-23402-4.1.1-004"]
def establishesGatewayControlSession (doNotEstablish : Option Bool) : Bool :=
  !doNotEstablish.getD false

/-! ## Non-seamless WLAN offload and MAPCON principles (clauses 4.1.5 and 4.8) -/

/-- An IP flow is offloaded to WLAN when user preference or operator policy selects it. -/
@[req "REQ-23402-4.1.5-002"]
def offloadFlow (userPreference operatorPolicy : Option Bool) : Bool :=
  userPreference.getD (operatorPolicy.getD false)

theorem user_preference_first (b : Bool) (p : Option Bool) : offloadFlow (some b) p = b := rfl

/-! ## Proxy Mobile IPv6 forwarding (clause 4.3.3) -/

/-- GTP on S2b encapsulates every end user IP packet. -/
@[req "REQ-23402-7.1.1-005"]
def gtpEncapsulate (teid : Nat) (packets : List (List UInt8)) : List (Nat × List UInt8) :=
  packets.map fun p => (teid, p)

theorem all_encapsulated (t : Nat) (ps : List (List UInt8)) :
    (gtpEncapsulate t ps).map (·.2) = ps := by
  simp [gtpEncapsulate, Function.comp_def]

end FiveGLean.TS23402
