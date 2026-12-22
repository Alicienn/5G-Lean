/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Snpn

/-!
# TS 33.501 annexes M, N, O, Q and S: integrated access and backhaul, redundant
transmission, 5G capable devices behind wireline access, positioning and
non-seamless WLAN offload
-/

namespace FiveGLean.TS33501

/-! ## Integrated access and backhaul (annex M) -/

/-- What the IAB-node, the donor and the 5GC support. -/
structure IabSecurity where
  nodeNas : Bool
  nodeRrc : Bool
  mutualAuth : Bool
  donorRrc : Bool
  coreNas : Bool
  coreMutualAuth : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-M.2.1-001" "REQ-33501-M.2.1-002" "REQ-33501-M.2.1-003"]
def IabSecurity.nodeConforms (x : IabSecurity) : Bool := x.nodeNas && x.nodeRrc && x.mutualAuth

@[req "REQ-33501-M.2.2-001"]
def IabSecurity.donorConforms (x : IabSecurity) : Bool := x.donorRrc

@[req "REQ-33501-M.2.3-001" "REQ-33501-M.2.3-002"]
def IabSecurity.coreConforms (x : IabSecurity) : Bool := x.coreNas && x.coreMutualAuth

/-- The node authenticates as a UE; the 5GC authorizes it as a gNB-DU. -/
@[req "REQ-33501-M.2.3-003"]
def iabNodeOperates (authenticated authorized : Bool) : Bool := authenticated && authorized

@[req "REQ-33501-M.3.2-001" "REQ-33501-M.3.2-002"]
def iabAuthorizer : String := "5GC, as described in TS 23.501"

/-- IKEv2 with a pre-shared key on F1, identified by a PSK ID or, with the
dynamic key K_IAB (A.23), by the node's DU IP address. -/
inductive IkeIdentity where
  | keyId (pskId : String)
  | ipAddress (du : String)
  deriving DecidableEq, Repr

@[req "REQ-33501-M.3.3.2-001" "REQ-33501-M.3.3.2-002" "REQ-33501-M.3.3.2-003" "REQ-33501-M.3.3.2-004"]
def iabIkeIdentity (dynamicPsk : Bool) (pskId duAddress : String) : IkeIdentity :=
  if dynamicPsk then .ipAddress duAddress else .keyId pskId

/-- The donor finds the security context by the DU address and uses K_IAB; with
separated CU-CP and CU-UP each gets its own key. -/
@[req "REQ-33501-M.3.3.2-005" "REQ-33501-M.3.3.2-006" "REQ-33501-M.3.3.2-007"]
def iabContext (contexts : List (String × List UInt8)) (duAddress : String) :
    Option (List UInt8) := contexts.lookup duAddress

@[req "REQ-33501-M.3.3.2-008" "REQ-33501-M.3.3.2-009" "REQ-33501-M.3.3.2-010"]
def iabKeys (derive : String → List UInt8) (cpAddress upAddress : String) :
    List UInt8 × List UInt8 := (derive cpAddress, derive upAddress)

@[req "REQ-33501-M.4-001"]
def iabManagementProtection (viaPduSession : Bool) : String :=
  if viaPduSession then "UP security, clause 6.6" else "operator means"

/-- Topology adaptation may move the tunnel with MOBIKE, or set up new SAs with
the stored key in transport mode. -/
@[req "REQ-33501-M.5-001" "REQ-33501-M.5-002"]
def iabMigration (tunnelMode : Bool) : String := if tunnelMode then "MOBIKE" else "new IKEv2"

/-! ## Redundant user plane transmission (annex N) -/

structure RedundantPolicy where
  integrity : UInt8
  confidentiality : UInt8
  deriving DecidableEq, Repr

/-- Both redundant sessions have the same policy. -/
@[req "REQ-33501-N.2.2.2-001" "REQ-33501-N.2.2.2-002" "REQ-33501-N.2.2.2-003"]
def redundantPoliciesOk (first second : RedundantPolicy) : Bool := first == second

/-- The MN picks an SN whose capabilities satisfy the policy. -/
@[req "REQ-33501-N.2.2.2-004" "REQ-33501-N.2.2.2-005"]
def selectSn (supportsUpIntegrity : String → Bool) (integrityRequired : Bool)
    (candidates : List String) : Option String :=
  candidates.find? fun sn => !integrityRequired || supportsUpIntegrity sn

theorem selected_sn_capable (s : String → Bool) (l : List String) (sn : String)
    (h : selectSn s true l = some sn) : s sn = true := by
  simpa using List.find?_some h

/-- The MN decides the activation, remembers what it applied to the first session
and imposes the same on the SN for the second. -/
@[req "REQ-33501-N.2.2.2-006" "REQ-33501-N.2.2.2-009" "REQ-33501-N.2.2.2-010" "REQ-33501-N.2.2.2-011"]
def redundantSnActivation (appliedOnFirst : Bool × Bool) : Bool × Bool := appliedOnFirst

@[req "REQ-33501-N.2.2.2-012" "REQ-33501-N.2.2.2-007" "REQ-33501-N.2.2.2-008"]
theorem both_sessions_same (a : Bool × Bool) : redundantSnActivation a = a := rfl

/-- N3 and N9 redundancy reuses the single path mechanisms at the same level. -/
@[req "REQ-33501-N.2.2-001" "REQ-33501-N.2.2-002" "REQ-33501-N.2.2-003"]
def redundantPathProtection (i : Interface) : List Mechanism := mandatory i

@[req "REQ-33501-N.2.1.1-001"]
def redundancyByDualConnectivity (twoNodes : Bool) : Nat := if twoNodes then 2 else 1

/-! ## Devices without 5G capability behind a 5G-CRG (annex O) -/

@[req "REQ-33501-O.3-001" "REQ-33501-O.3-002"]
def n5gcMskOnly (subscriptionLacksHierarchy : Bool) : Aun3Keys := aun3Keys subscriptionLacksHierarchy

/-! ## Location services over the user plane (annex Q) -/

@[req "REQ-33501-Q.2-001"]
def lcsUpProtection : Mechanism := .tls

/-! ## Non-seamless WLAN offload (annex S) -/

@[req "REQ-33501-S.1-001"]
def nswoTraverses3gppCore : Bool := false

@[req "REQ-33501-S.2-001" "REQ-33501-S.2-002"]
def nswoMethod : String := "EAP-AKA'"

/-- Where the USIM and ME configurations differ, the USIM wins; a UE supporting
and configured for 5G NSWO always uses it. -/
@[req "REQ-33501-S.3.1-001" "REQ-33501-S.3.1-002" "REQ-33501-S.3.1-003" "REQ-33501-S.3.1-004"]
def use5gNswo (ueSupports : Bool) (usim me : Option Bool) : Bool :=
  ueSupports && (usim.or me).getD false

theorem usim_takes_precedence (b : Bool) (m : Option Bool) : use5gNswo true (some b) m = b := rfl

@[req "REQ-33501-S.3.1-005"]
def networkNswoVariants : List String := ["5G NSWO", "EPS NSWO"]

/-- The identity is the SUCI in NAI form; the NSWOF forwards it with the access
network identity "5G:NSWO". -/
structure NswoAuthRequest where
  suci : String
  accessNetworkId : String
  nswoIndicator : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-S.3.2-001" "REQ-33501-S.3.2-002" "REQ-33501-S.3.2-003" "REQ-33501-S.3.2-004"]
def nswofRequest (suciNai : String) : NswoAuthRequest := ⟨suciNai, "5G:NSWO", true⟩

@[req "REQ-33501-S.3.2-005" "REQ-33501-S.3.2-006" "REQ-33501-S.3.2-007" "REQ-33501-S.3.2-008"]
theorem nswo_access_network_id (s : String) : (nswofRequest s).accessNetworkId = "5G:NSWO" := rfl

/-- The UDM, when NSWO is in the subscription, selects EAP-AKA'. -/
@[req "REQ-33501-S.3.2-009" "REQ-33501-S.3.2-010" "REQ-33501-S.3.2-011" "REQ-33501-S.3.2-012"]
def udmNswo (allowed indicator : Bool) : Option String :=
  if allowed && indicator then some "EAP-AKA'" else none

/-- The ME derives CK' and IK' with the access network identity; an AUTN failure
is handled as in clause 6.1.3.3; no K_AUSF is generated. -/
@[req "REQ-33501-S.3.2-013" "REQ-33501-S.3.2-014" "REQ-33501-S.3.2-015" "REQ-33501-S.3.2-016"]
def nswoPeerDerive (derive : String → List UInt8) (accessNetworkId : String) : List UInt8 :=
  derive accessNetworkId

@[req "REQ-33501-S.3.2-017" "REQ-33501-S.3.2-018" "REQ-33501-S.3.2-019" "REQ-33501-S.3.2-020"]
def nswoUeKeys (autnOk : Bool) (msk : List UInt8) : Option (List UInt8 × Bool) :=
  if autnOk then some (msk, false) else none

/-- The AUSF verifies RES, derives the MSK and not K_AUSF, and returns it with
EAP-Success. -/
structure NswoSuccess where
  msk : List UInt8
  kausfGenerated : Bool
  linksHomeControl : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-S.3.2-021" "REQ-33501-S.3.2-022" "REQ-33501-S.3.2-023" "REQ-33501-S.3.2-024"]
def ausfNswoVerify (res xres msk : List UInt8) : Option NswoSuccess :=
  if res == xres then some ⟨msk, false, false⟩ else none

@[req "REQ-33501-S.3.2-025" "REQ-33501-S.3.2-026" "REQ-33501-S.3.2-027" "REQ-33501-S.3.2-028"]
theorem nswo_no_kausf (r x m : List UInt8) (s : NswoSuccess) (h : ausfNswoVerify r x m = some s) :
    s.kausfGenerated = false ∧ s.linksHomeControl = false ∧ r = x := by
  unfold ausfNswoVerify at h
  split at h
  · rename_i he
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, by simpa using he⟩
  · simp at h

@[req "REQ-33501-S.4-001" "REQ-33501-S.4-002"]
def mayUseNswoWlan (roamingAgreement advertisedIsHome : Bool) : Bool :=
  advertisedIsHome || roamingAgreement

end FiveGLean.TS33501
