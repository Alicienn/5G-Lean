/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24302.Common

/-!
# TS 24.302 clauses 6.2 and 6.3: trust relationship and IP mobility mode

Whether a non-3GPP access network is trusted, and how UE and network agree on the IP mobility
mechanism (IPMS).
-/

namespace FiveGLean.TS24302.Access

open FiveGLean.Spec FiveGLean.TS24302
open FiveGLean.TS23003 (PlmnId)

/-! ## Trust relationship (6.2) -/

/-- The trust relationship of a non-3GPP access network. -/
inductive Trust where
  | trusted | untrusted
  deriving DecidableEq, Repr

/-- A pre-configured policy of the UE: any combination of access technology and PLMN, `none`
matching all. -/
structure Policy where
  technology : Option String
  plmn : Option PlmnId
  verdict : Trust
  deriving DecidableEq, Repr

structure AccessNetwork where
  technology : String
  plmn : PlmnId
  deriving DecidableEq, Repr

def Policy.matchesNetwork (p : Policy) (n : AccessNetwork) : Bool :=
  p.technology.all (· == n.technology) && p.plmn.all (· == n.plmn)

/-- The examples of 6.2.2: technology from a PLMN, a technology, a PLMN, any network. -/
@[req "REQ-24302-6.2.2-001" "REQ-24302-6.2.2-002" "REQ-24302-6.2.2-003" "REQ-24302-6.2.2-004"]
theorem matches_wildcards (n : AccessNetwork) (v : Trust) :
    (Policy.mk (some n.technology) (some n.plmn) v).matchesNetwork n = true ∧
    (Policy.mk (some n.technology) none v).matchesNetwork n = true ∧
    (Policy.mk none (some n.plmn) v).matchesNetwork n = true ∧
    (Policy.mk none none v).matchesNetwork n = true := by
  simp [Policy.matchesNetwork]

/-- The trust relationship: the dynamic indication received during 3GPP-based access
authentication, else the pre-configured policies, else untrusted. -/
@[req "REQ-24302-6.2.1-003" "REQ-24302-6.2.1-004" "REQ-24302-6.2.1-005" "REQ-24302-6.2.4-001"]
def trust (indication : Option Trust) (policies : List Policy) (n : AccessNetwork) : Trust :=
  indication.getD (((policies.find? (·.matchesNetwork n)).map (·.verdict)).getD .untrusted)

theorem indication_overrides (t : Trust) (ps : List Policy) (n : AccessNetwork) :
    trust (some t) ps n = t := rfl

theorem no_information_untrusted (ps : List Policy) (n : AccessNetwork)
    (h : ∀ p ∈ ps, p.matchesNetwork n = false) : trust none ps n = .untrusted := by
  have : ps.find? (·.matchesNetwork n) = none := by
    rw [List.find?_eq_none]; intro p hp; simp [h p hp]
  simp [trust, this]

/-- The clause whose access methods the UE follows. -/
inductive Method where
  | trustedClause64 | untrustedClause65
  deriving DecidableEq, Repr

@[req "REQ-24302-6.2.1-001" "REQ-24302-6.2.1-002"]
def method : Trust → Method
  | .trusted => .trustedClause64
  | .untrusted => .untrustedClause65

/-- The 3GPP AAA server sends the trust indicator during EAP-AKA based authentication when the
network is trusted (TS 29.273). -/
@[req "REQ-24302-6.2.3-001" "REQ-24302-6.2.3-002"]
def aaaIndication (eapAkaRunning : Bool) (trusted : Bool) : Option Trust :=
  if eapAkaRunning && trusted then some .trusted else none

/-! ## IP mobility mode selection (6.3) -/

/-- The mobility protocols. -/
inductive Protocol where
  | dsmipv6 | nbm | mipv4
  deriving DecidableEq, Repr

/-- The UE's mobility capabilities and configuration. -/
structure UeIpms where
  dsmipv6 : Bool
  mipv4 : Bool
  /-- IP address preservation based on NBM, towards all other accesses (initial attach). -/
  nbmAll : Bool
  /-- IP address preservation based on NBM from the source to the target access (handover). -/
  nbmHandover : Bool
  deriving DecidableEq, Repr

/-- The protocols indicated in AT_IPMS_IND. -/
@[req "REQ-24302-6.3.3.1.1-004" "REQ-24302-6.3.3.1.1-005" "REQ-24302-6.3.3.1.1-006"
  "REQ-24302-6.3.3.1.1-007"]
def indication (u : UeIpms) (handover : Bool) : List Protocol :=
  (if u.dsmipv6 then [.dsmipv6] else []) ++ (if u.mipv4 then [.mipv4] else []) ++
    (if (if handover then u.nbmHandover else u.nbmAll) then [.nbm] else [])

/-- NBM is indicated on handover according to the source-to-target support, on initial attach
according to the support towards all accesses. -/
@[req "REQ-24302-6.3.3.1.1-008"]
theorem nbm_indicated_iff (u : UeIpms) (h : Bool) :
    .nbm ∈ indication u h ↔ (if h then u.nbmHandover else u.nbmAll) = true := by
  obtain ⟨d, m, a, b⟩ := u
  cases d <;> cases m <;> cases a <;> cases b <;> cases h <;> simp [indication]

/-- The attributes the UE adds to its EAP-Response/AKA-Challenge. -/
structure ChallengeAttributes where
  ipmsInd : Option (List Protocol)
  resultInd : Bool
  deriving DecidableEq, Repr

/-- AT_IPMS_IND is only sent when the request carried AT_RESULT_IND, never when the UE supports
no mobility protocol, and always together with AT_RESULT_IND. -/
@[req "REQ-24302-6.3.3.1.1-002" "REQ-24302-6.3.3.1.1-003" "REQ-24302-6.3.3.1.1-009"
  "REQ-24302-6.4.2.2-002"]
def challengeResponse (u : UeIpms) (handover requestHasResultInd wantsIpms : Bool) :
    ChallengeAttributes :=
  let ind := indication u handover
  if requestHasResultInd && wantsIpms && !ind.isEmpty then ⟨some ind, true⟩ else ⟨none, false⟩

theorem ipms_needs_resultInd (u : UeIpms) (h r w : Bool) :
    (challengeResponse u h r w).ipmsInd.isSome = true →
      (challengeResponse u h r w).resultInd = true ∧ r = true := by
  unfold challengeResponse
  dsimp only
  split <;> simp_all

theorem no_protocol_no_attribute (u : UeIpms) (h r w : Bool) (hi : indication u h = []) :
    (challengeResponse u h r w).ipmsInd = none := by
  simp [challengeResponse, hi]

/-- What the network knows when it decides. -/
structure NetworkIpms where
  /-- The static configuration selects this protocol. -/
  staticChoice : Option Protocol
  supportsIpmsExchange : Bool
  /-- UE policies allow NBM, and home and access networks support it. -/
  nbmUsable : Bool
  /-- Protocols the access network and policy allow, preferred first. -/
  allowed : List Protocol
  deriving DecidableEq, Repr

/-- The selected protocol: an indicated one allowed by access network and policy, and NBM
when the UE indicated nothing and NBM is usable. -/
@[req "REQ-24302-6.3.3.1.2-003" "REQ-24302-6.3.3.1.2-004" "REQ-24302-6.4.3.2-002"]
def select (n : NetworkIpms) (ueIndication : Option (List Protocol)) : Option Protocol :=
  match ueIndication with
  | some ind => n.allowed.find? (ind.contains ·)
  | none => if n.nbmUsable then some .nbm else n.staticChoice

theorem select_indicated (n : NetworkIpms) (ind : List Protocol) (p : Protocol)
    (h : select n (some ind) = some p) : p ∈ ind ∧ p ∈ n.allowed := by
  have h1 := List.find?_some h
  exact ⟨by simpa using h1, List.mem_of_find?_eq_some h⟩

theorem select_default_nbm (n : NetworkIpms) (h : n.nbmUsable = true) :
    select n none = some .nbm := by simp [select, h]

/-- The messages by which the server informs the UE of the decision. -/
structure Decision where
  /-- An EAP-Request/AKA-Notification dialogue with AT_IPMS_RES. -/
  notification : Option Protocol
  deriving DecidableEq, Repr

/-- The server includes AT_RESULT_IND in the challenge when it supports IPMS, and after an
explicit indication informs the UE with AT_IPMS_RES. -/
@[req "REQ-24302-6.3.3.1.2-001" "REQ-24302-6.3.3.1.2-002" "REQ-24302-6.3.3.0-001"
  "REQ-24302-6.3.2-003"]
def serverRound (n : NetworkIpms) (ueIndication : Option (List Protocol)) :
    Bool × Decision :=
  (n.supportsIpmsExchange,
    ⟨if n.supportsIpmsExchange && ueIndication.isSome then select n ueIndication else none⟩)

theorem indication_answered (n : NetworkIpms) (ind : List Protocol) (p : Protocol)
    (hs : n.supportsIpmsExchange = true) (hf : n.allowed.find? (ind.contains ·) = some p) :
    (serverRound n (some ind)).2.notification = some p := by
  simp only [serverRound, hs, select, Option.isSome_some, Bool.and_self, ite_true]
  exact hf

/-- The UE's procedure on AT_IPMS_RES. -/
inductive Follow where
  | ts24303 | ts24304 | nbm
  deriving DecidableEq, Repr

@[req "REQ-24302-6.3.3.1.2-005" "REQ-24302-6.3.3.1.2-006"]
def followResult : Protocol → Follow
  | .dsmipv6 => .ts24303
  | .mipv4 => .ts24304
  | .nbm => .nbm

/-- An explicit indication answered with no selected protocol is an abnormal case: the UE may
not get connectivity. -/
@[req "REQ-24302-6.3.3.0-002"]
def abnormalIpms (indicated : Bool) (result : Option Protocol) : Bool := indicated && result.isNone

/-- With static configuration on both sides, a mismatch may stop access or session
continuity; equal configurations never mismatch. -/
@[req "REQ-24302-6.3.2-001" "REQ-24302-6.3.2-002"]
def mismatch (ue network : Protocol) : Bool := ue != network

theorem no_mismatch_same (p : Protocol) : mismatch p p = false := by simp [mismatch]

/-- The two ways of choosing the mechanism between 3GPP and non-3GPP access. -/
inductive Configuration where
  | static | dynamic
  deriving DecidableEq, Repr

/-- Only dynamic configuration uses the attribute exchange of 6.3.3. -/
@[req "REQ-24302-6.3.1-001" "REQ-24302-6.3.1-002" "REQ-24302-6.3.1-003"]
def usesExchange : Configuration → Bool
  | .static => false
  | .dynamic => true

end FiveGLean.TS24302.Access
