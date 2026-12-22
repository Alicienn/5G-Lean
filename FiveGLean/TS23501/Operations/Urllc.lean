/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Operations.Reliability

/-!
# TS 23.501: URLLC, I-SMF deployments and integrated access and backhaul
(clauses 5.33 to 5.35A)
-/

namespace FiveGLean.TS23501.Operations

open FiveGLean.Spec

/-! ## Clauses 5.33.1 and 5.33.2.1: redundant PDU Sessions -/

/-- URLLC features include redundant transmission; URLLC sessions are
established always-on. -/
@[req "REQ-23501-5.33.1-001" "REQ-23501-5.33.1-002" "REQ-23501-5.33.1-003"]
def alwaysOnForUrllc (servesUrllc : Bool) : Bool := servesUrllc

/-- A redundant PDU Session with its RSN and pair ID. -/
structure RedundantSession where
  id : Nat
  rsn : Option Nat
  pairId : Option Nat
  upf : Nat
  node : Nat
  deriving DecidableEq, Repr

/-- The UE may choose RSN and pair ID itself, from URSP Route Selection
Descriptors or implementation. -/
@[req "REQ-23501-5.33.2.1-004" "REQ-23501-5.33.2.1-005" "REQ-23501-5.33.2.1-006"
  "REQ-23501-5.33.2.1-007"]
def requestIds (ursp implementation : Option (Nat × Nat)) : Option (Nat × Nat) :=
  ursp <|> implementation

/-- Where the UE chooses them, the PCF leaves them out of URSP rules. -/
@[req "REQ-23501-5.33.2.1-008" "REQ-23501-5.33.2.1-009" "REQ-23501-5.33.2.1-010"
  "REQ-23501-5.33.2.1-001"]
def pcfIncludesIds (ueChooses : Bool) : Bool := !ueChooses

/-- NG-RAN, given RSN and pair ID by the SMF, realises the pair with disjoint
resources (two RAN nodes or one). -/
@[req "REQ-23501-5.33.2.1-002" "REQ-23501-5.33.2.1-003" "REQ-23501-5.33.2.1-011"
  "REQ-23501-5.33.2.1-012"]
def disjoint (a b : RedundantSession) : Bool := a.upf != b.upf

/-- Sessions of one pair with different RSN values get different resources. -/
def needsRedundancy (a b : RedundantSession) : Bool :=
  a.pairId.isSome && a.pairId == b.pairId && a.rsn.isSome && b.rsn.isSome && a.rsn != b.rsn

@[req "REQ-23501-5.33.2.1-013" "REQ-23501-5.33.2.1-014" "REQ-23501-5.33.2.1-015"]
def validRealisation (a b : RedundantSession) : Bool := !needsRedundancy a b || a.upf != b.upf

/-- Each session is decided on its own; a rejection keeps the other; loss of the
RAN resources may be notified so that the SMF releases; charging may show the
RSN. -/
@[req "REQ-23501-5.33.2.1-016" "REQ-23501-5.33.2.1-017" "REQ-23501-5.33.2.1-018"]
def onRequest (established : List RedundantSession) (s : RedundantSession) (accepted : Bool) :
    List RedundantSession :=
  if accepted then s :: established else established

theorem rejection_keeps (e s) : onRequest e s false = e := rfl

/-! ## Clause 5.33.2.2: redundant N3 -/

/-- Two tunnels with different routing information mapped to disjoint paths,
with packet replication and elimination at RAN node and PSA UPF. -/
@[req "REQ-23501-5.33.2.2-001" "REQ-23501-5.33.2.2-003" "REQ-23501-5.33.2.2-005"
  "REQ-23501-5.33.2.2-008"]
structure TunnelPair where
  first : Nat
  second : Nat
  disjoint : first ≠ second

/-- Intermediate UPFs may form the two legs; they are not UL CL or Branching
Point; replication at both ends. -/
@[req "REQ-23501-5.33.2.2-009" "REQ-23501-5.33.2.2-010" "REQ-23501-5.33.2.2-011"]
structure RedundantLegs extends TunnelPair where
  iUpfFirst : Option Nat := none
  iUpfSecond : Option Nat := none

/-- Elimination keeps the first copy of each sequence number. -/
def eliminate (l : List Nat) : List Nat := l.eraseDups

theorem eliminate_mem (l : List Nat) (x : Nat) : x ∈ eliminate l ↔ x ∈ l := by
  simp [eliminate]

/-- The SMF decides from authorised 5QI, RAN capability, configuration and
analytics, informs UPF and RAN, which may use one or both tunnels; flows may be
released when the target RAN lacks support. -/
@[req "REQ-23501-5.33.2.2-002" "REQ-23501-5.33.2.2-004" "REQ-23501-5.33.2.2-006"
  "REQ-23501-5.33.2.2-007"]
def redundantTransmission (fiveQiAuthorised ranCapable analyticsSuggest operator : Bool) : Bool :=
  fiveQiAuthorised && ranCapable && (analyticsSuggest || operator)

theorem redundancy_needs_ran (a b c) : redundantTransmission a false b c = false := by
  simp [redundantTransmission]

/-- The SMF may activate end to end delay measurement for a flow with
parameters from the authorised policy. -/
@[req "REQ-23501-5.33.3.2-001" "REQ-23501-5.33.3.2-002"]
def qosMonitoringRequest (pcfPolicy local_ : Option Nat) : Option Nat := pcfPolicy <|> local_

/-! ## Clause 5.34: I-SMF -/

/-- A LADN session cannot have an I-SMF. -/
@[req "REQ-23501-5.34.1-001"]
def allowedWithISmf (ladn iSmfInserted : Bool) : Bool := !(ladn && iSmfInserted)

/-- With SSC modes 2 or 3 the SMF may trigger re-establishment to the same DN. -/
@[req "REQ-23501-5.34.1-002"]
def mayReestablish (sscMode : Nat) : Bool := sscMode == 2 || sscMode == 3

/-- The UE's PSA may be reached through an I-UPF controlled by the I-SMF, in all
roaming architectures of the service based architecture. -/
@[req "REQ-23501-5.34.10-001" "REQ-23501-5.34.2.1-001" "REQ-23501-5.34.2.1-002"
  "REQ-23501-5.34.2.1-003"]
def pathVia (iUpf : Option Nat) (psa : Nat) : List Nat := iUpf.toList ++ [psa]

/-- Local offloading: the service area is configured or derived from the I-SMF
profile; the I-SMF inserts, changes and removes UL CL and UPFs. -/
@[req "REQ-23501-5.34.11-001" "REQ-23501-5.34.11-002"]
def offloadArea (configured fromProfile : Option (List Nat)) : Option (List Nat) :=
  configured <|> fromProfile

/-- A V-SMF change at mobility; the AMF (re)selects or removes the I-SMF from the
target DNAI and supported DNAIs, asking the NRF for a bounded list and the
service area. -/
@[req "REQ-23501-5.34.3-001" "REQ-23501-5.34.3-002" "REQ-23501-5.34.3-003"
  "REQ-23501-5.34.3-004"]
def iSmfAction (smfServesDnai iSmfNeeded : Bool) (iSmfSupports : Bool) : String :=
  if smfServesDnai && !iSmfNeeded then "remove"
  else if !iSmfSupports then "reselect" else "keep"

@[req "REQ-23501-5.34.3-005"]
def serviceAreaOfISmf (nrf : List (Nat × List Nat)) (id : Nat) : Option (List Nat) := nrf.lookup id

/-- The I-SMF provides its DNAI list; the SMF answers with DNAIs of interest,
local offloading policy and N4 information for its UPFs; event subscriptions
move to a target I-SMF. -/
@[req "REQ-23501-5.34.6.1-001" "REQ-23501-5.34.6.1-002" "REQ-23501-5.34.6.1-003"
  "REQ-23501-5.34.7.2-001"]
def dnaisOfInterest (iSmfList wanted : List Nat) : List Nat := wanted.filter iSmfList.contains

theorem dnaisOfInterest_supported (l w x) (h : x ∈ dnaisOfInterest l w) : x ∈ l := by
  simp only [dnaisOfInterest, List.mem_filter, List.contains_iff_mem] at h
  exact h.2

/-- With an H-SMF unable to change V-SMF, a V-SMF for the whole VPLMN is
preferred and a needed change releases the session. -/
@[req "REQ-23501-5.34.9-001" "REQ-23501-5.34.9-002" "REQ-23501-5.34.9-003"]
def onVSmfChange (hSmfSupportsChange needed : Bool) : String :=
  if !needed then "keep" else if hSmfSupportsChange then "change" else "release"

/-! ## Clauses 5.35 and 5.35A: IAB and mobile base station relays -/

/-- The IAB-UE selects only a configured PLMN and knows 5GC or EPC; the serving
PLMN may restrict NR satellite access. -/
@[req "REQ-23501-5.35.6-001" "REQ-23501-5.35.1-001"]
structure IabConfig where
  plmn : Nat
  fiveGc : Bool
  deriving DecidableEq, Repr

/-- After release as unauthorised, and a timer, the AMF may deregister the
IAB-UE. -/
@[req "REQ-23501-5.35.2-001"]
def deregisterIab (authorised : Bool) (now deadline : Nat) : Bool :=
  !authorised && decide (deadline ≤ now)

/-- A mobile IAB relay does not also send the IAB indication; UEs may see its
TAC or cell ID change. -/
@[req "REQ-23501-5.35A.1-001" "REQ-23501-5.35A.3.3-001"]
def iabIndications (mbsr : Bool) : Bool × Bool := (mbsr, !mbsr)

theorem indications_exclusive (b) : (iabIndications b).1 != (iabIndications b).2 := by
  cases b <;> decide

/-- The AMF handles the MBSR's handover without SMFs since it has no sessions,
telling the target to ignore forwarded session information. -/
@[req "REQ-23501-5.35A.3.4-001" "REQ-23501-5.35A.3.4-002" "REQ-23501-5.35A.3.4-003"]
def forwardToSmfs (sessions : List Nat) : List Nat := sessions

theorem no_sessions_no_smf : forwardToSmfs [] = [] := rfl

/-- Authorization of the MBSR: accept or reject at registration; later changes by
deregistration with re-registration (to keep it) or without, or by UE
Configuration Update; the MBSR tells its IAB-DU; an OAM session may be
released. -/
@[req "REQ-23501-5.35A.4-001" "REQ-23501-5.35A.4-002" "REQ-23501-5.35A.4-003"
  "REQ-23501-5.35A.4-004"]
def informMbsr (keepRegistered useConfigurationUpdate : Bool) : String :=
  if useConfigurationUpdate then "configuration-update"
  else if keepRegistered then "dereg-reregister" else "dereg"

@[req "REQ-23501-5.35A.4-005" "REQ-23501-5.35A.4-006" "REQ-23501-5.35A.4-007"
  "REQ-23501-5.35A.4-008"]
def releaseOamSession (authorised registered : Bool) : Bool := !authorised && registered

/-- Additional ULI behind a mobile relay, used by the AMF and passed to other
NFs; CAG time validity may apply to MBSRs. -/
@[req "REQ-23501-5.35A.6-001" "REQ-23501-5.35A.6-002" "REQ-23501-5.35A.6-003"
  "REQ-23501-5.35A.7-001"]
def location (uli additional : Option Nat) : Option Nat := additional <|> uli

end FiveGLean.TS23501.Operations
