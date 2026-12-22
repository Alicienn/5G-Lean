/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.503 clause 6.2.1: the Policy Control Function

The session management decisions of the PCF, the inputs it accepts and the policy control
subscription information, with the clauses on the V-PCF, application specific policy
information and offloading policies.
-/

namespace FiveGLean.TS23503.Pcf

open FiveGLean.Spec

/-! ## Session management functionality (6.2.1.1.1) -/

/-- The service information of an AF session, with the bit rate asked and whether it is
complete or preliminary. -/
structure ServiceInfo where
  service : String
  bitRate : Nat
  complete : Bool := true
  deriving DecidableEq, Repr

/-- What the operator policy and the subscription allow. -/
structure Limits where
  allowed : List String
  maxBitRate : Nat
  deriving DecidableEq, Repr

/-- The answer to an AF request. -/
inductive Answer where
  | stored (info : ServiceInfo)
  | rejected (acceptable : Option Nat)
  deriving DecidableEq, Repr

/-- The PCF may also use the requested QoS from the SMF and analytics, checks the service
information against operator policy and subscription before storing it, and rejects an
inconsistent request, saying what bandwidth would be acceptable. -/
@[req "REQ-23503-6.2.1.1.1-001" "REQ-23503-6.2.1.1.1-002" "REQ-23503-6.2.1.1.1-003"]
def check (l : Limits) (s : ServiceInfo) : Answer :=
  if !l.allowed.contains s.service then .rejected none
  else if l.maxBitRate < s.bitRate then .rejected (some l.maxBitRate)
  else .stored s

theorem stored_consistent {l s i} (h : check l s = .stored i) :
    i = s ∧ s.service ∈ l.allowed ∧ s.bitRate ≤ l.maxBitRate := by
  unfold check at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · simp only [Answer.stored.injEq] at h
      exact ⟨h.symm, by simpa using h1, by omega⟩

/-- QoS is authorized on complete service information, unless the PCF must use preliminary
information; once the complete information arrives the rules are updated. -/
@[req "REQ-23503-6.2.1.1.1-004" "REQ-23503-6.2.1.1.1-005"]
def authorizeNow (mustUsePreliminary : Bool) (s : ServiceInfo) : Bool :=
  s.complete || mustUsePreliminary

/-- The packet filters of the rules that generate signalled QoS rules stay within the number
the UE supports, when the SMF gave it. -/
@[req "REQ-23503-6.2.1.1.1-006"]
def filtersFit (supported : Option Nat) (filterCounts : List Nat) : Bool :=
  supported.all (filterCounts.sum ≤ ·)

/-- Add the rules while the filters fit. -/
def addRule (supported : Option Nat) (counts : List Nat) (n : Nat) : List Nat :=
  if filtersFit supported (n :: counts) then n :: counts else counts

theorem addRule_fits (s : Option Nat) (c : List Nat) (n : Nat) (h : filtersFit s c = true) :
    filtersFit s (addRule s c n) = true := by
  unfold addRule
  split
  · assumption
  · exact h

/-- On a report that the UE resumed from suspend state (EPC interworking) the PCF may
provision rules to trigger a session modification. -/
@[req "REQ-23503-6.2.1.1.1-007"]
def onResumed (rules : List Nat) : List Nat := rules

/-- The IP index is given at establishment for address allocation, and not when the SMF
already received an allocated address or prefix. -/
@[req "REQ-23503-6.2.1.1.1-008" "REQ-23503-6.2.1.1.1-009"]
def ipIndex (configured : Option Nat) (allocated : Option String) : Option Nat :=
  if allocated.isSome then none else configured

theorem ipIndex_allocated (c : Option Nat) (a : String) : ipIndex c (some a) = none := rfl

/-- The request to terminate an AF session, with its cause. -/
inductive TerminationCause where
  | other | psToCsHandover
  deriving DecidableEq, Repr

/-- When all rules of the AF session are removed, or the SM Policy Association ends, the PCF
asks the AF to terminate the session, with the cause PS to CS handover if the SMF said so. -/
@[req "REQ-23503-6.2.1.1.1-010" "REQ-23503-6.2.1.1.1-011"]
def terminateAf (sessionRules removed : List Nat) (associationEnded handover : Bool) :
    Option TerminationCause :=
  if associationEnded || sessionRules.all removed.contains then
    some (if handover then .psToCsHandover else .other)
  else none

theorem terminateAf_ended (s r : List Nat) (h : Bool) :
    (terminateAf s r true h).isSome = true := by
  simp [terminateAf]

/-- On a change of reachability to reachable the PCF stops the maximum waiting time and may
provision rules. -/
@[req "REQ-23503-6.2.1.1.1-012"]
def onReachable (reachable : Bool) (waiting : Option Nat) : Option Nat × Bool :=
  if reachable then (none, true) else (waiting, false)

theorem onReachable_stops (w : Option Nat) : (onReachable true w).1 = none := rfl

/-! ## Inputs for PCC decisions (6.2.1.2) -/

/-- The sources of information for PCC decisions. -/
@[req "REQ-23503-6.2.1.2-001" "REQ-23503-6.2.1.2-004" "REQ-23503-6.2.1.2-005"
  "REQ-23503-6.2.1.2-006"]
inductive Source where
  | smf | amf | ue | chf | nwdaf | udr | af | nef | predefined
  deriving DecidableEq, Repr

/-- The kinds of information and who provides them. -/
@[req "REQ-23503-6.2.1.2-007" "REQ-23503-6.2.1.2-008" "REQ-23503-6.2.1.2-009"]
inductive Information where
  | subscription | aspPolicy | serviceSpecific | applicationSession | bdt
  | spendingLimit | analytics | accessMobility | uePolicy | pduSession | charging
  deriving DecidableEq, Repr

/-- The sources of a kind of information: the BDT information reaches the PCF through the
NEF, the application session information directly or through it. -/
@[req "REQ-23503-6.2.1.2-010" "REQ-23503-6.2.1.2-011" "REQ-23503-6.2.1.2-012"]
def sources : Information → List Source
  | .subscription | .aspPolicy | .serviceSpecific => [.udr]
  | .applicationSession => [.af, .nef]
  | .bdt => [.nef]
  | .spendingLimit => [.chf]
  | .analytics => [.nwdaf]
  | .accessMobility => [.amf]
  | .uePolicy => [.amf, .ue]
  | .pduSession => [.smf]
  | .charging => [.predefined]

theorem every_information_has_source (i : Information) : sources i ≠ [] := by
  cases i <;> simp [sources]

/-- The NFs should give as much information as possible, though some may be missing or
already known; analytics are those of clause 6.1.1.3, and predefined information may add
charging rules that depend on the roaming status and QoS flow attributes. -/
@[req "REQ-23503-6.2.1.2-002" "REQ-23503-6.2.1.2-003" "REQ-23503-6.2.1.2-013"
  "REQ-23503-6.2.1.2-014"]
def informationAvailable (available : List Information) (needed : Information) (known : Bool) : Bool :=
  known || available.contains needed

/-! ## Subscription information (6.2.1.3) -/

/-- The policy control subscription information, with operator specific extensions of any
part and the URSP or ANDSP content with its PSIs by PLMN. -/
@[req "REQ-23503-6.2.1.3-004" "REQ-23503-6.2.1.3-005" "REQ-23503-6.2.1.3-006"
  "REQ-23503-6.2.1.3-007"]
structure Profile where
  allowedServices : List String := []
  categories : List String := []
  usageMonitoring : List (Nat × Nat) := []
  extensions : List (String × String) := []
  deriving DecidableEq, Repr

/-- The UE policy content of the profile. -/
@[req "REQ-23503-6.2.1.3-009" "REQ-23503-6.2.1.3-010"]
structure UePolicyData where
  andsp : Option String := none
  ursp : Option String := none
  psisByPlmn : List (Nat × List Nat) := []
  deriving DecidableEq, Repr

/-- Operator specific extensions may be added to a part or as a new block: here by named
block. -/
@[req "REQ-23503-6.2.1.3-008"]
def extend (p : Profile) (block value : String) : Profile :=
  { p with extensions := (block, value) :: p.extensions }

theorem extend_keeps (p : Profile) (b v : String) :
    (extend p b v).allowedServices = p.allowedServices ∧
      (extend p b v).categories = p.categories := ⟨rfl, rfl⟩

/-- The procedures at which the PCF may request subscription information. -/
@[req "REQ-23503-6.2.1.3-001" "REQ-23503-6.2.1.3-002"]
inductive Procedure where
  | pduEstablishment | pduModification | amAssociation | ueAssociation
  deriving DecidableEq, Repr

/-- On a notification of a change the PCF decides again and updates the SMF or AMF if
needed. -/
@[req "REQ-23503-6.2.1.3-003"]
def onSubscriptionChange (decide : Profile → List String) (old new : Profile) :
    Option (List String) :=
  if decide old = decide new then none else some (decide new)

theorem onSubscriptionChange_same (f : Profile → List String) (p : Profile) :
    onSubscriptionChange f p p = none := by
  simp [onSubscriptionChange]

/-! ## V-PCF, application specific information and offloading (6.2.1.4 to 6.2.1.13) -/

/-- The V-PCF may give service parameters to the H-PCF. -/
@[req "REQ-23503-6.2.1.4-001"]
def forwardToHome (parameters : List String) : List String := parameters

/-- The application specific policy information may be asked or updated per AF request. -/
@[req "REQ-23503-6.2.1.6-001"]
def updateApplicationInfo (stored : List (String × String)) (app value : String) :
    List (String × String) :=
  (app, value) :: stored.filter (·.1 != app)

theorem updateApplicationInfo_latest (s : List (String × String)) (a v : String) :
    (updateApplicationInfo s a v).lookup a = some v := by
  simp [updateApplicationInfo]

/-- In home routed roaming the H-PCF may give the VPLMN specific offloading policy of an
HR-SBO session, when the request shows the VPLMN and HR-SBO support. -/
@[req "REQ-23503-6.2.1.12-001" "REQ-23503-6.2.1.12-002"]
def vplmnOffloading (servingNetwork : Option String) (hrSbo : Bool) (policy : String)
    (offloadId : Option Nat) : Option (String × Option Nat) :=
  if servingNetwork.isSome && hrSbo then some (policy, offloadId) else none

theorem vplmnOffloading_needs_hrsbo (n : Option String) (p : String) (i : Option Nat) :
    vplmnOffloading n false p i = none := by
  simp [vplmnOffloading]

/-- Without roaming, a local offloading indication lets the PCF give the local offloading
management policy or its offload identifier. -/
@[req "REQ-23503-6.2.1.13-001"]
def localOffloading (roaming indication : Bool) (policy : String) : Option String :=
  if !roaming && indication then some policy else none

theorem localOffloading_roaming (i : Bool) (p : String) : localOffloading true i p = none := rfl

end FiveGLean.TS23503.Pcf
