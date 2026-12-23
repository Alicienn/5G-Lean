/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23402.Basic

/-!
# TS 23.402 clauses 8 and 16.10: the path switch at a handover between accesses

The PDN GW keeps the downlink on the source access while the target access is being
prepared (handover indication), switches it on the final request, and only then releases
the resources of the source access.
-/

namespace FiveGLean.TS23402

open FiveGLean.Spec

/-- The data path of one PDN connection at the PDN GW. -/
structure PathState where
  /-- The access carrying the downlink. -/
  downlink : Access
  /-- A target access being prepared. -/
  preparing : Option Access
  /-- Accesses that still hold resources for the connection. -/
  holding : List Access
  deriving DecidableEq, Repr

/-- The events seen by the PDN GW. -/
inductive PathEvent where
  /-- A request from the target side carrying the Handover Indication. -/
  | prepare (target : Access)
  /-- The request that asks for the tunnel switch. -/
  | switch
  /-- Release of the source resources. -/
  | release
  deriving DecidableEq, Repr

/-- The PDN GW: a Handover Indication prepares the target but does not switch the tunnel; the
switch happens at the final request; the source resources are then released. -/
def PathState.step (s : PathState) : PathEvent → PathState
  | .prepare t =>
    if t = s.downlink then s
    else { s with preparing := some t, holding := if t ∈ s.holding then s.holding else t :: s.holding }
  | .switch =>
    match s.preparing with
    | some t => { s with downlink := t, preparing := none }
    | none => s
  | .release => { s with holding := s.holding.filter fun a => a = s.downlink || s.preparing = some a }

/-- A connection established over one access. -/
def PathState.initial (a : Access) : PathState := ⟨a, none, [a]⟩

/-- With the Handover Indication the PDN GW does not switch the tunnel from the non-3GPP
access to the 3GPP access at that point. -/
@[req "REQ-23402-8.2.1.1-011" "REQ-23402-8.2.1.3-006"]
theorem PathState.indication_does_not_switch (s : PathState) (t : Access) :
    (s.step (.prepare t)).downlink = s.downlink := by
  simp only [PathState.step]
  split <;> rfl

/-- After the switch and the release, only the target access holds resources: the PDN GW
starts the resource deactivation in the non-3GPP access. -/
@[req "REQ-23402-8.2.1.1-014" "REQ-23402-8.3-019" "REQ-23402-8.6.1.1-005"
  "REQ-23402-8.6.1.2-001"]
theorem PathState.handover_releases_source (s t : Access) (h : t ≠ s) :
    (((PathState.initial s).step (.prepare t)).step .switch).step .release =
      ⟨t, none, [t]⟩ := by
  have h' : ¬ s = t := fun e => h e.symm
  simp [PathState.initial, PathState.step, h, h']

/-- The downlink always has resources on its access, before and after every event. -/
def PathState.Sound (s : PathState) : Prop :=
  s.downlink ∈ s.holding ∧ ∀ t, s.preparing = some t → t ∈ s.holding

theorem PathState.initial_sound (a : Access) : (PathState.initial a).Sound := by
  simp [PathState.Sound, PathState.initial]

theorem PathState.step_sound (s : PathState) (e : PathEvent) (h : s.Sound) : (s.step e).Sound := by
  obtain ⟨h1, h2⟩ := h
  cases e with
  | prepare t =>
    simp only [PathState.step]
    split
    case isTrue => exact ⟨h1, h2⟩
    case isFalse =>
      refine ⟨?_, ?_⟩
      · dsimp only
        split
        · exact h1
        · exact List.mem_cons_of_mem _ h1
      · intro u hu
        cases hu
        dsimp only
        split
        case isTrue hm => exact hm
        case isFalse => exact List.mem_cons_self
  | switch =>
    simp only [PathState.step]
    split
    case h_1 t ht => exact ⟨h2 t ht, fun u hu => by cases hu⟩
    case h_2 => exact ⟨h1, h2⟩
  | release =>
    refine ⟨List.mem_filter.2 ⟨h1, by simp [PathState.step]⟩, fun t ht => ?_⟩
    have ht' : s.preparing = some t := ht
    exact List.mem_filter.2 ⟨h2 t ht', by simp [ht']⟩

/-- Release in the trusted or untrusted access by the clause that applies to it. -/
@[req "REQ-23402-16.10.1.1-005" "REQ-23402-16.11-001"]
def releaseClause (source : Access) : String :=
  match source with
  | .threeGpp _ => "PDN GW initiated disconnection or bearer deactivation in 3GPP access"
  | .trusted => "clause 6.12 or clause 16.4"
  | .untrusted => "clause 7.9"

/-- A handover from 3GPP access releases the 3GPP side. -/
theorem releaseClause_3gpp (r : Rat) :
    releaseClause (.threeGpp r) = "PDN GW initiated disconnection or bearer deactivation in 3GPP access" :=
  rfl

/-- If the Handover Indicator of the binding update says initial attach or unknown, the trusted
access defers the linking with the Gx session to the later step. -/
@[req "REQ-23402-8.2.2-008"]
def deferGxLinking (indicator : RequestType) : Bool := indicator == .initial || indicator == .unknown

/-! ## The APN named by the UE at handover -/

/-- The APN the UE gives: one of those of the connections being transferred. -/
@[req "REQ-23402-8.2.1.1-003" "REQ-23402-8.2.1.1-008" "REQ-23402-8.2.1.2-003"
  "REQ-23402-8.2.6-003"]
def apnFromTransfer (transferred : List Apn) : Option Apn := transferred.head?

/-- The same when moving to non-3GPP access. -/
@[req "REQ-23402-8.2.2-004" "REQ-23402-8.2.3-003"]
def apnTowardsNon3gpp (transferred : List Apn) : Option Apn := apnFromTransfer transferred

theorem apn_of_transfer (l : List Apn) (a : Apn) (h : apnFromTransfer l = some a) : a ∈ l := by
  cases l with
  | nil => simp [apnFromTransfer] at h
  | cons x t =>
    simp only [apnFromTransfer, List.head?_cons, Option.some.injEq] at h
    exact h ▸ List.mem_cons_self

/-- Without an APN the MME takes the PDN GW of the default APN when the subscription has one. -/
@[req "REQ-23402-8.2.1.1-004"]
def mmePgwChoice (apn : Option Apn) (defaultApn : Apn) (table : List (Apn × PgwId)) :
    Option PgwId :=
  (table.find? fun e => e.1 == apn.getD defaultApn).map (·.2)

/-- For the address to be preserved towards untrusted access, the UE puts the address it had on
3GPP access in the CFG_Request; the ePDG does not change it and sends it on in the binding
update. -/
@[req "REQ-23402-8.2.3-008" "REQ-23402-8.2.3-009" "REQ-23402-8.2.3-010"]
def epdgAddressInfo (cfgRequestAddress : Option String) : Option String := cfgRequestAddress

/-- At the latest here the UE states its capability for address preservation. -/
@[req "REQ-23402-8.2.2-007"]
def statesPreservation (ueCapable stepReached : Bool) : Bool := ueCapable && stepReached

/-- Each connection is moved with its own repetition of step 3 (figure 8.2.6-1). -/
@[req "REQ-23402-8.2.6-008"]
def perConnectionStep (step connections : Nat) : List (Nat × Nat) :=
  (List.range connections).map fun p => (step, p)

theorem perConnectionStep_length (s n : Nat) : (perConnectionStep s n).length = n := by
  simp [perConnectionStep]

/-! ## Emergency handover from untrusted access to 3GPP (clauses 8.6.1 and 16.11) -/

/-- At an emergency handover the UE includes no APN, the MME authenticates it with the HSS and
may retrieve the PDN GW in use for emergency services; else it uses the static one of the MME
Emergency Configuration Data. -/
@[req "REQ-23402-16.11-002" "REQ-23402-16.11-003" "REQ-23402-16.11-004"
  "REQ-23402-16.11-005"]
def mmeEmergencyPgw (authenticated roaming policy : Bool) (fromHss : Option PgwId)
    (staticPgw : PgwId) : Option Apn × PgwId :=
  (none, if authenticated && !roaming && policy then fromHss.getD staticPgw else staticPgw)

theorem mme_static_when_unauthenticated (r p : Bool) (h : Option PgwId) (s : PgwId) :
    (mmeEmergencyPgw false r p h s).2 = s := rfl

/-- The same rules for the untrusted access side of clause 8.6.1.1. -/
@[req "REQ-23402-8.6.1.1-001" "REQ-23402-8.6.1.1-002" "REQ-23402-8.6.1.1-003"
  "REQ-23402-8.6.1.1-004"]
theorem mme_no_apn (a r p : Bool) (h : Option PgwId) (s : PgwId) :
    (mmeEmergencyPgw a r p h s).1 = none := rfl

/-! ## Optional interactions around the handover -/

/-- The MME or SGSN may authenticate the UE with the HSS and update its location; the PDN GW may
report a change of IP-CAN type, set up dedicated bearers by the PCC rules; the AAA server may
update the HSS; all depending on the deployment. -/
@[req "REQ-23402-8.2.1.1-009" "REQ-23402-8.2.1.1-010" "REQ-23402-8.2.1.3-004"
  "REQ-23402-8.2.1.3-005"]
def mobilityManagementSteps (authenticate locationUpdate : Bool) : List String :=
  (if authenticate then ["authenticate with HSS"] else []) ++
    (if locationUpdate then ["location update"] else [])

@[req "REQ-23402-8.2.1.1-012" "REQ-23402-8.2.1.1-013" "REQ-23402-8.2.1.3-007"
  "REQ-23402-16.10.2.1-009"]
def pccSteps (dynamicPcc dedicatedNeeded : Bool) : List String :=
  (if dynamicPcc then ["report IP-CAN type change"] else []) ++
    (if dedicatedNeeded then ["create dedicated bearers"] else [])

@[req "REQ-23402-8.2.2-010" "REQ-23402-8.2.2-012"]
def hssUpdate (registrationChanged : Bool) (other : List String) : Option (List String) :=
  if registrationChanged then some other else none

/-- The PDN GW may answer the request before the other procedure of the flow is complete. -/
@[req "REQ-23402-8.4.2-011" "REQ-23402-8.4.3-010"]
def mayAnswerEarly (requestReceived _otherStepComplete : Bool) : Bool := requestReceived

theorem answers_without_waiting : mayAnswerEarly true false = true := rfl

/-- Without the addresses after step A1, alternative A is used. -/
@[req "REQ-23402-8.2.1.2-008"]
def handoverAlternative (addressesAvailable : Bool) : String :=
  if addressesAvailable then "B" else "A"

/-- The Serving GW opens a Gateway Control Session to get the rules for the bearer binding of the
sessions the UE may open by the handover. -/
@[req "REQ-23402-8.2.1.2-009"]
def gatewayControlSession (activeSessions : List Apn) : List (Apn × String) :=
  activeSessions.map fun a => (a, "Gateway Control Session Establishment")

/-- The resources in the non-3GPP access may then be released. -/
@[req "REQ-23402-7.9.1-002" "REQ-23402-7.9.2-007"]
def releaseNon3gpp (conditionsMet : Bool) : Bool := conditionsMet

end FiveGLean.TS23402
