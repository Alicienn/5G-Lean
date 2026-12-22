/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: device triggering and SMS over NAS (clauses 4.13.2 and 4.13.3)
-/

namespace FiveGLean.TS23502.Sms

open FiveGLean.Spec

/-- Identifier used to trigger a UE. -/
inductive TriggerId where
  | supi
  | msisdn
  deriving DecidableEq, Repr

/-- An AF without NEF contact details discovers and selects NEF services. -/
@[req "REQ-23502-4.13.2.2-001"]
def nefFor (configured : Option Nat) (discover : Unit → Option Nat) : Option Nat :=
  configured.orElse discover

/-- Serving node identities returned by the UDM for a triggering request. -/
structure ServingNodes where
  allowedAfs : List Nat
  identifier : TriggerId
  nodes : List Nat
  deriving DecidableEq, Repr

/-- The UDM may fetch the allowed AFs and SMSF identities from the UDR, chooses
the identifier and may filter the serving nodes by VPLMN policy, giving at most
four. -/
@[req "REQ-23502-4.13.2.2-002" "REQ-23502-4.13.2.2-003" "REQ-23502-4.13.2.2-004"
  "REQ-23502-4.13.2.2-009"]
def udmAnswer (allowed : List Nat) (useSupi : Bool) (nodes : List Nat)
    (visibleInVplmn : Nat → Bool) : ServingNodes :=
  ⟨allowed, if useSupi then .supi else .msisdn, (nodes.filter visibleInVplmn).take 4⟩

/-- At most four serving nodes are returned. -/
theorem udmAnswer_le (a : List Nat) (b : Bool) (n : List Nat) (v : Nat → Bool) :
    (udmAnswer a b n v).nodes.length ≤ 4 := by
  simp only [udmAnswer, List.length_take]; omega

/-- UDM interrogations by SUPI are not relayed to SMS routers or IP-SM-GWs. -/
@[req "REQ-23502-4.13.2.2-008"]
def mayRelay (id : TriggerId) : Bool := id != .supi

/-- With an absent subscriber the SMS-SC stores the message and asks the UDM to
add its address to the Message Waiting List. -/
@[req "REQ-23502-4.13.2.2-005"]
def onAbsent (absent : Bool) : Bool × Bool := (!absent, absent)

/-- The SMS-SC may forward its routing information to the SMS-GMSC. -/
@[req "REQ-23502-4.13.2.2-006"]
def forwardRouting (routing : Option Nat) (give : Bool) : Option Nat :=
  if give then routing else none

/-- A failed delivery with non zero validity triggers a delivery status report to
the UDM for the Message Waiting List. -/
@[req "REQ-23502-4.13.2.2-007"]
def statusReportNeeded (failed : Bool) (validity : Nat) : Bool := failed && validity != 0

/-- The SMS-SC reports success or failure to the NEF. -/
@[req "REQ-23502-4.13.2.2-010"]
def deliveryReport (cause reference af : Nat) : Nat × Nat × Nat := (cause, reference, af)

/-- The UE acts on the trigger and may use its payload. -/
@[req "REQ-23502-4.13.2.2-011"]
def ueAction (usePayload : Bool) (payload : List UInt8) : List UInt8 :=
  if usePayload then payload else []

/-- Access types. -/
inductive Access where
  | threeGpp
  | nonThreeGpp
  deriving DecidableEq, Repr

/-- SMSF context of a UE: the AMF address per access type. -/
abbrev SmsfContext := List (Access × Nat)

/-- Registering an access that already exists replaces the old AMF address. -/
@[req "REQ-23502-4.13.3.1-005" "REQ-23502-4.13.3.1-007"]
def activate (ctx : SmsfContext) (access : Access) (amf : Nat) : SmsfContext :=
  (access, amf) :: ctx.filter (·.1 != access)

/-- Each access appears once after activation. -/
theorem activate_unique (c : SmsfContext) (a : Access) (m : Nat) :
    (activate c a m).filter (·.1 == a) = [(a, m)] := by
  unfold activate
  have : (c.filter (·.1 != a)).filter (·.1 == a) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simpa using (List.mem_filter.mp hx).2
  simp [this]

/-- The other access is registered in the UDM and the UDM may store the SMSF data
in the UDR. -/
@[req "REQ-23502-4.13.3.1-006" "REQ-23502-4.13.3.1-008"]
def udmRegistrations (ctx : SmsfContext) (store : Bool) : List Access × Bool :=
  (ctx.map (·.1), store)

/-- AMF side retrieval of SMS subscription data and subscription to changes, with
the MPS priority indication for MPS subscribers. -/
@[req "REQ-23502-4.13.3.1-001" "REQ-23502-4.13.3.1-002" "REQ-23502-4.13.3.1-003"
  "REQ-23502-4.13.3.1-004"]
def amfSubscription (smsAllowed mpsSubscriber : Bool) : Bool × Bool :=
  (smsAllowed, mpsSubscriber)

/-- The SMSF retrieves the SMS management data and subscribes to its changes. -/
@[req "REQ-23502-4.13.3.1-009" "REQ-23502-4.13.3.1-010"]
def smsfSubscription (retrieved : Bool) : List String :=
  if retrieved then ["Nudm_SDM_Get", "Nudm_SDM_Subscribe"] else []

/-- When the UE leaves all access types the AMF may unsubscribe and drop the SMSF
address. -/
@[req "REQ-23502-4.13.3.2-001" "REQ-23502-4.13.3.2-002"]
def amfDeregister (otherAccessRegistered : Bool) (smsfAddress : Option Nat) (choose : Bool) :
    Option Nat :=
  if !otherAccessRegistered && choose then none else smsfAddress

/-- The SMSF deregisters each impacted access type at the UDM, which may update
the UDR and drop its data change subscription. -/
@[req "REQ-23502-4.13.3.2-003" "REQ-23502-4.13.3.2-004" "REQ-23502-4.13.3.2-005"]
def smsfDeregister (ctx : SmsfContext) (impacted : List Access) : SmsfContext :=
  ctx.filter fun e => !impacted.contains e.1

/-- No impacted access remains. -/
theorem smsfDeregister_removed (c : SmsfContext) (i : List Access) :
    ∀ e ∈ smsfDeregister c i, i.contains e.1 = false := by
  intro e h
  simpa using (List.mem_filter.mp h).2

/-- MPS priority values set by the SMSF for transport. -/
@[req "REQ-23502-4.13.3.3-001"]
def transportPriority (messageIsMps : Bool) (chosen : Option Nat) : Option Nat :=
  if messageIsMps then chosen else none

/-- On the last message the SMSF says so in the N1N2 message transfer, for MO
submit reports and for MT CP acks. -/
@[req "REQ-23502-4.13.3.3-002" "REQ-23502-4.13.3.6-005"]
def lastMessageIndication (lastOne : Bool) : Option Bool := if lastOne then some true else none

/-- The UDM returns both SMSF addresses and may give the MPS for Messaging
indication to the SMS-GMSC. -/
@[req "REQ-23502-4.13.3.6-001" "REQ-23502-4.13.3.6-002"]
def routingInfo (smsf3gpp smsfNon3gpp : Nat) (mps include_ : Bool) : List Nat × Option Bool :=
  ([smsf3gpp, smsfNon3gpp], if mps && include_ then some true else none)

/-- The SMS-GMSC sets a Message Priority header for MPS, and the AMF pages such a
message with priority. -/
@[req "REQ-23502-4.13.3.6-003" "REQ-23502-4.13.3.6-004"]
def priorityHeader (mpsFromUdm priorityFromSc : Bool) : Bool := mpsFromUdm || priorityFromSc

/-- For an MPS message to a connected UE the AMF adds the RAN paging priority, used
by NG-RAN to page an inactive UE with priority. -/
@[req "REQ-23502-4.13.3.7-001" "REQ-23502-4.13.3.7-002"]
def pagingPriority (mpsIndication mpsHeader : Bool) (priority : Nat) : Option Nat :=
  if mpsIndication || mpsHeader then some priority else none

/-- Result of a MT SMS delivery attempt. -/
inductive Attempt where
  | otherAccess
  | informSmsf
  | otherEntity
  | setFlag
  deriving DecidableEq, Repr

/-- After a failure the AMF may try the other access, and informs the SMSF at once
when both failed. -/
@[req "REQ-23502-4.13.3.9-001" "REQ-23502-4.13.3.9-002"]
def onFailure (triedBoth : Bool) (operatorRetries : Bool) : Attempt :=
  if triedBoth || !operatorRetries then .informSmsf else .otherAccess

/-- The SMS-GMSC may try another transport entity. -/
@[req "REQ-23502-4.13.3.9-003"]
def gmscRetry (entities : List Nat) (failed : Nat) (operatorRetries : Bool) : Option Nat :=
  if operatorRetries then entities.find? (· != failed) else none

/-- When the UE cannot receive SMS the UDM sets URRP-AMF and stores the SC address
in the Message Waiting Data. -/
@[req "REQ-23502-4.13.3.9-004"]
def udmUnreachable (mwd : List Nat) (sc : Nat) : Bool × List Nat :=
  (true, if mwd.contains sc then mwd else sc :: mwd)

end FiveGLean.TS23502.Sms
