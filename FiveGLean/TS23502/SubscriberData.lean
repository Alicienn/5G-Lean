/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: subscriber data management (clause 4.5)

Executable model of the subscription data notifications to AMF and SMF and of
the purge of subscriber data in the AMF.
-/

namespace FiveGLean.TS23502.SubscriberData

open FiveGLean.Spec

/-- Network function consuming subscription data. -/
inductive Consumer where
  | amf (id : Nat)
  | smf (id : Nat)
  deriving DecidableEq, Repr

/-- A consumer registered at the UDM for a UE. -/
structure Registration where
  consumer : Consumer
  subscribed : Bool
  deriving DecidableEq, Repr

/-- The UDM notifies every affected AMF of a relevant profile change. -/
@[req "REQ-23502-4.5.1-001"]
def notifyAmfs (regs : List Registration) (affectsAmf : Bool) : List Consumer :=
  if affectsAmf then
    (regs.filter fun r => match r.consumer with | .amf _ => true | _ => false).map (·.consumer)
  else []

/-- The UDM notifies the SMFs that subscribed to session management data changes. -/
@[req "REQ-23502-4.5.2-001"]
def notifySmfs (regs : List Registration) : List Consumer :=
  (regs.filter fun r =>
    match r.consumer with | .smf _ => r.subscribed | _ => false).map (·.consumer)

/-- An unsubscribed SMF is never notified. -/
theorem notifySmfs_subscribed (regs : List Registration) (c : Consumer)
    (h : c ∈ notifySmfs regs) : ∃ r ∈ regs, r.consumer = c ∧ r.subscribed = true := by
  simp only [notifySmfs, List.mem_map, List.mem_filter] at h
  obtain ⟨r, ⟨hr, hp⟩, rfl⟩ := h
  refine ⟨r, hr, rfl, ?_⟩
  cases hc : r.consumer <;> rw [hc] at hp <;> simp at hp
  exact hp

/-- How the AMF delivers a changed Service Gap Time. -/
inductive ServiceGapDelivery where
  | notSent
  | inRegistrationAccept
  | byConfigurationUpdate
  | pending
  deriving DecidableEq, Repr

/-- A changed Service Gap Time is given to a capable UE in the next Registration
Accept, or, if no Registration Request comes within a period longer than any MICO
or eDRX interval, by a UE Configuration Update. -/
def serviceGap (capable registrationRequest : Bool) (waited period : Nat) :
    ServiceGapDelivery :=
  if !capable then .notSent
  else if registrationRequest then .inRegistrationAccept
  else if period < waited then .byConfigurationUpdate
  else .pending

/-- The AMF gives a capable UE the changed Service Gap Time in the next Registration Accept, or
by a UE Configuration Update when no Registration Request comes within a period longer than any
MICO mode or eDRX interval that the UE uses. -/
def serviceGapDelivery (capable registrationRequest : Bool)
    (waited configured micoInterval edrxInterval : Nat) : ServiceGapDelivery :=
  serviceGap capable registrationRequest waited
    (max configured (max micoInterval edrxInterval + 1))

/-- A changed Service Gap Time is provided to a UE that indicated the capability: the new value,
with the way it reaches the UE. Without a Registration Request, the AMF may initiate the UE
Configuration Update (`initiates`); otherwise the value stays pending. Nothing is provided when the
value did not change or the UE does not have the capability. -/
@[req "REQ-23502-4.5.1-002"]
def serviceGapProvide (oldValue newValue : Nat) (capable registrationRequest initiates : Bool)
    (waited configured micoInterval edrxInterval : Nat) : Option (ServiceGapDelivery × Nat) :=
  if capable && newValue != oldValue then
    let delivery := serviceGapDelivery capable registrationRequest waited configured micoInterval
      edrxInterval
    some (if delivery == .byConfigurationUpdate && !initiates then .pending else delivery,
      newValue)
  else none

/-- AMF storage of one deregistered UE and its UDM relationship. -/
structure PurgeState where
  subscriberData : Bool
  mmContext : Bool
  udmSubscription : Bool
  udmRegistration : Bool
  deriving DecidableEq, Repr

/-- Purging is an implementation option after deregistration; when the AMF purges
it unsubscribes and deregisters from the UDM. -/
@[req "REQ-23502-4.5.3-001" "REQ-23502-4.5.3-002"]
def purge (deregistered choosePurge : Bool) (s : PurgeState) : PurgeState :=
  if deregistered && choosePurge then ⟨false, false, false, false⟩ else s

/-- A registered UE is never purged. -/
theorem purge_registered (c : Bool) (s : PurgeState) : purge false c s = s := by
  simp [purge]

/-- UDM actions towards the UDR after a purge. -/
inductive UdrAction where
  | unsubscribe
  | updateUeContext
  deriving DecidableEq, Repr

/-- The UDM may unsubscribe from the UDR data it had subscribed to and may update
the UE context there. -/
@[req "REQ-23502-4.5.3-004"]
def udmAfterPurge (hadUdrSubscription updateContext : Bool) : List UdrAction :=
  (if hadUdrSubscription then [.unsubscribe] else []) ++
    (if updateContext then [.updateUeContext] else [])

/-- After a purge the UDM may unsubscribe from the UDR the data that it had subscribed to. -/
@[req "REQ-23502-4.5.3-003"]
def udrUnsubscribe (subscribed : List Nat) (chooses : Bool) : List Nat :=
  if chooses then subscribed else []

end FiveGLean.TS23502.SubscriberData
