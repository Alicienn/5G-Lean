/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.Basic

/-!
# Information kept from received IEs

Most sentences of clause 8 have the form "if the X IE is included in the Y message, the node
shall (if supported) store it and use it as defined elsewhere". They are modelled as data: a
`Rule` per (message, IE), and one function `applyRules` that updates the stored information
from the IEs of a received message. The general properties are proved once:
an absent IE changes nothing, and a present IE whose condition holds is stored.
-/

namespace FiveGLean.TS36413

/-- The pieces of information a node keeps about a UE, a peer or a cell. -/
inductive Info where
  | ueAmbr
  | ueAmbrDownlinkNonGbr
  | handoverRestrictionList
  | subscriberProfileId
  | additionalRrmPolicyIndex
  | srvccOperationPossible
  | srvccOperationNotPossible
  | ueRadioCapability
  | ueRadioCapabilityId
  | ueRadioCapabilityForPaging
  | ueRadioCapabilityNrFormat
  | lteMIndication
  | enhancedCoverageRestricted
  | ceModeBRestricted
  | ceModeBSupport
  | ueUserPlaneCiotSupport
  | nrUeSecurityCapabilities
  | ueSecurityCapabilities
  | securityContext
  | aerialUeSubscription
  | subscriptionDifferentiation
  | ueLevelQos
  | pendingDataIndication
  | maskedImeisv
  | expectedUeBehaviour
  | managementBasedMdtAllowed
  | managementBasedMdtPlmnList
  | traceActivation
  | gummei
  | mmeUeS1apId2
  | timeReferenceDistribution
  | proSeAuthorized
  | v2xServicesAuthorized
  | nrV2xServicesAuthorized
  | ueSidelinkAmbr
  | nrUeSidelinkAmbr
  | pc5QosParameters
  | registeredLai
  | csgMembershipStatus
  | csFallbackIndicator
  | additionalCsFallbackIndicator
  | recommendedCellsForPaging
  | cellIdAndCeLevel
  | secondaryRatUsageReport
  | userLocationInformation
  | pscellInformation
  | tunnelInformationForBbf
  | lhnId
  | sourceTransportLayerAddress
  | sourceSnId
  | directForwardingPath
  | ueContextReferenceAtSource
  | ueHistoryInformation
  | mobilityInformation
  | emergencyIndicator
  | imsVoiceEpsFallback
  | iabAuthorized
  | iabNodeIndication
  | interSystemMeasurementConfig
  | srvccHoIndication
  | requestType
  | dlNasPduDeliveryAckRequest
  | ueCapabilityInfoRequest
  | coarseUeLocation
  | coarseUeLocationRequested
  | edtSession
  | mmeGroupId
  | ueUsageType
  | dcnId
  | coverageLevel
  | ueApplicationLayerMeasurementCapability
  | sTmsi
  | additionalGuti
  | gwTransportLayerAddress
  | siptoLgwTransportLayerAddress
  | relayNodeIndicator
  | endIndication
  | dlCpSecurityInformation
  | routingId
  | mdtPrivacyIndicator
  | cdma2000HoStatus
  | enbName
  | mmeName
  | defaultPagingDrx
  | nbIotDefaultPagingDrx
  | supportedTas
  | csgIdList
  | connectedEnGnbs
  | servedPlmns
  | servedDcns
  | gummeiType
  | iabSupported
  | mmeRelaySupportIndicator
  | ueRetentionInformation
  deriving DecidableEq, Repr

/-- Stored information: an opaque value per kind. -/
abbrev Store := Info → Option Nat

/-- Nothing stored. -/
def Store.empty : Store := fun _ => none

/-- Replaces one piece of information. -/
def Store.set (s : Store) (k : Info) (v : Option Nat) : Store := fun j => if j = k then v else s j

theorem Store.set_same (s : Store) (k : Info) (v : Option Nat) : s.set k v k = v := by
  simp [Store.set]

theorem Store.set_other (s : Store) {k j : Info} (v : Option Nat) (h : j ≠ k) :
    s.set k v j = s j := by
  simp [Store.set, h]

/-- The IEs of a received message with their (opaque) values. -/
abbrev Received := List (Info × Nat)

/-- The value of an IE of a received message. -/
def Received.get (m : Received) (k : Info) : Option Nat := (m.find? (·.1 == k)).map (·.2)

/-- What the receiving node supports and in which cell the UE is. -/
structure Env where
  supported : Info → Bool := fun _ => true
  hybridCell : Bool := false
  csgCell : Bool := false

/-- When a rule applies. -/
inductive Condition where
  | always
  /-- "shall, if supported". -/
  | ifSupported
  /-- The Enhanced Coverage Restricted IE is not set to restricted, neither in the message nor
  in the UE context (value 1). -/
  | enhancedCoverageNotRestricted
  /-- The serving cell is a hybrid cell. -/
  | hybridCell
  deriving DecidableEq, Repr

/-- What is done with a present IE. -/
inductive Action where
  | store
  /-- Remove the information held in the target slot. -/
  | remove
  deriving DecidableEq, Repr

/-- "If the `ie` IE is included, keep it in the `target` slot". -/
structure Rule where
  ie : Info
  target : Info := ie
  cond : Condition := .always
  action : Action := .store
  deriving DecidableEq, Repr

/-- A plain "shall store" rule. -/
abbrev Rule.keep (k : Info) : Rule := { ie := k }

/-- A "shall, if supported, store" rule. -/
abbrev Rule.ifSup (k : Info) : Rule := { ie := k, cond := .ifSupported }

/-- Whether a condition holds. `before` is the stored information when the message arrives. -/
def Condition.holds (env : Env) (m : Received) (before : Store) (ie : Info) : Condition → Bool
  | .always => true
  | .ifSupported => env.supported ie
  | .enhancedCoverageNotRestricted =>
    m.get .enhancedCoverageRestricted != some 1 && before .enhancedCoverageRestricted != some 1
  | .hybridCell => env.hybridCell

/-- Applies one rule to the store `s`. -/
def Rule.apply (env : Env) (m : Received) (before : Store) (s : Store) (r : Rule) : Store :=
  match m.get r.ie with
  | none => s
  | some v =>
    if r.cond.holds env m before r.ie then
      match r.action with
      | .store => s.set r.target (some v)
      | .remove => s.set r.target none
    else s

/-- The stored information after receiving `m`. -/
def applyRules (env : Env) (rules : List Rule) (m : Received) (s : Store) : Store :=
  rules.foldl (Rule.apply env m s) s

theorem Rule.apply_other (env : Env) (m : Received) (before s : Store) (r : Rule) {k : Info}
    (h : k ≠ r.target) : r.apply env m before s k = s k := by
  unfold Rule.apply
  cases m.get r.ie with
  | none => rfl
  | some v =>
    cases r.cond.holds env m before r.ie
    · rfl
    · cases r.action <;> exact Store.set_other _ _ h

theorem Rule.apply_absent (env : Env) (m : Received) (before s : Store) (r : Rule)
    (h : m.get r.ie = none) : r.apply env m before s = s := by
  simp [Rule.apply, h]

private theorem foldl_keep (env : Env) (m : Received) (before : Store) (k : Info) :
    ∀ (rules : List Rule) (s : Store), (∀ r ∈ rules, r.target = k → m.get r.ie = none) →
      rules.foldl (Rule.apply env m before) s k = s k := by
  intro rules
  induction rules with
  | nil => intro s _; rfl
  | cons r t ih =>
    intro s h
    rw [List.foldl_cons, ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    by_cases hk : k = r.target
    · rw [Rule.apply_absent _ _ _ _ _ (h r (List.mem_cons_self ..) hk.symm)]
    · exact Rule.apply_other _ _ _ _ _ hk

/-- Absent IEs leave the stored information unchanged. -/
theorem applyRules_absent (env : Env) (rules : List Rule) (m : Received) (s : Store) (k : Info)
    (h : ∀ r ∈ rules, r.target = k → m.get r.ie = none) : applyRules env rules m s k = s k :=
  foldl_keep env m s k rules s h

/-- Information that only storing rules write is never lost by receiving a message. -/
theorem applyRules_keeps_some (env : Env) (rules : List Rule) (m : Received) (s : Store)
    (k : Info) (hr : ∀ r ∈ rules, r.target = k → r.action = .store) (h : (s k).isSome) :
    (applyRules env rules m s k).isSome := by
  unfold applyRules
  suffices ∀ (l : List Rule) (acc : Store), (∀ r ∈ l, r.target = k → r.action = .store) →
      (acc k).isSome → (l.foldl (Rule.apply env m s) acc k).isSome from this rules s hr h
  intro l
  induction l with
  | nil => intro _ _ h; exact h
  | cons x t ih =>
    intro acc hl ha
    rw [List.foldl_cons]
    refine ih _ (fun r hm => hl r (List.mem_cons_of_mem _ hm)) ?_
    by_cases hk : k = x.target
    · have hx := hl x (List.mem_cons_self ..) hk.symm
      unfold Rule.apply
      cases m.get x.ie with
      | none => exact ha
      | some v =>
        cases x.cond.holds env m s x.ie with
        | false => exact ha
        | true => simp [hx, hk, Store.set_same]
    · rw [Rule.apply_other _ _ _ _ _ hk]
      exact ha

/-- A present IE whose condition holds is stored, provided no other rule writes the same slot. -/
theorem applyRules_stored (env : Env) (rules : List Rule) (m : Received) (s : Store) (r : Rule)
    (v : Nat) (hnd : (rules.map (·.target)).Nodup) (hr : r ∈ rules) (hv : m.get r.ie = some v)
    (hc : r.cond.holds env m s r.ie = true) (ha : r.action = .store) :
    applyRules env rules m s r.target = some v := by
  unfold applyRules
  suffices ∀ (l : List Rule) (acc : Store), (l.map (·.target)).Nodup → r ∈ l →
      l.foldl (Rule.apply env m s) acc r.target = some v from this rules s hnd hr
  intro l
  induction l with
  | nil => intro _ _ h; exact absurd h (List.not_mem_nil)
  | cons x t ih =>
    intro acc hn hm
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hm with h | h
    · subst h
      rw [foldl_keep]
      · simp [Rule.apply, hv, hc, ha, Store.set_same]
      · intro y hy hyt
        exact absurd (List.mem_map.mpr ⟨y, hy, hyt⟩) hn.1
    · exact ih _ hn.2 h

end FiveGLean.TS36413
