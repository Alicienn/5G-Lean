/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS23003.Plmn

/-!
# TS 24.302: shared notions

Back-off timer values and retry restrictions, which TS 24.302 uses both over the trusted WLAN
(clause 6.4.2.6) and towards the ePDG (clause 7.2.2.2): the UE must not try again until it is
switched off, until the UICC holding the USIM is removed, or until a timer expires.
-/

namespace FiveGLean.TS24302

open FiveGLean.TS23003 (PlmnId)

/-- The meaning of a received back-off timer value. -/
inductive TimerValue where
  | zero
  | deactivated
  /-- A value neither zero nor deactivated, in seconds. -/
  | seconds (n : Nat)
  deriving DecidableEq, Repr

/-- What a restriction forbids. A UE compares each new attempt with these. -/
inductive Scope where
  /-- The authentication procedure to any WLAN. -/
  | anyWlan
  /-- The same PLMN (through WLANs or through any ePDG). -/
  | plmn (p : PlmnId)
  /-- The same PLMN for the same APN. -/
  | plmnApn (p : PlmnId) (apn : String)
  /-- The same WLAN for the same APN to the same PLMN. -/
  | wlanPlmnApn (wlan : String) (p : PlmnId) (apn : String)
  /-- The same APN, by SCM_REQUEST indicating a PDN connection. -/
  | apn (apn : String)
  /-- The same ePDG. -/
  | epdg (id : String)
  /-- The same WLAN. -/
  | wlan (id : String)
  /-- Any attempt (a back-off without a narrower target). -/
  | all
  deriving DecidableEq, Repr

/-- An attempt a UE considers making. -/
structure Attempt where
  wlan : Option String
  plmn : PlmnId
  apn : Option String
  epdg : Option String
  deriving DecidableEq, Repr

/-- Whether a restriction of this scope concerns the attempt. -/
def Scope.covers : Scope → Attempt → Bool
  | .anyWlan, a => a.wlan.isSome
  | .plmn p, a => a.plmn == p
  | .plmnApn p n, a => a.plmn == p && a.apn == some n
  | .wlanPlmnApn w p n, a => a.wlan == some w && a.plmn == p && a.apn == some n
  | .apn n, a => a.apn == some n
  | .epdg e, a => a.epdg == some e
  | .wlan w, a => a.wlan == some w
  | .all, _ => true

/-- A retry restriction. `until_` is the absolute expiry time of its timer, `none` when only
switching off or removing the UICC lifts it. -/
structure Restriction where
  scope : Scope
  until_ : Option Nat
  deriving DecidableEq, Repr

/-- The events that lift restrictions. -/
inductive Lift where
  | switchOff
  | uiccRemoval
  | time (now : Nat)
  deriving DecidableEq, Repr

/-- Whether an event lifts a restriction. -/
def Restriction.liftedBy (r : Restriction) : Lift → Bool
  | .switchOff => true
  | .uiccRemoval => true
  | .time now => match r.until_ with
    | some t => decide (t ≤ now)
    | none => false

/-- The restrictions that remain after an event. -/
def afterLift (rs : List Restriction) (e : Lift) : List Restriction :=
  rs.filter fun r => !r.liftedBy e

/-- Whether the UE may make the attempt. -/
def allowed (rs : List Restriction) (a : Attempt) : Bool :=
  rs.all fun r => !r.scope.covers a

theorem afterLift_switchOff (rs : List Restriction) : afterLift rs .switchOff = [] := by
  simp [afterLift, Restriction.liftedBy]

theorem afterLift_uicc (rs : List Restriction) : afterLift rs .uiccRemoval = [] := by
  simp [afterLift, Restriction.liftedBy]

/-- A restriction without a timer survives the passing of time: only switching off or removing
the UICC lifts it. -/
theorem blocked_time (rs : List Restriction) (r : Restriction) (h : r ∈ rs)
    (hu : r.until_ = none) (now : Nat) (a : Attempt) (hc : r.scope.covers a = true) :
    allowed (afterLift rs (.time now)) a = false := by
  have hm : r ∈ afterLift rs (.time now) := by
    simp [afterLift, List.mem_filter, h, Restriction.liftedBy, hu]
  simp only [allowed, List.all_eq_false]
  exact ⟨r, hm, by simp [hc]⟩

end FiveGLean.TS24302
