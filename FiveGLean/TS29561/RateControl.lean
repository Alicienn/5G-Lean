/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.CIoT.RateControl
import FiveGLean.TS29561.Types

/-!
# TS 29.561 annex A.2: rate control of small data

Small Data Rate Control and Serving PLMN rate control as the UPF or NEF sees them. The counting
rules are those of TS 23.501 (`FiveGLean.TS23501.CIoT`); this file adds what is signalled and
what the UPF or NEF keeps. `enforce_never_exceeds` bounds the traffic in one time unit.
-/

namespace FiveGLean.TS29561

open FiveGLean.Spec
open FiveGLean.TS23501.CIoT (SmallDataRate ServingPlmnRate)

/-! ## Small Data Rate Control (clause A.2.2) -/

/-- The time units of the limits. -/
inductive TimeUnit where
  | minute
  | hour
  | day
  | week
  deriving DecidableEq, Repr

@[req "REQ-29561-A.2.2-005"]
def TimeUnit.seconds : TimeUnit → Nat
  | .minute => 60
  | .hour => 3600
  | .day => 86400
  | .week => 604800

/-- The parameters: the maximum DL and UL data packets per time unit, and the maximum number of
additional UL exception reports per time unit. -/
@[req "REQ-29561-A.2.2-001" "REQ-29561-A.2.2-002" "REQ-29561-A.2.2-003"
  "REQ-29561-A.2.2-004"]
structure SmallDataParams where
  unit : TimeUnit
  maxDl : Nat
  maxUl : Nat
  maxExceptions : Nat
  deriving DecidableEq, Repr

/-- The part counted by the rules of TS 23.501, for one direction. -/
def SmallDataParams.ulRate (p : SmallDataParams) : SmallDataRate := ⟨p.maxUl, p.maxExceptions⟩

def SmallDataParams.dlRate (p : SmallDataParams) : SmallDataRate := ⟨p.maxDl, 0⟩

/-- Who gets what at establishment: the UL parameters to the UE in ePCO, the DL (and possibly
UL) ones to the UPF or NEF. -/
structure RateSignalling where
  ueEpco : Option Nat
  anchorDl : Option Nat
  anchorUl : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-29561-A.2.2-006"]
def signalAtEstablishment (ueSupports configured : Bool) (p : SmallDataParams)
    (alsoUl : Bool) : RateSignalling :=
  if ueSupports && configured then
    ⟨some p.maxUl, some p.maxDl, if alsoUl then some p.maxUl else none⟩
  else ⟨none, none, none⟩

theorem nothing_without_support (c : Bool) (p : SmallDataParams) (u : Bool) :
    signalAtEstablishment false c p u = ⟨none, none, none⟩ := rfl

/-- A remaining rate, with its validity time, applies before the configured one. -/
structure Remaining where
  limit : Nat
  validUntil : Nat
  deriving DecidableEq, Repr

@[req "REQ-29561-A.2.2-007"]
def effectiveLimit (configured : Nat) (remaining : Option Remaining) (now : Nat) : Nat :=
  match remaining with
  | some r => if now < r.validUntil then r.limit else configured
  | none => configured

theorem remaining_first (c : Nat) (r : Remaining) (now : Nat) (h : now < r.validUntil) :
    effectiveLimit c (some r) now = r.limit := by simp [effectiveLimit, h]

theorem configured_after (c : Nat) (r : Remaining) (now : Nat) (h : r.validUntil ≤ now) :
    effectiveLimit c (some r) now = c := by
  show (if now < r.validUntil then r.limit else c) = c
  rw [ite_eq_right (by omega)]

/-- A change of the UL parameters needs a PDU session modification carrying them in ePCO (and
they may also be sent to the UPF or NEF); a change of the DL ones is sent to the UPF or NEF. -/
structure Modification where
  sessionModification : Bool
  toAnchorUl : Bool
  toAnchorDl : Bool
  deriving DecidableEq, Repr

@[req "REQ-29561-A.2.2-008" "REQ-29561-A.2.2-009" "REQ-29561-A.2.2-010"]
def onModification (old new : SmallDataParams) (ulToAnchor : Bool) : Modification :=
  ⟨decide (old.maxUl ≠ new.maxUl), decide (old.maxUl ≠ new.maxUl) && ulToAnchor,
    decide (old.maxDl ≠ new.maxDl)⟩

theorem no_change_no_signalling (p : SmallDataParams) (u : Bool) :
    onModification p p u = ⟨false, false, false⟩ := by simp [onModification]

/-- One time window of enforcement: count packets accepted up to the limit. -/
def enforce (limit : Nat) (count : Nat) : List Unit → Nat
  | [] => count
  | _ :: t => if count < limit then enforce limit (count + 1) t else enforce limit count t

/-- **In one time unit, at most `limit` packets pass**, however many arrive. The UPF or NEF
enforces the DL limit and may enforce the UL one. -/
@[req "REQ-29561-A.2.2-011"]
theorem enforce_never_exceeds (limit : Nat) (pkts : List Unit) (c : Nat) (h : c ≤ limit) :
    enforce limit c pkts ≤ limit := by
  induction pkts generalizing c with
  | nil => exact h
  | cons _ t ih =>
    unfold enforce
    split
    · exact ih (c + 1) (by omega)
    · exact ih c h

/-! ## Serving PLMN rate control (clause A.2.3) -/

/-- "X NAS Data PDUs per deci hour", with X an integer of at least 10. -/
@[req "REQ-29561-A.2.3-001"]
def servingRate (x : Nat) : Option ServingPlmnRate :=
  if h : 10 ≤ x then some ⟨x, h⟩ else none

theorem servingRate_floor (x : Nat) (r : ServingPlmnRate) (_h : servingRate x = some r) :
    10 ≤ r.perDeciHour := r.atLeast10

theorem servingRate_below (x : Nat) (h : x < 10) : servingRate x = none := by
  unfold servingRate
  rw [dite_eq_right (by omega)]

/-- What the SMF tells the UPF or NEF. -/
inductive RateInfo where
  | rate (x : ServingPlmnRate)
  | notApplicable
  | absent

/-- The UPF or NEF keeps the latest information: a new one replaces the old, none keeps it
valid, and "does not apply" removes it. -/
@[req "REQ-29561-A.2.3-002" "REQ-29561-A.2.3-005" "REQ-29561-A.2.3-006"
  "REQ-29561-A.2.3-007"]
def store (current : Option ServingPlmnRate) : RateInfo → Option ServingPlmnRate
  | .rate x => some x
  | .absent => current
  | .notApplicable => none

@[req "REQ-29561-A.2.3-008"]
theorem store_removes (c : Option ServingPlmnRate) : store c .notApplicable = none := rfl

theorem store_keeps (c : Option ServingPlmnRate) : store c .absent = c := rfl

theorem store_replaces (c : Option ServingPlmnRate) (x : ServingPlmnRate) :
    store c (.rate x) = some x := rfl

/-- The UE enforces the UL rate it got from the (V-)SMF; the (V-)SMF may enforce UL or DL. -/
@[req "REQ-29561-A.2.3-003" "REQ-29561-A.2.3-004"]
def enforcedBy (uplink : Bool) (smfEnforces : Bool) : List String :=
  if uplink then "UE" :: (if smfEnforces then ["V-SMF"] else [])
  else "UPF or NEF" :: (if smfEnforces then ["V-SMF"] else [])

end FiveGLean.TS29561
