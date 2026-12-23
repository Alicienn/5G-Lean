/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clause 5.3.7: emergency numbers, forbidden lists and timers T3245 and T3247

Computable model of the local emergency number lists, of the erasure of the forbidden lists by
timer T3245, of the PLMN-specific attempt counters and of the handling of reject messages
received without integrity protection with timer T3247. Every `@[req]` declaration cites at most
four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.General

open FiveGLean.Spec

/-! ## Emergency numbers -/

/-- Numbers from the USIM and ME, and the two lists received from the network. -/
structure Numbers where
  usimAndMe : List Nat
  localList : List Nat
  extended : List Nat
  deriving DecidableEq, Repr

/-- A dialled number is an emergency number when any of the lists holds it. -/
@[req "REQ-24301-5.3.7-001"]
def isEmergency (n : Numbers) (dialled : Nat) : Bool :=
  n.usimAndMe.contains dialled || n.localList.contains dialled || n.extended.contains dialled

/-- Domain selected for an emergency session. -/
inductive Domain where
  | ps
  | cs
  deriving DecidableEq, Repr

/-- How an emergency session is started. -/
inductive Setup where
  | ims
  | emergencySetup
  | setup
  deriving DecidableEq, Repr

/-- PS domain uses TS 24.229; in the CS domain the local list and the USIM and ME numbers choose
between EMERGENCY SETUP and SETUP. -/
@[req "REQ-24301-5.3.7-002", req "REQ-24301-5.3.7-003", req "REQ-24301-5.3.7-004"]
def setupFor (d : Domain) (n : Numbers) (dialled : Nat) : Setup :=
  match d with
  | .ps => .ims
  | .cs =>
    if n.usimAndMe.contains dialled || n.localList.contains dialled then .emergencySetup
    else .setup

/-- Validity of the extended list, from the EENLV field. -/
inductive Validity where
  | plmnOnly
  | country
  deriving DecidableEq, Repr

/-- The number lists a network sends. -/
structure Offer where
  localList : Option (List Nat)
  extended : Option (List Nat)
  validity : Validity := .country
  deriving DecidableEq, Repr

/-- The network may send either or both lists in ATTACH ACCEPT or TAU ACCEPT. -/
def offer (localList extended : Option (List Nat)) : Offer := ⟨localList, extended, .country⟩

/-- The stored lists and the validity of the extended one. -/
structure Stored where
  localList : List Nat := []
  extended : List Nat := []
  validity : Validity := .country
  deriving DecidableEq, Repr

/-- Up to ten local and twenty extended entries are stored. -/
def capacity : Nat × Nat := (10, 20)

/-- A received list replaces the stored one and is stored; both received lists are also passed
on. -/
@[req "REQ-24301-5.3.7-006", req "REQ-24301-5.3.7-007", req "REQ-24301-5.3.7-008"]
def receive (s : Stored) (o : Offer) : Stored × (Option (List Nat) × Option (List Nat)) :=
  ({ localList := (o.localList.map (·.take capacity.1)).getD s.localList,
     extended := (o.extended.map (·.take capacity.2)).getD s.extended,
     validity := if o.extended.isSome then o.validity else s.validity },
   (o.localList, o.extended))

/-- What the upper layers are given. -/
structure ToUpperLayers where
  localList : Option (List Nat)
  extended : Option (List Nat)
  deriving DecidableEq, Repr

/-- The upper layers get the received local list, the received extended list, or both. -/
@[req "REQ-24301-5.3.7-009"]
def toUpperLayers (o : Offer) : ToUpperLayers :=
  { localList := o.localList, extended := o.extended }

/-- A list of up to ten local and twenty extended entries from the network is stored whole. -/
@[req "REQ-24301-5.3.7-015"]
theorem receive_stores (s : Stored) (l e : List Nat) (v : Validity) (hl : l.length ≤ 10)
    (he : e.length ≤ 20) :
    (receive s ⟨some l, some e, v⟩).1.localList = l ∧
      (receive s ⟨some l, some e, v⟩).1.extended = e := by
  simp [receive, capacity, List.take_of_length_le hl, List.take_of_length_le he]

/-- The stored local list after an accept message without one: kept, except after a registration
in another country than that of the PLMN that sent it. -/
@[req "REQ-24301-5.3.7-010"]
def localAfterAccept (s : Stored) (o : Offer) (otherCountry : Bool) : Option (List Nat) :=
  if o.localList.isNone then some (if otherCountry then [] else s.localList) else none

/-- The stored extended list after an accept message without one: kept while the registered PLMN
is the same; after a PLMN change, deleted when valid in that PLMN only, and otherwise kept except
in another country. -/
@[req "REQ-24301-5.3.7-011", req "REQ-24301-5.3.7-012", req "REQ-24301-5.3.7-013"]
def extendedAfterAccept (s : Stored) (o : Offer) (plmnChanged otherCountry : Bool) :
    Option (List Nat) :=
  if o.extended.isNone then
    some (if plmnChanged && (s.validity == .plmnOnly || otherCountry) then [] else s.extended)
  else none

/-- Both lists are deleted at switch off and USIM removal. -/
@[req "REQ-24301-5.3.7-014"]
def onSwitchOffOrRemoval (_ : Stored) : Stored := {}

/-! ## Timer T3245 -/

/-- Lists and validity flags that T3245 restores. -/
structure Forbidden where
  plmns : List Nat := []
  s101 : List Nat := []
  gprs : List Nat := []
  invalidEps : Bool := false
  invalidNonEps : Bool := false
  t3245 : Option Nat := none
  deriving DecidableEq, Repr

/-- Adding a PLMN or invalidating the USIM starts T3245 if it is not running. -/
@[req "REQ-24301-5.3.7-016"]
def onBarring (f : Forbidden) (duration : Nat) : Forbidden :=
  { f with t3245 := f.t3245.or (some duration) }

/-- On expiry the lists are erased (not for a UE attached for disaster roaming) and the USIM
is valid again. -/
@[req "REQ-24301-5.3.7-017"]
def onT3245Expiry (f : Forbidden) (disasterRoaming : Bool) : Forbidden :=
  { plmns := if disasterRoaming then f.plmns else []
    s101 := []
    gprs := if disasterRoaming then f.gprs else []
    invalidEps := false, invalidNonEps := false, t3245 := none }

/-- Time left after a switch off with `t1` left and `t` elapsed. -/
@[req "REQ-24301-5.3.7-020", req "REQ-24301-5.3.7-021"]
def afterSwitchOn (t1 : Nat) : Option Nat → Option Nat
  | some t => if t < t1 then some (t1 - t) else none
  | none => some t1

/-! ## Attempt and event counters -/

/-- Counters kept by the UE. -/
structure Counters where
  /-- Per PLMN attempt counters. -/
  attempts : List (Nat × Nat) := []
  psAttempts : List (Nat × Nat) := []
  disaster : List (Nat × Nat) := []
  invalidGprs : Nat := 0
  invalidNonGprs : Nat := 0
  inNonVolatile : Bool := false
  deriving DecidableEq, Repr

/-- A UE supporting N1 mode stores the counters in non-volatile memory. -/
@[req "REQ-24301-5.3.7-024"]
def persist (c : Counters) (n1 : Bool) : Counters := { c with inNonVolatile := n1 }

/-- Removal of the UICC erases the lists and resets the event counters. -/
@[req "REQ-24301-5.3.7-025"]
def onUiccRemoval (_ : Counters) : Counters := {}

/-- Power saving mode and MICO mode leave the counters. -/
def onPowerMode (c : Counters) (_active : Bool) : Counters := c

/-- Increment the counter of a PLMN while below the implementation maximum. -/
def bump (maximum plmn : Nat) (l : List (Nat × Nat)) : List (Nat × Nat) :=
  if l.any (·.1 == plmn) then
    l.map fun e => if e.1 == plmn && decide (e.2 < maximum) then (e.1, e.2 + 1) else e
  else if 0 < maximum then (plmn, 1) :: l else l

/-! ## Rejection without integrity protection -/

/-- The causes that start T3247. -/
def triggeringCauses : List Nat := [3, 6, 7, 8, 11, 12, 13, 14, 15, 31, 35, 36]

/-- An unprotected reject before secure exchange starts T3247 with a random value between 30 and
60 minutes, if not running. -/
@[req "REQ-24301-5.3.7-027"]
def startT3247 (secure isProtected running : Bool) (cause random : Nat) : Option Nat :=
  if !secure && !isProtected && !running && triggeringCauses.contains cause then
    some (30 + random % 31)
  else none

/-- UE registration data touched by an unprotected reject. -/
structure Registration where
  updateStatusNotAllowed : Bool := false
  identityKept : Bool := true
  equivalentPlmns : List Nat := []
  counters : Counters := {}
  fiveGDeregistered : Bool := false
  forbiddenTracking : List Nat := []
  forbiddenForUnprotected : List Nat := []
  limitedService : Bool := false
  usimEpsValid : Bool := true
  usimNonEpsValid : Bool := true
  attemptCounter : Nat := 0
  deriving DecidableEq, Repr

/-- What the UE does next. -/
inductive Next where
  | searchCell
  | searchCellSamePlmn
  | followProcedures
  | discardOrSearch
  deriving DecidableEq, Repr

/-- "EU3 ROAMING NOT ALLOWED": the identity and the TAI list are deleted. -/
@[req "REQ-24301-5.3.7-029", req "REQ-24301-5.3.7-038"]
def roamingNotAllowed (r : Registration) : Registration :=
  { r with updateStatusNotAllowed := true, identityKept := false }

/-- The current tracking area is stored as forbidden for roaming and remembered as such, and the
UE has limited service. -/
@[req "REQ-24301-5.3.7-032", req "REQ-24301-5.3.7-045"]
def forbidTracking (r : Registration) (tai : Nat) : Registration :=
  { r with
    forbiddenTracking := tai :: r.forbiddenTracking
    forbiddenForUnprotected := tai :: r.forbiddenForUnprotected
    limitedService := true }

/-- Causes #3, #6, #7 and #8 with a GPRS event counter below its maximum: the count goes up
and the UE either deregisters and searches another cell, or follows the general procedures. -/
@[req "REQ-24301-5.3.7-028", req "REQ-24301-5.3.7-030", req "REQ-24301-5.3.7-035",
  req "REQ-24301-5.3.7-033"]
def onUsimCause (r : Registration) (maximum tai : Nat) (deregister : Bool) :
    Registration × Next :=
  if r.counters.invalidGprs < maximum then
    let counted := { r with
      counters := { r.counters with invalidGprs := r.counters.invalidGprs + 1 } }
    if deregister then
      (forbidTracking (roamingNotAllowed counted) tai, .searchCell)
    else (counted, .followProcedures)
  else (r, .followProcedures)

/-- Otherwise, and for #12, #13 and #15, the general procedures apply. -/
@[req "REQ-24301-5.3.7-034", req "REQ-24301-5.3.7-036", req "REQ-24301-5.3.7-037",
  req "REQ-24301-5.3.7-053"]
def followsProcedures (cause : Nat) (counterBelowMaximum : Bool) : Bool :=
  cause = 12 || cause = 13 || cause = 15 || cause = 80 ||
    ((cause = 3 || cause = 6 || cause = 7 || cause = 8) && !counterBelowMaximum)

/-- In single registration mode, cause #8 also deregisters the 5GMM side. -/
@[req "REQ-24301-5.3.7-031"]
def onCause8FiveG (r : Registration) (singleRegistration : Bool) (cause : Nat) : Registration :=
  if singleRegistration && cause = 8 then { r with fiveGDeregistered := true } else r

/-- At home, causes #11, #14, #35 and #36 forbid roaming, drop the equivalent PLMNs and reset the
attempt counter. -/
@[req "REQ-24301-5.3.7-039", req "REQ-24301-5.3.7-040"]
def onHomeForbidden (r : Registration) : Registration :=
  { roamingNotAllowed r with equivalentPlmns := [], attemptCounter := 0 }

/-- The GMM handling per cause, when A/Gb or Iu mode is supported: that of the same cause for
#11 and #14, that of #11 for #35 and #36. -/
@[req "REQ-24301-5.3.7-041", req "REQ-24301-5.3.7-042"]
def gmmCause (twoGOrThreeG : Bool) (cause : Nat) : Option Nat :=
  if !twoGOrThreeG then none
  else if cause = 11 ∨ cause = 14 then some cause
  else if cause = 35 ∨ cause = 36 then some 11
  else none

/-- 5GMM handling in single registration mode: that of the received cause for #11 and #36, a
deregistration for #14 and #35. -/
@[req "REQ-24301-5.3.7-043", req "REQ-24301-5.3.7-044"]
def fiveGHandling (singleRegistration : Bool) (cause : Nat) : Option (Nat ⊕ Unit) :=
  if !singleRegistration then none
  else if cause = 11 ∨ cause = 36 then some (.inl cause)
  else if cause = 14 ∨ cause = 35 then some (.inr ())
  else none

/-- The home handling ends with a search for a cell in the same PLMN. -/
def homeSearch (_r : Registration) : Next := .searchCellSamePlmn

/-- Outside the home PLMN, #11, #35 and #36 bump the attempt counter and #14 the PS one. -/
@[req "REQ-24301-5.3.7-047", req "REQ-24301-5.3.7-048", req "REQ-24301-5.3.7-054"]
def onVisitedReject (c : Counters) (maximum plmn cause : Nat) : Counters :=
  if cause = 11 ∨ cause = 35 ∨ cause = 36 then
    { c with attempts := bump maximum plmn c.attempts }
  else if cause = 14 then { c with psAttempts := bump maximum plmn c.psAttempts }
  else if cause = 80 then { c with disaster := bump maximum plmn c.disaster }
  else c

/-- A CIoT UE may discard #31, else it bars roaming, forbids the tracking area and searches. -/
@[req "REQ-24301-5.3.7-049", req "REQ-24301-5.3.7-050", req "REQ-24301-5.3.7-051",
  req "REQ-24301-5.3.7-052"]
def onCause31 (r : Registration) (ciot discards : Bool) (tai : Nat) : Registration × Next :=
  if ciot && !discards then
    ({ r with
        updateStatusNotAllowed := true
        forbiddenTracking := tai :: r.forbiddenTracking
        forbiddenForUnprotected := tai :: r.forbiddenForUnprotected }, .searchCell)
  else (r, .discardOrSearch)

/-! ## Expiry of T3247 and removal of PLMNs -/

/-- A counter permits validity when the UE keeps none or it is below the maximum. -/
def permits (maximum : Nat) : Option Nat → Bool
  | none => true
  | some n => n < maximum

/-- On expiry the tracking areas stored for unprotected rejects are removed. -/
@[req "REQ-24301-5.3.7-055", req "REQ-24301-5.3.7-056"]
def removeUnprotected (r : Registration) : Registration :=
  { r with
    forbiddenTracking := r.forbiddenTracking.filter (!r.forbiddenForUnprotected.contains ·)
    forbiddenForUnprotected := [] }

/-- The USIM becomes valid for EPS unless the GPRS counter reached its maximum. -/
@[req "REQ-24301-5.3.7-057", req "REQ-24301-5.3.7-058"]
def validForEps (maximum : Nat) (counter : Option Nat) : Bool := permits maximum counter

/-- The same for non-EPS services. -/
@[req "REQ-24301-5.3.7-059", req "REQ-24301-5.3.7-060", req "REQ-24301-5.3.7-061"]
def validForNonEps (maximum : Nat) (counter : Option Nat) : Bool := permits maximum counter

/-- PLMNs whose counter is above zero and below the maximum are removed from a forbidden list. -/
def removeCounted (maximum : Nat) (counters : List (Nat × Nat)) (list : List Nat) : List Nat :=
  list.filter fun p => !counters.any fun e => e.1 == p && decide (0 < e.2 ∧ e.2 < maximum)

/-- If the forbidden GPRS list becomes empty, E-UTRA is enabled again. -/
@[req "REQ-24301-5.3.7-062"]
def reenablesEutra (maximum : Nat) (counters : List (Nat × Nat)) (gprs : List Nat) : Bool :=
  (removeCounted maximum counters gprs).isEmpty

/-- At switch off, and possibly at USIM removal, counted PLMNs leave the forbidden list. -/
@[req "REQ-24301-5.3.7-063", req "REQ-24301-5.3.7-064"]
def atSwitchOff (maximum : Nat) (c : Counters) (forbidden : List Nat) : List Nat :=
  removeCounted maximum c.attempts forbidden

/-- A PLMN removed from the forbidden list has its counter reset. -/
@[req "REQ-24301-5.3.7-065"]
def onPlmnRemoved (plmn : Nat) (c : Counters) : Counters :=
  { c with attempts := c.attempts.filter (·.1 != plmn) }

/-! ## Properties -/

/-- A counter at its maximum is not increased. -/
theorem onUsimCause_bounded (r : Registration) (m t : Nat) (d : Bool)
    (h : r.counters.invalidGprs ≤ m) : (onUsimCause r m t d).1.counters.invalidGprs ≤ m := by
  unfold onUsimCause forbidTracking roamingNotAllowed
  split
  · split <;> (simp only; omega)
  · exact h

end FiveGLean.TS24301.General
