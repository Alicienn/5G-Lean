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
@[req "REQ-24301-5.3.7-002", req "REQ-24301-5.3.7-004"]
def setupFor (d : Domain) (n : Numbers) (dialled : Nat) : Setup :=
  match d with
  | .ps => .ims
  | .cs =>
    if n.usimAndMe.contains dialled || n.localList.contains dialled then .emergencySetup
    else .setup

/-- The kind of mobile originating CS fallback that an EXTENDED SERVICE REQUEST indicates. -/
inductive CsFallbackKind where
  | call
  | emergencyCall
  deriving DecidableEq, Repr

/-- What a call in the CS domain makes the UE and its call control entity send. -/
structure CsCall where
  extendedServiceRequest : Option CsFallbackKind
  callControl : Setup
  deriving DecidableEq, Repr

/-- In the CS domain the stored local list and the USIM and ME numbers decide both the EXTENDED
SERVICE REQUEST, sent when the call uses CS fallback, and the call control message. -/
@[req "REQ-24301-5.3.7-003"]
def csCall (usesCsFallback : Bool) (n : Numbers) (dialled : Nat) : CsCall :=
  let emergency := n.usimAndMe.contains dialled || n.localList.contains dialled
  { extendedServiceRequest :=
      if usesCsFallback then some (if emergency then .emergencyCall else .call) else none
    callControl := setupFor .cs n dialled }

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

/-- In a UE configured to use T3245, adding a PLMN to a forbidden list or invalidating the USIM
starts T3245 if it is not running. -/
@[req "REQ-24301-5.3.7-016"]
def onBarring (usesT3245 : Bool) (f : Forbidden) (duration : Nat) : Forbidden :=
  if usesT3245 then { f with t3245 := f.t3245.or (some duration) } else f

/-- On expiry the lists are erased (not for a UE attached for disaster roaming) and the USIM
is valid again. -/
@[req "REQ-24301-5.3.7-017"]
def onT3245Expiry (f : Forbidden) (disasterRoaming : Bool) : Forbidden :=
  { plmns := if disasterRoaming then f.plmns else []
    s101 := []
    gprs := if disasterRoaming then f.gprs else []
    invalidEps := false, invalidNonEps := false, t3245 := none }

/-- What becomes of a T3245 that was running at switch off. -/
inductive T3245AtSwitchOn where
  | restart (value : Nat)
  | asOnExpiry
  deriving DecidableEq, Repr

/-- Switch on with the same USIM, `t1` left at switch off and `t` elapsed, if the UE can tell.
These rules say nothing about another USIM. -/
@[req "REQ-24301-5.3.7-020", req "REQ-24301-5.3.7-021"]
def afterSwitchOn (sameUsim : Bool) (t1 : Nat) (elapsed : Option Nat) :
    Option T3245AtSwitchOn :=
  if !sameUsim then none
  else match elapsed with
    | some t => if t < t1 then some (.restart (t1 - t)) else some .asOnExpiry
    | none => some (.restart t1)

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

/-- The message in which an EMM cause arrives. -/
inductive Rejecting where
  | attachReject
  | trackingAreaUpdateReject
  | serviceReject
  | otherMessage
  deriving DecidableEq, Repr

/-- A reject in one of the three messages, without integrity protection and before the network
has established secure exchange. -/
def unprotectedReject (m : Rejecting) (secure isProtected : Bool) : Bool :=
  m != .otherMessage && !secure && !isProtected

/-- How a reject arrived, and whether the UE is configured to use T3245. -/
structure Arrival where
  message : Rejecting
  secure : Bool := false
  isProtected : Bool := false
  usesT3245 : Bool := false
  deriving DecidableEq, Repr

/-- The rules for rejects without integrity protection bind a UE that is not configured to use
T3245. -/
def Arrival.covered (a : Arrival) : Bool :=
  !a.usesT3245 && unprotectedReject a.message a.secure a.isProtected

/-- A covered reject starts T3247, if not running, with a random value between 30 and 60
minutes. -/
@[req "REQ-24301-5.3.7-027"]
def startT3247 (a : Arrival) (running : Bool) (cause random : Nat) : Option Nat :=
  if a.covered && !running && triggeringCauses.contains cause then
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

/-- The causes #3, #6, #7 and #8 about the USIM. -/
def usimCauses : List Nat := [3, 6, 7, 8]

/-- The UE maintains the event counter for GPRS services and it is below its maximum, for one of
the USIM causes. `gprsMax` is `none` when the UE maintains no such counter. -/
def gprsCounted (c : Counters) (gprsMax : Option Nat) (cause : Nat) : Bool :=
  usimCauses.contains cause && gprsMax.any (c.invalidGprs < ·)

/-- The count of the event: the GPRS counter goes up and, for #3, #6 and #8, the non-GPRS counter
too while below its maximum. -/
def countUsimEvent (c : Counters) (nonGprsMax : Option Nat) (cause : Nat) : Counters :=
  { c with
    invalidGprs := c.invalidGprs + 1
    invalidNonGprs :=
      if [3, 6, 8].contains cause && nonGprsMax.any (c.invalidNonGprs < ·) then
        c.invalidNonGprs + 1
      else c.invalidNonGprs }

/-- The outcome of an unprotected reject. -/
structure Outcome where
  registration : Registration
  proceedsPerGeneralClauses : Bool
  searchesAnotherArea : Bool
  deriving DecidableEq, Repr

/-- With the GPRS counter below its maximum, the UE may bar roaming, delete its identities, count
the event, forbid the current tracking area and take limited service. -/
@[req "REQ-24301-5.3.7-028", req "REQ-24301-5.3.7-029", req "REQ-24301-5.3.7-030",
  req "REQ-24301-5.3.7-032"]
def deregisterOnUsimCause (a : Arrival) (r : Registration) (gprsMax nonGprsMax : Option Nat)
    (cause tai : Nat) : Option Outcome :=
  if a.covered && gprsCounted r.counters gprsMax cause then
    some
      { registration :=
          { r with
            updateStatusNotAllowed := true
            identityKept := false
            equivalentPlmns := if [3, 6, 8].contains cause then [] else r.equivalentPlmns
            counters := countUsimEvent r.counters nonGprsMax cause
            attemptCounter := 0
            forbiddenTracking := tai :: r.forbiddenTracking
            forbiddenForUnprotected := tai :: r.forbiddenForUnprotected
            limitedService := true }
        proceedsPerGeneralClauses := false
        searchesAnotherArea := true }
  else none

/-- That alternative ends with a search for a cell in another tracking or location area. -/
@[req "REQ-24301-5.3.7-033"]
theorem deregisterOnUsimCause_searches (a : Arrival) (r : Registration) (g n : Option Nat)
    (cause tai : Nat) (ha : a.covered = true) (hc : gprsCounted r.counters g cause = true) :
    ∃ o, deregisterOnUsimCause a r g n cause tai = some o ∧ o.searchesAnotherArea = true := by
  simp [deregisterOnUsimCause, ha, hc]

/-- The other alternative proceeds by the general clauses, counting the event while the GPRS
counter is below its maximum; without that the general clauses apply alone. -/
@[req "REQ-24301-5.3.7-034", req "REQ-24301-5.3.7-035"]
def proceedOnUsimCause (a : Arrival) (r : Registration) (gprsMax nonGprsMax : Option Nat)
    (cause : Nat) : Option Outcome :=
  if a.covered && usimCauses.contains cause then
    some
      { registration :=
          if gprsCounted r.counters gprsMax cause then
            { r with counters := countUsimEvent r.counters nonGprsMax cause }
          else r
        proceedsPerGeneralClauses := true
        searchesAnotherArea := false }
  else none

/-- After such a reject the general procedures apply to #12, #13, #15 and #80, and to the USIM
causes without a GPRS counter below its maximum. #80 is not in the list of causes that introduces
these actions although an item of that list treats it. -/
@[req "REQ-24301-5.3.7-036" "REQ-24301-5.3.7-037" "REQ-24301-5.3.7-053"]
def followsProcedures (a : Arrival) (c : Counters) (gprsMax : Option Nat) (cause : Nat) :
    Bool :=
  a.covered &&
    ([12, 13, 15, 80].contains cause || (usimCauses.contains cause && !gprsCounted c gprsMax cause))

/-- The causes #11, #14, #35 and #36 about the PLMN. -/
def plmnCauses : List Nat := [11, 14, 35, 36]

/-- In the (E)HPLMN the UE bars roaming, deletes its identities and the equivalent PLMNs, resets
the attempt counter and forbids the current tracking area. -/
@[req "REQ-24301-5.3.7-038", req "REQ-24301-5.3.7-039", req "REQ-24301-5.3.7-040",
  req "REQ-24301-5.3.7-045"]
def onHomeReject (a : Arrival) (r : Registration) (home : Bool) (cause tai : Nat) :
    Option Registration :=
  if a.covered && home && plmnCauses.contains cause then
    some
      { r with
        updateStatusNotAllowed := true
        identityKept := false
        equivalentPlmns := []
        attemptCounter := 0
        forbiddenTracking := tai :: r.forbiddenTracking
        forbiddenForUnprotected := tai :: r.forbiddenForUnprotected
        limitedService := true }
  else none

/-- The GMM handling when A/Gb or Iu mode is supported: that of the received cause for #11 and
#14, that of #11 for #35 and #36. The result is the GMM cause whose handling applies. -/
@[req "REQ-24301-5.3.7-041", req "REQ-24301-5.3.7-042"]
def gmmAsCause (a : Arrival) (home supportsGsmOrUmts : Bool) (cause : Nat) : Option Nat :=
  if !a.covered || !home || !supportsGsmOrUmts then none
  else if cause = 11 ∨ cause = 14 then some cause
  else if cause = 35 ∨ cause = 36 then some 11
  else none

/-- In single registration mode #11 and #36 are handled in 5GMM as the same cause; the result is
that 5GMM cause. -/
@[req "REQ-24301-5.3.7-043"]
def fiveGmmAsCause (a : Arrival) (home singleRegistration : Bool) (cause : Nat) : Option Nat :=
  if a.covered && home && singleRegistration && (cause = 11 ∨ cause = 36) then some cause
  else none

/-- A deregistration on the 5GMM side for 3GPP access. -/
structure FiveGmmDeregistration where
  stateDeregistered : Bool
  statusRoamingNotAllowed : Bool
  attemptCountersReset : Bool
  identitiesDeleted : Bool
  deriving DecidableEq, Repr

/-- In single registration mode, #8 with the GPRS counter below its maximum, and #14 or #35 in the
(E)HPLMN, deregister 5GMM. -/
@[req "REQ-24301-5.3.7-031", req "REQ-24301-5.3.7-044"]
def fiveGmmDeregisters (a : Arrival) (singleRegistration counted home : Bool) (cause : Nat) :
    Option FiveGmmDeregistration :=
  if a.covered && singleRegistration &&
      ((counted && cause = 8) || (home && (cause = 14 || cause = 35))) then
    some
      { stateDeregistered := true, statusRoamingNotAllowed := true,
        attemptCountersReset := true, identitiesDeleted := true }
  else none

/-- Outside the (E)HPLMN, #11, #35 and #36 count an attempt and #14 a PS attempt for the PLMN, in
the lists that the UE maintains and below their maximum. -/
@[req "REQ-24301-5.3.7-047", req "REQ-24301-5.3.7-048"]
def countVisitedReject (a : Arrival) (c : Counters) (home : Bool)
    (attemptsMax psMax : Option Nat) (plmn cause : Nat) : Counters :=
  if !a.covered || home then c
  else
    { c with
      attempts :=
        if [11, 35, 36].contains cause then
          (attemptsMax.map fun m => bump m plmn c.attempts).getD c.attempts
        else c.attempts
      psAttempts :=
        if cause = 14 then (psMax.map fun m => bump m plmn c.psAttempts).getD c.psAttempts
        else c.psAttempts }

/-- For #80 in such a reject the attempt counter that the PLMN which sent it holds for the UE
determined PLMN with disaster condition goes up while below the maximum. -/
@[req "REQ-24301-5.3.7-054"]
def onDisasterReject (a : Arrival) (c : Counters) (maximum sender cause : Nat) : Counters :=
  if a.covered && cause = 80 then
    { c with disaster := bump maximum sender c.disaster }
  else c

/-- A UE that indicated CIoT support and does not discard #31 bars roaming, forbids the current
tracking area and searches another one. -/
@[req "REQ-24301-5.3.7-049", req "REQ-24301-5.3.7-050", req "REQ-24301-5.3.7-051",
  req "REQ-24301-5.3.7-052"]
def onCause31 (a : Arrival) (r : Registration) (ciot discards : Bool) (cause tai : Nat) :
    Option Outcome :=
  if a.covered && cause = 31 && ciot && !discards then
    some
      { registration :=
          { r with
            updateStatusNotAllowed := true
            forbiddenTracking := tai :: r.forbiddenTracking
            forbiddenForUnprotected := tai :: r.forbiddenForUnprotected }
        proceedsPerGeneralClauses := false
        searchesAnotherArea := true }
  else none

/-! ## Expiry of T3247 and removal of PLMNs -/

/-- On expiry of T3247 the tracking areas stored for unprotected rejects are removed. -/
@[req "REQ-24301-5.3.7-056"]
def removeUnprotectedAtT3247Expiry (r : Registration) : Registration :=
  { r with
    forbiddenTracking := r.forbiddenTracking.filter (!r.forbiddenForUnprotected.contains ·)
    forbiddenForUnprotected := [] }

/-- On expiry of T3247 the USIM is valid again for EPS services when the UE keeps no GPRS event
counter (`gprsMax` is `none`) or the counter is below its maximum. -/
@[req "REQ-24301-5.3.7-057", req "REQ-24301-5.3.7-058"]
def setUsimEpsValidAtT3247Expiry (gprsMax : Option Nat) (r : Registration) : Registration :=
  { r with usimEpsValid := r.usimEpsValid || gprsMax.all (r.counters.invalidGprs < ·) }

/-- The same for non-EPS services and the counter of those. -/
@[req "REQ-24301-5.3.7-059", req "REQ-24301-5.3.7-060", req "REQ-24301-5.3.7-061"]
def setUsimNonEpsValidAtT3247Expiry (nonGprsMax : Option Nat) (r : Registration) : Registration :=
  { r with
    usimNonEpsValid := r.usimNonEpsValid || nonGprsMax.all (r.counters.invalidNonGprs < ·) }

/-- PLMNs whose counter is above zero and below the maximum are removed from a forbidden list. -/
def removeCounted (maximum : Nat) (counters : List (Nat × Nat)) (list : List Nat) : List Nat :=
  list.filter fun p => !counters.any fun e => e.1 == p && decide (0 < e.2 ∧ e.2 < maximum)

/-- On expiry of T3247, if the forbidden GPRS list becomes empty, E-UTRA is enabled again. -/
@[req "REQ-24301-5.3.7-062"]
def reenablesEutraAtT3247Expiry (maximum : Nat) (counters : List (Nat × Nat)) (gprs : List Nat) : Bool :=
  (removeCounted maximum counters gprs).isEmpty

/-- At switch off the counted PLMNs leave the forbidden list. -/
@[req "REQ-24301-5.3.7-063"]
def atSwitchOff (maximum : Nat) (c : Counters) (forbidden : List Nat) : List Nat :=
  removeCounted maximum c.attempts forbidden

/-- At USIM removal the UE should do the same. -/
@[req "REQ-24301-5.3.7-064"]
def atUsimRemoval (maximum : Nat) (c : Counters) (forbidden : List Nat) : List Nat :=
  atSwitchOff maximum c forbidden

/-- A PLMN removed from the forbidden list has its counter reset. -/
@[req "REQ-24301-5.3.7-065"]
def onPlmnRemoved (plmn : Nat) (c : Counters) : Counters :=
  { c with attempts := c.attempts.filter (·.1 != plmn) }

/-! ## Properties -/

/-- A counter at its maximum is not increased. -/
theorem proceedOnUsimCause_bounded (a : Arrival) (r : Registration) (m : Nat) (n : Option Nat)
    (cause : Nat) (o : Outcome) (h : r.counters.invalidGprs ≤ m)
    (ho : proceedOnUsimCause a r (some m) n cause = some o) :
    o.registration.counters.invalidGprs ≤ m := by
  unfold proceedOnUsimCause at ho
  split at ho
  · cases ho
    simp only
    split
    · rename_i hc
      simp only [gprsCounted, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [countUsimEvent]
      omega
    · exact h
  · cases ho

end FiveGLean.TS24301.General
