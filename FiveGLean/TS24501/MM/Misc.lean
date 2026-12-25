/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.RegReject

/-!
# TS 24.501 clauses 5.3.10 to 5.3.19A: miscellaneous 5GMM functions

One section per clause: DNN and S-NSSAI based congestion control (AMF),
emergency number lists, forbidden tracking areas, equivalent PLMNs and SNPNs,
5G-GUTI deletion, eDRX, service gap control, restriction on the use of enhanced
coverage, control plane data back-off, and the T3245 timer that clears the
forbidden lists. Timers that survive a switch off (T3447, T3245) use the
explicit `PTimer` model with the `t1 - t` restart rule.

Time is counted in seconds. Random choices are inputs. PLMN and SNPN identities
and TAIs are octet strings.
-/

namespace FiveGLean.TS24501.MM.Misc

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM

/-! ## A timer that survives a switch off -/

/-- A timer counted in seconds: `remaining = some r` while it is running. -/
structure PTimer where
  remaining : Option Nat := none
  deriving DecidableEq, Repr

namespace PTimer

def running (t : PTimer) : Bool := t.remaining.isSome

/-- Start (or restart) with a value. -/
def start (v : Nat) : PTimer := { remaining := some v }

def stop : PTimer := {}

/-- Start only if the timer is not already running. -/
def startIfStopped (t : PTimer) (v : Nat) : PTimer := if t.running then t else start v

/-- One second passes; the Boolean is true when the timer expires. -/
def tick (t : PTimer) : PTimer × Bool :=
  match t.remaining with
  | none => (t, false)
  | some 0 => (stop, true)
  | some 1 => (stop, true)
  | some (n + 2) => ({ remaining := some (n + 1) }, false)

end PTimer

/-- What the UE does with a timer that was running at switch off. -/
inductive Resume where
  /-- Restart the timer with the value. -/
  | restart (v : Nat)
  /-- The time is over: the expiry behaviour applies (or, for timers that need
  no expiry handling, nothing is restarted). -/
  | expired
  deriving DecidableEq, Repr

/-- The restart rule at switch on: `t1` is the time remaining at switch off,
`elapsed` the time between switch off and switch on (`none` if the UE cannot
determine it). If `t1 > t` the timer restarts with `t1 - t`; if the UE cannot
determine `t` it restarts with `t1`; otherwise the timer has run out. -/
@[req "REQ-24501-5.3.17-018" "REQ-24501-5.3.17-019" "REQ-24501-5.3.19A.1-005"
  "REQ-24501-5.3.19A.1-006" "REQ-24501-5.3.19A.2-007" "REQ-24501-5.3.19A.2-008"]
def resume (t1 : Nat) (elapsed : Option Nat) : Resume :=
  match elapsed with
  | none => .restart t1
  | some t => if t < t1 then .restart (t1 - t) else .expired

/-- The timer value to restore at switch on, when the SIM/entry is the same. -/
def switchOn (t : PTimer) (sameSubscription : Bool) (elapsed : Option Nat) : Option Resume :=
  match t.remaining with
  | none => none
  | some t1 => if sameSubscription then some (resume t1 elapsed) else none

/-! ## Clause 5.3.10: DNN based congestion control -/

/-- The AMF may start DNN based congestion control when a DNN congestion
criterion of TS 23.501 is met. -/
def dnnCongestionControl (criteriaMet : Bool) (amfChoosesToStart : Bool := true) : Bool :=
  criteriaMet && amfChoosesToStart

/-! ## Clause 5.3.11: S-NSSAI based congestion control -/

/-- The AMF may start S-NSSAI based congestion control when a criterion of
TS 23.501 is met, or when a UE that does not support S-NSSAI location validity
information requests a PDU session for an S-NSSAI limited by an NS-AoS and is
outside the NS-AoS of the S-NSSAI. -/
@[req "REQ-24501-5.3.11-002"]
def snssaiCongestionControl (criteriaMet : Bool) (ueSupportsLocValidity nsAoSLimited ueInsideNsAoS : Bool)
    (amfChoosesToStart : Bool := true) : Bool :=
  amfChoosesToStart && (criteriaMet || (!ueSupportsLocValidity && nsAoSLimited && !ueInsideNsAoS))

/-! ## Clause 5.3.12: local emergency numbers lists (3GPP access) and 5.3.12A (non-3GPP) -/

/-- The network that sent a list: MCC (the country) and PLMN or SNPN identity. -/
structure NetId where
  mcc : Nat
  id : Bytes
  deriving DecidableEq, Repr

/-- The Extended emergency number list IE: the EENLV field (`onlyPlmn = true`:
"valid only in the PLMN from which this IE is received", otherwise "valid in
the country of the PLMN") and the numbers. -/
structure ExtIe where
  onlyPlmn : Bool
  numbers : List Bytes
  deriving DecidableEq, Repr

/-- The emergency number lists in a REGISTRATION ACCEPT message. -/
structure AcceptEm where
  localIe : Option (List Bytes) := none
  extIe : Option ExtIe := none
  deriving DecidableEq, Repr

/-- The stored lists, where each came from, and whether it was received via
non-3GPP access. `extOnlyNet`: the stored EENLV says valid only in the PLMN (an
SNPN list is always valid only in its SNPN). -/
structure Em where
  loc : List Bytes := []
  locSrc : Option NetId := none
  locNon3gpp : Bool := false
  ext : List Bytes := []
  extSrc : Option NetId := none
  extOnlyNet : Bool := false
  extNon3gpp : Bool := false
  deriving DecidableEq, Repr

/-- The UE stores up to ten local emergency numbers. -/
def maxLocalEm : Nat := 10
/-- The UE stores up to twenty extended local emergency numbers. -/
def maxExtEm : Nat := 20

/-- What goes to the upper layers: the received lists. -/
abbrev ToUpper := Option (List Bytes) × Option (List Bytes)

/-- The network side: a PLMN may send both lists; an SNPN only the extended
list, with EENLV set to "valid only in the PLMN from which this IE is
received". -/
@[req "REQ-24501-5.3.12-001" "REQ-24501-5.3.12-002" "REQ-24501-5.3.12-003"]
def amfEmergencyIes (snpn : Bool) (localList : Option (List Bytes)) (ext : Option (List Bytes))
    (onlyPlmn : Bool := true) : AcceptEm :=
  if snpn then { localIe := none, extIe := ext.map fun n => { onlyPlmn := true, numbers := n } }
  else { localIe := localList, extIe := ext.map fun n => { onlyPlmn := onlyPlmn, numbers := n } }

/-- The EENLV evaluation for the stored extended list: an SNPN list is valid only
in the SNPN regardless of the received value. -/
@[req "REQ-24501-5.3.12-004"]
def storedOnlyNet (snpn : Bool) (e : ExtIe) : Bool := snpn || e.onlyPlmn

/-- The local list on a REGISTRATION ACCEPT over 3GPP access: replaced on every
receipt, kept when absent unless the UE registered in a different country. -/
@[req "REQ-24501-5.3.12-006" "REQ-24501-5.3.12-009"]
def localOn3gpp (reg : NetId) (s : Em) : Option (List Bytes) → Em
  | some l => { s with loc := l.take maxLocalEm, locSrc := some reg, locNon3gpp := false }
  | none =>
    match s.locSrc with
    | some src => if src.mcc != reg.mcc then { s with loc := [], locSrc := none, locNon3gpp := false } else s
    | none => s

/-- The extended list is kept when absent and the registered network has not
changed; if it changed, an EENLV "only in the PLMN" deletes it and a
"country" EENLV keeps it unless the country changed. -/
@[req "REQ-24501-5.3.12-011" "REQ-24501-5.3.12-012"]
def extKeep (reg : NetId) (s : Em) : Bool :=
  match s.extSrc with
  | none => true
  | some src => if src == reg then true else if s.extOnlyNet then false else src.mcc == reg.mcc

/-- The extended list on a REGISTRATION ACCEPT over 3GPP access. -/
@[req "REQ-24501-5.3.12-007" "REQ-24501-5.3.12-010"]
def extOn3gpp (snpn : Bool) (reg : NetId) (s : Em) : Option ExtIe → Em
  | some e => { s with ext := e.numbers.take maxExtEm, extSrc := some reg, extOnlyNet := storedOnlyNet snpn e, extNon3gpp := false }
  | none => if extKeep reg s then s else { s with ext := [], extSrc := none, extOnlyNet := false, extNon3gpp := false }

/-- A REGISTRATION ACCEPT over 3GPP access: the stored lists, and the lists
provided to the upper layers (the received ones). -/
@[req "REQ-24501-5.3.12-005" "REQ-24501-5.3.12-008" "REQ-24501-5.3.12-014"]
def onAccept3gpp (snpn : Bool) (reg : NetId) (s : Em) (a : AcceptEm) : Em × ToUpper :=
  let s1 := localOn3gpp reg s a.localIe
  let s2 := extOn3gpp snpn reg s1 a.extIe
  (s2, (a.localIe.map (·.take maxLocalEm), a.extIe.map (·.numbers.take maxExtEm)))

/-- Switch off or removal of the USIM deletes both lists. -/
@[req "REQ-24501-5.3.12-013"]
def emOnSwitchOffOrUsimRemoved (_ : Em) : Em := {}

/-! ### Clause 5.3.12A: REGISTRATION ACCEPT via non-3GPP access -/

/-- The UE context of clause 5.3.12A.2. -/
structure NonCtx where
  /-- The current country, if the UE can determine it. -/
  country : Option Nat := none
  /-- The UE is registered or attached over 3GPP access. -/
  reg3gpp : Bool := false
  /-- After switch on or removal of the USIM the UE has not been registered or
  attached via 3GPP access in the current country. -/
  notRegisteredIn3gppInCountry : Bool := false
  deriving DecidableEq, Repr

/-- Clause 5.3.12A.2: store the lists received via non-3GPP access when the
country is known, not yet registered via 3GPP there, and the MCC matches. -/
def storeInCountry (c : NonCtx) (reg : NetId) : Bool :=
  c.country == some reg.mcc && c.notRegisteredIn3gppInCountry

/-- The extended list is replaced when the UE is neither registered nor attached
over 3GPP, the accept comes from another PLMN than the stored list's and the
stored EENLV says "valid only in the PLMN". -/
@[req "REQ-24501-5.3.12A.2-004" "REQ-24501-5.3.12A.2-005" "REQ-24501-5.3.12A.2-006"]
def replaceExtOtherPlmn (c : NonCtx) (reg : NetId) (s : Em) : Bool :=
  !c.reg3gpp && (match s.extSrc with | some src => src != reg | none => false) && s.extOnlyNet

/-- Without an extended list in the accept, the stored list is discarded (UE
neither registered nor attached over 3GPP) if the country changed or the PLMN
differs and the stored EENLV is "only in the PLMN". -/
@[req "REQ-24501-5.3.12A.2-008" "REQ-24501-5.3.12A.2-009"]
def discardExtNon3gpp (c : NonCtx) (reg : NetId) (s : Em) : Bool :=
  !c.reg3gpp &&
    (match s.extSrc with
     | some src => (c.country == some reg.mcc && src.mcc != reg.mcc) || (src != reg && s.extOnlyNet)
     | none => false)

/-- A REGISTRATION ACCEPT via non-3GPP access: the presence or absence of the
lists is ignored and the stored lists kept, unless the conditions of clause
5.3.12A.2 are met. -/
@[req "REQ-24501-5.3.12A.1-001" "REQ-24501-5.3.12A.2-001" "REQ-24501-5.3.12A.2-002"
  "REQ-24501-5.3.12A.2-003" "REQ-24501-5.3.12A.2-007"]
def onAcceptNon3gpp (snpn : Bool) (c : NonCtx) (reg : NetId) (s : Em) (a : AcceptEm) : Em :=
  let inCountry := storeInCountry c reg
  let s1 :=
    match a.localIe with
    | some l => if inCountry || s.locNon3gpp then { s with loc := l.take maxLocalEm, locSrc := some reg, locNon3gpp := true } else s
    | none => s
  match a.extIe with
  | some e =>
    if inCountry || s1.extNon3gpp || replaceExtOtherPlmn c reg s1 then
      { s1 with ext := e.numbers.take maxExtEm, extSrc := some reg, extOnlyNet := storedOnlyNet snpn e, extNon3gpp := true }
    else s1
  | none =>
    if discardExtNon3gpp c reg s1 then { s1 with ext := [], extSrc := none, extOnlyNet := false, extNon3gpp := false } else s1

/-! ## Clause 5.3.13: lists of 5GS forbidden tracking areas -/

/-- A tracking area identity. -/
abbrev Tai := Bytes

/-- The two lists of one scope; the oldest entry first. -/
structure ForbTa where
  roaming : List Tai := []
  regional : List Tai := []
  deriving DecidableEq, Repr

/-- Which list a cause or an IE refers to. -/
inductive TaList where
  | roaming
  | regional
  deriving DecidableEq, Repr

/-- The scope of a pair of lists: outside SNPN access operation mode a single
pair; in SNPN access operation mode a pair per SNPN and per entry of the "list
of subscriber data" (or PLMN subscription). -/
abbrev Scope := Bytes × Bytes

/-- The scope key. -/
@[req "REQ-24501-5.3.13-003"]
def scopeKey (snpnMode : Bool) (snpn entry : Bytes) : Scope :=
  if snpnMode then (snpn, entry) else ([], [])

/-- All lists of the UE, per access (3GPP, wireline) and scope; the lists of the
two accesses are managed independently. -/
@[req "REQ-24501-5.3.13-015"]
structure ForbStore where
  /-- The number of TAIs a list holds (at least 40, enforced by `cap_ge`). -/
  cap : Nat := 40
  cap_ge : 40 ≤ cap := by decide
  tg : List (Scope × ForbTa) := []
  wl : List (Scope × ForbTa) := []
  deriving DecidableEq, Repr

namespace ForbStore

def entries (s : ForbStore) : Access → List (Scope × ForbTa)
  | .threeGpp => s.tg
  | .nonThreeGpp => s.wl

def setEntries (s : ForbStore) (a : Access) (l : List (Scope × ForbTa)) : ForbStore :=
  match a with
  | .threeGpp => { s with tg := l }
  | .nonThreeGpp => { s with wl := l }

def get (s : ForbStore) (a : Access) (k : Scope) : ForbTa :=
  match (s.entries a).find? (·.1 == k) with
  | some (_, f) => f
  | none => {}

def set (s : ForbStore) (a : Access) (k : Scope) (f : ForbTa) : ForbStore :=
  s.setEntries a (((s.entries a).filter (·.1 != k)) ++ [(k, f)])

end ForbStore

/-- Insert a TAI at the end of a list of capacity `cap`; when the list is full
the oldest entry is deleted. A TAI already present moves to the end. -/
@[req "REQ-24501-5.3.13-016"]
def insertTai (cap : Nat) (l : List Tai) (t : Tai) : List Tai :=
  let l1 := l.filter (· != t) ++ [t]
  l1.drop (l1.length - cap)

/-- Add a TAI to a list of a scope. A list holds `cap` TAIs, at least 40. -/
def ForbStore.add (s : ForbStore) (a : Access) (k : Scope) (which : TaList) (t : Tai) : ForbStore :=
  let f := s.get a k
  match which with
  | .roaming => s.set a k { f with roaming := insertTai s.cap f.roaming t }
  | .regional => s.set a k { f with regional := insertTai s.cap f.regional t }

/-- The events that erase the lists. -/
inductive ForbErase where
  | switchOff
  | usimRemoved
  /-- An entry of the "list of subscriber data" is updated: the SNPN identity of the
  entry and, when the entry itself is identified, the entry. -/
  | subscriberEntryUpdated (snpn : Bytes) (entry : Option Bytes)
  | periodic
  deriving DecidableEq, Repr

/-- The period of the periodic erasure is in the range 12 to 24 hours. -/
def validErasePeriod (hours : Nat) : Bool := 12 ≤ hours && hours ≤ 24

/-- The periodic erasure is due when the chosen period has elapsed. -/
@[req "REQ-24501-5.3.13-006"]
def periodicEraseDue (periodHours elapsedHours : Nat) : Bool :=
  validErasePeriod periodHours && periodHours ≤ elapsedHours

/-- Erase the lists: switch off, USIM removed and the periodic erasure erase all
lists; the update of an entry of the list of subscriber data erases only the lists
associated with that SNPN (and entry, when identified), for both accesses. The
cap is kept. -/
@[req "REQ-24501-5.3.13-004" "REQ-24501-5.3.13-005"]
def forbErase (ev : ForbErase) (s : ForbStore) : ForbStore :=
  match ev with
  | .subscriberEntryUpdated snpn entry =>
    let keep := fun (p : Scope × ForbTa) => !(p.1.1 == snpn && (match entry with | none => true | some e => p.1.2 == e))
    { s with tg := s.tg.filter keep, wl := s.wl.filter keep }
  | _ => { s with tg := [], wl := [] }

/-- Remove tracking areas from both lists of a scope: no removal when the UE is
registered for emergency services. -/
@[req "REQ-24501-5.3.13-011"]
def removeTais (s : ForbStore) (a : Access) (k : Scope) (emergencyRegistered : Bool) (tais : List Tai) :
    ForbStore :=
  if emergencyRegistered then s
  else
    let f := s.get a k
    s.set a k { roaming := f.roaming.filter (fun t => !tais.contains t), regional := f.regional.filter (fun t => !tais.contains t) }

/-- TAIs received in the TAI list or the Service area list of "allowed tracking
areas" of a REGISTRATION ACCEPT or CONFIGURATION UPDATE COMMAND are removed from
the lists (outside SNPN access operation mode: the single scope; in SNPN access
operation mode: the scope of the selected SNPN and entry). -/
@[req "REQ-24501-5.3.13-007" "REQ-24501-5.3.13-008" "REQ-24501-5.3.13-009"]
def onAllowedTais (s : ForbStore) (snpnMode : Bool) (snpn entry : Bytes) (emergencyRegistered : Bool)
    (tais : List Tai) : ForbStore :=
  removeTais s .threeGpp (scopeKey snpnMode snpn entry) emergencyRegistered tais

/-- The location validity of an SNPN for localized services changes from not
met to met: its tracking areas are removed for that SNPN and the selected entry. -/
@[req "REQ-24501-5.3.13-010"]
def onLocalizedValidity (s : ForbStore) (snpn entry : Bytes) (emergencyRegistered : Bool) (tais : List Tai) :
    ForbStore :=
  removeTais s .threeGpp (snpn, entry) emergencyRegistered tais

/-- The list that a cause updates: #12 the regional list, #13 and #15 the
roaming list; over 3GPP access also #62 (the roaming list). Over wireline
access only #12 and #13 update a list. -/
def causeList (a : Access) (cause : Nat) : Option TaList :=
  match a, cause with
  | _, 12 => some .regional
  | _, 13 => some .roaming
  | .threeGpp, 15 => some .roaming
  | .threeGpp, 62 => some .roaming
  | _, _ => none

/-- A REGISTRATION REJECT, SERVICE REJECT or DEREGISTRATION REQUEST with a cause
updates the suitable list with the current TAI. -/
@[req "REQ-24501-5.3.13-012" "REQ-24501-5.3.13-014"]
def onCause (s : ForbStore) (a : Access) (k : Scope) (cause : Nat) (cur : Tai) : ForbStore :=
  match causeList a cause with
  | some w => s.add a k w cur
  | none => s

/-- In N1 mode over 3GPP access, the TAIs of a "5GS forbidden tracking areas for
roaming" or "... for regional provision of service" IE received in a REGISTRATION
REJECT, SERVICE REJECT, DEREGISTRATION REQUEST, REGISTRATION ACCEPT or SERVICE ACCEPT
update the suitable list; TAIs of a PLMN other than the serving or an equivalent PLMN
(`plmns`, with `plmnOf` giving the PLMN of a TAI) are ignored. -/
def onForbiddenIe (s : ForbStore) (k : Scope) (which : TaList) (plmns : List Bytes) (plmnOf : Tai → Bytes) (tais : List Tai) : ForbStore :=
  (tais.filter (fun t => plmns.contains (plmnOf t))).foldl (fun acc t => acc.add .threeGpp k which t) s

/-- The UE may remove the tracking area of an ACTIVATE DEFAULT EPS BEARER
CONTEXT REQUEST that carries an S-NSSAI and PLMN ID from the roaming list; it does
not when registered for emergency services. -/
@[req "REQ-24501-5.3.13-011" "REQ-24501-5.3.13-013"]
def onEpsBearerWithSnssai (ueChooses emergencyRegistered : Bool) (s : ForbStore) (k : Scope) (t : Tai) : ForbStore :=
  if ueChooses && !emergencyRegistered then
    let f := s.get .threeGpp k
    s.set .threeGpp k { f with roaming := f.roaming.filter (· != t) }
  else s

/-- The forbidden PLMN lists are the same lists before and after SNPN access
operation mode is activated or deactivated. -/
structure PlmnLists where
  forbiddenPlmn : List Bytes := []
  forbiddenGprs : List Bytes := []
  deriving DecidableEq, Repr

/-- Activating or deactivating SNPN access operation mode. -/
def toggleSnpnMode (_ : Bool) (l : PlmnLists) : PlmnLists := l

/-! ## Clause 5.3.14: equivalent PLMNs -/

/-- The equivalent PLMNs lists, per access type. -/
structure EqPlmns where
  tg : List Bytes := []
  ntg : List Bytes := []
  deriving DecidableEq, Repr

def maxEqPlmns : Nat := 16

/-- The stored list after a registration procedure: the list downloaded by the
network plus the registered PLMN (at most 16 entries); deleted if the network
sent none. -/
@[req "REQ-24501-5.3.14-001" "REQ-24501-5.3.14-003"]
def eqAfterRegistration (registered : Bytes) : Option (List Bytes) → List Bytes
  | some l => (registered :: l.filter (· != registered)).take maxEqPlmns
  | none => []

/-- PLMNs of the list are equivalent to each other (and a PLMN to itself). -/
@[req "REQ-24501-5.3.14-002"]
def equivalentPlmn (l : List Bytes) (a b : Bytes) : Bool := a == b || (l.contains a && l.contains b)

/-- Switch off keeps the stored list. -/
def eqOnSwitchOff (e : EqPlmns) : EqPlmns := e

/-- What deletes a stored list of equivalent PLMNs. -/
inductive EqDelete where
  | usimRemoved
  /-- A UE registered for emergency services enters 5GMM-DEREGISTERED over the
  access. -/
  | emergencyDeregistered (a : Access)
  deriving DecidableEq, Repr

/-- Removal of the USIM deletes the lists; a UE registered for emergency services
entering 5GMM-DEREGISTERED deletes the list of that access. -/
@[req "REQ-24501-5.3.14-005"]
def eqDelete (e : EqPlmns) : EqDelete → EqPlmns
  | .usimRemoved => {}
  | .emergencyDeregistered .threeGpp => { e with tg := [] }
  | .emergencyDeregistered .nonThreeGpp => { e with ntg := [] }

/-- The list of an access; the additional list for non-3GPP access is separate
when the UE registers to different PLMNs over the two accesses and the lists
are managed independently. -/
def eqOf (e : EqPlmns) : Access → List Bytes
  | .threeGpp => e.tg
  | .nonThreeGpp => e.ntg

/-- The list of an access after a registration on that access. -/
@[req "REQ-24501-5.3.14-006"]
def eqRegister (e : EqPlmns) (a : Access) (registered : Bytes) (downloaded : Option (List Bytes)) : EqPlmns :=
  match a with
  | .threeGpp => { e with tg := eqAfterRegistration registered downloaded }
  | .nonThreeGpp => { e with ntg := eqAfterRegistration registered downloaded }

/-! ## Clause 5.3.14A: equivalent SNPNs -/

/-- Lists of equivalent SNPNs per entry of the "list of subscriber data" (or per
PLMN subscription), for 3GPP access and the additional lists for non-3GPP
access. -/
structure EqSnpns where
  /-- The UE supports equivalent SNPNs. -/
  supported : Bool := false
  tg : List (Bytes × List Bytes) := []
  ntg : List (Bytes × List Bytes) := []
  deriving DecidableEq, Repr

/-- The UE may support equivalent SNPNs; only a UE that does stores lists. The
list is common to both accesses (`tg`) unless the UE is registered to different
SNPNs over them (`differentSnpns`): then an additional list is stored for non-3GPP
access. When the 3GPP access moves to another SNPN, the non-3GPP registration
keeps the list that was common until then. -/
@[req "REQ-24501-5.3.14A-001" "REQ-24501-5.3.14A-002" "REQ-24501-5.3.14A-003"
  "REQ-24501-5.3.14A-008"]
def eqSnpnStore (e : EqSnpns) (a : Access) (differentSnpns : Bool) (entry : Bytes)
    (l : List Bytes) : EqSnpns :=
  if !e.supported then e else
  let drop := fun (m : List (Bytes × List Bytes)) => m.filter (·.1 != entry)
  let upd := fun (m : List (Bytes × List Bytes)) => drop m ++ [(entry, l)]
  match a, differentSnpns with
  | _, false => { e with tg := upd e.tg, ntg := drop e.ntg }
  | .nonThreeGpp, true => { e with ntg := upd e.ntg }
  | .threeGpp, true =>
    { e with tg := upd e.tg,
             ntg := if e.ntg.any (·.1 == entry) then e.ntg else e.ntg ++ e.tg.filter (·.1 == entry) }

/-- The list associated with an entry (per entry of the "list of subscriber
data", or per PLMN subscription), and for non-3GPP access the additional list when
there is one. -/
def eqSnpnOf (e : EqSnpns) (a : Access) (entry : Bytes) : List Bytes :=
  let additional : Option (Bytes × List Bytes) := match a with
    | .threeGpp => none
    | .nonThreeGpp => e.ntg.find? (·.1 == entry)
  match additional.or (e.tg.find? (·.1 == entry)) with
  | some (_, l) => l
  | none => []

/-- SNPNs of the list of the selected entry are equivalent for SNPN selection,
cell selection and cell re-selection. -/
@[req "REQ-24501-5.3.14A-005"]
def equivalentSnpn (e : EqSnpns) (a : Access) (entry : Bytes) (x y : Bytes) : Bool :=
  x == y || ((eqSnpnOf e a entry).contains x && (eqSnpnOf e a entry).contains y)

/-- Switch off keeps the stored lists. -/
def eqSnpnOnSwitchOff (e : EqSnpns) : EqSnpns := e

/-- Events that delete the list of an entry. -/
inductive EqSnpnEvent where
  | usimRemoved
  | entryUpdated (entry : Bytes)
  | emergencyDeregistered (entry : Bytes)
  deriving DecidableEq, Repr

/-- Deletion of the stored list(s). -/
@[req "REQ-24501-5.3.14A-007"]
def eqSnpnDelete (e : EqSnpns) : EqSnpnEvent → EqSnpns
  | .usimRemoved => { e with tg := [], ntg := [] }
  | .entryUpdated k => { e with tg := e.tg.filter (·.1 != k), ntg := e.ntg.filter (·.1 != k) }
  | .emergencyDeregistered k => { e with tg := e.tg.filter (·.1 != k), ntg := e.ntg.filter (·.1 != k) }

/-! ## Clause 5.3.15A: 5G-GUTI deletion in 5GMM-REGISTERED -/

/-- 5G-GUTI deleted in 5GMM-REGISTERED when the last successful registration was
in N1 mode: the UE should set 5U2 NOT UPDATED, delete the last visited
registered TAI, TAI list and ngKSI, and enter 5GMM-DEREGISTERED (`should`
options are `follow`); it shall delete the 5G-GUTI. -/
@[req "REQ-24501-5.3.15A-001" "REQ-24501-5.3.15A-002" "REQ-24501-5.3.15A-003"]
def onGutiDeleted (follow : Bool) (lastRegN1 : Bool) (d : AccessData) : AccessData :=
  match d.state with
  | .registered _ =>
    let d1 := { d with guti := none }
    if lastRegN1 && follow then
      { d1 with updateStatus := .notUpdated, lastVisitedTai := none, taiList := [], store := d1.store.deleteKsi, state := .deregistered .normalService }
    else d1
  | _ => d

/-! ## Clause 5.3.16: eDRX -/

/-- The eDRX situation of the UE (or of the network for that UE). -/
structure Edrx where
  /-- The Negotiated extended DRX parameters IE was provided in the last
  registration procedure. -/
  negotiated : Bool := false
  emergencyPdu : Bool := false
  /-- An emergency PDU session was released locally: no eDRX until parameters
  are received with PDU session context synchronization. -/
  blocked : Bool := false
  deriving DecidableEq, Repr

/-- Which DRX is used. -/
inductive Drx where
  | edrx
  | ueSpecific
  deriving DecidableEq, Repr

/-- The UE may request eDRX (it may use the cycle stored in the USIM; `wants`
is the UE's choice), but not during a registration for emergency services. -/
@[req "REQ-24501-5.3.16-002"]
def requestEdrx (wants emergencyRegistration : Bool) : Bool := wants && !emergencyRegistration

/-- The UE and the network may negotiate eDRX during a registration procedure
when the UE has an emergency PDU session. -/
def mayNegotiateEdrx (_ : Edrx) : Bool := true

/-- eDRX is used only if the Negotiated extended DRX parameters IE was received
(provided) in the last registration procedure and there is no emergency PDU
session (nor a pending local release). -/
@[req "REQ-24501-5.3.16-005"]
def edrxInUse (e : Edrx) : Bool := e.negotiated && !e.emergencyPdu && !e.blocked

/-- The DRX a UE uses: eDRX, or the stored UE specific DRX parameter if available. -/
@[req "REQ-24501-5.3.16-009" "REQ-24501-5.3.16-010"]
def drxOf (e : Edrx) : Drx := if edrxInUse e then .edrx else .ueSpecific

/-- Successful release of the emergency PDU session: eDRX resumes if parameters
were negotiated (UE and network). A local release blocks eDRX until a
registration or service request with PDU session context synchronization
delivers parameters. -/
@[req "REQ-24501-5.3.16-006" "REQ-24501-5.3.16-007"]
def onEmergencyPduReleased (e : Edrx) (local_ : Bool) : Edrx :=
  if local_ then { e with emergencyPdu := false, blocked := true } else { e with emergencyPdu := false }

/-- A registration (`isRegistration`) or service request with PDU session context
synchronization carrying the IE (or not). The block is lifted on completion; the
negotiation status follows the IE only for a registration (the last registration
procedure decides), a service request keeps it unless it delivers parameters. -/
def onSyncProcedure (e : Edrx) (isRegistration negotiatedIe : Bool) : Edrx :=
  { e with negotiated := if isRegistration then negotiatedIe else (e.negotiated || negotiatedIe), blocked := false }

/-- Network side with a new 5G-GUTI assigned together with the eDRX parameters:
the old 5G-GUTI uses the UE specific DRX, the new one the eDRX, until the old
5G-GUTI is invalid. -/
@[req "REQ-24501-5.3.16-011"]
def networkDrxFor (e : Edrx) (newGutiAssigned : Bool) (usingNewGuti : Bool) : Drx :=
  if e.negotiated && newGutiAssigned && !e.emergencyPdu && !e.blocked then
    (if usingNewGuti then .edrx else .ueSpecific)
  else drxOf e

/-! ## Clause 5.3.17: service gap control (T3447) -/

/-- Why the N1 NAS signalling connection was established. -/
inductive ConnCause where
  | paging
  | initialRegNoFollowOn
  | mobilityRegNoFollowOnNoUplink
  | emergency
  | exceptionData
  | other
  deriving DecidableEq, Repr

/-- The causes that do not start T3447. -/
def ConnCause.exempt : ConnCause → Bool
  | .other => false
  | _ => true

/-- The network considers SGC active when it supports SGC and the T3447 value
is in the 5GMM context. -/
@[req "REQ-24501-5.3.17-002"]
def sgcActive (supported : Bool) (valueInContext : Option Nat) : Bool := supported && valueInContext.isSome

/-- The UE state for SGC. -/
structure SgcUe where
  supports : Bool := false
  /-- The stored service gap time value. -/
  value : Option Nat := none
  timer : PTimer := {}
  deriving DecidableEq, Repr

/-- The UE starts T3447 when the N1 NAS signalling connection is released, if it
supports SGC, the value is available and non-zero and the connection was not
established for an exempt cause. -/
@[req "REQ-24501-5.3.17-015" "REQ-24501-5.3.17-003" "REQ-24501-5.3.17-004" "REQ-24501-5.3.17-005" "REQ-24501-5.3.17-006"
  "REQ-24501-5.3.17-007" "REQ-24501-5.3.17-008" "REQ-24501-5.3.17-009"]
def onConnectionReleased (u : SgcUe) (cause : ConnCause) : SgcUe :=
  match u.value with
  | some v => if u.supports && v != 0 && !cause.exempt then { u with timer := PTimer.start v } else u
  | none => u

/-- Four minutes. -/
def fourMinutes : Nat := 240

/-- The network starts T3447 (if not already running) after the UE enters
5GMM-IDLE mode for a non-exempt cause: with the context value minus 4 minutes
for a UE that supports SGC and was sent a non-zero value, with the context
value otherwise. -/
@[req "REQ-24501-5.3.17-010" "REQ-24501-5.3.17-011" "REQ-24501-5.3.17-012"]
def amfT3447 (t : PTimer) (cause : ConnCause) (sgcActive ueSupports : Bool) (ctxValue sentValue : Nat) : PTimer :=
  if !sgcActive || cause.exempt then t
  else if ueSupports && sentValue != 0 then t.startIfStopped (ctxValue - fourMinutes)
  else if !ueSupports then t.startIfStopped ctxValue
  else t

/-- Inter-system change from S1 to N1 mode with a T3447 value IE in the
REGISTRATION ACCEPT: T3447 keeps running and the received value replaces the
stored one (used at the next start). -/
@[req "REQ-24501-5.3.17-013" "REQ-24501-5.3.17-014"]
def onS1ToN1Accept (u : SgcUe) (ie : Option Nat) : SgcUe :=
  match ie with
  | some v => if u.supports && u.timer.running then { u with value := some v } else u
  | none => u

/-- Switch on with the same USIM: the restart rule. -/
@[req "REQ-24501-5.3.17-016"]
def sgcSwitchOn (u : SgcUe) (sameUsim : Bool) (elapsed : Option Nat) : SgcUe :=
  match switchOn u.timer sameUsim elapsed with
  | some (.restart v) => { u with timer := PTimer.start v }
  | _ => { u with timer := {} }

/-! ## Clause 5.3.18: restriction on the use of enhanced coverage -/

/-- The N1 mode and coverage enhancement capabilities of the UE. -/
inductive CeMode where
  | nb
  | wb (ceModeA ceModeB : Bool)
  deriving DecidableEq, Repr

/-- Support for the restriction on the use of enhanced coverage is indicated in
NB-N1 mode, and in WB-N1 mode by a UE that supports CE mode A or CE mode B. -/
@[req "REQ-24501-5.3.18-002" "REQ-24501-5.3.18-003"]
def indicatesEcRestrictionSupport : CeMode → Bool
  | .nb => true
  | .wb a b => a || b

/-- The restriction in the REGISTRATION ACCEPT message. -/
inductive EcRestriction where
  | notRestricted
  | ceModeBRestricted
  | bothRestricted
  | ecRestricted
  deriving DecidableEq, Repr

/-- When restricted, the UE shall not use enhanced coverage in the registered PLMN
and in any PLMN in the list of equivalent PLMNs. -/
@[req "REQ-24501-5.3.18-004"]
def ecAllowedIn (r : EcRestriction) (registered : Bytes) (eq : List Bytes) (plmn : Bytes) : Bool :=
  match r with
  | .notRestricted => true
  | _ => !(plmn == registered || eq.contains plmn)

/-- The network calculates the NAS timer values as in clauses 4.19 and 4.20 when
the UE supports CE mode B and use of enhanced coverage or CE mode B is not
restricted. -/
@[req "REQ-24501-5.3.18-005"]
def amfExtendedTimers (ueSupportsCeModeB : Bool) (r : EcRestriction) : Bool :=
  ueSupportsCeModeB && (r == .notRestricted || r == .ceModeBRestricted)

/-- The indications of the generic UE configuration update procedure. -/
structure GucuInd where
  registrationRequested : Bool
  releaseRequested : Bool
  deriving DecidableEq, Repr

/-- For a UE that supports restriction on use of enhanced coverage or CE mode B,
the AMF initiates the generic UE configuration update procedure with registration
requested and release of the N1 NAS signalling connection not requested when it
enforces a change of the restriction, the UE is in 5GMM-CONNECTED mode and no
registration procedure is ongoing. -/
@[req "REQ-24501-5.3.18-006"]
def amfInitiatesGucu (ueSupportsRestriction ueSupportsCeModeB changeEnforced connected
    ongoingRegistration : Bool) : Option GucuInd :=
  if (ueSupportsRestriction || ueSupportsCeModeB) && changeEnforced && connected && !ongoingRegistration then
    some { registrationRequested := true, releaseRequested := false }
  else none

/-! ## Clause 5.3.19: congestion control for user data via the control plane -/

/-- The T3448 value the network includes: only for a UE that indicated support for
control plane CIoT 5GS optimizations, when congestion control is active; the
value is spread by `spread` so that timeouts are not synchronised. Including the
value is a network choice (`includes`; e.g. omitted for a high priority UE by local
policy). -/
@[req "REQ-24501-5.3.19-003"]
def t3448Value (ueSupportsCpCiot active includes : Bool) (base spread ueIndex : Nat) : Option Nat :=
  if ueSupportsCpCiot && active && includes then some (base + ueIndex % (max spread 1 + 1)) else none

/-- The stored control plane data back-off time of the UE is replaced by a newly
selected one and is otherwise unchanged. -/
def storeCpBackoff (stored : Option Nat) (provided : Option Nat) : Option Nat :=
  match provided with
  | some v => some v
  | none => stored

/-- With control plane CIoT 5GS optimizations supported by the UE and congestion
control active, the network may include a T3448 value, and it stores the control
plane data back-off time of that UE whether or not it includes the value. The
stored time is the value the network selects for the UE. The result is the value of
the IE and the stored back-off time. -/
@[req "REQ-24501-5.3.19-002"]
def informCpBackoff (ueSupportsCpCiot active includes : Bool) (base spread ueIndex : Nat)
    (stored : Option Nat) : Option Nat × Option Nat :=
  if ueSupportsCpCiot && active then
    (t3448Value ueSupportsCpCiot active includes base spread ueIndex,
      storeCpBackoff stored (t3448Value ueSupportsCpCiot active true base spread ueIndex))
  else (none, stored)

/-- Based on the stored back-off time the network may reject the transfer of user
data via the control plane, but it shall not reject it for a UE configured for
high priority access when the local policy says so. -/
@[req "REQ-24501-5.3.19-004" "REQ-24501-5.3.19-005"]
def mayRejectCpData (storedBackoff : Option Nat) (highPriorityUe policyExemptsHighPriority : Bool) : Bool :=
  storedBackoff.isSome && !(highPriorityUe && policyExemptsHighPriority)

/-! ## Clause 5.3.19A: timer T3245 and the forbidden lists -/

/-- The PLMN lists and USIM validity T3245 acts on. -/
structure PlmnForbid where
  forbiddenPlmn : List Bytes := []
  forbiddenGprs : List Bytes := []
  usimValid3gpp : Bool := true
  usimValidNon3gpp : Bool := true
  deriving DecidableEq, Repr

/-- The UE adds a PLMN to the "forbidden PLMN list" (or sets the USIM invalid)
and T3245 is not running: it starts T3245 (the value is chosen as in TS 24.008,
an input here). Only a UE configured to use T3245 does. -/
@[req "REQ-24501-5.3.19A.1-001"]
def plmnT3245Start (configured : Bool) (t : PTimer) (value : Nat) : PTimer :=
  if configured then t.startIfStopped value else t

/-- Upon expiry of T3245 the UE erases the "forbidden PLMN list" and "forbidden
PLMNs for GPRS service" list and sets the USIM valid for 5GS services, unless it
is registered for disaster roaming services. -/
@[req "REQ-24501-5.3.19A.1-002"]
def plmnT3245Expiry (disasterRoaming : Bool) (p : PlmnForbid) : PlmnForbid :=
  if disasterRoaming then p else { forbiddenPlmn := [], forbiddenGprs := [], usimValid3gpp := true, usimValidNon3gpp := true }

/-- Switch on with the same USIM: restart rule, or the expiry behaviour. -/
@[req "REQ-24501-5.3.19A.1-003" "REQ-24501-5.3.19A.1-004"]
def plmnT3245SwitchOn (disasterRoaming : Bool) (t : PTimer) (p : PlmnForbid) (sameUsim : Bool)
    (elapsed : Option Nat) : PTimer × PlmnForbid :=
  match switchOn t sameUsim elapsed with
  | some (.restart v) => (PTimer.start v, p)
  | some .expired => ({}, plmnT3245Expiry disasterRoaming p)
  | none => (t, p)

/-- Twelve and twenty-four hours in seconds. -/
def h12 : Nat := 43200
def h24 : Nat := 86400

/-- The SNPN lists and the validity of the selected entry T3245 acts on. -/
structure SnpnForbid where
  permanent : List Bytes := []
  temporary : List Bytes := []
  permanentLocalized : List Bytes := []
  temporaryLocalized : List Bytes := []
  entryValid3gpp : Bool := true
  entryValidNon3gpp : Bool := true
  deriving DecidableEq, Repr

/-- The range of the T3245 random value: 12 h to 24 h, or the next valid time
period for localized services in SNPN (start, end) when there is one. -/
def snpnT3245Range (localized : Bool) (nextValid : Option (Nat × Nat)) : Nat × Nat :=
  if localized then
    match nextValid with
    | some r => r
    | none => (h12, h24)
  else (h12, h24)

/-- The value drawn from a range with the random input `u` (uniform when `u`
is). -/
def drawIn (r : Nat × Nat) (u : Nat) : Nat := r.1 + u % (r.2 - r.1 + 1)

/-- Start T3245 for SNPN lists when it is not running. -/
@[req "REQ-24501-5.3.19A.2-001" "REQ-24501-5.3.19A.2-002" "REQ-24501-5.3.19A.2-003"]
def snpnT3245Start (configured localized : Bool) (nextValid : Option (Nat × Nat)) (u : Nat) (t : PTimer) : PTimer :=
  if configured then t.startIfStopped (drawIn (snpnT3245Range localized nextValid) u) else t

/-- Expiry: all four lists erased and the selected entry set valid. -/
@[req "REQ-24501-5.3.19A.2-004"]
def snpnT3245Expiry (_ : SnpnForbid) : SnpnForbid := {}

/-- Switch on with the same selected entry: restart rule, or expiry. -/
@[req "REQ-24501-5.3.19A.2-005" "REQ-24501-5.3.19A.2-006"]
def snpnT3245SwitchOn (t : PTimer) (p : SnpnForbid) (sameEntry : Bool) (elapsed : Option Nat) :
    PTimer × SnpnForbid :=
  match switchOn t sameEntry elapsed with
  | some (.restart v) => (PTimer.start v, p)
  | some .expired => ({}, snpnT3245Expiry p)
  | none => (t, p)

end FiveGLean.TS24501.MM.Misc
