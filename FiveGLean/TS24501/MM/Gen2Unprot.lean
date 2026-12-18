/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.State
import FiveGLean.TS24501.MM.Timers

/-!
# TS 24.501 clauses 5.3.20.2 and 5.3.20.3: reject messages without integrity protection

When the UE receives a REGISTRATION REJECT or SERVICE REJECT without integrity
protection, before the network has established secure NAS exchange, with one of
the listed 5GMM causes, clause 5.3.20.2 (PLMN) and 5.3.20.3 (SNPN) define the
attempt counters, the timer T3247, the forbidden lists and what happens when
T3247 expires, the UE is switched off, the USIM is removed or an entry of the
"list of subscriber data" is updated.

* `Ctx` is the UE's 5GMM context (`UeMm`) with the lists and counters of these
  clauses. Counter lists are association lists keyed by PLMN or SNPN identity; a
  missing key means the value zero.
* `handlePlmn` and `handleSnpn` take the `Facts` of the received message and the
  `Config` (the "may"/"should" options and the UE implementation specific
  choices) and return the new context and the `Act`s that the model cannot hold
  (timers, cell search, proceeding as in clauses 5.5.1 and 5.6.1, TS 24.301
  handling). `handle` selects the clause from the network kind.
* `onT3247Expiry`, `onSwitchOff`, `onUsimRemoved`, `onFplmnRemoval` and
  `onEntryUpdated` are the other events.

The random value of T3247 is not drawn here: `Act.startT3247` carries the range in
seconds. Theorems: `Gen2UnprotProofs.lean`, tests: `Gen2UnprotTests.lean`.
-/

namespace FiveGLean.TS24501.MM.Gen2.Unprot

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM

/-! ## Counter lists -/

/-- Value of the counter of a key; zero if it has no entry. -/
def cntOf (l : List (Bytes × Nat)) (k : Bytes) : Nat :=
  match l.find? (fun p => p.1 == k) with
  | some p => p.2
  | none => 0

/-- Increment the counter of a key if its value is less than the maximum. -/
def bump (l : List (Bytes × Nat)) (k : Bytes) (m : Nat) : List (Bytes × Nat) :=
  if cntOf l k < m then
    (if l.any (fun p => p.1 == k) then l.map (fun p => if p.1 == k then (p.1, p.2 + 1) else p)
     else l ++ [(k, 1)])
  else l

/-- The counter of the key has a value greater than zero and less than the
maximum value. -/
def inOpen (l : List (Bytes × Nat)) (m : Nat) (k : Bytes) : Bool :=
  decide (0 < cntOf l k) && decide (cntOf l k < m)

/-- Remove from a list the keys whose counter is in (0, max). -/
def dropOpen (l : List (Bytes × Nat)) (m : Nat) (xs : List Bytes) : List Bytes :=
  xs.filter (fun k => !inOpen l m k)

/-- The keys whose counter is in (0, max). -/
def openKeys (l : List (Bytes × Nat)) (m : Nat) : List Bytes :=
  (l.map (·.1)).filter (inOpen l m)

/-- Forbidden-SNPN lists of the UE, per access type (clause 5.3.20.3). -/
structure SnpnForbidden where
  perm3 : List Bytes := []
  temp3 : List Bytes := []
  permLoc3 : List Bytes := []
  tempLoc3 : List Bytes := []
  permOnb3 : List Bytes := []
  tempOnb3 : List Bytes := []
  permN : List Bytes := []
  tempN : List Bytes := []
  permOnbN : List Bytes := []
  tempOnbN : List Bytes := []
  deriving DecidableEq, Repr

/-- The UE's 5GMM context with the lists and counters of clauses 5.3.20.2 and
5.3.20.3. All counter lists are stored in non-volatile memory (`restart`). -/
@[req "REQ-24501-5.3.20.2-001" "REQ-24501-5.3.20.2-002" "REQ-24501-5.3.20.2-003"
  "REQ-24501-5.3.20.2-004" "REQ-24501-5.3.20.2-005" "REQ-24501-5.3.20.2-006"
  "REQ-24501-5.3.20.2-007" "REQ-24501-5.3.20.2-008" "REQ-24501-5.3.20.2-009"
  "REQ-24501-5.3.20.2-010" "REQ-24501-5.3.20.2-011" "REQ-24501-5.3.20.2-012"
  "REQ-24501-5.3.20.2-013" "REQ-24501-5.3.20.2-014" "REQ-24501-5.3.20.2-015"
  "REQ-24501-5.3.20.2-016" "REQ-24501-5.3.20.2-017"
  "REQ-24501-5.3.20.3-001" "REQ-24501-5.3.20.3-002" "REQ-24501-5.3.20.3-003"
  "REQ-24501-5.3.20.3-004" "REQ-24501-5.3.20.3-005"]
structure Ctx where
  ue : UeMm
  /-- "5GS forbidden tracking areas for roaming" and "... for regional provision
  of service": (PLMN or SNPN identity, TAI). -/
  fbRoaming : List (Bytes × Bytes) := []
  fbRegional : List (Bytes × Bytes) := []
  /-- The entries stored for a non-integrity protected NAS reject message. -/
  fbRoamingMem : List (Bytes × Bytes) := []
  fbRegionalMem : List (Bytes × Bytes) := []
  /-- PLMN-specific attempt counters: 3GPP access, non-3GPP access. -/
  plmnCnt : List (Bytes × Nat) := []
  plmnCntNon : List (Bytes × Nat) := []
  /-- PLMN-specific N1 mode attempt counters: 3GPP access, non-3GPP access. -/
  n1Cnt : List (Bytes × Nat) := []
  n1CntNon : List (Bytes × Nat) := []
  /-- PLMN-specific attempt counters for the UE determined PLMN with disaster
  condition (MINT). -/
  disCnt : List (Bytes × Nat) := []
  /-- "Forbidden PLMNs" (with its extension) and "forbidden PLMNs for non-3GPP
  access to 5GCN". -/
  fplmn : List Bytes := []
  fplmnNon : List Bytes := []
  /-- PLMNs where N1 mode is not allowed, per access, and whether the N1 mode
  capability is enabled. -/
  n1Barred : List Bytes := []
  n1BarredNon : List Bytes := []
  n1Enabled : Bool := true
  n1EnabledNon : Bool := true
  /-- PLMNs considered available for disaster roaming service, and the PLMN where
  the UE is registered for disaster roaming services. -/
  disasterAvailable : List Bytes := []
  disasterRegistered : Option Bytes := none
  t3247Running : Bool := false
  /-- SNPN-specific attempt counters (3GPP, non-3GPP), the forbidden SNPN lists
  and the SNPNs for which N1 mode was disabled (3GPP, non-3GPP). -/
  snpnCnt : List (Bytes × Nat) := []
  snpnCntNon : List (Bytes × Nat) := []
  snpnFb : SnpnForbidden := {}
  n1BarredSnpn : List Bytes := []
  n1BarredSnpnNon : List Bytes := []
  deriving DecidableEq, Repr

/-- Actions of the UE that the context does not hold. Times are in seconds. -/
inductive Act where
  | stopT3510
  | stopT3517
  | startT3247 (lo hi : Nat)
  | searchSuitableCell
  /-- Proceed as specified in clauses 5.5.1 and 5.6.1. -/
  | proceed
  | discard
  /-- Registration attempt over the given access type. -/
  | attempt (a : Access)
  /-- Registration attempt over another access point of non-3GPP access. -/
  | attemptOtherAp
  /-- Single-registration mode: handle the EMM parameters as in TS 24.301 for the
  EMM cause of the same value in a NAS message without integrity protection. -/
  | emmAsRejected (cause : Nat)
  /-- Single-registration mode and #73: EU3 ROAMING NOT ALLOWED, delete 4G-GUTI,
  TAI list, eKSI, reset the attach or TAU attempt counter and enter
  EMM-DEREGISTERED. -/
  | epsRoamingNotAllowed
  /-- The actions of TS 24.008 for the expiry of T3247 (A/Gb or Iu mode). -/
  | t3247Legacy
  /-- The actions of TS 24.301 for the expiry of T3247 (S1 mode). -/
  | t3247S1
  /-- Initiate a registration procedure if still needed, or perform PLMN or SNPN
  selection. -/
  | registerIfNeeded
  deriving DecidableEq, Repr

/-- The result of an event. -/
structure Out where
  ctx : Ctx
  acts : List Act
  deriving DecidableEq, Repr

/-- The message and the situation of the UE when it is received. -/
structure Facts where
  cause : Nat
  access : Access := .threeGpp
  /-- REGISTRATION REJECT (true) or SERVICE REJECT (false). -/
  isRegReject : Bool := true
  integrity : Bool := false
  /-- The network has established secure NAS exchange for the N1 NAS signalling
  connection. -/
  secureEstablished : Bool := false
  registeredOther : Bool := false
  inHome : Bool := false
  tai : Bytes := []
  /-- The PLMN or SNPN that sent the message. -/
  net : Bytes := []
  singleReg : Bool := false
  ciot : Bool := false
  onboarding : Bool := false
  /-- The sending SNPN is selected for localized services and a next valid time
  period exists: its start time (seconds) and its length. -/
  localized : Option (Nat × Nat) := none
  otherAccessAvail : Bool := false
  otherApAvail : Bool := false
  deriving DecidableEq, Repr

/-- The "may"/"should" options. -/
structure Config where
  /-- The UE performs the optional registration attempt over another access
  (or access point). -/
  tryOther : Bool := false
  /-- When both another access point and the other access are available, the UE
  tries the access point only (the spec offers either one or the other). -/
  preferAp : Bool := true
  /-- A UE with CIoT optimizations discards a reject with cause #31. -/
  discard31 : Bool := false
  /-- The UE discards a reject with cause #62. -/
  discard62 : Bool := false
  /-- The UE removes the forbidden PLMNs also when the USIM is removed. -/
  cleanOnUsimRemoval : Bool := true
  /-- The UE supports access to an SNPN using credentials from a credentials
  holder or equivalent SNPNs, and access for localized services. -/
  credHolder : Bool := false
  localizedSupport : Bool := false
  deriving DecidableEq, Repr

/-- The implementation specific maximum value of the counters is at most 10. -/
@[req "REQ-24501-5.3.20.2-021" "REQ-24501-5.3.20.3-006"]
def maxValid (u : UeMm) : Bool := decide (u.counterMax ≤ 10)

/-- The counters are kept across a restart and are not affected by MICO mode or
power saving mode: the context is unchanged. -/
@[req "REQ-24501-5.3.20.2-018" "REQ-24501-5.3.20.2-020"]
def restart (c : Ctx) : Ctx := c

/-- Which of the two clauses applies. -/
def isSnpn (c : Ctx) : Bool :=
  match c.ue.net with
  | .snpn _ _ => true
  | .plmn => false

/-! ## Helpers -/

def setUe (c : Ctx) (u : UeMm) : Ctx := { c with ue := u }

def setCnt (c : Ctx) (k : Counters) : Ctx := { c with ue := { c.ue with counters := k } }

/-- 5U3 ROAMING NOT ALLOWED and deletion of 5G-GUTI, last visited registered TAI,
TAI list and ngKSI of an access. -/
def notAllowed (d : AccessData) : AccessData :=
  { d with updateStatus := .roamingNotAllowed, guti := none, taiList := [], lastVisitedTai := none, store := d.store.deleteKsi }

/-- 5U3 ROAMING NOT ALLOWED only. -/
def only5U3 (d : AccessData) : AccessData := { d with updateStatus := .roamingNotAllowed }

def limited (d : AccessData) : AccessData := { d with state := .deregistered .limitedService }

/-- Store the current TAI in the list of "5GS forbidden tracking areas for
roaming" and memorize that it was stored for a non-integrity protected reject. -/
def storeTai (c : Ctx) (f : Facts) : Ctx :=
  let e := (f.net, f.tai)
  { c with fbRoaming := (if e ∈ c.fbRoaming then c.fbRoaming else c.fbRoaming ++ [e]), fbRoamingMem := (if e ∈ c.fbRoamingMem then c.fbRoamingMem else c.fbRoamingMem ++ [e]) }

/-- Reset the registration attempt counter after a REGISTRATION REJECT, the service
request attempt counter after a SERVICE REJECT. -/
def resetAttempts (u : UeMm) (f : Facts) : UeMm :=
  if f.isRegReject then { u with registrationAttempts := 0 } else { u with serviceRequestAttempts := 0 }

/-- The optional attempt over the other access (a "may"; it needs the other access
to be available, the USIM or entry valid for it and, if `needNotReg`, the UE not
registered over it yet). -/
def mayTryOther (cfg : Config) (f : Facts) (valid : Bool) (needNotReg : Bool) : List Act :=
  if cfg.tryOther && f.otherAccessAvail && valid && (!needNotReg || !f.registeredOther) then
    [.attempt (if f.access == .threeGpp then .nonThreeGpp else .threeGpp)]
  else []

def mayTryAp (cfg : Config) (f : Facts) : List Act :=
  if cfg.tryOther && f.otherApAvail then [.attemptOtherAp] else []

/-- The "either ... or" option over non-3GPP access: another access point or the
3GPP access, not both; `preferAp` chooses the access point when both are possible. -/
def mayTryApOrOther (cfg : Config) (f : Facts) (valid : Bool) (needNotReg : Bool) : List Act :=
  let ap := mayTryAp cfg f
  let ot := mayTryOther cfg f valid needNotReg
  if ap.isEmpty then ot else if ot.isEmpty then ap else if cfg.preferAp then ap else ot

/-- The 5GMM causes that start the unprotected-reject handling (PLMN). -/
@[req "REQ-24501-5.3.20.2-022"]
def plmnCauses : List Nat := [3, 6, 7, 11, 12, 13, 15, 27, 31, 36, 62, 72, 73, 80]

/-- The 5GMM causes that start the unprotected-reject handling (SNPN). -/
@[req "REQ-24501-5.3.20.3-007"]
def snpnCauses : List Nat := [3, 6, 7, 12, 13, 15, 27, 36, 72, 74, 75]

/-- The message is handled by these clauses: no integrity protection, before
secure exchange of NAS messages, and one of the causes. -/
def applies (causes : List Nat) (f : Facts) : Bool :=
  !f.integrity && !f.secureEstablished && decide (f.cause ∈ causes)

/-- The timer T3247 range for PLMN: 30 to 60 minutes. -/
@[req "REQ-24501-5.3.20.2-022"]
def plmnT3247 : Nat × Nat := (30 * 60, 60 * 60)

/-- The T3247 range in an SNPN (clause 5.3.20.3). Causes #36 and #74 use 30
minutes (15 to 30 minutes without localized services), the others 60 minutes (30
to 60). With a next valid time period `(start, len)` of localized services, the
range starts at `start` and ends 30 (60) minutes later if the period is longer,
at the end of the period otherwise. -/
@[req "REQ-24501-5.3.20.3-008" "REQ-24501-5.3.20.3-009" "REQ-24501-5.3.20.3-010"
  "REQ-24501-5.3.20.3-011" "REQ-24501-5.3.20.3-012"]
def snpnT3247 (cause : Nat) (localized : Option (Nat × Nat)) : Nat × Nat :=
  let short := cause == 36 || cause == 74
  let lim := if short then 30 * 60 else 60 * 60
  match localized with
  | some (s, len) => (s, s + (if len > lim then lim else len))
  | none => if short then (15 * 60, 30 * 60) else (30 * 60, 60 * 60)

/-- Stop T3510 or T3517 and start T3247 if it is not running. -/
def preActs (c : Ctx) (range : Nat × Nat) : List Act :=
  [.stopT3510, .stopT3517] ++ (if c.t3247Running then [] else [.startT3247 range.1 range.2])

/-! ## Clause 5.3.20.2: causes #3, #6, #7 -/

/-- Causes #3, #6, #7 over 3GPP access. -/
@[req "REQ-24501-5.3.20.2-023" "REQ-24501-5.3.20.2-024" "REQ-24501-5.3.20.2-025"
  "REQ-24501-5.3.20.2-026" "REQ-24501-5.3.20.2-027" "REQ-24501-5.3.20.2-028"
  "REQ-24501-5.3.20.2-029"]
def cause367Tg (cfg : Config) (f : Facts) (c : Ctx) : Out :=
  if f.registeredOther then
    ⟨setUe (storeTai c f) ((storeTai c f).ue.modAcc .threeGpp limited), [.searchSuitableCell]⟩
  else if c.ue.counters.gprs < c.ue.counterMax then
    let u0 := c.ue.modAcc .threeGpp notAllowed
    let u1 := if f.cause == 7 then u0 else { u0 with ePlmns := [] }
    let k := u1.counters
    let k1 := { k with gprs := k.gprs + 1 }
    let k2 := if f.cause != 7 && k.nonGprs < u1.counterMax then { k1 with nonGprs := k.nonGprs + 1 } else k1
    let u2 := resetAttempts { u1 with counters := k2 } f
    let c1 := storeTai (setUe c u2) f
    let c2 := setUe c1 (c1.ue.modAcc .threeGpp limited)
    ⟨c2, (if f.singleReg then [.emmAsRejected f.cause] else []) ++ [.searchSuitableCell]
      ++ mayTryOther cfg f c.ue.usimValidNon3gpp false⟩
  else ⟨c, [.proceed]⟩

/-- Causes #3, #6, #7 over non-3GPP access. -/
@[req "REQ-24501-5.3.20.2-030" "REQ-24501-5.3.20.2-031" "REQ-24501-5.3.20.2-032"
  "REQ-24501-5.3.20.2-033" "REQ-24501-5.3.20.2-034" "REQ-24501-5.3.20.2-035"]
def cause367Ntg (cfg : Config) (f : Facts) (c : Ctx) : Out :=
  if f.registeredOther then
    ⟨setUe c (c.ue.modAcc .nonThreeGpp limited), mayTryAp cfg f⟩
  else if c.ue.counters.nonThreeGpp < c.ue.counterMax then
    let u0 := (c.ue.modAcc .nonThreeGpp notAllowed).modAcc .nonThreeGpp limited
    let k := u0.counters
    ⟨setUe c { u0 with counters := { k with nonThreeGpp := k.nonThreeGpp + 1 } },
      mayTryApOrOther cfg f c.ue.usimValid3gpp false⟩
  else ⟨c, [.proceed]⟩

/-- Causes #12, #13, #15: proceed as in clauses 5.5.1 and 5.6.1; additionally the UE
may try the other access if it is not registered over it yet. -/
@[req "REQ-24501-5.3.20.2-036" "REQ-24501-5.3.20.2-037"]
def causes121315 (cfg : Config) (f : Facts) (c : Ctx) : Out :=
  let valid := if f.access == .threeGpp then c.ue.usimValidNon3gpp else c.ue.usimValid3gpp
  ⟨c, [.proceed] ++ mayTryOther cfg f valid true⟩

/-! ## Causes #11, #36, #73 -/

/-- Causes #11, #36, #73 in the HPLMN or EHPLMN (over 3GPP and non-3GPP access). -/
@[req "REQ-24501-5.3.20.2-038" "REQ-24501-5.3.20.2-039" "REQ-24501-5.3.20.2-040"
  "REQ-24501-5.3.20.2-041" "REQ-24501-5.3.20.2-042" "REQ-24501-5.3.20.2-043"
  "REQ-24501-5.3.20.2-044" "REQ-24501-5.3.20.2-045" "REQ-24501-5.3.20.2-046"
  "REQ-24501-5.3.20.2-047" "REQ-24501-5.3.20.2-048" "REQ-24501-5.3.20.2-049"]
def cause11Home (cfg : Config) (f : Facts) (c : Ctx) : Out :=
  if f.access == .threeGpp then
    let u0 := resetAttempts ((c.ue.modAcc .threeGpp notAllowed)) f
    let c1 := storeTai (setUe c { u0 with ePlmns := [] }) f
    let c2 := setUe c1 (c1.ue.modAcc .threeGpp limited)
    ⟨c2, (if f.cause == 11 && f.singleReg then [.emmAsRejected 11] else [])
      ++ (if f.cause == 73 && f.singleReg then [.epsRoamingNotAllowed] else [])
      ++ [.searchSuitableCell] ++ mayTryOther cfg f c.ue.usimValidNon3gpp true⟩
  else
    let u0 := resetAttempts (c.ue.modAcc .nonThreeGpp notAllowed) f
    ⟨setUe c (u0.modAcc .nonThreeGpp limited), mayTryApOrOther cfg f c.ue.usimValid3gpp true⟩

/-- Causes #11, #36, #73 outside the HPLMN or EHPLMN: the PLMN-specific attempt
counter of the access is incremented if below the maximum. -/
@[req "REQ-24501-5.3.20.2-050" "REQ-24501-5.3.20.2-051"]
def cause11Roam (f : Facts) (c : Ctx) : Out :=
  if f.access == .threeGpp then ⟨{ c with plmnCnt := bump c.plmnCnt f.net c.ue.counterMax }, [.proceed]⟩
  else ⟨{ c with plmnCntNon := bump c.plmnCntNon f.net c.ue.counterMax }, [.proceed]⟩

/-- Cause #27: the N1 mode attempt counter of the access type is incremented. -/
@[req "REQ-24501-5.3.20.2-052" "REQ-24501-5.3.20.2-053"]
def cause27 (f : Facts) (c : Ctx) : Out :=
  if f.access == .threeGpp then ⟨{ c with n1Cnt := bump c.n1Cnt f.net c.ue.counterMax }, [.proceed]⟩
  else ⟨{ c with n1CntNon := bump c.n1CntNon f.net c.ue.counterMax }, [.proceed]⟩

/-- Cause #72: the N1 mode attempt counter for non-3GPP access is incremented. -/
@[req "REQ-24501-5.3.20.2-054" "REQ-24501-5.3.20.2-055"]
def cause72 (f : Facts) (c : Ctx) : Out :=
  ⟨{ c with n1CntNon := bump c.n1CntNon f.net c.ue.counterMax }, [.proceed]⟩

/-- Causes #31 (UE with CIoT optimizations) and #62: discard, or 5U3, store the
TAI and search for a cell in another tracking area. -/
@[req "REQ-24501-5.3.20.2-056" "REQ-24501-5.3.20.2-057" "REQ-24501-5.3.20.2-058"
  "REQ-24501-5.3.20.2-059"]
def cause31 (cfg : Config) (f : Facts) (c : Ctx) : Out :=
  if !f.ciot then ⟨c, [.proceed]⟩
  else if cfg.discard31 then ⟨c, [.discard]⟩
  else ⟨storeTai (setUe c (c.ue.modAcc f.access only5U3)) f, [.searchSuitableCell]⟩

@[req "REQ-24501-5.3.20.2-060" "REQ-24501-5.3.20.2-061" "REQ-24501-5.3.20.2-062"
  "REQ-24501-5.3.20.2-063"]
def cause62 (cfg : Config) (f : Facts) (c : Ctx) : Out :=
  if cfg.discard62 then ⟨c, [.discard]⟩
  else ⟨storeTai (setUe c (c.ue.modAcc f.access only5U3)) f, [.searchSuitableCell]⟩

/-- Cause #80: proceed as in clause 5.5.1 and increment the attempt counter of the
PLMN for the UE determined PLMN with disaster condition. -/
@[req "REQ-24501-5.3.20.2-064" "REQ-24501-5.3.20.2-065"]
def cause80 (f : Facts) (c : Ctx) : Out :=
  ⟨{ c with disCnt := bump c.disCnt f.net c.ue.counterMax }, [.proceed]⟩

/-- Dispatch on the cause (PLMN). -/
def plmnCase (cfg : Config) (f : Facts) (c : Ctx) : Out :=
  if f.cause == 3 || f.cause == 6 || f.cause == 7 then
    (if f.access == .threeGpp then cause367Tg cfg f c else cause367Ntg cfg f c)
  else if f.cause == 12 || f.cause == 13 || f.cause == 15 then causes121315 cfg f c
  else if f.cause == 11 || f.cause == 36 || f.cause == 73 then
    (if f.inHome then cause11Home cfg f c else cause11Roam f c)
  else if f.cause == 27 then cause27 f c
  else if f.cause == 72 then cause72 f c
  else if f.cause == 31 then cause31 cfg f c
  else if f.cause == 62 then cause62 cfg f c
  else cause80 f c

/-- The UE receives a reject without integrity protection in a PLMN. -/
def handlePlmn (cfg : Config) (f : Facts) (c : Ctx) : Out :=
  if applies plmnCauses f then
    let pre := preActs c plmnT3247
    let o := plmnCase cfg f { c with t3247Running := true }
    ⟨o.ctx, pre ++ o.acts⟩
  else ⟨c, []⟩

/-! ## Clause 5.3.20.3: SNPN -/

/-- Store the current TAI in the list of "5GS forbidden tracking areas for roaming"
for the current SNPN (and, with credentials holder, the selected entry; the model
holds one selected entry), memorize it, and enter LIMITED-SERVICE. -/
def snpnStoreLimited (c : Ctx) (f : Facts) : Ctx :=
  let c1 := storeTai c f
  setUe c1 (c1.ue.modAcc .threeGpp limited)

/-- Causes #3, #6, #7 (not onboarding) over 3GPP access in an SNPN. -/
@[req "REQ-24501-5.3.20.3-013" "REQ-24501-5.3.20.3-014" "REQ-24501-5.3.20.3-015"
  "REQ-24501-5.3.20.3-016" "REQ-24501-5.3.20.3-017"]
def snpn367Tg (cfg : Config) (f : Facts) (c : Ctx) : Out :=
  if f.registeredOther then ⟨snpnStoreLimited c f, [.searchSuitableCell]⟩
  else if c.ue.counters.snpnThreeGpp < c.ue.counterMax then
    let u0 := c.ue.modAcc .threeGpp notAllowed
    let u1 := if f.cause == 7 then u0 else { u0 with eSnpns := [] }
    let k := u1.counters
    let u2 := resetAttempts { u1 with counters := { k with snpnThreeGpp := k.snpnThreeGpp + 1 } } f
    ⟨snpnStoreLimited (setUe c u2) f, [.searchSuitableCell] ++ mayTryOther cfg f c.ue.entryValidNon3gpp false⟩
  else ⟨c, [.proceed]⟩

/-- Causes #3, #6, #7 (not onboarding) over non-3GPP access in an SNPN. -/
@[req "REQ-24501-5.3.20.3-018" "REQ-24501-5.3.20.3-019" "REQ-24501-5.3.20.3-020"
  "REQ-24501-5.3.20.3-021" "REQ-24501-5.3.20.3-022"]
def snpn367Ntg (cfg : Config) (f : Facts) (c : Ctx) : Out :=
  if f.registeredOther then ⟨setUe c (c.ue.modAcc .nonThreeGpp limited), []⟩
  else if c.ue.counters.snpnNonThreeGpp < c.ue.counterMax then
    let u0 := (c.ue.modAcc .nonThreeGpp notAllowed).modAcc .nonThreeGpp limited
    let k := u0.counters
    ⟨setUe c { u0 with counters := { k with snpnNonThreeGpp := k.snpnNonThreeGpp + 1 } },
      mayTryOther cfg f c.ue.entryValid3gpp false⟩
  else ⟨c, [.proceed]⟩

/-- Causes #12, #13, #15 in an SNPN. -/
@[req "REQ-24501-5.3.20.3-023" "REQ-24501-5.3.20.3-024" "REQ-24501-5.3.20.3-025"]
def snpn121315 (cfg : Config) (f : Facts) (c : Ctx) : Out :=
  let valid := if f.access == .threeGpp then c.ue.entryValidNon3gpp else c.ue.entryValid3gpp
  ⟨c, [.proceed] ++ mayTryOther cfg f valid true⟩

/-- The SNPN-specific attempt counter of the access type for the SNPN. -/
def bumpSnpn (c : Ctx) (a : Access) (net : Bytes) : Ctx :=
  if a == .threeGpp then { c with snpnCnt := bump c.snpnCnt net c.ue.counterMax }
  else { c with snpnCntNon := bump c.snpnCntNon net c.ue.counterMax }

/-- Cause #27 in an SNPN. -/
@[req "REQ-24501-5.3.20.3-026" "REQ-24501-5.3.20.3-027"]
def snpn27 (f : Facts) (c : Ctx) : Out := ⟨bumpSnpn c f.access f.net, [.proceed]⟩

/-- Cause #72 in an SNPN. -/
@[req "REQ-24501-5.3.20.3-028" "REQ-24501-5.3.20.3-029"]
def snpn72 (f : Facts) (c : Ctx) : Out := ⟨bumpSnpn c .nonThreeGpp f.net, [.proceed]⟩

/-- Causes #36, #74, #75 (or #3, #6, #7 for onboarding services). -/
@[req "REQ-24501-5.3.20.3-030" "REQ-24501-5.3.20.3-031"]
def snpnCount (f : Facts) (c : Ctx) : Out := ⟨bumpSnpn c f.access f.net, [.proceed]⟩

/-- Dispatch on the cause (SNPN). -/
def snpnCase (cfg : Config) (f : Facts) (c : Ctx) : Out :=
  if (f.cause == 3 || f.cause == 6 || f.cause == 7) && !f.onboarding then
    (if f.access == .threeGpp then snpn367Tg cfg f c else snpn367Ntg cfg f c)
  else if f.cause == 12 || f.cause == 13 || f.cause == 15 then snpn121315 cfg f c
  else if f.cause == 27 then snpn27 f c
  else if f.cause == 72 then snpn72 f c
  else snpnCount f c

/-- The UE receives a reject without integrity protection in an SNPN: T3510 or
T3517 stopped, T3247 started if it is not running. -/
@[req "REQ-24501-5.3.20.3-007"]
def handleSnpn (cfg : Config) (f : Facts) (c : Ctx) : Out :=
  if applies snpnCauses f then
    let pre := preActs c (snpnT3247 f.cause f.localized)
    let o := snpnCase cfg f { c with t3247Running := true }
    ⟨o.ctx, pre ++ o.acts⟩
  else ⟨c, []⟩

/-- Handle the message with the clause that matches the network kind. -/
def handle (cfg : Config) (f : Facts) (c : Ctx) : Out :=
  if isSnpn c then handleSnpn cfg f c else handlePlmn cfg f c

/-! ## T3247 expiry, switch off, USIM removal, entries -/

/-- Remove the entries stored for a non-integrity protected reject from a list of
forbidden tracking areas. -/
def dropMem (l mem : List (Bytes × Bytes)) : List (Bytes × Bytes) := l.filter (fun e => !(e ∈ mem))

/-- Remove the SNPN identities with an open counter from the 3GPP lists. -/
def pruneSnpn3 (cnt : List (Bytes × Nat)) (m : Nat) (s : SnpnForbidden) : SnpnForbidden :=
  { s with perm3 := dropOpen cnt m s.perm3, temp3 := dropOpen cnt m s.temp3, permLoc3 := dropOpen cnt m s.permLoc3, tempLoc3 := dropOpen cnt m s.tempLoc3, permOnb3 := dropOpen cnt m s.permOnb3, tempOnb3 := dropOpen cnt m s.tempOnb3 }

/-- Remove the SNPN identities with an open counter from the non-3GPP lists. -/
def pruneSnpnN (cnt : List (Bytes × Nat)) (m : Nat) (s : SnpnForbidden) : SnpnForbidden :=
  { s with permN := dropOpen cnt m s.permN, tempN := dropOpen cnt m s.tempN, permOnbN := dropOpen cnt m s.permOnbN, tempOnbN := dropOpen cnt m s.tempOnbN }

/-- Expiry of T3247 in a PLMN. -/
@[req "REQ-24501-5.3.20.2-066" "REQ-24501-5.3.20.2-067" "REQ-24501-5.3.20.2-068"
  "REQ-24501-5.3.20.2-069" "REQ-24501-5.3.20.2-070"]
def plmnExpiry (c : Ctx) : Out :=
  let u := c.ue
  let m := u.counterMax
  let k := u.counters
  let u1 := { u with usimValid3gpp := u.usimValid3gpp || decide (k.gprs < m), usimValidNon3gpp := u.usimValidNon3gpp || decide (k.nonThreeGpp < m), usimValidNonEps := u.usimValidNonEps || decide (k.nonGprs < m) }
  let keep (p : Bytes) : Bool := c.disasterRegistered == some p
  let c1 := { c with ue := u1, t3247Running := false, fbRoaming := dropMem c.fbRoaming c.fbRoamingMem, fbRegional := dropMem c.fbRegional c.fbRegionalMem, fbRoamingMem := [], fbRegionalMem := [] }
  let c2 := { c1 with fplmn := (dropOpen c.plmnCnt m c.fplmn) ++ (c.fplmn.filter (fun p => inOpen c.plmnCnt m p && keep p)) }
  let c3 := { c2 with fplmnNon := dropOpen c.plmnCntNon m c.fplmnNon, n1Enabled := true, n1EnabledNon := true, n1Barred := dropOpen c.n1Cnt m c.n1Barred, n1BarredNon := dropOpen c.n1CntNon m c.n1BarredNon, disasterAvailable := c.disasterAvailable ++ openKeys c.disCnt m }
  ⟨c3, [.t3247Legacy, .t3247S1, .registerIfNeeded]⟩

/-- Expiry of T3247 in an SNPN. -/
@[req "REQ-24501-5.3.20.3-032" "REQ-24501-5.3.20.3-033" "REQ-24501-5.3.20.3-034"
  "REQ-24501-5.3.20.3-035" "REQ-24501-5.3.20.3-036" "REQ-24501-5.3.20.3-037"
  "REQ-24501-5.3.20.3-038"]
def snpnExpiry (c : Ctx) : Out :=
  let u := c.ue
  let m := u.counterMax
  let k := u.counters
  let u1 := { u with entryValid3gpp := u.entryValid3gpp || decide (k.snpnThreeGpp < m), entryValidNon3gpp := u.entryValidNon3gpp || decide (k.snpnNonThreeGpp < m) }
  let fb := pruneSnpnN c.snpnCntNon m (pruneSnpn3 c.snpnCnt m c.snpnFb)
  ⟨{ c with ue := u1, t3247Running := false, fbRoaming := dropMem c.fbRoaming c.fbRoamingMem, fbRegional := dropMem c.fbRegional c.fbRegionalMem, fbRoamingMem := [], fbRegionalMem := [], snpnFb := fb, n1Enabled := true, n1EnabledNon := true, n1BarredSnpn := dropOpen c.snpnCnt m c.n1BarredSnpn, n1BarredSnpnNon := dropOpen c.snpnCntNon m c.n1BarredSnpnNon }, [.registerIfNeeded]⟩

/-- Expiry of T3247. -/
def onT3247Expiry (c : Ctx) : Out := if isSnpn c then snpnExpiry c else plmnExpiry c

/-- The UE is switched off (PLMN): the PLMNs with an open attempt counter are
removed from the "forbidden PLMNs" lists, and made available for disaster roaming. -/
@[req "REQ-24501-5.3.20.2-071" "REQ-24501-5.3.20.2-073" "REQ-24501-5.3.20.2-075"]
def onSwitchOff (c : Ctx) : Ctx :=
  let m := c.ue.counterMax
  { c with fplmn := dropOpen c.plmnCnt m c.fplmn, fplmnNon := dropOpen c.plmnCntNon m c.fplmnNon, disasterAvailable := c.disasterAvailable ++ openKeys c.disCnt m }

/-- The UE is switched off or the UICC is removed (SNPN): the SNPN identities with an
open attempt counter are removed from the forbidden SNPN lists. -/
@[req "REQ-24501-5.3.20.3-039" "REQ-24501-5.3.20.3-040"]
def onSnpnSwitchOff (c : Ctx) : Ctx :=
  let m := c.ue.counterMax
  { c with snpnFb := pruneSnpnN c.snpnCntNon m (pruneSnpn3 c.snpnCnt m c.snpnFb) }

/-- The UICC containing the USIM is removed: the UE erases the lists of counters and
resets the event counters, after performing the SNPN actions of switch off ("shall",
unconditional) and, as a "should" (`cleanOnUsimRemoval`), the PLMN actions of switch off. -/
@[req "REQ-24501-5.3.20.2-019" "REQ-24501-5.3.20.2-072" "REQ-24501-5.3.20.2-074"
  "REQ-24501-5.3.20.2-076"]
def onUsimRemoved (cfg : Config) (c : Ctx) : Ctx :=
  let c0 := onSnpnSwitchOff c
  let c1 := if cfg.cleanOnUsimRemoval then onSwitchOff c0 else c0
  { c1 with plmnCnt := [], plmnCntNon := [], n1Cnt := [], n1CntNon := [], disCnt := [], snpnCnt := [], snpnCntNon := [], ue := { c1.ue with counters := {} } }

/-- A PLMN is removed from the "forbidden PLMNs" list: its PLMN-specific attempt counter
is reset (the non-3GPP list and counter are not concerned by the sentence). -/
@[req "REQ-24501-5.3.20.2-077"]
def onFplmnRemoval (p : Bytes) (c : Ctx) : Ctx :=
  { c with fplmn := c.fplmn.filter (· != p), plmnCnt := c.plmnCnt.filter (·.1 != p) }

/-- Remove from a list the SNPNs of `assoc` with an open counter. -/
def dropAssoc (cnt : List (Bytes × Nat)) (m : Nat) (assoc : List Bytes) (l : List Bytes) : List Bytes :=
  l.filter (fun s => !(decide (s ∈ assoc) && inOpen cnt m s))

/-- An entry of the "list of subscriber data" is updated. `entry` is the SNPN of the
entry, `assoc` the SNPNs associated with it. -/
@[req "REQ-24501-5.3.20.3-041" "REQ-24501-5.3.20.3-042" "REQ-24501-5.3.20.3-043"
  "REQ-24501-5.3.20.3-044" "REQ-24501-5.3.20.3-045"]
def onEntryUpdated (cfg : Config) (entry : Bytes) (assoc : List Bytes) (c : Ctx) : Ctx :=
  let m := c.ue.counterMax
  let s := c.snpnFb
  let s1 :=
    if !cfg.credHolder then
      { s with perm3 := if inOpen c.snpnCnt m entry then s.perm3.filter (· != entry) else s.perm3, temp3 := if inOpen c.snpnCnt m entry then s.temp3.filter (· != entry) else s.temp3, permN := if inOpen c.snpnCntNon m entry then s.permN.filter (· != entry) else s.permN, tempN := if inOpen c.snpnCntNon m entry then s.tempN.filter (· != entry) else s.tempN }
    else
      { s with perm3 := dropAssoc c.snpnCnt m assoc s.perm3, temp3 := dropAssoc c.snpnCnt m assoc s.temp3, permN := dropAssoc c.snpnCntNon m assoc s.permN, tempN := dropAssoc c.snpnCntNon m assoc s.tempN }
  let s2 := if cfg.localizedSupport then { s1 with permLoc3 := dropAssoc c.snpnCnt m assoc s1.permLoc3, tempLoc3 := dropAssoc c.snpnCnt m assoc s1.tempLoc3 } else s1
  { c with snpnFb := s2 }

end FiveGLean.TS24501.MM.Gen2.Unprot
