/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.TauCombined

/-!
# TS 24.301 clause 5.5.3.3.5: combined tracking area updating not accepted by the network

Computable model of the combined TRACKING AREA UPDATE REJECT: the network side (which cause the
MME uses) and the UE side per EMM cause. The EPS part of each cause reuses the effect of the normal
procedure (`TauReject`), and every piece takes the received EMM cause and is empty for any other
cause; the combined procedure adds the MM update status, CS fallback and 1xCS
fallback handling, the automatic attach or new attach, and the update type of the next attempt.
Every `@[req]` declaration cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Tau

open FiveGLean.Spec
open FiveGLean.TS24301.Attach

/-- Pending circuit switched fallback context of a reject. -/
structure FallbackCtx where
  /-- A CS fallback call, emergency call or paging for CS fallback is pending. -/
  csfb : Bool := false
  /-- Only a paging is pending, no CS fallback call or emergency call. -/
  pagingOnly : Bool := false
  onex : Bool := false
  /-- The UE has a dual Rx/Tx configuration. -/
  dualRxTx : Bool := false
  /-- The UE supports enhanced 1xCS fallback. -/
  enhanced1x : Bool := false
  cellFound : Bool := true
  emergencyPdn : Bool := false
  deriving DecidableEq, Repr

/-- Additional effects of the combined procedure. -/
structure CombinedExtra where
  mmUpdate : Option Nat := none
  selectGeranUtran : Bool := false
  proceedMmCc : Bool := false
  abortToMm : Bool := false
  selectCdma : Bool := false
  newAttachEnhanced1x : Bool := false
  autoAttach : Bool := false
  newAttach : Bool := false
  indicateImsiAttach : Bool := false
  usimInvalidNonEps : Bool := false
  notifyCongestion : Bool := false
  disableEutra : Bool := false
  mayPlmnSelectionNonEps : Bool := false
  plmnSelection : Bool := false
  deletesEplmn : Bool := false
  deriving DecidableEq, Repr

/-- Effect of a combined reject: the EPS part and the additional part. -/
structure CombinedReject where
  base : RejectEffect := {}
  extra : CombinedExtra := {}
  deriving DecidableEq, Repr

def CombinedReject.mk' (b : RejectEffect) (e : CombinedExtra := {}) : CombinedReject := { base := b, extra := e }

def CombinedExtra.merge (a b : CombinedExtra) : CombinedExtra :=
  { mmUpdate := a.mmUpdate.orElse (fun _ => b.mmUpdate)
    selectGeranUtran := a.selectGeranUtran || b.selectGeranUtran
    proceedMmCc := a.proceedMmCc || b.proceedMmCc
    abortToMm := a.abortToMm || b.abortToMm
    selectCdma := a.selectCdma || b.selectCdma
    newAttachEnhanced1x := a.newAttachEnhanced1x || b.newAttachEnhanced1x
    autoAttach := a.autoAttach || b.autoAttach
    newAttach := a.newAttach || b.newAttach
    indicateImsiAttach := a.indicateImsiAttach || b.indicateImsiAttach
    usimInvalidNonEps := a.usimInvalidNonEps || b.usimInvalidNonEps
    notifyCongestion := a.notifyCongestion || b.notifyCongestion
    disableEutra := a.disableEutra || b.disableEutra
    mayPlmnSelectionNonEps := a.mayPlmnSelectionNonEps || b.mayPlmnSelectionNonEps
    plmnSelection := a.plmnSelection || b.plmnSelection
    deletesEplmn := a.deletesEplmn || b.deletesEplmn }

def CombinedReject.merge (a b : CombinedReject) : CombinedReject :=
  { base := RejectEffect.merge a.base b.base, extra := CombinedExtra.merge a.extra b.extra }

/-- Select GERAN or UTRAN for a pending CS fallback call, emergency call or paging and continue
with MM and CC when a cell is found; else abort the EMM procedure at the MM sublayer when a call (not
only a paging) is pending. -/
def csfbExtra (f : FallbackCtx) : CombinedExtra :=
  { selectGeranUtran := f.csfb, proceedMmCc := f.csfb && f.cellFound, abortToMm := f.csfb && !f.pagingOnly && !f.cellFound }

/-- Select cdma2000 1x for a pending 1xCS fallback, with a new attach for a dual Rx/Tx UE
supporting enhanced 1xCS fallback. -/
def onexExtra (f : FallbackCtx) : CombinedExtra :=
  { selectCdma := f.onex, newAttachEnhanced1x := f.onex && f.dualRxTx && f.enhanced1x }

/-- Nothing pending and no emergency PDN connection request. -/
def nothingPending (f : FallbackCtx) : Bool := !f.csfb && !f.onex && !f.emergencyPdn

/-- Network side: the MME rejects with cause #10 after locally deactivating all the bearers. -/
@[req "REQ-24301-5.5.3.3.5-002"]
def mmeCombinedRejectCause10 (deactivatedBearers remainingActiveBearers : Nat) : Option Nat :=
  if deactivatedBearers > 0 && remainingActiveBearers == 0 then some 10 else none

/-- Network side: cause #22 with T3346 for congestion control or the service gap timer, cause
#9 for N1 to S1 change without N26, cause #31 for CIoT redirection. -/
@[req "REQ-24301-5.5.3.3.5-004" "REQ-24301-5.5.3.3.5-008" "REQ-24301-5.5.3.3.5-009"]
def mmeCombinedRejectCause (congestion n1ToS1NoN26 serviceGap redirection : Bool) : Option Nat :=
  if n1ToS1NoN26 then some 9
  else if congestion || serviceGap then some 22
  else if redirection then some 31 else none

/-- The MME with a retrievable EPS security context proceeds as in the normal procedure; without
one it may initiate the identification procedure for the IMSI, or reject with #9. -/
def mmeCombinedContextAction (retrievable : Bool) : Bool × Bool × Bool :=
  (retrievable, !retrievable, !retrievable)

/-- On receipt the UE stops T3430, stops user data and enters MM idle when the message is
integrity protected or the cause is not #25; an unprotected #25 or #78 is discarded. -/
@[req "REQ-24301-5.5.3.3.5-011"]
def ueCombinedOnRejectReceived (integrityProtected : Bool) (cause : Nat) : Bool × Bool :=
  ueOnRejectReceived integrityProtected cause

/-- #3, #6, #8: EU3, identities deleted, USIM invalid for EPS and non-EPS services, equivalent PLMNs
deleted, EMM-DEREGISTERED.NO-IMSI. -/
@[req "REQ-24301-5.5.3.3.5-013" "REQ-24301-5.5.3.3.5-015"]
def crC368Eps (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 3 || cause == 6 || cause == 8 then
    CombinedReject.mk' (cause368State cause c) { usimInvalidNonEps := true, deletesEplmn := true }
  else {}

/-- #3, #6, #8: maintained counters set to their maximum after an integrity check; legacy handling
of the MM and GMM parameters. -/
@[req "REQ-24301-5.5.3.3.5-016" "REQ-24301-5.5.3.3.5-017" "REQ-24301-5.5.3.3.5-018"]
def crC368Counters (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 3 || cause == 6 || cause == 8 then
    CombinedReject.mk' (RejectEffect.merge (cause368Delegated cause c)
      { counterGprsMax := c.integrityOk && c.gprsCounter })
  else {}

/-- #3 and #6 in single-registration mode: 5GMM parameters handled; #8 deregisters 5GMM with
5U3. -/
@[req "REQ-24301-5.5.3.3.5-019"]
def crC368FiveGs (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 8 then CombinedReject.mk' (cause8FiveGs cause c)
  else if cause == 3 || cause == 6 then CombinedReject.mk' { fiveGHandled := c.singleReg }
  else {}

/-- #7: EU3, identities deleted, USIM invalid for EPS, EMM-DEREGISTERED, counter maximum. -/
@[req "REQ-24301-5.5.3.3.5-021" "REQ-24301-5.5.3.3.5-023" "REQ-24301-5.5.3.3.5-024"]
def crC7State (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 7 then CombinedReject.mk' (cause7State cause c) else {}

/-- #7: a CS/PS mode UE sets U2, selects GERAN or UTRAN and proceeds with MM; E-UTRAN is not
reselected until switch off or removal of the UICC. -/
@[req "REQ-24301-5.5.3.3.5-025" "REQ-24301-5.5.3.3.5-026"]
def crC7Fallback (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 7 && c.csPsMode then
    CombinedReject.mk'
      { selectGeranUtran := true, proceedsMm := true,
        eutraBlockedUntil := [.switchOff, .uiccRemoved] }
      { mmUpdate := some 2 }
  else {}

/-- #7: legacy and 5GMM parameters handled. -/
@[req "REQ-24301-5.5.3.3.5-027" "REQ-24301-5.5.3.3.5-028"]
def crC7Delegated (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 7 then CombinedReject.mk' (delegated c) else {}

/-- #9: EU2, identities deleted, EMM-DEREGISTERED.NORMAL-SERVICE. The automatic attach is decided
by `crC9Attach`, which also waits for pending fallback. -/
@[req "REQ-24301-5.5.3.3.5-029" "REQ-24301-5.5.3.3.5-030"]
def crC9State (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 9 then CombinedReject.mk' { cause9State cause c with startsAttach := false } else {}

/-- #9: pending CS fallback call, emergency call or paging selects GERAN or UTRAN, then MM and CC,
else the EMM procedure is aborted at MM. -/
@[req "REQ-24301-5.5.3.3.5-031" "REQ-24301-5.5.3.3.5-032"]
def crC9Csfb (cause : Nat) (f : FallbackCtx) : CombinedReject :=
  if cause == 9 then CombinedReject.mk' {} (csfbExtra f) else {}

/-- #9: a pending 1xCS fallback selects cdma2000 1x; a dual Rx/Tx UE supporting enhanced 1xCS
fallback performs a new attach. -/
@[req "REQ-24301-5.5.3.3.5-033" "REQ-24301-5.5.3.3.5-034"]
def crC9Onex (cause : Nat) (f : FallbackCtx) : CombinedReject :=
  if cause == 9 then CombinedReject.mk' {} (onexExtra f) else {}

/-- #9: with nothing pending and no emergency PDN connection request the UE automatically
attaches. -/
@[req "REQ-24301-5.5.3.3.5-035"]
def crC9Attach (cause : Nat) (f : FallbackCtx) : CombinedReject :=
  if cause == 9 then
    CombinedReject.mk' { startsAttach := nothingPending f } { autoAttach := nothingPending f }
  else {}

/-- #9: legacy handling, U2 for a CS/PS mode UE, 5GMM handling. -/
@[req "REQ-24301-5.5.3.3.5-036" "REQ-24301-5.5.3.3.5-037" "REQ-24301-5.5.3.3.5-038"]
def crC9Rest (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 9 then
    CombinedReject.mk' (cause9Delegated cause c) { mmUpdate := if c.csPsMode then some 2 else none }
  else {}

/-- #10: EMM-DEREGISTERED.NORMAL-SERVICE and the mapped or partial native EPS security context is
deleted. -/
@[req "REQ-24301-5.5.3.3.5-039" "REQ-24301-5.5.3.3.5-040"]
def crC10State (cause : Nat) : CombinedReject :=
  if cause == 10 then CombinedReject.mk' { state := .deregNormal, deletesMappedContext := true }
  else {}

/-- #10: pending CS fallback call, emergency call or paging selects GERAN or UTRAN, then MM and CC,
else the EMM procedure is aborted at MM. -/
@[req "REQ-24301-5.5.3.3.5-041" "REQ-24301-5.5.3.3.5-042"]
def crC10Csfb (cause : Nat) (f : FallbackCtx) : CombinedReject :=
  if cause == 10 then CombinedReject.mk' {} (csfbExtra f) else {}

/-- #10: a pending 1xCS fallback selects cdma2000 1x; a dual Rx/Tx UE supporting enhanced 1xCS
fallback performs a new attach. -/
@[req "REQ-24301-5.5.3.3.5-043" "REQ-24301-5.5.3.3.5-044"]
def crC10Onex (cause : Nat) (f : FallbackCtx) : CombinedReject :=
  if cause == 10 then CombinedReject.mk' {} (onexExtra f) else {}

/-- #10: with nothing pending and no emergency PDN connection request the UE performs a new
attach. -/
@[req "REQ-24301-5.5.3.3.5-045"]
def crC10Attach (cause : Nat) (f : FallbackCtx) : CombinedReject :=
  if cause == 10 then
    CombinedReject.mk' { startsAttach := nothingPending f } { newAttach := nothingPending f }
  else {}

/-- #10: legacy GMM state, U2 for a CS/PS mode UE, 5GMM state. -/
@[req "REQ-24301-5.5.3.3.5-046" "REQ-24301-5.5.3.3.5-047" "REQ-24301-5.5.3.3.5-048"]
def crC10Rest (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 10 then
    CombinedReject.mk' (cause10Delegated cause c) { mmUpdate := if c.csPsMode then some 2 else none }
  else {}

/-- #11 and #35: EU3, identities deleted, counter reset, equivalent PLMNs deleted,
EMM-DEREGISTERED.PLMN-SEARCH, forbidden PLMN list with T3245 and the PLMN counter. -/
@[req "REQ-24301-5.5.3.3.5-049" "REQ-24301-5.5.3.3.5-050" "REQ-24301-5.5.3.3.5-051" "REQ-24301-5.5.3.3.5-052"]
def crC1135State (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 11 || cause == 35 then
    CombinedReject.mk' (RejectEffect.merge (cause11_35State cause) (cause11_35Lists cause c))
  else {}

/-- #11 and #35: PLMN selection and the legacy handling of the MM and GMM parameters; for #11 the
5GMM parameters. -/
@[req "REQ-24301-5.5.3.3.5-053" "REQ-24301-5.5.3.3.5-054" "REQ-24301-5.5.3.3.5-055"]
def crC1135Select (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 11 || cause == 35 then
    CombinedReject.mk' (cause11_35Delegated cause c) { plmnSelection := true }
  else {}

/-- #35 in single-registration mode deregisters 5GMM with 5U3; the registration attempt counter is
reset. -/
def crC1135FiveGs (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 35 then
    CombinedReject.mk' { fiveGHandled := c.singleReg, fiveGDeregistered := c.singleReg }
  else {}

/-- #12: EU3, identities deleted, counter reset, EMM-DEREGISTERED.LIMITED-SERVICE, the TAI is stored
as forbidden for regional provision, and remembered when unprotected. -/
@[req "REQ-24301-5.5.3.3.5-058" "REQ-24301-5.5.3.3.5-059" "REQ-24301-5.5.3.3.5-060" "REQ-24301-5.5.3.3.5-061"]
def crC12State (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 12 then
    CombinedReject.mk' (RejectEffect.merge (cause12State cause) (cause12Lists cause c))
  else {}

/-- #12: legacy and 5GMM handling. -/
@[req "REQ-24301-5.5.3.3.5-062" "REQ-24301-5.5.3.3.5-063"]
def crC12Delegated (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 12 then CombinedReject.mk' (delegated c) else {}

/-- #13: EU3, equivalent PLMNs deleted, counter reset, EMM-REGISTERED.PLMN-SEARCH, the TAI is stored
as forbidden for roaming and removed from the TAI list. -/
@[req "REQ-24301-5.5.3.3.5-064" "REQ-24301-5.5.3.3.5-065" "REQ-24301-5.5.3.3.5-066" "REQ-24301-5.5.3.3.5-067"]
def crC13State (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 13 then
    CombinedReject.mk' (RejectEffect.merge (cause13State cause) (cause13Lists cause c))
  else {}

/-- #13: PLMN selection, then the next procedure indicates "combined TA/LA updating with IMSI
attach". -/
@[req "REQ-24301-5.5.3.3.5-068" "REQ-24301-5.5.3.3.5-069"]
def crC13Select (cause : Nat) (n1DualRegistration : Bool := false) : CombinedReject :=
  if cause == 13 then
    CombinedReject.mk' { plmnSelection := !n1DualRegistration }
      { indicateImsiAttach := true, plmnSelection := !n1DualRegistration }
  else {}

/-- #13: legacy and 5GMM handling. -/
@[req "REQ-24301-5.5.3.3.5-070" "REQ-24301-5.5.3.3.5-071"]
def crC13Delegated (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 13 then CombinedReject.mk' (cause13Delegated cause c) else {}

/-- #14: EU3, identities deleted, counter reset, EMM-DEREGISTERED.PLMN-SEARCH. -/
@[req "REQ-24301-5.5.3.3.5-072" "REQ-24301-5.5.3.3.5-073" "REQ-24301-5.5.3.3.5-074"]
def crC14State (cause : Nat) : CombinedReject :=
  if cause == 14 then CombinedReject.mk' (cause14State cause) else {}

/-- #14: the PLMN is stored in the forbidden PLMNs for GPRS service (T3245) and the maintained PS
attempt counter is set to its maximum. -/
@[req "REQ-24301-5.5.3.3.5-075" "REQ-24301-5.5.3.3.5-076"]
def crC14Lists (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 14 then
    CombinedReject.mk' { forbiddenGprs := true, startsT3245 := c.t3245Configured,
                         counterPsMax := c.integrityOk && c.psCounter }
  else {}

/-- #14: a CS/PS mode UE sets U2; a mode 1 UE supporting A/Gb or Iu may select GERAN or UTRAN,
proceed with MM and must then disable E-UTRA, or may select a PLMN. -/
@[req "REQ-24301-5.5.3.3.5-077" "REQ-24301-5.5.3.3.5-078" "REQ-24301-5.5.3.3.5-079" "REQ-24301-5.5.3.3.5-080"]
def crC14Fallback (cause : Nat) (c : RejCtx) (mode1 choosesGeranUtran : Bool) : CombinedReject :=
  if cause == 14 && c.csPsMode then
    let selects := mode1 && c.supportsAgbIu && choosesGeranUtran
    CombinedReject.mk' { proceedsMm := selects }
      { mmUpdate := some 2, selectGeranUtran := selects, disableEutra := selects,
        mayPlmnSelectionNonEps := mode1 && c.supportsAgbIu }
  else {}

/-- #14: a CS/PS UE in mode 1 with S1 mode only, or in mode 2, deletes the equivalent PLMN list and
selects a PLMN; legacy handling. -/
@[req "REQ-24301-5.5.3.3.5-081" "REQ-24301-5.5.3.3.5-082"]
def crC14Select (cause : Nat) (c : RejCtx) (mode2 : Bool := false) : CombinedReject :=
  if cause == 14 then
    CombinedReject.mk' (cause14Delegated cause c)
      { deletesEplmn := c.csPsMode && (mode2 || c.s1Only),
        plmnSelection := c.csPsMode && (mode2 || c.s1Only) }
  else {}

/-- #15: EU3, counter reset, EMM-REGISTERED.LIMITED-SERVICE, the TAI is stored as forbidden for
roaming and remembered when unprotected. -/
@[req "REQ-24301-5.5.3.3.5-085" "REQ-24301-5.5.3.3.5-086" "REQ-24301-5.5.3.3.5-087" "REQ-24301-5.5.3.3.5-088"]
def crC15State (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 15 then
    CombinedReject.mk' (RejectEffect.merge (cause15State cause) (cause15Lists cause c))
  else {}

/-- #15: the TAI is removed from the TAI list, and when no Extended EMM cause value applies another
tracking or location area is searched. -/
@[req "REQ-24301-5.5.3.3.5-089" "REQ-24301-5.5.3.3.5-092"]
def crC15Search (cause : Nat) (c : RejCtx) (extendedValueApplies : Bool := false) :
    CombinedReject :=
  if cause == 15 then
    CombinedReject.mk' (RejectEffect.merge (cause15Search cause c extendedValueApplies)
      { removeTaiFromList := true })
  else {}

/-- #15 in WB-S1 mode with "E-UTRAN not allowed", E-UTRA disabling supported and allowed: E-UTRA is
disabled and a suitable cell is searched. -/
@[req "REQ-24301-5.5.3.3.5-090"]
def crC15Extended (cause : Nat) (wbS1 eutraNotAllowedValue supportsAndEnabled : Bool) :
    CombinedReject :=
  if cause == 15 then
    CombinedReject.mk' (cause15Extended cause wbS1 eutraNotAllowedValue supportsAndEnabled)
  else {}

/-- #15: the next procedure indicates "combined TA/LA updating with IMSI attach"; legacy and 5GMM
handling. -/
@[req "REQ-24301-5.5.3.3.5-093" "REQ-24301-5.5.3.3.5-094" "REQ-24301-5.5.3.3.5-095"]
def crC15Next (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 15 then CombinedReject.mk' (delegated c) { indicateImsiAttach := true } else {}

/-- #22: a usable T3346 value is required, else the case is abnormal; the procedure is aborted, the
counter reset, EU2, ATTEMPTING-TO-UPDATE unless emergency. -/
@[req "REQ-24301-5.5.3.3.5-096" "REQ-24301-5.5.3.3.5-098"]
def crC22State (cause : Nat) (c : RejCtx) : Option CombinedReject :=
  if cause == 22 && c.t3346.any (fun v => t3346Usable true v c.t3346Deactivated) then
    some (CombinedReject.mk' (cause22State cause c))
  else none

/-- #22: T3346 started with the received value when integrity protected, else a random default
value; legacy handling; MO MMTEL notification. -/
@[req "REQ-24301-5.5.3.3.5-100" "REQ-24301-5.5.3.3.5-101" "REQ-24301-5.5.3.3.5-102" "REQ-24301-5.5.3.3.5-103"]
def crC22Timer (cause : Nat) (c : RejCtx) (integrityProtected : Bool) (received random : Nat)
    (moMmtel : Bool) : Option (Nat × CombinedReject) :=
  if cause == 22 then
    some (if integrityProtected then received else random,
      CombinedReject.mk' (delegated c) { notifyCongestion := moMmtel })
  else none

/-- #22: 5GMM handling in single-registration mode. -/
@[req "REQ-24301-5.5.3.3.5-104"]
def crC22FiveGs (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 22 then CombinedReject.mk' { fiveGHandled := c.singleReg } else {}

/-- #25 from a CSG cell, integrity protected: EU3, counter reset, EMM-REGISTERED.LIMITED-SERVICE. -/
@[req "REQ-24301-5.5.3.3.5-105" "REQ-24301-5.5.3.3.5-106"]
def crC25State (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 25 && c.csgCell && !c.notProtected then CombinedReject.mk' (cause25State cause c)
  else {}

/-- #25: the CSG leaves the Allowed CSG list. -/
@[req "REQ-24301-5.5.3.3.5-107"]
def crC25Csg (cause : Nat) (c : RejCtx) (allowed : List (Nat × Nat)) (csgId plmn : Nat) :
    List (Nat × Nat) :=
  if cause == 25 then cause25Csg cause c allowed csgId plmn else allowed

/-- #25: a suitable cell is searched and the next procedure indicates "combined TA/LA updating with
IMSI attach"; legacy handling. -/
@[req "REQ-24301-5.5.3.3.5-109" "REQ-24301-5.5.3.3.5-110" "REQ-24301-5.5.3.3.5-111"]
def crC25Next (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 25 && c.csgCell && !c.notProtected then
    CombinedReject.mk' (cause25Delegated cause c) { indicateImsiAttach := true }
  else {}

/-- #31 in a UE that indicated CIoT optimizations and N1 mode: legacy and 5GMM states, EU3, counter
reset, EMM-REGISTERED.LIMITED-SERVICE. -/
@[req "REQ-24301-5.5.3.3.5-113" "REQ-24301-5.5.3.3.5-114"]
def crC31State (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 31 && c.ciotAndN1Indicated then
    CombinedReject.mk' (RejectEffect.merge (cause31State cause c) (delegated c))
  else {}

/-- #31: N1 mode is enabled and E-UTRA is disabled; 5GMM handling. -/
@[req "REQ-24301-5.5.3.3.5-115" "REQ-24301-5.5.3.3.5-116"]
def crC31Modes (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 31 && c.ciotAndN1Indicated then
    CombinedReject.mk' { enablesN1 := true, disableEutra := true, fiveGHandled := c.singleReg }
      { disableEutra := true }
  else {}

/-- #36: EU3, identities deleted, counter reset, equivalent PLMNs deleted,
EMM-DEREGISTERED.PLMN-SEARCH. -/
@[req "REQ-24301-5.5.3.3.5-117" "REQ-24301-5.5.3.3.5-118"]
def crC36State (cause : Nat) : CombinedReject :=
  if cause == 36 then CombinedReject.mk' (cause36State cause) else {}

/-- #36: forbidden PLMN list with T3245, PLMN counter maximum, PLMN selection, 5GMM handling. -/
@[req "REQ-24301-5.5.3.3.5-119" "REQ-24301-5.5.3.3.5-120" "REQ-24301-5.5.3.3.5-121" "REQ-24301-5.5.3.3.5-122"]
def crC36Lists (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 36 then CombinedReject.mk' (cause36Lists cause c) else {}

/-- #40: all EPS bearer contexts are deactivated locally, EMM-DEREGISTERED.NORMAL-SERVICE. -/
@[req "REQ-24301-5.5.3.3.5-123"]
def crC40Bearers (cause : Nat) : CombinedReject :=
  if cause == 40 then CombinedReject.mk' { deactivatesBearers := true, state := .deregNormal }
  else {}

/-- #40: pending CS fallback call, emergency call or paging selects GERAN or UTRAN, then MM and CC,
else the EMM procedure is aborted at MM. -/
@[req "REQ-24301-5.5.3.3.5-124" "REQ-24301-5.5.3.3.5-125"]
def crC40Csfb (cause : Nat) (f : FallbackCtx) : CombinedReject :=
  if cause == 40 then CombinedReject.mk' {} (csfbExtra f) else {}

/-- #40: a pending 1xCS fallback selects cdma2000 1x; a dual Rx/Tx UE supporting enhanced 1xCS
fallback performs a new attach. -/
@[req "REQ-24301-5.5.3.3.5-126" "REQ-24301-5.5.3.3.5-127"]
def crC40Onex (cause : Nat) (f : FallbackCtx) : CombinedReject :=
  if cause == 40 then CombinedReject.mk' {} (onexExtra f) else {}

/-- #40: with nothing pending and no emergency PDN connection request the UE performs a new
attach. -/
@[req "REQ-24301-5.5.3.3.5-128"]
def crC40Attach (cause : Nat) (f : FallbackCtx) : CombinedReject :=
  if cause == 40 then
    CombinedReject.mk' { startsAttach := nothingPending f } { newAttach := nothingPending f }
  else {}

/-- #40: legacy GMM state, U2 for a CS/PS mode UE, 5GMM deregistered. -/
@[req "REQ-24301-5.5.3.3.5-129" "REQ-24301-5.5.3.3.5-130" "REQ-24301-5.5.3.3.5-131"]
def crC40Rest (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 40 then
    CombinedReject.mk'
      { legacyHandled := c.supportsAgbIu, fiveGHandled := c.singleReg,
        fiveGDeregistered := c.singleReg }
      { mmUpdate := if c.csPsMode then some 2 else none }
  else {}

/-- #42: EU2, identities and equivalent PLMNs deleted, counter set to 5, E-UTRA disabled,
PLMN-SEARCH and PLMN selection. -/
@[req "REQ-24301-5.5.3.3.5-132" "REQ-24301-5.5.3.3.5-134"]
def crC42State (cause : Nat) : CombinedReject :=
  if cause == 42 then CombinedReject.mk' (cause42State cause) else {}

/-- #42: legacy states GMM-DEREGISTERED with GU2 and U2 and identities deleted; 5GMM deregistered
with 5U2. -/
def crC42Rest (cause : Nat) (c : RejCtx) : CombinedReject :=
  if cause == 42 then CombinedReject.mk' (cause42Delegated cause c) { mmUpdate := some 2 } else {}

/-- The combined reject effect of a cause, composed from the pieces above. -/
def combinedRejectEffect (cause : Nat) (c : RejCtx) (f : FallbackCtx) : CombinedReject :=
  let parts : List CombinedReject :=
    match cause with
    | 3 | 6 | 8 => [crC368Eps cause c, crC368Counters cause c, crC368FiveGs cause c]
    | 7 => [crC7State cause c, crC7Fallback cause c, crC7Delegated cause c]
    | 9 => [crC9State cause c, crC9Csfb cause f, crC9Onex cause f, crC9Attach cause f,
        crC9Rest cause c]
    | 10 => [crC10State cause, crC10Csfb cause f, crC10Onex cause f, crC10Attach cause f,
        crC10Rest cause c]
    | 11 | 35 => [crC1135State cause c, crC1135Select cause c, crC1135FiveGs cause c]
    | 12 => [crC12State cause c, crC12Delegated cause c]
    | 13 => [crC13State cause c, crC13Select cause, crC13Delegated cause c]
    | 14 => [crC14State cause, crC14Lists cause c, crC14Fallback cause c false false,
        crC14Select cause c]
    | 15 => [crC15State cause c, crC15Search cause c, crC15Next cause c]
    | 22 => [(crC22State cause c).getD {}, crC22FiveGs cause c]
    | 25 => [crC25State cause c, crC25Next cause c]
    | 31 => [crC31State cause c, crC31Modes cause c]
    | 36 => [crC36State cause, crC36Lists cause c]
    | 40 => [crC40Bearers cause, crC40Csfb cause f, crC40Onex cause f, crC40Attach cause f,
        crC40Rest cause c]
    | 42 => [crC42State cause, crC42Rest cause c]
    | _ => []
  parts.foldl CombinedReject.merge {}

end FiveGLean.TS24301.Tau
