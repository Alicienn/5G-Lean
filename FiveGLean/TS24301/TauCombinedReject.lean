/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.TauCombined

/-!
# TS 24.301 clause 5.5.3.3.5: combined tracking area updating not accepted by the network

Computable model of the combined TRACKING AREA UPDATE REJECT: the network side (which cause the
MME uses) and the UE side per EMM cause. The EPS part of each cause reuses the effect of the normal
procedure (`TauReject`); the combined procedure adds the MM update status, CS fallback and 1xCS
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

/-- Select cdma2000 1x for a pending 1xCS fallback, with a new attach for enhanced 1xCS fallback. -/
def onexExtra (f : FallbackCtx) : CombinedExtra :=
  { selectCdma := f.onex, newAttachEnhanced1x := f.onex && f.enhanced1x }

/-- Nothing pending and no emergency PDN connection request. -/
def nothingPending (f : FallbackCtx) : Bool := !f.csfb && !f.onex && !f.emergencyPdn

/-- Network side: the MME rejects with cause #10 after locally deactivating all the bearers. -/
@[req "REQ-24301-5.5.3.3.5-001" "REQ-24301-5.5.3.3.5-002"]
def mmeCombinedRejectCause10 (rejectRequested noBearersRemain : Bool) : Option Nat :=
  if rejectRequested && noBearersRemain then some 10 else none

/-- Network side: cause #22 with T3346 for congestion control or the service gap timer, cause
#9 for N1 to S1 change without N26, cause #31 for CIoT redirection. -/
@[req "REQ-24301-5.5.3.3.5-003" "REQ-24301-5.5.3.3.5-004" "REQ-24301-5.5.3.3.5-008" "REQ-24301-5.5.3.3.5-009"]
def mmeCombinedRejectCause (congestion n1ToS1NoN26 serviceGap redirection : Bool) : Option Nat :=
  if n1ToS1NoN26 then some 9
  else if congestion || serviceGap then some 22
  else if redirection then some 31 else none

/-- The MME with a retrievable EPS security context proceeds as in the normal procedure; without
one it may initiate the identification procedure for the IMSI, or reject with #9. -/
@[req "REQ-24301-5.5.3.3.5-005" "REQ-24301-5.5.3.3.5-006" "REQ-24301-5.5.3.3.5-007"]
def mmeCombinedContextAction (retrievable : Bool) : Bool × Bool × Bool :=
  (retrievable, !retrievable, !retrievable)

/-- On receipt the UE stops T3430, stops user data and enters MM idle when the message is
integrity protected or the cause is not #25; an unprotected #25 or #78 is discarded. -/
@[req "REQ-24301-5.5.3.3.5-010" "REQ-24301-5.5.3.3.5-011" "REQ-24301-5.5.3.3.5-012"]
def ueCombinedOnRejectReceived (integrityProtected : Bool) (cause : Nat) : Bool × Bool :=
  ueOnRejectReceived integrityProtected cause

/-- #3, #6, #8: EU3, identities deleted, USIM invalid for EPS and non-EPS services, equivalent PLMNs deleted, EMM-DEREGISTERED.NO-IMSI. -/
@[req "REQ-24301-5.5.3.3.5-013" "REQ-24301-5.5.3.3.5-014" "REQ-24301-5.5.3.3.5-015"]
def crC368Eps (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (cause368State c) { usimInvalidNonEps := true, deletesEplmn := true }

/-- #3, #6, #8: counters set to their maximum after an integrity check; legacy handling of the MM and GMM parameters. -/
@[req "REQ-24301-5.5.3.3.5-016" "REQ-24301-5.5.3.3.5-017" "REQ-24301-5.5.3.3.5-018"]
def crC368Counters (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (cause368Delegated c)

/-- #3, #6 and #8 in single registration mode: 5GMM parameters handled; #8 deregisters 5GMM with 5U3. -/
@[req "REQ-24301-5.5.3.3.5-019" "REQ-24301-5.5.3.3.5-020"]
def crC368FiveGs (cause : Nat) (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (if cause == 8 then cause8FiveGs c else { fiveGHandled := c.singleReg && cause == 3 || c.singleReg && cause == 6 })

/-- #7: EU3, identities deleted, USIM invalid for EPS, EMM-DEREGISTERED, counter maximum. -/
@[req "REQ-24301-5.5.3.3.5-021" "REQ-24301-5.5.3.3.5-022" "REQ-24301-5.5.3.3.5-023" "REQ-24301-5.5.3.3.5-024"]
def crC7State (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (cause7State c)

/-- #7: a CS/PS UE sets U2 and selects GERAN or UTRAN; E-UTRAN is not reselected until switch off. -/
@[req "REQ-24301-5.5.3.3.5-025" "REQ-24301-5.5.3.3.5-026"]
def crC7Fallback (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' { neverReselectEutra := true, selectGeranUtran := c.csPsMode }
    { mmUpdate := if c.csPsMode then some 2 else none }

/-- #7: legacy and 5GMM parameters handled. -/
@[req "REQ-24301-5.5.3.3.5-027" "REQ-24301-5.5.3.3.5-028"]
def crC7Delegated (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (delegated c)

/-- #9: EU2, identities deleted, EMM-DEREGISTERED.NORMAL-SERVICE. -/
@[req "REQ-24301-5.5.3.3.5-029" "REQ-24301-5.5.3.3.5-030"]
def crC9State (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (cause9State c)

/-- #9: pending CS fallback call, emergency call or paging selects GERAN or UTRAN, then MM and CC, else the EMM procedure is aborted at MM. -/
@[req "REQ-24301-5.5.3.3.5-031" "REQ-24301-5.5.3.3.5-032"]
def crC9Csfb (f : FallbackCtx) : CombinedReject :=
  CombinedReject.mk' {} (csfbExtra f)

/-- #9: a pending 1xCS fallback selects cdma2000 1x; with enhanced 1xCS fallback and dual Rx/Tx a new attach is performed. -/
@[req "REQ-24301-5.5.3.3.5-033" "REQ-24301-5.5.3.3.5-034"]
def crC9Onex (f : FallbackCtx) : CombinedReject :=
  CombinedReject.mk' {} (onexExtra f)

/-- #9: with nothing pending and no emergency PDN connection request the UE automatically attaches. -/
@[req "REQ-24301-5.5.3.3.5-035"]
def crC9Attach (f : FallbackCtx) : CombinedReject :=
  CombinedReject.mk' { startsAttach := nothingPending f } { autoAttach := nothingPending f }

/-- #9: legacy handling, U2 for a CS/PS mode UE, 5GMM handling. -/
@[req "REQ-24301-5.5.3.3.5-036" "REQ-24301-5.5.3.3.5-037" "REQ-24301-5.5.3.3.5-038"]
def crC9Rest (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (cause9Delegated c) { mmUpdate := if c.csPsMode then some 2 else none }

/-- #10: EMM-DEREGISTERED.NORMAL-SERVICE and the mapped or partial native EPS security context is deleted. -/
@[req "REQ-24301-5.5.3.3.5-039" "REQ-24301-5.5.3.3.5-040"]
def crC10State (_c : RejCtx) : CombinedReject :=
  CombinedReject.mk' { state := .deregNormal, deletesMappedContext := true }

/-- #10: pending CS fallback call, emergency call or paging selects GERAN or UTRAN, then MM and CC, else the EMM procedure is aborted at MM. -/
@[req "REQ-24301-5.5.3.3.5-041" "REQ-24301-5.5.3.3.5-042"]
def crC10Csfb (f : FallbackCtx) : CombinedReject :=
  CombinedReject.mk' {} (csfbExtra f)

/-- #10: a pending 1xCS fallback selects cdma2000 1x; with enhanced 1xCS fallback and dual Rx/Tx a new attach is performed. -/
@[req "REQ-24301-5.5.3.3.5-043" "REQ-24301-5.5.3.3.5-044"]
def crC10Onex (f : FallbackCtx) : CombinedReject :=
  CombinedReject.mk' {} (onexExtra f)

/-- #10: with nothing pending and no emergency PDN connection request the UE performs a new attach. -/
@[req "REQ-24301-5.5.3.3.5-045"]
def crC10Attach (f : FallbackCtx) : CombinedReject :=
  CombinedReject.mk' { startsAttach := nothingPending f } { newAttach := nothingPending f }

/-- #10: legacy GMM state, U2 for a CS/PS mode UE, 5GMM state. -/
@[req "REQ-24301-5.5.3.3.5-046" "REQ-24301-5.5.3.3.5-047" "REQ-24301-5.5.3.3.5-048"]
def crC10Rest (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (cause10Delegated c) { mmUpdate := if c.csPsMode then some 2 else none }

/-- #11 and #35: EU3, identities deleted, counter reset, equivalent PLMNs deleted, EMM-DEREGISTERED.PLMN-SEARCH, forbidden PLMN list with T3245 and the PLMN counter. -/
@[req "REQ-24301-5.5.3.3.5-049" "REQ-24301-5.5.3.3.5-050" "REQ-24301-5.5.3.3.5-051" "REQ-24301-5.5.3.3.5-052"]
def crC1135State (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (RejectEffect.merge (cause11_35State c) (cause11_35Lists c))

/-- #11 and #35: PLMN selection and the legacy handling of the MM and GMM parameters. -/
@[req "REQ-24301-5.5.3.3.5-053" "REQ-24301-5.5.3.3.5-054" "REQ-24301-5.5.3.3.5-055"]
def crC1135Select (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (cause11_35Delegated c) { plmnSelection := true }

/-- #35 in single registration mode deregisters 5GMM with 5U3; the registration attempt counter is reset. -/
@[req "REQ-24301-5.5.3.3.5-056" "REQ-24301-5.5.3.3.5-057"]
def crC1135FiveGs (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' { fiveGHandled := c.singleReg, resetsTauCounter := true }

/-- #12: EU3, identities deleted, counter reset, EMM-DEREGISTERED.LIMITED-SERVICE, the TAI is stored as forbidden for regional provision, and remembered when unprotected. -/
@[req "REQ-24301-5.5.3.3.5-058" "REQ-24301-5.5.3.3.5-059" "REQ-24301-5.5.3.3.5-060" "REQ-24301-5.5.3.3.5-061"]
def crC12State (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (RejectEffect.merge (cause12State c) (cause12Lists c))

/-- #12: legacy and 5GMM handling. -/
@[req "REQ-24301-5.5.3.3.5-062" "REQ-24301-5.5.3.3.5-063"]
def crC12Delegated (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (delegated c)

/-- #13: EU3, equivalent PLMNs deleted, counter reset, EMM-REGISTERED.PLMN-SEARCH, the TAI is stored as forbidden for roaming and removed from the TAI list. -/
@[req "REQ-24301-5.5.3.3.5-064" "REQ-24301-5.5.3.3.5-065" "REQ-24301-5.5.3.3.5-066" "REQ-24301-5.5.3.3.5-067"]
def crC13State (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (RejectEffect.merge (cause13State c) (cause13Lists c))

/-- #13: PLMN selection, then the next procedure indicates "combined TA/LA updating with IMSI attach". -/
@[req "REQ-24301-5.5.3.3.5-068" "REQ-24301-5.5.3.3.5-069"]
def crC13Select (_c : RejCtx) : CombinedReject :=
  CombinedReject.mk' { plmnSelection := true } { indicateImsiAttach := true, plmnSelection := true }

/-- #13: legacy and 5GMM handling. -/
@[req "REQ-24301-5.5.3.3.5-070" "REQ-24301-5.5.3.3.5-071"]
def crC13Delegated (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (cause13Delegated c)

/-- #14: EU3, identities deleted, counter reset, EMM-DEREGISTERED.PLMN-SEARCH. -/
@[req "REQ-24301-5.5.3.3.5-072" "REQ-24301-5.5.3.3.5-073" "REQ-24301-5.5.3.3.5-074"]
def crC14State (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (cause14State c)

/-- #14: the PLMN is stored in the forbidden PLMNs for GPRS service (T3245) and the PS attempt counter is set to its maximum. -/
@[req "REQ-24301-5.5.3.3.5-075" "REQ-24301-5.5.3.3.5-076"]
def crC14Lists (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (cause14Lists c)

/-- #14: a CS/PS mode UE sets U2; a mode 1 UE supporting A/Gb or Iu may select GERAN or UTRAN and must then disable E-UTRA, or may select a PLMN. -/
@[req "REQ-24301-5.5.3.3.5-077" "REQ-24301-5.5.3.3.5-078" "REQ-24301-5.5.3.3.5-079" "REQ-24301-5.5.3.3.5-080"]
def crC14Fallback (c : RejCtx) (mode1 supportsAgbIu : Bool) : CombinedReject :=
  CombinedReject.mk' {}
    { mmUpdate := if c.csPsMode then some 2 else none
      selectGeranUtran := mode1 && supportsAgbIu
      disableEutra := mode1 && supportsAgbIu
      mayPlmnSelectionNonEps := mode1 && supportsAgbIu }

/-- #14: a UE in mode 1 with S1 mode only, or in mode 2, deletes the equivalent PLMN list and selects a PLMN; legacy and 5GMM handling. -/
@[req "REQ-24301-5.5.3.3.5-081" "REQ-24301-5.5.3.3.5-082" "REQ-24301-5.5.3.3.5-083" "REQ-24301-5.5.3.3.5-084"]
def crC14Select (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (cause14Delegated c) { deletesEplmn := c.csPsMode && c.s1Only, plmnSelection := c.s1Only }

/-- #15: EU3, counter reset, EMM-REGISTERED.LIMITED-SERVICE, the TAI is stored as forbidden for roaming and remembered when unprotected. -/
@[req "REQ-24301-5.5.3.3.5-085" "REQ-24301-5.5.3.3.5-086" "REQ-24301-5.5.3.3.5-087" "REQ-24301-5.5.3.3.5-088"]
def crC15State (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (RejectEffect.merge (cause15State c) (cause15Lists c))

/-- #15: the TAI is removed from the TAI list, then E-UTRA is disabled, NB-IoT is disabled or a suitable cell is searched. -/
@[req "REQ-24301-5.5.3.3.5-089" "REQ-24301-5.5.3.3.5-090" "REQ-24301-5.5.3.3.5-091" "REQ-24301-5.5.3.3.5-092"]
def crC15Search (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (cause15Search c)

/-- #15: the next procedure indicates "combined TA/LA updating with IMSI attach"; legacy and 5GMM handling. -/
@[req "REQ-24301-5.5.3.3.5-093" "REQ-24301-5.5.3.3.5-094" "REQ-24301-5.5.3.3.5-095"]
def crC15Next (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (delegated c) { indicateImsiAttach := true }

/-- #22: a usable T3346 value is required, else the case is abnormal; the procedure is aborted, the counter reset, EU2, ATTEMPTING-TO-UPDATE, T3346 stopped. -/
@[req "REQ-24301-5.5.3.3.5-096" "REQ-24301-5.5.3.3.5-097" "REQ-24301-5.5.3.3.5-098" "REQ-24301-5.5.3.3.5-099"]
def crC22State (c : RejCtx) (present : Bool) (value : Nat) (deactivated : Bool) : Option CombinedReject :=
  if t3346Usable present value deactivated then some (CombinedReject.mk' (cause22State c)) else none

/-- #22: T3346 started with the received value when integrity protected, else a random default value; legacy handling; MO MMTEL notification. -/
@[req "REQ-24301-5.5.3.3.5-100" "REQ-24301-5.5.3.3.5-101" "REQ-24301-5.5.3.3.5-102" "REQ-24301-5.5.3.3.5-103"]
def crC22Timer (c : RejCtx) (integrityProtected : Bool) (received random : Nat) (moMmtel : Bool) :
    Nat × CombinedReject :=
  (t3346Start integrityProtected received random,
    CombinedReject.mk' (delegated c) { notifyCongestion := moMmtel })

/-- #22: 5GMM handling in single registration mode. -/
@[req "REQ-24301-5.5.3.3.5-104"]
def crC22FiveGs (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' { fiveGHandled := c.singleReg }

/-- #25: EU3, counter reset, EMM-REGISTERED.LIMITED-SERVICE. -/
@[req "REQ-24301-5.5.3.3.5-105" "REQ-24301-5.5.3.3.5-106"]
def crC25State (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (cause25State c)

/-- #25: the CSG leaves the Allowed CSG list and a suitable cell is searched. -/
@[req "REQ-24301-5.5.3.3.5-107" "REQ-24301-5.5.3.3.5-108" "REQ-24301-5.5.3.3.5-109"]
def crC25Csg (allowed : List (Nat × Nat)) (csgId plmn : Nat) : List (Nat × Nat) :=
  cause25Csg allowed csgId plmn

/-- #25: the next procedure indicates "combined TA/LA updating with IMSI attach"; legacy and 5GMM handling. -/
@[req "REQ-24301-5.5.3.3.5-110" "REQ-24301-5.5.3.3.5-111"]
def crC25Next (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (cause25Delegated c) { indicateImsiAttach := true }

/-- #31: legacy and 5GMM states, EU3, counter reset, EMM-REGISTERED.LIMITED-SERVICE. -/
@[req "REQ-24301-5.5.3.3.5-112" "REQ-24301-5.5.3.3.5-113" "REQ-24301-5.5.3.3.5-114"]
def crC31State (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (RejectEffect.merge (cause31State c) (delegated c))

/-- #31: N1 mode is enabled and E-UTRA is disabled; 5GMM handling. -/
@[req "REQ-24301-5.5.3.3.5-115" "REQ-24301-5.5.3.3.5-116"]
def crC31Modes (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' { disableEutra := true, fiveGHandled := c.singleReg } { disableEutra := true }

/-- #36: EU3, identities deleted, counter reset, equivalent PLMNs deleted, EMM-DEREGISTERED.PLMN-SEARCH. -/
@[req "REQ-24301-5.5.3.3.5-117" "REQ-24301-5.5.3.3.5-118"]
def crC36State (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (cause36State c)

/-- #36: forbidden PLMN list with T3245, PLMN counter maximum, PLMN selection, 5GMM handling. -/
@[req "REQ-24301-5.5.3.3.5-119" "REQ-24301-5.5.3.3.5-120" "REQ-24301-5.5.3.3.5-121" "REQ-24301-5.5.3.3.5-122"]
def crC36Lists (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (cause36Lists c)

/-- #40: all EPS bearer contexts are deactivated locally. -/
@[req "REQ-24301-5.5.3.3.5-123"]
def crC40Bearers : CombinedReject :=
  CombinedReject.mk' { deactivatesBearers := true }

/-- #40: pending CS fallback call, emergency call or paging selects GERAN or UTRAN, then MM and CC, else the EMM procedure is aborted at MM. -/
@[req "REQ-24301-5.5.3.3.5-124" "REQ-24301-5.5.3.3.5-125"]
def crC40Csfb (f : FallbackCtx) : CombinedReject :=
  CombinedReject.mk' {} (csfbExtra f)

/-- #40: a pending 1xCS fallback selects cdma2000 1x; with enhanced 1xCS fallback and dual Rx/Tx a new attach is performed. -/
@[req "REQ-24301-5.5.3.3.5-126" "REQ-24301-5.5.3.3.5-127"]
def crC40Onex (f : FallbackCtx) : CombinedReject :=
  CombinedReject.mk' {} (onexExtra f)

/-- #40: with nothing pending and no emergency PDN connection request the UE performs a new attach. -/
@[req "REQ-24301-5.5.3.3.5-128"]
def crC40Attach (f : FallbackCtx) : CombinedReject :=
  CombinedReject.mk' { startsAttach := nothingPending f } { newAttach := nothingPending f }

/-- #40: legacy GMM state, U2 for a CS/PS mode UE, 5GMM deregistered. -/
@[req "REQ-24301-5.5.3.3.5-129" "REQ-24301-5.5.3.3.5-130" "REQ-24301-5.5.3.3.5-131"]
def crC40Rest (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' { state := .deregNormal, legacyHandled := c.supportsAgbIu, fiveGHandled := c.singleReg }
    { mmUpdate := if c.csPsMode then some 2 else none }

/-- #42: EU2, identities and equivalent PLMNs deleted, counter set to 5, E-UTRA disabled for twice T, PLMN-SEARCH. -/
@[req "REQ-24301-5.5.3.3.5-132" "REQ-24301-5.5.3.3.5-133" "REQ-24301-5.5.3.3.5-134"]
def crC42State (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (cause42State c)

/-- #42: legacy states GMM-DEREGISTERED with GU2 and U2 and identities deleted; 5GMM deregistered with 5U2. -/
@[req "REQ-24301-5.5.3.3.5-135" "REQ-24301-5.5.3.3.5-136"]
def crC42Rest (c : RejCtx) : CombinedReject :=
  CombinedReject.mk' (cause42Delegated c) { mmUpdate := some 2 }

/-- The combined reject effect of a cause, composed from the pieces above. -/
def combinedRejectEffect (cause : Nat) (c : RejCtx) (f : FallbackCtx) : CombinedReject :=
  let parts : List CombinedReject :=
    match cause with
    | 3 | 6 | 8 => [crC368Eps c, crC368Counters c, crC368FiveGs cause c]
    | 7 => [crC7State c, crC7Fallback c, crC7Delegated c]
    | 9 => [crC9State c, crC9Csfb f, crC9Onex f, crC9Attach f, crC9Rest c]
    | 10 => [crC10State c, crC10Csfb f, crC10Onex f, crC10Attach f, crC10Rest c]
    | 11 | 35 => [crC1135State c, crC1135Select c, crC1135FiveGs c]
    | 12 => [crC12State c, crC12Delegated c]
    | 13 => [crC13State c, crC13Select c, crC13Delegated c]
    | 14 => [crC14State c, crC14Lists c, crC14Select c]
    | 15 => [crC15State c, crC15Search c, crC15Next c]
    | 22 => [{ base := cause22State c }, crC22FiveGs c]
    | 25 => [crC25State c, crC25Next c]
    | 31 => [crC31State c, crC31Modes c]
    | 36 => [crC36State c, crC36Lists c]
    | 40 => [crC40Bearers, crC40Csfb f, crC40Onex f, crC40Attach f, crC40Rest c]
    | 42 => [crC42State c, crC42Rest c]
    | _ => []
  parts.foldl CombinedReject.merge {}

end FiveGLean.TS24301.Tau
