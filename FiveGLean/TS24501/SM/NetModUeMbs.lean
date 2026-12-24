/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetModUeRecv

/-!
# TS 24.501 clause 6.3.2.3: the UE handles the Received MBS container

For each Received MBS information the UE updates what it knows of the multicast MBS sessions
(`MbsSt`) and tells the lower layers and the upper layers (`MbsOut`). The back-off timer T3587 is
kept per TMGI.
-/

namespace FiveGLean.TS24501.SM.NetMod

open FiveGLean.Core FiveGLean.TS24501.SM.ModRel FiveGLean.Spec

/-- The state of the T3587 back-off of one TMGI: running with the remaining seconds, or
deactivated (until switch off, USIM removal or update of the SNPN entry). -/
inductive T3587 where
  | running (secs : Nat)
  | deactivated
  deriving DecidableEq, Repr

/-- What the UE knows about the multicast MBS sessions. -/
structure MbsSt where
  joined : List Nat := []
  released : List Nat := []
  /-- TMGIs given to the lower layers. -/
  lower : List Nat := []
  /-- TMGIs with a stored MBS service area / MBS security information. -/
  areas : List Nat := []
  security : List Nat := []
  /-- The UE shall not request to join again (outside the local MBS service area). -/
  noRejoinOutside : List Nat := []
  backoffs : List (Nat × T3587) := []
  deriving DecidableEq, Repr

inductive MbsOut where
  | tmgiToLower (tmgi : Nat)
  | deleteTmgiInLower (tmgi : Nat)
  | startTimeToUpper (tmgi : Nat)
  | startT3587 (tmgi secs : Nat)
  | stopT3587 (tmgi : Nat)
  deriving DecidableEq, Repr

/-- Where the UE is relative to the received MBS service area (the current TAI or the CGI of the
current cell is part of it). -/
abbrev InArea := Bool

/-- The rejection "multicast MBS session has not started or will not start soon" with the MBS
back-off timer value: a value that is neither zero nor deactivated starts T3587 for the TMGI,
"deactivated" bars the TMGI without a timer, and zero lets the UE try again (a T3587 running for
the TMGI is stopped in the last two cases). -/
def mbsBackoff (s : MbsSt) (t : Nat) : Option BoVal → MbsSt × List MbsOut :=
  let others := s.backoffs.filter (·.1 != t)
  let stop : List MbsOut :=
    if s.backoffs.any fun b => b.1 == t && b.2 != .deactivated then [.stopT3587 t] else []
  fun
  | some (.secs n) => ({ s with backoffs := (t, .running n) :: others }, [.startT3587 t n])
  | some .deactivated => ({ s with backoffs := (t, .deactivated) :: others }, stop)
  | some .zero => ({ s with backoffs := others }, stop)
  | none => (s, [])

/-- Handling of one Received MBS information. `provideStartTime` is the UE's choice to hand the
MBS start time to the upper layers. -/
@[req "REQ-24501-6.3.2.3-079" "REQ-24501-6.3.2.3-080" "REQ-24501-6.3.2.3-082"
  "REQ-24501-6.3.2.3-089" "REQ-24501-6.3.2.3-090"]
def applyMbs (s : MbsSt) (i : MbsInfo) (provideStartTime : Bool := true) :
    MbsSt × List MbsOut :=
  let t := i.tmgi
  let area := if i.serviceArea && !s.areas.contains t then t :: s.areas else s.areas
  match i.decision with
  | .joinAccepted =>
    ({ s with joined := if s.joined.contains t then s.joined else t :: s.joined,
              lower := if s.lower.contains t then s.lower else t :: s.lower, areas := area },
     [.tmgiToLower t] ++ (if provideStartTime && i.startTime then [.startTimeToUpper t] else []))
  | .joinRejected =>
    let s1 := { s with areas := area }
    match i.rejection with
    | some .outsideLocalArea =>
      ({ s1 with noRejoinOutside := if s1.noRejoinOutside.contains t then s1.noRejoinOutside
                                    else t :: s1.noRejoinOutside }, [])
    | some .notStarted => mbsBackoff s1 t i.backoff
    | _ => (s1, [])
  | .removed =>
    ({ s with joined := s.joined.erase t, lower := s.lower.erase t,
              released := if i.rejection == some .released && !s.released.contains t
                          then t :: s.released else s.released },
     [.deleteTmgiInLower t])
  | .serviceAreaUpdate =>
    ({ s with areas := if s.areas.contains t then s.areas else t :: s.areas }, [])
  | .securityUpdate =>
    ({ s with security := if s.security.contains t then s.security else t :: s.security }, [])

/-- Handling of the whole container, in order. -/
def applyMbsAll (s : MbsSt) (is : List MbsInfo) : MbsSt × List MbsOut :=
  is.foldl (fun (acc : MbsSt × List MbsOut) i =>
    let r := applyMbs acc.1 i
    (r.1, acc.2 ++ r.2)) (s, [])

/-- May the UE attempt to join the multicast MBS session `tmgi` (also identified by the source or
destination IP address information of the TMGI)? Not while T3587 runs or is deactivated for the
TMGI, and not after the rejection "outside of local MBS service area" unless the current TAI or
cell is now part of the service area. A back-off value of zero leaves the UE free to try. -/
@[req "REQ-24501-6.3.2.3-085"]
def mayJoin (s : MbsSt) (tmgi : Nat) (inAreaNow : InArea) : Bool :=
  !(s.backoffs.any fun b => b.1 == tmgi) &&
  (!s.noRejoinOutside.contains tmgi || inAreaNow)

/-- Expiry of T3587 for the TMGI. A "deactivated" mark is not a timer and stays. -/
def t3587Expiry (s : MbsSt) (tmgi : Nat) : MbsSt :=
  { s with backoffs := s.backoffs.filter fun b => !(b.1 == tmgi && b.2 != .deactivated) }

/-- The UE is switched off, the USIM is removed, or the entry in the "list of subscriber data" for
the current SNPN is updated: the "deactivated" marks are lifted. -/
def liftDeactivatedT3587 (s : MbsSt) : MbsSt :=
  { s with backoffs := s.backoffs.filter fun b => b.2 != .deactivated }

/-- Rejection "not started or will not start soon" with a back-off value that is neither zero nor
deactivated: T3587 starts with that value and the UE does not attempt to join again until it
expires. -/
@[req "REQ-24501-6.3.2.3-086"]
theorem mbs_backoff_running (s : MbsSt) (i : MbsInfo) (n : Nat) (area : InArea)
    (h : i.decision = .joinRejected) (hr : i.rejection = some .notStarted)
    (hb : i.backoff = some (.secs n)) (ho : s.noRejoinOutside.contains i.tmgi = false) :
    (applyMbs s i).2 = [.startT3587 i.tmgi n] ∧
    mayJoin (applyMbs s i).1 i.tmgi area = false ∧
    mayJoin (t3587Expiry (applyMbs s i).1 i.tmgi) i.tmgi area = true := by
  have ho' : i.tmgi ∉ s.noRejoinOutside := by simpa using ho
  refine ⟨?_, ?_, ?_⟩
  · simp [applyMbs, mbsBackoff, h, hr, hb]
  · simp [applyMbs, mbsBackoff, mayJoin, h, hr, hb]
  · simp [applyMbs, mbsBackoff, mayJoin, t3587Expiry, h, hr, hb, ho']

/-- A "deactivated" back-off value bars the TMGI, beyond any timer expiry, until the UE is switched
off, the USIM is removed or the SNPN entry is updated. -/
@[req "REQ-24501-6.3.2.3-087"]
theorem mbs_backoff_deactivated (s : MbsSt) (i : MbsInfo) (area : InArea)
    (h : i.decision = .joinRejected) (hr : i.rejection = some .notStarted)
    (hb : i.backoff = some .deactivated) (ho : s.noRejoinOutside.contains i.tmgi = false) :
    mayJoin (applyMbs s i).1 i.tmgi area = false ∧
    mayJoin (t3587Expiry (applyMbs s i).1 i.tmgi) i.tmgi area = false ∧
    mayJoin (liftDeactivatedT3587 (applyMbs s i).1) i.tmgi area = true := by
  have ho' : i.tmgi ∉ s.noRejoinOutside := by simpa using ho
  refine ⟨?_, ?_, ?_⟩
  · simp [applyMbs, mbsBackoff, mayJoin, h, hr, hb]
  · simp [applyMbs, mbsBackoff, mayJoin, t3587Expiry, h, hr, hb]
  · simp [applyMbs, mbsBackoff, mayJoin, liftDeactivatedT3587, h, hr, hb, ho']

/-- A back-off value of zero: the UE may attempt to join again with the same TMGI. -/
@[req "REQ-24501-6.3.2.3-088"]
theorem mbs_backoff_zero (s : MbsSt) (i : MbsInfo) (area : InArea)
    (h : i.decision = .joinRejected) (hr : i.rejection = some .notStarted)
    (hb : i.backoff = some .zero) (ho : s.noRejoinOutside.contains i.tmgi = false) :
    mayJoin (applyMbs s i).1 i.tmgi area = true := by
  have ho' : i.tmgi ∉ s.noRejoinOutside := by simpa using ho
  simp [applyMbs, mbsBackoff, mayJoin, h, hr, hb, ho']

/-- Restart of T3587 after switch off and on with the same USIM: with `t1` the remaining time at
switch off and `t` the elapsed time, the timer is restarted with `t1 - t` if `t1 > t`, and need
not be restarted otherwise (the existing rule for the other back-off timers). -/
def t3587AfterPowerOff (t1 t : Nat) : Option Nat := restoreAfterPowerOff t1 (some t)

end FiveGLean.TS24501.SM.NetMod
