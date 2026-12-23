/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.3.4: on RRCConnectionSetup and RRCConnectionResume

The timers that are stopped, the availability indications of the setup complete
message and the header compression context on resume.

Not modelled: the security context, the radio configuration (see `UE.lean` and
`Bearers.lean`) and the identities included in the message.
-/

namespace FiveGLean.TS36331.ConnectionSetup

/-- Barring timers of the access classes. -/
def barringTimers : List Nat := [303, 305, 306, 308]

/-- Reselection priority, offloading, GNSS and redirection timers. -/
def idleTimers : List Nat := [320, 350, 360, 322]

/-- Four further availability indications. -/
structure Other where
  logWlan : Bool
  connEstFail : Bool
  flightPath : Bool
  mobilityHistory : Bool
  deriving Repr, DecidableEq

/-- Idle measurements and the delta configuration of NB-IoT. -/
def otherTimers : List Nat := [331, 323, 309]

/-- The barring timers of the access classes are stopped. -/
@[req "REQ-36331-5.3.3.4-021" "REQ-36331-5.3.3.4-022" "REQ-36331-5.3.3.4-023"
  "REQ-36331-5.3.3.4-024"]
def stopBarring (running : List Nat) : List Nat :=
  running.filter fun t => !barringTimers.contains t

/-- T320, T350, T360 and T322 are stopped. -/
@[req "REQ-36331-5.3.3.4-026" "REQ-36331-5.3.3.4-027" "REQ-36331-5.3.3.4-030"
  "REQ-36331-5.3.3.4-031"]
def stopIdle (running : List Nat) : List Nat :=
  running.filter fun t => !idleTimers.contains t

/-- T331, T323 and T309 (for all access categories) are stopped. -/
@[req "REQ-36331-5.3.3.4-032" "REQ-36331-5.3.3.4-034" "REQ-36331-5.3.3.4-036"]
def stopOther (running : List Nat) : List Nat :=
  running.filter fun t => !otherTimers.contains t

/-- The running timers after entering RRC_CONNECTED. -/
def stopOnSetup (running : List Nat) : List Nat :=
  stopOther (stopIdle (stopBarring (running.filter fun t => !(t == 300 || t == 302))))

/-- None of the listed timers is left running. -/
theorem stopped (r : List Nat) (t : Nat)
    (h : t ∈ [300, 302] ++ barringTimers ++ idleTimers ++ otherTimers) :
    t ∉ stopOnSetup r := by
  intro hm
  simp only [stopOnSetup, stopOther, stopIdle, stopBarring, List.mem_filter, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hm
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨⟨⟨⟨_, h300, h302⟩, hb⟩, hi⟩, ho⟩ := hm
  rcases h with (((h | h) | h) | h) | h
  · exact h300 h
  · exact h302 h
  · exact hb h
  · exact hi h
  · exact ho h

/-- The information the UE holds. -/
structure Stored where
  nbIot : Bool := false
  /-- Radio link failure information is in `VarRLF-Report`. -/
  rlfReport : Bool := false
  /-- The RPLMN is in the `plmn-IdentityList` of `VarRLF-Report`. -/
  rlfPlmnListed : Bool := false
  logMbsfn : Bool := false
  logMeas : Bool := false
  /-- The RPLMN is in the `plmn-IdentityList` of `VarLogMeasReport`. -/
  logPlmnListed : Bool := false
  /-- The logged measurements include Bluetooth results. -/
  logBt : Bool := false
  /-- The logged measurements include WLAN results. -/
  logWlan : Bool := false
  connEstFail : Bool := false
  /-- The RPLMN is the `plmn-Identity` of `VarConnEstFailReport`. -/
  connEstFailSamePlmn : Bool := false
  flightPath : Bool := false
  storesMobilityHistory : Bool := false
  mobilityHistory : Bool := false
  idleMeas : Bool := false

/-- The availability indications of `RRCConnectionSetupComplete`. -/
structure Available where
  rlfInfo : Bool
  logMbsfn : Bool
  logMeas : Bool
  logBt : Bool
  logWlan : Bool
  connEstFail : Bool
  flightPath : Bool
  mobilityHistory : Bool
  idleMeas : Bool
  deriving Repr, DecidableEq

/-- WLAN logs, connection establishment failure, flight path and mobility
history indications, none of them for NB-IoT. -/
@[req "REQ-36331-5.3.3.4-076" "REQ-36331-5.3.3.4-077" "REQ-36331-5.3.3.4-078"
  "REQ-36331-5.3.3.4-079"]
def other (s : Stored) : Other :=
  { logWlan := !s.nbIot && s.logPlmnListed && s.logMeas && s.logWlan
    connEstFail := !s.nbIot && s.connEstFail && s.connEstFailSamePlmn
    flightPath := !s.nbIot && s.flightPath
    mobilityHistory := !s.nbIot && s.storesMobilityHistory && s.mobilityHistory }

/-- Radio link failure and logged measurement indications, each only with its
report of the registered PLMN; NB-IoT has none of the logged ones. -/
@[req "REQ-36331-5.3.3.4-073" "REQ-36331-5.3.3.4-074"
  "REQ-36331-5.3.3.4-075"]
def available (s : Stored) : Available :=
  let logs := !s.nbIot && s.logPlmnListed
  { rlfInfo := s.rlfReport && s.rlfPlmnListed
    logMbsfn := logs && s.logMbsfn
    logMeas := logs && s.logMeas
    logBt := logs && s.logMeas && s.logBt
    logWlan := (other s).logWlan
    connEstFail := (other s).connEstFail
    flightPath := (other s).flightPath
    mobilityHistory := (other s).mobilityHistory
    idleMeas := !s.nbIot && s.idleMeas }

/-- What the UE does with the stored context of the DRBs on resume. -/
inductive Rohc
  /-- Lower layers are told that the stored UE AS context is used, with
  `drb-ContinueROHC` when it is configured. -/
  | contextUsed (continueRohc : Bool)
  | continued
  | reset
  deriving Repr, DecidableEq

/-- On a resume from suspension in EPC, or of NB-IoT in 5GC without
`fullConfig`, `drb-ContinueROHC` keeps the header compression context, else it
is reset. -/
@[req "REQ-36331-5.3.3.4-093" "REQ-36331-5.3.3.4-094" "REQ-36331-5.3.3.4-095"
  "REQ-36331-5.3.3.4-096"]
def resumeRohc (earlyOrPur suspendedEpc nbIot suspended5gc fullConfig continueRohc : Bool) :
    List Rohc :=
  if earlyOrPur then []
  else if suspendedEpc || (nbIot && suspended5gc && !fullConfig) then
    if continueRohc then [.contextUsed true, .continued] else [.contextUsed false, .reset]
  else []

end FiveGLean.TS36331.ConnectionSetup
