/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.E2E.Theorems
import FiveGLean.TS24501.MM.Paging
import FiveGLean.TS24501.MM.SvcAmf

/-!
# Paging and service request

Downlink data reaches the UPF for a UE with a PDU session that is in 5GMM-IDLE mode. The UPF
reports it, the SMF asks the AMF to reach the UE, the AMF pages (`Notif.amfHandle`, T3513 of TS
24.501), the UE reacts (`Notif.ueHandle`) with a service request (`Svc.Request.requestOf`), the AMF
receives it (`Svc.Amf.onRequest`) and the user plane of the session is activated again (TS 23.502
clauses 4.2.3.2 and 4.2.3.3).

The radio link may lose the paging message and the service request. The AMF pages again when T3513
expires, at most twice; the UE abandons a request that is not answered (T3517) and can answer the
next paging. The context setup, the service accept and the core network exchanges are not lost.
Security, the NGAP encoding of the context setup and service reject are not modelled.
-/

namespace FiveGLean.E2E.Paging

open FiveGLean.Core FiveGLean.TS23501 FiveGLean.TS24501 FiveGLean.TS24501.MM

/-- The messages of the scenario. -/
inductive Body where
  | dataReport
  | reachUe
  | page
  | rrcPage
  | serviceRequest (c : Svc.Content)
  | n2ServiceRequest (c : Svc.Content)
  | activate
  | activated (ul : Nat)
  | contextSetup (ul : Nat)
  | accept
  | contextSetupDone (dl : Nat)
  | modify (dl : Nat)
  | modified (dl : Nat)
  | unreachable
  | discard

/-- A message in flight. -/
structure Msg where
  src : Node
  dst : Node
  body : Body

def Msg.sameLink (a b : Msg) : Bool := a.src == b.src && a.dst == b.dst

def send (a b : Node) (x : Body) : Msg := ⟨a, b, x⟩

/-- The nodes with the state of the paging and service request machines. -/
structure St where
  n : Nodes
  paging : Notif.AmfPaging := {}
  uePaging : Notif.UePaging := {}
  svc : Svc.Amf.State := { mode := .idle }
  /-- A service request of the UE is in progress (T3517 running). -/
  asking : Bool := false
  t3513 : Bool := false
  /-- Downlink data waits at the UPF. -/
  data : Bool := true

def pagingCfg : Notif.AmfConfig := { t3513 := 1, reinitiate := true, maxRepage := 2 }

/-- The downlink data is user data on a PDU session without restriction. -/
def facts : Notif.PageFacts := { pending := .userData false true }

def tctx {T : Type} : TCtx T := { timers := Timers.empty, now := 0 }

/-- A step of the paging machine of the AMF, with what it sends. -/
def amfPaging (s : St) (e : TEvent Notif.AmfIn AmfTimer) : St × List Msg :=
  let r := Notif.amfHandle pagingCfg tctx s.paging e
  let timer := r.2.1.foldl (fun t c => match c with
    | .start .t3513 _ => true
    | .stop .t3513 => false
    | _ => t) (match e with | .expiry .t3513 => false | _ => s.t3513)
  ({ s with paging := r.1, t3513 := timer, svc := { s.svc with pagingOngoing := r.1.ongoing.isSome } },
    r.2.2.filterMap fun
      | .page _ => some (send .amf .sran .page)
      | .pagingFailed => some (send .amf .smf .unreachable)
      | _ => none)

/-- What the UE knows when the paging arrives. -/
def ueFacts (s : St) : Notif.UeFacts :=
  { state := .registered .normalService, ongoing := s.asking }

/-- PAGING at the UE: it answers with a service request unless one is already in progress. -/
def uePage (s : St) : St × List Msg :=
  let r := Notif.ueHandle {} tctx s.uePaging
    (.input (.paging .sTmsi .threeGpp none (ueFacts s)))
  let asks := r.2.2.any fun
    | .serviceRequest .threeGpp false => true
    | _ => false
  if asks then
    ({ s with uePaging := r.1, asking := true,
              n := { s.n with ue := { s.n.ue with cm := ueCmStep s.n.ue.cm .nasTransmit } } },
      [send .ue .sran (.serviceRequest (Svc.Request.requestOf { kind := .a }))])
  else ({ s with uePaging := r.1 }, [])

/-- Delivery of a message. -/
@[req "REQ-24501-5.6.2.2.1-034"]
def recv (s : St) (m : Msg) : Option (St × List Msg) :=
  let n := s.n
  match m.dst, m.body with
  | .smf, .dataReport => some (s, [send .smf .amf .reachUe])
  | .amf, .reachUe => some (amfPaging s (.input (.trigger facts)))
  | .sran, .page => some (s, [send .sran .ue .rrcPage])
  | .ue, .rrcPage => some (uePage s)
  | .sran, .serviceRequest c =>
    some ({ s with n := { n with sran := { n.sran with context := true } } },
      [send .sran .amf (.n2ServiceRequest c)])
  | .amf, .n2ServiceRequest c =>
    let s1 := (amfPaging s (.input (.response { integrityOk := true }))).1
    let r := Svc.Amf.onRequest s1.svc c
    let s2 := { s1 with svc := r.1,
                        n := { n with amf := { n.amf with cm := amfCmStep n.amf.cm .n2Established } } }
    some (s2, if r.2.contains .progress then [send .amf .smf .activate] else [])
  | .smf, .activate => some (s, [send .smf .amf (.activated upfTeid)])
  | .amf, .activated ul => some (s, [send .amf .sran (.contextSetup ul)])
  | .sran, .contextSetup ul =>
    some ({ s with n := { n with sran := { n.sran with ul := some ul, dl := some (ranTeid .sran) } } },
      [send .sran .ue .accept, send .sran .amf (.contextSetupDone (ranTeid .sran))])
  | .ue, .accept =>
    some ({ s with asking := false }, [])
  | .amf, .contextSetupDone dl =>
    some ({ s with svc := { s.svc with ongoing := none, mode := .connected } },
      [send .amf .smf (.contextSetupDone dl)])
  | .smf, .contextSetupDone dl =>
    some ({ s with n := { n with smf := { n.smf with dl := some (.sran, dl) } } },
      [send .smf .upf (.modify dl)])
  | .upf, .modify dl =>
    some ({ s with data := false, n := { n with upf := { n.upf with dl := some (.sran, dl) } } },
      [send .upf .smf (.modified dl)])
  | .smf, .modified _ => some (s, [])
  | .smf, .unreachable => some (s, [send .smf .upf .discard])
  | .upf, .discard => some ({ s with data := false }, [])
  | _, _ => none

def net : Choreo St Msg := { recv := recv, sameLink := Msg.sameLink }

/-- The UE, registered with a PDU session, after the release of its access network connection: no
RAN context and no downlink tunnel. -/
def idleNodes : Nodes :=
  { established with
    ue := { established.ue with cm := .idle }
    amf := { established.amf with cm := .idle }
    sran := {}
    smf := { established.smf with dl := none }
    upf := { established.upf with dl := none } }

/-- Downlink data has arrived for the idle UE. -/
def start : St × List Msg := ({ n := idleNodes }, [send .upf .smf .dataReport])

/-- A configuration with the losses left. -/
structure Lossy where
  c : St × List Msg
  losses : Nat

def droppable (m : Msg) : Bool :=
  match m.body with
  | .rrcPage | .serviceRequest _ => true
  | _ => false

/-- T3517 expires: the UE abandons its request and returns to 5GMM-IDLE. -/
def abandon (s : St) : St × List Msg :=
  ({ s with asking := false, n := { s.n with ue := { s.n.ue with cm := .idle } } }, [])

/-- The expiry of T3513. -/
def repage (s : St) : St × List Msg := amfPaging { s with t3513 := false } (.expiry .t3513)

/-- The expiry of the running timers, once nothing is in flight, in any order. -/
def expiries (s : St) : List (St × List Msg) :=
  (if s.t3513 then [repage s] else []) ++ (if s.asking then [abandon s] else [])

/-- The expiries when T3517 is shorter than T3513. -/
def ueFirst (s : St) : List (St × List Msg) :=
  if s.asking then [abandon s] else if s.t3513 then [repage s] else []

/-- A delivery, a loss, or a timer expiry, the expiries being those of `timers`. -/
def succWith (timers : St → List (St × List Msg)) (s : Lossy) : List (Option Lossy) :=
  (net.succ s.c).map (·.map fun c => { s with c := c }) ++
  (match s.losses with
   | 0 => []
   | k + 1 => (List.range s.c.2.length).filterMap fun i =>
      if (s.c.2[i]?).any droppable then
        some (some { c := (s.c.1, s.c.2.eraseIdx i), losses := k })
      else none) ++
  (if s.c.2.isEmpty then (timers s.c.1).map fun c => some { s with c := c } else [])

def succ : Lossy → List (Option Lossy) := succWith expiries

/-- A UE that does not answer: the paging never reaches it. -/
def muteSucc (s : Lossy) : List (Option Lossy) :=
  if s.c.2.any droppable then
    [some { s with c := (s.c.1, s.c.2.filter fun m => !droppable m) }]
  else succ s

/-- Downlink data only goes to a node that serves the UE, and the UE and the AMF agree. -/
def safe (s : Lossy) : Bool :=
  let n := s.c.1.n
  downlinkHasContext n && registrationAgrees n && connectionAgrees n

/-- No paging or service request is left open. -/
def closed (s : St) : Bool := s.paging.ongoing.isNone && !s.t3513 && !s.asking && !s.data

/-- The UE is connected and the user plane of its session carries the data. -/
def served (s : Lossy) : Bool :=
  let n := s.c.1.n
  closed s.c.1 && n.ue.cm == .connected && n.amf.cm == .connected && n.sran.context &&
    n.upf.dl == some (.sran, ranTeid .sran) && n.smf.dl == n.upf.dl && n.sran.dl.isSome

/-- The UE was not reached: it stays idle and nothing is pending. -/
def givenUp (s : Lossy) : Bool :=
  let n := s.c.1.n
  closed s.c.1 && n.ue.cm == .idle && n.amf.cm == .idle && !n.sran.context && n.upf.dl == none

def servedOrGivenUp (s : Lossy) : Bool := served s || givenUp s

theorem paging_check :
    Explore.check succ safe servedOrGivenUp 60 { c := start, losses := 2 } = true := by
  decide +kernel

/-- Downlink data for an idle UE, with up to two lost radio messages and timers that expire in any
order: every run is safe, no message is unexpected, and a run with nothing left to do has either
activated the user plane or left the UE idle with nothing pending. -/
@[req "REQ-24501-5.6.2.2.1-034" "REQ-24501-5.6.2.2.1-040"]
theorem paging_sound {k : Nat} {t : Lossy} (h : Explore.Steps succ { c := start, losses := 2 } k t) :
    safe t = true ∧ none ∉ succ t ∧ (succ t = [] → servedOrGivenUp t = true) ∧ k < 60 :=
  Explore.check_sound paging_check h

theorem short_t3517_check :
    Explore.check (succWith ueFirst) safe served 60 { c := start, losses := 2 } = true := by
  decide +kernel

/-- When T3517 expires before T3513, the same losses never stop the data from being delivered. -/
@[req "REQ-24501-5.6.2.2.1-034"]
theorem short_t3517_sound {k : Nat} {t : Lossy}
    (h : Explore.Steps (succWith ueFirst) { c := start, losses := 2 } k t) :
    safe t = true ∧ none ∉ succWith ueFirst t ∧
    (succWith ueFirst t = [] → served t = true) ∧ k < 60 :=
  Explore.check_sound short_t3517_check h

/-- Otherwise one lost SERVICE REQUEST can be enough: while its procedure is in progress the UE
does not answer the repeated pagings, and the network gives up although the UE is reachable. -/
theorem lost_request_can_fail :
    ∃ k t, Explore.Steps succ { c := start, losses := 1 } k t ∧
      (succ t = [] ∧ givenUp t = true) := by
  have h : Explore.somewhere succ (fun t => (succ t).isEmpty && givenUp t) 30
      { c := start, losses := 1 } = true := by
    decide +kernel
  obtain ⟨k, t, hs, ht⟩ := Explore.somewhere_sound h
  rw [Bool.and_eq_true] at ht
  exact ⟨k, t, hs, List.isEmpty_iff.mp ht.1, ht.2⟩

theorem mute_check : Explore.check muteSucc safe givenUp 60 { c := start, losses := 0 } = true := by
  decide +kernel

/-- A UE that never receives the paging: after the reinitiations the network gives up, and nothing
is left pending. -/
@[req "REQ-24501-5.6.2.2.1-041"]
theorem mute_sound {k : Nat} {t : Lossy}
    (h : Explore.Steps muteSucc { c := start, losses := 0 } k t) :
    safe t = true ∧ none ∉ muteSucc t ∧ (muteSucc t = [] → givenUp t = true) ∧ k < 60 :=
  Explore.check_sound mute_check h

end FiveGLean.E2E.Paging
