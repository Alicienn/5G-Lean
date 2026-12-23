/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23402.Basic

/-!
# TS 23.402 clause 9: optimised handover between E-UTRAN and HRPD

The S101 and S103 reference points, pre-registration and the data forwarding
supervision in the MME.
-/

namespace FiveGLean.TS23402

open FiveGLean.Spec

/-! ## S101 and S103 -/

/-- A message of S101 between the MME and the HRPD access node. -/
structure S101Message where
  session : String
  container : List UInt8
  deriving DecidableEq, Repr

/-- The HRPD and E-UTRAN messages are transported as opaque containers, not modified by the MME
or the HRPD access node. -/
@[req "REQ-23402-9.1.2.2-001" "REQ-23402-9.1.2.2-002"
  "REQ-23402-17.1.2.2-001" "REQ-23402-17.1.2.2-002"]
def transport (m : S101Message) : S101Message := m

theorem container_unchanged (m : S101Message) : (transport m).container = m.container := rfl

/-- The S101 Session ID distinguishes the messages of different UEs, so that a response reaches
the UE it came from; an emergency attached UE without UICC or authenticated IMSI is
identified by its IMEI. -/
@[req "REQ-23402-9.1.2.2-004" "REQ-23402-9.2.2-001"]
def sessionId (authenticatedImsi : Option String) (imei : String) : String :=
  authenticatedImsi.getD imei

theorem unauthenticated_uses_imei (e : String) : sessionId none e = e := rfl

/-- A response is routed to the source that opened the session. -/
def route (sessions : List (String × String)) (id : String) : Option String :=
  (sessions.find? fun s => s.1 == id).map (·.2)

theorem route_of_opened (sessions : List (String × String)) (id ue : String) :
    route ((id, ue) :: sessions) id = some ue := by simp [route]

/-- Messages may carry indications of status, type and forwarding addresses, and S101 gets
reliability at the application layer. -/
@[req "REQ-23402-9.1.2.2-003" "REQ-23402-9.1.2.2-005"]
structure S101Extensions where
  status : Option String
  messageType : Option String
  forwardingAddress : Option String
  retransmitted : Bool

/-- S103 tunnels per UE and per PDN with GRE and the Key extension; each Key identifies one PDN
connectivity. -/
@[req "REQ-23402-9.1.2.5-001" "REQ-23402-9.1.2.5-002"
  "REQ-23402-9.1.2.5-003" "REQ-23402-9.1.2.5-004"]
def s103Tunnels (connections : List (String × Apn)) : List (Nat × String × Apn) :=
  connections.zipIdx.map fun p => (p.2, p.1.1, p.1.2)

theorem s103_keys_distinct (cs : List (String × Apn)) : ((s103Tunnels cs).map (·.1)).Nodup := by
  have : (s103Tunnels cs).map (·.1) = cs.zipIdx.map Prod.snd := by
    simp [s103Tunnels, List.map_map, Function.comp_def]
  rw [this, List.zipIdx_map_snd]
  exact List.nodup_range'

/-! ## Pre-registration (clauses 9.2 and 9.3) -/

/-- The phases of an optimised handover. -/
inductive Phase where
  | idle | preRegistered | handingOver | complete
  deriving DecidableEq, Repr

/-- The UE pre-registers with the target system through the source system, possibly long before
the handover, over the S101 tunnel. -/
@[req "REQ-23402-9.2.1-001" "REQ-23402-9.2.1-004" "REQ-23402-9.2.1-005" "REQ-23402-9.3.0-001"]
def preRegister : Phase → Phase
  | .idle => .preRegistered
  | p => p

/-- The handover signalling then also goes over S101. -/
@[req "REQ-23402-9.2.1-002" "REQ-23402-9.2.1-006"]
def startHandover : Phase → Phase
  | .preRegistered => .handingOver
  | p => p

theorem handover_needs_preregistration (p : Phase) (h : startHandover p = .handingOver) :
    p = .preRegistered ∨ p = .handingOver := by cases p <;> simp_all [startHandover]

/-- Alternatively E-UTRAN redirects the UE to HRPD by an RRC release with redirection. -/
@[req "REQ-23402-9.2.1-003"]
def redirectInstead (preRegistrationUsed : Bool) : Bool := !preRegistrationUsed

/-- An HRPD access node not configured for emergency handover rejects such a request; one that
supports it skips authentication or accepts its failure. -/
@[req "REQ-23402-9.3.1-002" "REQ-23402-9.3.1-003"]
def acceptHandover (emergency supportsEmergency authenticated : Bool) : Bool :=
  if emergency then supportsEmergency else authenticated

theorem emergency_needs_support (a : Bool) : acceptHandover true false a = false := rfl

theorem emergency_ignores_authentication (a b : Bool) :
    acceptHandover true true a = acceptHandover true true b := rfl

/-- Session maintenance before the handover phase is signalled by tunnelling HRPD messages over
S101. -/
@[req "REQ-23402-9.3.1-005"]
def sessionMaintenance (phase : Phase) (message : S101Message) : Option S101Message :=
  if phase = .preRegistered then some (transport message) else none

/-! ## Data forwarding and resource release in the MME (clause 9.3.2) -/

/-- The PDN GW identifies a PDN connection by the GRE Key, made from the uplink TEID of the
default bearer. -/
@[req "REQ-23402-9.3.2-001"]
def greKeyOfTeid (teid : Nat) : Nat := teid % 2 ^ 32

theorem gre_key_injective (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : greKeyOfTeid a = greKeyOfTeid b) : a = b := by
  unfold greKeyOfTeid at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

/-- The data forwarding set up with the Serving GW that anchors the UE. -/
structure Forwarding where
  servingGw : String
  bearers : List Nat
  deriving DecidableEq, Repr

/-- The MME configures indirect forwarding when it got forwarding parameters, with the Serving
GW that anchors the UE. -/
@[req "REQ-23402-9.3.2-002" "REQ-23402-9.3.2-003"]
def configureForwarding (anchor : String) (hsGwParameters : Option (List Nat)) :
    Option Forwarding :=
  hsGwParameters.map fun b => ⟨anchor, b⟩

theorem anchor_kept (a : String) (b : List Nat) (f : Forwarding)
    (h : configureForwarding a (some b) = some f) : f.servingGw = a := by
  cases h; rfl

/-- The state of the MME after the handover to HRPD: whether data forwarding was applied, and
whether the supervision timer runs. -/
structure MmeState where
  forwarding : Bool
  timerRunning : Bool
  released : Bool
  deriving DecidableEq, Repr

/-- The steps the MME performs: without forwarding it skips step 17 and performs 16 and 18 at
once; with forwarding it starts a timer and performs 16, 17 and 18 at its expiry. -/
inductive MmeEvent where
  | handoverDone (forwardingApplied : Bool)
  | timerExpiry
  | deleteBearerRequest
  deriving DecidableEq, Repr

/-- The MME reaction: the new state and the steps performed. -/
@[req "REQ-23402-9.3.2-007" "REQ-23402-9.3.2-008" "REQ-23402-9.3.2-009" "REQ-23402-9.3.2-010"]
def mmeStep (s : MmeState) : MmeEvent → MmeState × List Nat
  | .handoverDone false => (⟨false, false, true⟩, [16, 18])
  | .handoverDone true => (⟨true, true, false⟩, [])
  | .timerExpiry =>
    if s.timerRunning then (⟨s.forwarding, false, true⟩, [16, 17, 18]) else (s, [])
  | .deleteBearerRequest =>
    if s.timerRunning then (⟨s.forwarding, false, true⟩, []) else (s, [])

/-- A Delete Bearer Request before expiry stops the timer and skips steps 16 to 18. -/
theorem delete_before_expiry (s : MmeState) (h : s.timerRunning = true) :
    (mmeStep s .deleteBearerRequest).2 = [] ∧
      (mmeStep (mmeStep s .deleteBearerRequest).1 .timerExpiry).2 = [] := by
  simp [mmeStep, h]

/-- The release happens at most once: after it, neither event performs a step again. -/
theorem release_once (s : MmeState) (h : s.timerRunning = false) :
    (mmeStep s .timerExpiry).2 = [] ∧ (mmeStep s .deleteBearerRequest).2 = [] := by
  simp [mmeStep, h]

/-- The MME tells the Serving GW not to start a delete procedure towards the PDN GW, and the
forwarding tunnel of step 9 is released with the EPS bearer resources. -/
@[req "REQ-23402-9.3.2-011" "REQ-23402-9.3.2-013"]
def releaseForwarding (f : Option Forwarding) : Option Forwarding × Bool :=
  (f.map fun x => { x with bearers := [] }, false)

/-- After the handover or idle mobility to HRPD the PDN GW releases the resources of the
serving nodes of the E-UTRAN side. -/
@[req "REQ-23402-9.3.2-012" "REQ-23402-9.4-003"]
def releaseEutranSide (_bearers : List Nat) : List Nat := []

theorem no_eutran_resource_left (b : List Nat) : releaseEutranSide b = [] := rfl

/-- Without dynamic PCC the policy may come from information configured with the PDN GW. -/
@[req "REQ-23402-9.3.2-004"]
def policyInfo (dynamic : Option String) (configured : String) : String := dynamic.getD configured

/-- Two steps triggered by the same Proxy Binding Update may run in either order. -/
@[req "REQ-23402-9.3.2-005" "REQ-23402-9.4-001"]
def parallelOrders (first second : String) : List (List String) := [[first, second], [second, first]]

end FiveGLean.TS23402
