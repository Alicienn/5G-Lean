/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29561.Types

/-!
# TS 29.561 clauses 11.1.2, 11.2.1, 12.1.2 and 12.2.1: accounting

The accounting dialogue between the SMF (or SMF+PGW-C) and a DN-AAA, over RADIUS or
Diameter. The central property is the one of clause 11.1.2: the DN-AAA only takes a PDU
session as terminated after the Stop that carries the Session Stop indicator
(`not_terminated_without_indicator`), and the SMF puts the indicator on exactly the last
stop (`release_all_indicator_last`).
-/

namespace FiveGLean.TS29561

open FiveGLean.Spec

/-! ## Who and with what -/

/-- The accounting client may live in the SMF or the SMF+PGW-C. -/
@[req "REQ-29561-11.1.2-002" "REQ-29561-12.1.2-003"]
def acctClientHosts : List Host := [.smf, .smfPgwc]

/-- RADIUS accounting follows RFC 2866, 3162 and 4818; Diameter accounting RFC 7155. -/
@[req "REQ-29561-11.1.2-001" "REQ-29561-12.1.2-001"]
def acctRfcs : Protocol → List Nat
  | .radius => [2866, 3162, 4818]
  | .diameter => [7155]

/-- Accounting goes to the server identified in the DNN provisioning; authentication and
accounting servers may be configured separately. -/
structure DnnServers where
  authentication : Option Nat
  accounting : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-29561-11.1.2-003" "REQ-29561-12.1.2-004" "REQ-29561-11.2.1-021"
  "REQ-29561-12.2.1-019"]
def DnnServers.accountingServer (s : DnnServers) : Option Nat := s.accounting

/-- The accounting server may store what it is told and identify the user with it. -/
structure UserRecord where
  user : String
  address : Nat
  deriving DecidableEq, Repr

@[req "REQ-29561-11.1.2-004" "REQ-29561-12.1.2-005"]
def identify (store : List UserRecord) (address : Nat) : Option String :=
  (store.find? (·.address == address)).map (·.user)

/-! ## Charging identifiers (clause 11.3) -/

/-- A Charging ID that fits 32 bits goes in 3GPP-Charging-Id, a longer one in
3GPP-Charging-Id-v2, which may add the SMF address and the session opening time stamp. -/
inductive ChargingAttr where
  | v1 (id : Nat)
  | v2 (text : String)
  deriving DecidableEq, Repr

@[req "REQ-29561-11.3.1-001" "REQ-29561-11.3.1-043" "REQ-29561-11.3.1-053"
  "REQ-29561-11.2.1-016"]
def chargingAttr (id : Nat) (smf opening : Option String) : ChargingAttr :=
  if id < 2 ^ 32 then .v1 id
  else .v2 (String.intercalate " " (toString id :: (smf.toList ++ opening.toList)))

theorem chargingAttr_long (id : Nat) (s t : Option String) (h : 2 ^ 32 ≤ id) :
    ∃ v, chargingAttr id s t = .v2 v := by
  unfold chargingAttr
  rw [ite_eq_right (by omega)]
  exact ⟨_, rfl⟩

/-! ## The Start message -/

/-- The content of an Accounting-Request START. -/
structure StartInfo where
  user : String
  address : IpSet
  charging : ChargingAttr
  snssai : Option (Nat × Option Nat) := none
  sessionId : Option Nat := none
  dnai : Option String := none
  deriving DecidableEq, Repr

/-- An SMF may start accounting even if it did not authenticate the user; the message says who
the user is and which addresses they have, for the servers of applications. -/
@[req "REQ-29561-11.2.1-014" "REQ-29561-11.2.1-015" "REQ-29561-12.2.1-014"]
def startInfo (user : String) (address : IpSet) (charging : ChargingAttr) : StartInfo :=
  { user, address, charging }

/-- The S-NSSAI, PDU Session Id and the DNAI of an AF influenced PCC rule are added when the
DNN configuration or the session has them. -/
@[req "REQ-29561-11.2.1-017" "REQ-29561-12.2.1-015"]
def StartInfo.enrich (i : StartInfo) (configured : Bool) (snssai : Nat × Option Nat)
    (session : Nat) (dnai : Option String) : StartInfo :=
  { i with snssai := if configured then some snssai else none
           sessionId := if configured then some session else none
           dnai }

/-! ## Gating user data on the Start response -/

/-- The SMF's options on the Start response. -/
structure StartPolicy where
  /-- Applications need the Start information before they process packets: user data is
  dropped until the response. -/
  dropUntilResponse : Bool
  /-- The SMF holds the final answer to the AMF or MME until the response. -/
  waitForResponse : Bool
  /-- The SMF rejects the access if no response comes. -/
  rejectIfNone : Bool
  deriving DecidableEq, Repr

@[req "REQ-29561-11.2.1-018" "REQ-29561-12.2.1-016"]
def userDataForwarded (p : StartPolicy) (responded : Bool) : Bool :=
  !p.dropUntilResponse || responded

theorem no_data_before_response (p : StartPolicy) (h : p.dropUntilResponse = true) :
    userDataForwarded p false = false := by simp [userDataForwarded, h]

/-- What happens to the access while the Start response is awaited. -/
inductive AccessStep where
  | wait
  | proceed
  | reject
  deriving DecidableEq, Repr

@[req "REQ-29561-11.2.1-019" "REQ-29561-11.2.1-020" "REQ-29561-12.2.1-017"
  "REQ-29561-12.2.1-018"]
def accessStep (p : StartPolicy) (response : Option Bool) : AccessStep :=
  match response with
  | some true => .proceed
  | some false => if p.rejectIfNone then .reject else .proceed
  | none => if p.waitForResponse then .wait else .proceed

theorem waits_only_if_asked (p : StartPolicy) (r : Option Bool) (h : accessStep p r = .wait) :
    p.waitForResponse = true ∧ r = none := by
  unfold accessStep at h
  split at h
  · cases h
  · split at h <;> cases h
  · split at h
    · exact ⟨by assumption, rfl⟩
    · cases h

/-- The message of the access procedure that may be held until the response: in 5GS the
`Namf_Communication_N1N2MessageTransfer` of step 13 (the H-SMF `Nsmf_PDUSession_Update` when
home routed), in EPC the Update Bearer Request of step 21. -/
def heldMessage : Node → Bool → String
  | .smf, false => "Namf_Communication_N1N2MessageTransfer"
  | .smf, true => "Nsmf_PDUSession_Update"
  | .smfPgwc, _ => "Update Bearer Request"

@[req "REQ-29561-11.2.1-031" "REQ-29561-11.2.1-032" "REQ-29561-12.2.1-025"
  "REQ-29561-12.2.1-026"]
theorem held_5g (homeRouted : Bool) :
    heldMessage .smf homeRouted =
      if homeRouted then "Nsmf_PDUSession_Update"
      else "Namf_Communication_N1N2MessageTransfer" := by
  cases homeRouted <;> rfl

@[req "REQ-29561-11.2.1-053" "REQ-29561-12.2.1-047"]
theorem held_epc (homeRouted : Bool) : heldMessage .smfPgwc homeRouted = "Update Bearer Request" := by
  cases homeRouted <;> rfl

/-- When the IPv4 address is assigned by DHCPv4 after the establishment, the Start waits for
the DHCPACK. -/
@[req "REQ-29561-11.2.1-022" "REQ-29561-12.2.1-020"]
def startDue (ipv4ByDhcpLater : Bool) (ackReceived waitForIt : Bool) : Bool :=
  !(ipv4ByDhcpLater && waitForIt) || ackReceived

/-! ## Stop, the Session Stop indicator, and the DN-AAA view -/

/-- An Accounting-Request for one QoS flow. -/
inductive AcctMessage where
  | start (flow : Nat)
  | interim (flow : Nat)
  | stop (flow : Nat) (sessionStop : Bool)
  | accountingOn
  | accountingOff
  deriving DecidableEq, Repr

/-- A QoS flow (or PDU session) release request, when accounting had been started for it,
sends a Stop. The response to the AMF or MME does not wait for the Accounting-Response. -/
structure ReleaseResult where
  toAaa : List AcctMessage
  respondNow : Bool
  deriving DecidableEq, Repr

@[req "REQ-29561-11.2.1-023" "REQ-29561-11.2.1-024" "REQ-29561-12.2.1-021"
  "REQ-29561-12.2.1-022"]
def release5g (started : Bool) (flow : Nat) (indicator : Bool) : ReleaseResult :=
  ⟨if started then [.stop flow indicator] else [], true⟩

/-- The SMF+PGW-C does the same towards the MME. -/
@[req "REQ-29561-11.2.1-045" "REQ-29561-11.2.1-046" "REQ-29561-12.2.1-039"
  "REQ-29561-12.2.1-040"]
def releaseEpc (flow : Nat) (indicator : Bool) : ReleaseResult := ⟨[.stop flow indicator], true⟩

theorem release_responds_immediately (s i : Bool) (f : Nat) :
    (release5g s f i).respondNow = true ∧ (releaseEpc f i).respondNow = true := ⟨rfl, rfl⟩

/-- Releasing one flow among the flows of a PDU session: the indicator says that this was the
last flow and that the session is terminated, so that addresses and tunnels can go. -/
@[req "REQ-29561-11.1.2-010" "REQ-29561-11.1.2-005" "REQ-29561-12.1.2-006"]
def stopFlow (flows : List Nat) (flow : Nat) (terminated : Bool) : List Nat × AcctMessage :=
  let rest := flows.erase flow
  (rest, .stop flow (rest.isEmpty && terminated))

/-- Releasing all flows of a terminated session, one after the other. -/
def releaseAll : List Nat → List AcctMessage
  | [] => []
  | [f] => [(stopFlow [f] f true).2]
  | f :: g :: t => (stopFlow (f :: g :: t) f true).2 :: releaseAll (g :: t)

/-- **The indicator is on the last Stop, and only there.** -/
theorem release_all_indicator_last (f : Nat) (t : List Nat) :
    releaseAll (f :: t) =
      ((f :: t).dropLast.map (fun x => .stop x false)) ++
        [.stop ((f :: t).getLast (by simp)) true] := by
  induction t generalizing f with
  | nil => simp [releaseAll, stopFlow]
  | cons g t ih =>
    have h : (stopFlow (f :: g :: t) f true).2 = .stop f false := by
      simp [stopFlow]
    simp [releaseAll, h, ih g]

/-- The DN-AAA's view of one PDU session. -/
structure ServerSession where
  flows : List Nat := []
  address : Option Nat := none
  terminated : Bool := false
  /-- Address returned to the pool. -/
  released : Bool := false
  deriving DecidableEq, Repr

/-- The DN-AAA handles an accounting message. It takes the session as terminated only on a
Stop with the Session Stop indicator, and frees the address only then. -/
@[req "REQ-29561-11.1.2-011" "REQ-29561-11.1.2-007" "REQ-29561-12.1.2-007"]
def serverStep (s : ServerSession) : AcctMessage → ServerSession
  | .start f => { s with flows := f :: s.flows }
  | .interim _ => s
  | .stop f ind =>
    let rest := s.flows.erase f
    if ind then { flows := rest, address := s.address, terminated := true, released := true }
    else { s with flows := rest }
  | .accountingOn | .accountingOff => { s with flows := [], terminated := true, released := true }

def serverRun (s : ServerSession) (ms : List AcctMessage) : ServerSession := ms.foldl serverStep s

/-- Whether a message can end a session: a Stop with the indicator, or the Accounting-On or
Off of a restarting SMF. -/
def AcctMessage.ends : AcctMessage → Bool
  | .stop _ true => true
  | .accountingOn => true
  | .accountingOff => true
  | _ => false

/-- **Safety**: without such a message the DN-AAA does not take the session as terminated, and
keeps the address. -/
theorem not_terminated_without_indicator (ms : List AcctMessage) (s : ServerSession)
    (h : s.terminated = false) (h' : s.released = false) (hm : ∀ m ∈ ms, m.ends = false) :
    (serverRun s ms).terminated = false ∧ (serverRun s ms).released = false := by
  induction ms generalizing s with
  | nil => exact ⟨h, h'⟩
  | cons m t ih =>
    have hm0 := hm m List.mem_cons_self
    refine ih (serverStep s m) ?_ ?_ (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    all_goals
      cases m with
      | start _ => assumption
      | interim _ => assumption
      | stop _ ind =>
        cases ind
        · assumption
        · simp [AcctMessage.ends] at hm0
      | accountingOn => simp [AcctMessage.ends] at hm0
      | accountingOff => simp [AcctMessage.ends] at hm0

/-- A subscriber without any session gets the address deallocated. -/
@[req "REQ-29561-11.2.1-025" "REQ-29561-11.2.1-047" "REQ-29561-12.2.1-041"]
def deallocate (sessions : List ServerSession) : List (Option Nat) :=
  if sessions.all (·.terminated) then sessions.map (·.address) else []

/-! ## Restarts: Accounting-On and Accounting-Off -/

/-- The sessions the DN-AAA holds for an SMF. -/
structure Server where
  sessions : List (Nat × ServerSession)
  deriving Repr

/-- Accounting-On (after a restart) and Accounting-Off (before a scheduled one) let the
DN-AAA release the resources of that SMF's sessions, which keeps both sides synchronized. -/
@[req "REQ-29561-11.1.2-006" "REQ-29561-11.2.1-026" "REQ-29561-11.2.1-048"
  "REQ-29561-12.2.1-042"]
def Server.reset (s : Server) (smf : Nat) : Server := ⟨s.sessions.filter (·.1 != smf)⟩

theorem Server.reset_clears (s : Server) (smf : Nat) :
    ∀ x ∈ (s.reset smf).sessions, x.1 ≠ smf := by
  intro x hx
  simp [Server.reset] at hx
  exact hx.2

/-- When the SMF sends Accounting-On or Off. -/
inductive Restart where
  | restarted
  | scheduled
  deriving DecidableEq, Repr

@[req "REQ-29561-11.2.1-027" "REQ-29561-11.2.1-029" "REQ-29561-11.2.1-049"
  "REQ-29561-11.2.1-051"]
def restartMessage : Restart → AcctMessage
  | .restarted => .accountingOn
  | .scheduled => .accountingOff

@[req "REQ-29561-12.2.1-043" "REQ-29561-12.2.1-045"]
theorem restartMessage_ends (r : Restart) : (restartMessage r).ends = true := by cases r <;> rfl

@[req "REQ-29561-11.2.1-028" "REQ-29561-11.2.1-030" "REQ-29561-11.2.1-050"
  "REQ-29561-11.2.1-052"]
theorem restart_releases (s : ServerSession) (r : Restart) :
    (serverStep s (restartMessage r)).released = true := by cases r <;> rfl

@[req "REQ-29561-12.2.1-044" "REQ-29561-12.2.1-046"]
theorem restart_releases_diameter (sessions : Server) (smf : Nat) :
    ∀ x ∈ (sessions.reset smf).sessions, x.1 ≠ smf := sessions.reset_clears smf

/-! ## Diameter: the session termination of the last flow -/

/-- With Diameter, deactivating the last QoS flow also sends a Session-Termination-Request;
the DN-AAA answers with an STA and frees the addresses. -/
@[req "REQ-29561-12.2.1-023"]
def strNeeded (flows : List Nat) (flow : Nat) : Bool := (flows.erase flow).isEmpty

@[req "REQ-29561-12.2.1-024"]
def onStr (s : ServerSession) : Bool × ServerSession :=
  (true, { s with terminated := true, released := true })

theorem str_releases (s : ServerSession) : (onStr s).1 = true ∧ (onStr s).2.released = true :=
  ⟨rfl, rfl⟩

end FiveGLean.TS29561
