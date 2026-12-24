/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.244 clause 5.31: L2TP tunnelling

The UP function is the LAC; tunnels are shared by sessions with the same network
instance and LNS.
-/

namespace FiveGLean.TS29244.L2tp

/-- What identifies a tunnel. -/
structure TunnelKey where
  networkInstance : Nat
  lns : Nat
  deriving DecidableEq, Repr

/-- The UP function's role. -/
inductive Role where
  | lac
  | lns
  deriving DecidableEq, Repr

/-- The UP function is the LAC. -/
def upRole : Role := .lac

/-- The L2TP Session Information. -/
structure SessionInfo where
  calledNumber : Option String
  callingNumber : Option String
  mru : Option Nat
  allocateAddress : Bool
  wantDns : Bool
  wantNbns : Bool
  deriving DecidableEq, Repr

/-- The user authentication parameters. -/
structure Authentication where
  type : Nat
  username : String
  secret : List UInt8
  deriving DecidableEq, Repr

/-- The L2TP Tunnel Information. -/
structure TunnelInfo where
  lns : Nat
  password : Option (List UInt8)
  preference : Option Nat
  deriving DecidableEq, Repr

/-- The CP function requests an L2TP session when both sides support L2TP. -/
def requestL2tp (cp up needed : Bool) : Bool := cp && up && needed

/-- The tunnels and sessions of the UP function. -/
structure State where
  tunnels : List TunnelKey
  sessions : List (Nat × TunnelKey)
  deriving Repr

/-- Setup reuses a tunnel (possibly established from local configuration) and only
adds a session; otherwise it sets up tunnel and session. Returns whether a tunnel
was created. -/
@[req "REQ-29244-5.31.2-009" "REQ-29244-5.31.2-011" "REQ-29244-5.31.2-012"]
def setup (st : State) (session : Nat) (k : TunnelKey) : State × Bool :=
  if st.tunnels.contains k then ({ st with sessions := (session, k) :: st.sessions }, false)
  else (⟨k :: st.tunnels, (session, k) :: st.sessions⟩, true)

theorem setup_tunnel (st : State) (s : Nat) (k : TunnelKey) : k ∈ (setup st s k).1.tunnels := by
  by_cases h : k ∈ st.tunnels <;> simp [setup, h]

/-- The response of the UP function. -/
structure Response where
  lns : Option Nat
  failure : Option Nat
  dns : List Nat
  nbns : List Nat
  ueAddress : Option Nat
  deriving DecidableEq, Repr

/-- Uplink traffic of the session is forwarded through its L2TP tunnel towards the LNS. -/
@[req "REQ-29244-5.31.2-017"]
def uplinkTunnel (st : State) (session : Nat) : Option TunnelKey :=
  (st.sessions.find? (·.1 == session)).map (·.2)

/-- Deleting a PFCP session releases the L2TP session, and may release a tunnel
with no other session. -/
@[req "REQ-29244-5.31.3-001" "REQ-29244-5.31.3-002"]
def release (releaseIdle : Bool) (st : State) (session : Nat) : State :=
  let rest := st.sessions.filter (·.1 != session)
  ⟨if releaseIdle then st.tunnels.filter (fun k => rest.any (·.2 == k)) else st.tunnels, rest⟩

theorem release_removes (b : Bool) (st : State) (s : Nat) :
    ∀ x ∈ (release b st s).sessions, x.1 ≠ s := by
  intro x hx
  simp [release] at hx
  exact hx.2

/-- Events from the LNS side. -/
inductive LnsEvent where
  | sessionTerminated (session : Nat)
  | tunnelTerminated (tunnel : TunnelKey)
  | lnsLost (lns : Nat)
  deriving DecidableEq, Repr

/-- The PFCP sessions the UP function then terminates and reports as deleted. -/
def terminated (st : State) : LnsEvent → List Nat
  | .sessionTerminated s => (st.sessions.filter (·.1 == s)).map (·.1)
  | .tunnelTerminated k => (st.sessions.filter (·.2 == k)).map (·.1)
  | .lnsLost l => (st.sessions.filter (·.2.lns == l)).map (·.1)

theorem terminated_tunnel (st : State) (k : TunnelKey) (s : Nat) (h : (s, k) ∈ st.sessions) :
    s ∈ terminated st (.tunnelTerminated k) := by
  simp only [terminated, List.mem_map, List.mem_filter]
  exact ⟨(s, k), ⟨h, by simp⟩, rfl⟩

end FiveGLean.TS29244.L2tp
