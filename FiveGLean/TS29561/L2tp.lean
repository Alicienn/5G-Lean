/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.L2tp
import FiveGLean.TS29244.Ie.Part1
import FiveGLean.TS29561.DnAuth

/-!
# TS 29.561 clause 18: L2TP tunnels towards an L2TP network server

The SMF (or SMF+PGW-C) decides that a PDU Session goes through L2TP and asks the UPF, the
L2TP access concentrator, over PFCP. The tunnel and session information are those of TS
29.244 (`FiveGLean.TS29244.L2tp`), as are the two failure causes.
-/

namespace FiveGLean.TS29561

open FiveGLean.Spec
open FiveGLean.TS29244.L2tp (SessionInfo TunnelInfo Authentication)
open FiveGLean.TS29244.Ie (causeFor)

/-! ## Deciding to use L2TP -/

/-- Where the L2TP tunnel parameters come from. -/
inductive L2tpOrigin where
  | dnnConfig
  | dnAaa
  | upf
  deriving DecidableEq, Repr

/-- Parameters known to the SMF: from the DNN configuration and from the DN-AAA's answer. -/
structure L2tpSources where
  local_ : Option TunnelInfo
  aaa : Option TunnelInfo
  /-- The parameters are configured in the UPF itself. -/
  upfConfigured : Bool
  deriving DecidableEq, Repr

/-- On an establishment request the SMF asks for an L2TP tunnel when the DNN configuration or
the DN-AAA's information say so, and passes them on to the UPF. -/
@[req "REQ-29561-18.1-001" "REQ-29561-18.1-002" "REQ-29561-18.1-009"]
def useL2tp (s : L2tpSources) : Bool := s.local_.isSome || s.aaa.isSome || s.upfConfigured

/-- The tunnel parameters the SMF gives to the UPF: received from the DN-AAA, or configured in
the SMF; none when the UPF holds them. -/
@[req "REQ-29561-18.1-003" "REQ-29561-18.1-004" "REQ-29561-18.1-010"]
def tunnelParameters (s : L2tpSources) : Option (L2tpOrigin × TunnelInfo) :=
  match s.aaa, s.local_ with
  | some t, _ => some (.dnAaa, t)
  | none, some t => some (.dnnConfig, t)
  | none, none => none

theorem no_parameters_when_upf_holds (s : L2tpSources) (h : tunnelParameters s = none)
    (hu : useL2tp s = true) : s.upfConfigured = true := by
  unfold tunnelParameters at h
  unfold useL2tp at hu
  split at h <;> simp_all

/-! ## Authentication and address allocation -/

/-- What the UE sends in the ePCO IE, and what the DNN configures locally. -/
structure UeAuth where
  ePco : Option Authentication
  localConfig : Option Authentication
  deriving DecidableEq, Repr

/-- The SMF passes the PAP or CHAP information to the UPF when the UE sent it, else what the
DNN configures. -/
@[req "REQ-29561-18.1-005" "REQ-29561-18.1-007" "REQ-29561-18.1-008"]
def authForUpf (a : UeAuth) : Option Authentication := a.ePco.or a.localConfig

theorem ue_auth_preferred (a : UeAuth) (x : Authentication) (h : a.ePco = some x) :
    authForUpf a = some x := by simp [authForUpf, h]

/-- The PFCP Session Establishment Request: tunnel information, and session information with
the GPSI as calling number and the address, DNS and NBNS indications. -/
structure PfcpL2tp where
  tunnel : Option TunnelInfo
  session : Option SessionInfo
  auth : Option Authentication
  deriving DecidableEq, Repr

@[req "REQ-29561-18.1-011" "REQ-29561-18.1-012"]
def pfcpRequest (s : L2tpSources) (a : UeAuth) (gpsi : Option String)
    (allocate dns nbns : Bool) : PfcpL2tp :=
  ⟨(tunnelParameters s).map (·.2),
    some ⟨none, gpsi, none, allocate, dns, nbns⟩,
    authForUpf a⟩

/-- When L2TP is used the SMF selects a UPF that supports it and may ask the LNS to allocate the
UE address, which the UPF then retrieves. -/
structure UpfCapability where
  l2tp : Bool
  lacConfigured : Bool
  deriving DecidableEq, Repr

@[req "REQ-29561-18.1-006"]
def selectUpf (upfs : List (Nat × UpfCapability)) : Option Nat :=
  (upfs.find? (fun u => u.2.l2tp && u.2.lacConfigured)).map (·.1)

theorem selected_upf_supports (u : List (Nat × UpfCapability)) (n : Nat)
    (h : selectUpf u = some n) : ∃ c, (n, c) ∈ u ∧ c.l2tp = true := by
  simp only [selectUpf, Option.map_eq_some_iff] at h
  obtain ⟨⟨m, c⟩, hf, rfl⟩ := h
  have hp := List.find?_some hf
  simp only [Bool.and_eq_true] at hp
  exact ⟨c, List.mem_of_find?_eq_some hf, hp.1⟩

/-! ## Establishment -/

/-- The start of a tunnel: SCCRQ with a Tunnel ID, and possibly a CHAP challenge for the
LNS. -/
structure Sccrq where
  tunnelId : Nat
  chapChallenge : Option (List UInt8)
  deriving DecidableEq, Repr

@[req "REQ-29561-18.1-013"]
def startTunnel (existing : Bool) (tunnelId : Nat) (challenge : Option (List UInt8)) :
    Option Sccrq :=
  if existing then none else some ⟨tunnelId, challenge⟩

/-- Why a tunnel could not be established. -/
inductive TunnelFailure where
  | authentication
  | lnsUnreachable
  deriving DecidableEq, Repr

/-- The PFCP cause the UPF answers with: 87 (tunnel authentication failure) or 89 (LNS not
reachable). -/
@[req "REQ-29561-18.1-014"]
def failureCause : TunnelFailure → Nat
  | .authentication => causeFor .l2tpTunnelAuthFailure
  | .lnsUnreachable => causeFor .lnsNotReachable

theorem failureCause_values (f : TunnelFailure) : failureCause f = 87 ∨ failureCause f = 89 := by
  cases f
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- What the SMF does with a failed establishment: by local policy or O&M it may reject the
session or go on. -/
@[req "REQ-29561-18.1-015" "REQ-29561-18.1-016"]
def onTunnelFailure (policyRejects : Nat → Bool) (cause : Nat) : Option String :=
  if policyRejects cause then some "reject establishment" else none

/-- The LNS may renegotiate LCP after it received the ICCN. -/
@[req "REQ-29561-18.1-017"]
def lcpRenegotiationAllowed (iccnReceived : Bool) : Bool := iccnReceived

/-- The establishment response to the UE, with the DNS and NBNS servers when the LNS gave
them. -/
structure UeResponse where
  accepted : Bool
  dns : List Nat
  nbns : List Nat
  deriving DecidableEq, Repr

@[req "REQ-29561-18.1-018"]
def ueResponse (dns nbns : List Nat) : UeResponse := ⟨true, dns, nbns⟩

end FiveGLean.TS29561
