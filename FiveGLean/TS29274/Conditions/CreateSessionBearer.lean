/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Conditions.CreateSession

/-!
# TS 29.274 clause 7.2.1: the bearer contexts of a Create Session Request

Which tunnel endpoints and parameters each bearer context carries.
-/

namespace FiveGLean.TS29274.CreateSession

open FiveGLean.Spec
open FiveGLean.TS29274.Conditions
open FiveGLean.TS29274.Transport (Interface)

/-- A Traffic Flow Template may be sent on S4 and S11. -/
@[req "REQ-29274-7.2.1-288"]
def bearerTft (i : Interface) : Presence := if fromCore i then .may else .none

/-- The eNodeB S1-U endpoint at an X2 handover with SGW relocation. -/
@[req "REQ-29274-7.2.1-289"]
def enodebEndpoint (p : Procedure) (i : Interface) : Bool :=
  i == .s11 && p == .relocation .x2Handover

/-- At a restoration with a new SGW the MME sends the endpoint the eNodeB
allocated. -/
@[req "REQ-29274-7.2.1-290"]
def restorationEnodebEndpoint (newSgw : Bool) (allocated : Option Nat) (i : Interface) :
    Option Nat :=
  if i == .s11 && newSgw then allocated else none

/-- The SGW's S5/S8 user plane endpoint at a set up or an MME triggered
restoration. -/
@[req "REQ-29274-7.2.1-292"]
def sgwUserEndpoint (p : Procedure) (i : Interface) : Bool :=
  toPgw i && (threeGppSetups.contains p || p == .mmeRestoration)

/-- The PGW's S5/S8 endpoint at a SGW relocation with GTP on S5/S8. -/
@[req "REQ-29274-7.2.1-293"]
def relocationPgwEndpoint (p : Procedure) (gtp : Bool) (i : Interface) : Bool :=
  fromCore i && isTauRauHandover p && gtp

/-- The same endpoint at an MME triggered restoration. -/
@[req "REQ-29274-7.2.1-294"]
def restorationPgwEndpoint (p : Procedure) (i : Interface) : Bool :=
  i == .s11 && p == .mmeRestoration

/-- With PMIP on S5/S8: the alternate user plane address of the PGW and the
uplink GRE key, when that address differs from the control plane one. -/
@[req "REQ-29274-7.2.1-295" "REQ-29274-7.2.1-296"]
def pmipUserPlane (p : Procedure) (controlAddress : Nat) (alternate : Option Nat)
    (uplinkGreKey : Nat) (i : Interface) : Option (Nat × Nat) :=
  if fromCore i && isTauRauHandover p then
    (alternate.filter (· != controlAddress)).map (·, uplinkGreKey)
  else none

/-- The S12 endpoint of the RNC at an enhanced serving RNS relocation with SGW
relocation. -/
@[req "REQ-29274-7.2.1-297"]
def rncEndpoint (p : Procedure) (s12Used : Bool) (i : Interface) : Bool :=
  i == .s4 && s12Used && p == .relocation .enhancedSrns

/-- The ePDG's S2b-U endpoint at its set ups and restoration. -/
@[req "REQ-29274-7.2.1-298"]
def epdgUserEndpoint (p : Procedure) (i : Interface) : Bool :=
  i == .s2b && (s2bSetups.contains p || p == .epdgRestoration)

/-- The TWAN's S2a-U endpoint at its set ups. -/
@[req "REQ-29274-7.2.1-299"]
def twanUserEndpoint (p : Procedure) (i : Interface) : Bool :=
  i == .s2a && s2aSetups.contains p

/-- At a restoration the bearer QoS is the one the PGW-C had set. -/
@[req "REQ-29274-7.2.1-300"]
def restorationBearerQos {α : Type} (setByPgw requested : α) (p : Procedure) : α :=
  match p with
  | .pgwRestoration _ => setByPgw
  | _ => requested

/-- The MME's S11-U endpoint at an attach or new connection that uses S11-U. -/
@[req "REQ-29274-7.2.1-301"]
def setupS11uEndpoint (p : Procedure) (s11uUsed : Bool) (i : Interface) : Bool :=
  i == .s11 && s11uUsed && [Procedure.eutranAttach, .ueRequestedPdn].contains p

/-- It may also be sent at a TAU with SGW change when the MME needs that
tunnel. -/
@[req "REQ-29274-7.2.1-302"]
def tauS11uEndpoint (p : Procedure) (s11uUsed needed : Bool) (i : Interface) : Presence :=
  if i == .s11 && s11uUsed && needed && p == .relocation .tau then .may else .none

/-- The SGSN's S4-U endpoint when S4-U is used. -/
@[req "REQ-29274-7.2.1-303"]
def sgsnUserEndpoint (s4uUsed : Bool) (i : Interface) : Bool := i == .s4 && s4uUsed

/-- A restoration keeps the bearer QoS whatever is requested. -/
theorem restorationBearerQos_restoring {α : Type} (a b : α) (newSgw : Bool) :
    restorationBearerQos a b (.pgwRestoration newSgw) = a := rfl

end FiveGLean.TS29274.CreateSession
