/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Ie.Part1
import FiveGLean.TS24301.PdnConnectivity
import FiveGLean.TS24501.SM.EpsMap
import FiveGLean.TS24501.IE.SmB

/-!
# Interworking of GTPv2-C values with the NAS models

N26 carries the EPS view of a PDU session between the AMF and the MME. This
module connects the GTPv2-C PDN Type and EPS Bearer ID values with the types of
the TS 24.301 and TS 24.501 models, and proves that the mapping of TS 24.501
clause 6.1.4 survives the GTPv2-C coding.
-/

namespace FiveGLean.TS29274.Interwork

open FiveGLean.Core FiveGLean.Spec FiveGLean.TS29274
open FiveGLean.TS24501.SM.Eps (pduToPdn pdnToPdu LocalPduInfo)
open FiveGLean.TS24501.IE.Sm (PduSessionType MappedEpsBearerContext)

/-- The GTPv2-C PDN type of the PDN type of a TS 24.501 EPS bearer context. -/
def ofEps : TS24501.SM.Eps.PdnType → Ie.PdnType
  | .ipv4 => .ipv4 | .ipv6 => .ipv6 | .ipv4v6 => .ipv4v6 | .nonIp => .nonIp
  | .ethernet => .ethernet

/-- The inverse conversion. -/
def toEps : Ie.PdnType → TS24501.SM.Eps.PdnType
  | .ipv4 => .ipv4 | .ipv6 => .ipv6 | .ipv4v6 => .ipv4v6 | .nonIp => .nonIp
  | .ethernet => .ethernet

/-- The GTPv2-C PDN type of the PDN type of a TS 24.301 request. -/
def ofNas : TS24301.Pdn.PdnType → Ie.PdnType
  | .ipv4 => .ipv4 | .ipv6 => .ipv6 | .ipv4v6 => .ipv4v6 | .nonIp => .nonIp
  | .ethernet => .ethernet

theorem toEps_ofEps (t : TS24501.SM.Eps.PdnType) : toEps (ofEps t) = t := by cases t <;> rfl
theorem ofEps_toEps (t : Ie.PdnType) : ofEps (toEps t) = t := by cases t <;> rfl

theorem ofNas_injective (a b : TS24301.Pdn.PdnType) (h : ofNas a = ofNas b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by simp [ofNas])

/-- PDN Type IE for a PDN type. -/
@[req "REQ-29274-1-003" "REQ-29274-8.34-001"]
def pdnTypeIe (t : Ie.PdnType) (inst : Nat := 0) : FiveGLean.TS29274.Ie :=
  Ie.pdnType.encode [some (.num t.code)] inst

/-- The PDN type carried by a received IE. -/
def pdnTypeOfIe (ie : FiveGLean.TS29274.Ie) : Option Ie.PdnType :=
  (Ie.pdnType.decode ie).bind (fun vs => Ie.PdnType.ofCode? (numAt vs 0))

theorem pdnTypeOfIe_pdnTypeIe (t : Ie.PdnType) (inst : Nat) :
    pdnTypeOfIe (pdnTypeIe t inst) = some t := by
  have h : Ie.pdnType.wf [some (.num t.code)] = true := by cases t <;> decide
  rw [pdnTypeOfIe, pdnTypeIe, IeDef.decode_encode _ _ _ h]
  cases t <;> rfl

/-- What a PDU session type becomes after the mapping to EPS, the GTPv2-C coding
on N26, and the mapping back with the locally available information. -/
def viaN26 (ethBoth : Bool) (info : Option LocalPduInfo) (t : PduSessionType) :
    Option PduSessionType := do
  let p ← pduToPdn ethBoth t
  let q ← pdnTypeOfIe (pdnTypeIe (ofEps p))
  some (pdnToPdu info (toEps q))

/-- IP session types come back unchanged. -/
theorem viaN26_ip (ethBoth : Bool) (info : Option LocalPduInfo) (t : PduSessionType)
    (h : t = .ipv4 ∨ t = .ipv6 ∨ t = .ipv4v6) : viaN26 ethBoth info t = some t := by
  rcases h with rfl | rfl | rfl <;> simp [viaN26, pduToPdn, pdnTypeOfIe_pdnTypeIe, toEps_ofEps,
    pdnToPdu]

/-- An Ethernet session comes back when the Ethernet PDN type is supported in S1
mode or the information was kept locally. -/
theorem viaN26_ethernet (ethBoth : Bool) (info : Option LocalPduInfo)
    (h : ethBoth = true ∨ info = some .ethernet) :
    viaN26 ethBoth info .ethernet = some .ethernet := by
  rcases h with rfl | rfl
  · simp [viaN26, pduToPdn, pdnTypeOfIe_pdnTypeIe, toEps_ofEps, pdnToPdu]
  · cases ethBoth <;> simp [viaN26, pduToPdn, pdnTypeOfIe_pdnTypeIe, toEps_ofEps, pdnToPdu]

/-! ## EPS Bearer ID -/

/-- EPS Bearer ID IE of a mapped EPS bearer context of TS 24.501. -/
@[req "REQ-29274-8.8-002"]
def ebiIe (c : MappedEpsBearerContext) (inst : Nat := 0) : FiveGLean.TS29274.Ie :=
  Ie.ebi.encode [some (.num c.ebi.val)] inst

theorem ebiIe_decode (c : MappedEpsBearerContext) (inst : Nat) :
    Ie.ebi.decode (ebiIe c inst) = some [some (.num c.ebi.val)] := by
  have h : Ie.ebi.wf [some (.num c.ebi.val)] = true := by
    have : ∀ n : Fin 16, Ie.ebi.wf [some (.num n.val)] = true := by decide
    exact this c.ebi
  exact IeDef.decode_encode _ _ _ h

end FiveGLean.TS29274.Interwork
