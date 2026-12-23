/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.3.10.2 and 5.3.10.3: DRB management

The actions on PDCP, RLC and logical channels, as a list in the order the
specification gives them, for master cell group bearers. SRBs are in
`SrbConfig.lean`. LTE dual connectivity, LWA, LWIP and secondary RLC bearers
(duplication) are not modelled here.
-/

namespace FiveGLean.TS36331.Bearers

inductive Action where
  | applySpecifiedConfig
  | establishRlc
  | establishLogicalChannel
  | establishPdcp
  | disableCiphering
  | associateEpsBearer (eps : Nat)
  | indicateEstablished (eps : Nat)
  | reconfigurePdcp
  | reestablishRlc
  | reconfigureRlc
  | reconfigureLogicalChannel
  | releasePdcp
  | releaseRlc
  | releaseLogicalChannel
  /-- Indication of the released DRB to upper layers; `afterHandover` delays
  it until the handover succeeds. -/
  | indicateReleased (eps : Nat) (afterHandover : Bool)
  deriving Repr, DecidableEq

/-- An entry of `drb-ToAddModList`. -/
structure DrbEntry where
  eps : Nat
  /-- `pdcp-Config` is included: the bearer uses E-UTRA PDCP. -/
  pdcpConfig : Bool
  rlcConfig : Bool := true
  logicalChannelConfig : Bool := true
  cipheringDisabled : Bool := false
  reestablishRlc : Bool := false
  deriving Repr, DecidableEq

/-- DRB establishment (clause 5.3.10.3). `nbIot5gc`: NB-IoT UE connected to
5GC, the only case in which `cipheringDisabled` applies and in which the bearer
is tied to a PDU session instead of an EPS bearer. `knownEps`: a DRB was
configured with the same EPS bearer identity (full configuration or change to
E-UTRA PDCP), so upper layers are not told of a new bearer. -/
@[req "REQ-36331-5.3.10.3-005" "REQ-36331-5.3.10.3-008" "REQ-36331-5.3.10.3-009"]
def establishDrb (e : DrbEntry) (nbIot5gc knownEps : Bool) : List Action :=
  (if e.pdcpConfig then [.establishPdcp] else []) ++
  (if e.rlcConfig then [.establishRlc] else []) ++
  (if e.logicalChannelConfig then [.establishLogicalChannel] else []) ++
  if nbIot5gc then
    (if e.pdcpConfig && e.cipheringDisabled then [.disableCiphering] else [])
  else if knownEps then [.associateEpsBearer e.eps]
  else if e.pdcpConfig then [.indicateEstablished e.eps] else []

/-- Reconfiguration of an existing MCG DRB (clause 5.3.10.3). -/
@[req "REQ-36331-5.3.10.3-013" "REQ-36331-5.3.10.3-014" "REQ-36331-5.3.10.3-016"
  "REQ-36331-5.3.10.3-017"]
def reconfigureDrb (e : DrbEntry) : List Action :=
  (if e.pdcpConfig then [.reconfigurePdcp] else []) ++
  (if e.rlcConfig then
    (if e.reestablishRlc then [.reestablishRlc] else []) ++ [.reconfigureRlc] else []) ++
  (if e.logicalChannelConfig then [.reconfigureLogicalChannel] else [])

/-- With EPC, a DRB with an E-UTRA PDCP entity that is not added back is
indicated to upper layers, after the handover if the message is one. -/
@[req "REQ-36331-5.3.10.2-007" "REQ-36331-5.3.10.2-008"]
def releaseIndication (eps : Nat) (eutraPdcp epc readded handover : Bool) : List Action :=
  if epc && eutraPdcp && !readded then [.indicateReleased eps handover] else []

/-- Release of one DRB: the PDCP entity goes with a full configuration or an
E-UTRA PDCP entity, else RLC is re-established; the RLC entities and the DTCH go
in both cases. -/
@[req "REQ-36331-5.3.10.2-003" "REQ-36331-5.3.10.2-005" "REQ-36331-5.3.10.2-006"]
def releaseDrb (eps : Nat) (fullConfig eutraPdcp epc readded handover : Bool) : List Action :=
  (if fullConfig || eutraPdcp then [.releasePdcp] else [.reestablishRlc]) ++
  [.releaseRlc, .releaseLogicalChannel] ++
  releaseIndication eps eutraPdcp epc readded handover

/-- Upper layers hear of a release exactly when the UE is connected to EPC, the
bearer used E-UTRA PDCP and its EPS bearer is not re-added. -/
theorem indicateReleased_iff (eps : Nat) (f p e r h a : Bool) :
    Action.indicateReleased eps a ∈ releaseDrb eps f p e r h ↔
      e = true ∧ p = true ∧ r = false ∧ a = h := by
  cases f <;> cases p <;> cases e <;> cases r <;> simp [releaseDrb, releaseIndication]

/-- Changing only the PDCP side of a bearer (EN-DC bearer type change to NR
PDCP) never signals a release to upper layers. -/
theorem no_release_when_readded (eps : Nat) (f p e h a : Bool) :
    Action.indicateReleased eps a ∉ releaseDrb eps f p e true h := by
  cases f <;> cases p <;> cases e <;> simp [releaseDrb, releaseIndication]

example : establishDrb { eps := 5, pdcpConfig := true } false false =
    [.establishPdcp, .establishRlc, .establishLogicalChannel, .indicateEstablished 5] := by decide

end FiveGLean.TS36331.Bearers
