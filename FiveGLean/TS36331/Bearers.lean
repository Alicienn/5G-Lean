/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.3.10.1 to 5.3.10.3: SRB and DRB management

The actions on PDCP, RLC and logical channels, as a list in the order the
specification gives them, for master cell group bearers with a UE connected to
EPC, which is the NSA case. LTE dual connectivity, LWA, LWIP, NB-IoT and
secondary RLC bearers (duplication) are not modelled.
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

/-- Establishment of an SRB whose identity is not also in the NR
`srb-ToAddModList` (clause 5.3.10.1). With `nrPdcp` the PDCP entity is left to
the NR radio bearer configuration. -/
@[req "REQ-36331-5.3.10.1-002" "REQ-36331-5.3.10.1-003" "REQ-36331-5.3.10.1-004"
  "REQ-36331-5.3.10.1-006"]
def establishSrb (nrPdcp : Bool) : List Action :=
  [.applySpecifiedConfig, .establishRlc, .establishLogicalChannel] ++
    if nrPdcp then [] else [.establishPdcp]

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

/-- DRB establishment (clause 5.3.10.3). `knownEps`: a DRB was configured
with the same EPS bearer identity (full configuration or change to E-UTRA
PDCP), so upper layers are not told of a new bearer. -/
@[req "REQ-36331-5.3.10.3-005" "REQ-36331-5.3.10.3-008" "REQ-36331-5.3.10.3-009"]
def establishDrb (e : DrbEntry) (knownEps : Bool) : List Action :=
  (if e.pdcpConfig then [.establishPdcp] else []) ++
  (if e.rlcConfig then [.establishRlc] else []) ++
  (if e.logicalChannelConfig then [.establishLogicalChannel] else []) ++
  (if e.pdcpConfig && e.cipheringDisabled then [.disableCiphering] else []) ++
  (if knownEps then [.associateEpsBearer e.eps]
   else if e.pdcpConfig then [.indicateEstablished e.eps] else [])

/-- Reconfiguration of an existing MCG DRB (clause 5.3.10.3). -/
@[req "REQ-36331-5.3.10.3-013" "REQ-36331-5.3.10.3-014" "REQ-36331-5.3.10.3-016"
  "REQ-36331-5.3.10.3-017"]
def reconfigureDrb (e : DrbEntry) : List Action :=
  (if e.pdcpConfig then [.reconfigurePdcp] else []) ++
  (if e.rlcConfig then
    (if e.reestablishRlc then [.reestablishRlc] else []) ++ [.reconfigureRlc] else []) ++
  (if e.logicalChannelConfig then [.reconfigureLogicalChannel] else [])

/-- DRB release (clause 5.3.10.2). `eutraPdcp`: the DRB has a `pdcp-Config`
(E-UTRA PDCP); `readded`: a new DRB is added with the same EPS bearer
identity. -/
@[req "REQ-36331-5.3.10.2-003" "REQ-36331-5.3.10.2-005" "REQ-36331-5.3.10.2-006"
  "REQ-36331-5.3.10.2-008"]
def releaseDrb (eps : Nat) (eutraPdcp readded handover : Bool) : List Action :=
  (if eutraPdcp then [.releasePdcp, .reestablishRlc] else []) ++
  [.releaseRlc, .releaseLogicalChannel] ++
  (if eutraPdcp && !readded then [.indicateReleased eps handover] else [])

/-- Upper layers hear of a release exactly when the bearer used E-UTRA PDCP
and its EPS bearer is not re-added; during a handover only once it
succeeds. -/
@[req "REQ-36331-5.3.10.2-007"]
theorem indicateReleased_iff (eps : Nat) (p r h a : Bool) :
    Action.indicateReleased eps a ∈ releaseDrb eps p r h ↔ p = true ∧ r = false ∧ a = h := by
  cases p <;> cases r <;> simp [releaseDrb]

/-- Changing only the PDCP side of a bearer (EN-DC bearer type change to NR
PDCP) never signals a release to upper layers. -/
theorem no_release_when_readded (eps : Nat) (p h a : Bool) :
    Action.indicateReleased eps a ∉ releaseDrb eps p true h := by
  cases p <;> simp [releaseDrb]

example : establishDrb { eps := 5, pdcpConfig := true } false =
    [.establishPdcp, .establishRlc, .establishLogicalChannel, .indicateEstablished 5] := by decide

end FiveGLean.TS36331.Bearers
