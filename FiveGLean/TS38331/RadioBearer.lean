/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.6: radio bearer configuration

The procedure applied to a received `RadioBearerConfig` IE: SRB release, SRB
addition or reconfiguration, DRB release, DRB addition or reconfiguration,
multicast MRB release and addition, and the release of the SDAP entities left
without a bearer. The result is the new bearer configuration of the UE and the
ordered list of instructions given to the PDCP, SDAP and upper layers.

Algorithms and keys are not values here: an action says which key (master or
secondary) and which derivation path (E-UTRA/5GC without NGEN-DC, NGEN-DC,
NR or EPC) the PDCP entity uses. The key derivations are in
`FiveGLean.TS38331.KeyUpdate`.
-/

namespace FiveGLean.TS38331.Rbc

open FiveGLean.Spec

/-- A radio bearer: `srb-Identity` (1 to 6), `drb-Identity` (index 0 to 31)
or `mrb-Identity`. -/
inductive Rb where
  | srb (id : Fin 7)
  | drb (id : Fin 32)
  | mrb (id : Nat)
  deriving Repr, DecidableEq

/-- `keyToUse`: the master or the secondary key set. -/
inductive KeyToUse where
  | master
  | secondary
  deriving Repr, DecidableEq

/-- Which of the three alternatives of clause 5.3.5.6 gives the keys: a UE
connected (or handing over) to E-UTRA/5GC without NGEN-DC capability, the same
with NGEN-DC capability, or NR and E-UTRA/EPC. -/
inductive KeyPath where
  | e5gcNoNgenDc
  | ngenDc
  | nrOrEpc
  deriving Repr, DecidableEq

/-- Instructions of clause 5.3.5.6 to lower and upper layers. -/
inductive Action where
  | releasePdcp (rb : Rb)
  | releaseEutraPdcp (rb : Rb)
  | associateEutraRlc (rb : Rb)
  | establishPdcp (rb : Rb)
  | establishTargetPdcp (rb : Rb)
  | targetNewMasterKeys (rb : Rb)
  | targetContinueState (rb : Rb)
  | configurePdcp (rb : Rb)
  | configureDefaultPdcp (rb : Rb)
  | reconfigurePdcp (rb : Rb)
  | reconfigureTargetPdcp (rb : Rb)
  | setIntegrity (rb : Rb) (path : KeyPath) (key : KeyToUse)
  | setCiphering (rb : Rb) (path : KeyPath) (key : KeyToUse)
  | setTargetIntegrity (rb : Rb)
  | setTargetCiphering (rb : Rb)
  | keepSourceSecurity (rb : Rb)
  | reestablishPdcp (rb : Rb)
  | discardSdus (rb : Rb)
  | recoverData (rb : Rb)
  | sdapReleaseIndication (drb : Fin 32)
  | epsBearerReleased (drb : Fin 32) (epsBearer : Fin 16)
  | epsBearerEstablished (drb : Fin 32) (epsBearer : Fin 16)
  | associateEpsBearer (drb : Fin 32) (epsBearer : Fin 16)
  | establishSdap (pduSession : Nat)
  | userPlaneEstablished (pduSession : Nat)
  | configureSdap (drb : Fin 32)
  | reconfigureSdapAfterRa (drb : Fin 32)
  | associateN3c (rb : Rb)
  | continueRohc (rb : Rb)
  | continueEhcDl (rb : Rb)
  | continueEhcUl (rb : Rb)
  | continueUdc (rb : Rb)
  | establishMbsSdap (session : Nat)
  | mbsUserPlaneEstablished (session : Nat)
  | associateMbsSession (rb : Rb) (session : Nat)
  | releaseSdap (pduSession : Nat)
  | userPlaneReleased (pduSession : Nat)
  | releaseMbsSdap (session : Nat)
  | mbsUserPlaneReleased (session : Nat)
  deriving Repr, DecidableEq

/-- A DRB of the current UE configuration. -/
structure Drb where
  id : Fin 32
  pduSession : Option Nat
  epsBearer : Option (Fin 16) := none
  cipheringDisabled : Bool := false
  integrity : Bool := false
  daps : Bool := false
  /-- QoS flows (`QFI`) mapped to this DRB by its SDAP configuration. -/
  flows : List (Fin 64) := []
  deriving Repr, DecidableEq

/-- A multicast MRB of the current UE configuration. -/
structure Mrb where
  id : Nat
  session : Nat
  deriving Repr, DecidableEq

/-- The radio bearers and SDAP entities of the UE. -/
structure State where
  srbs : List (Fin 7) := []
  drbs : List Drb := []
  mrbs : List Mrb := []
  sdap : List Nat := []
  mbsSdap : List Nat := []
  deriving Repr, DecidableEq

/-- The `pdcp-Config` fields read by the procedure. -/
structure PdcpCfg where
  cipheringDisabled : Bool := false
  integrity : Bool := false
  continueRohc : Bool := false
  continueEhcDl : Bool := false
  continueEhcUl : Bool := false
  continueUdc : Bool := false
  deriving Repr, DecidableEq

/-- The `sdap-Config` fields read by the procedure. -/
structure SdapCfg where
  pduSession : Nat
  addFlows : List (Fin 64) := []
  deriving Repr, DecidableEq

/-- One entry of `srb-ToAddModList` (or `srb4/5/6-ToAddMod`). -/
structure SrbMod where
  id : Fin 7
  reestablishPdcp : Bool := false
  discardOnPdcp : Bool := false
  pdcpConfig : Bool := false
  deriving Repr, DecidableEq

/-- One entry of `drb-ToAddModList`. -/
structure DrbMod where
  id : Fin 32
  reestablishPdcp : Bool := false
  recoverPdcp : Bool := false
  pdcp : Option PdcpCfg := none
  sdap : Option SdapCfg := none
  epsBearer : Option (Fin 16) := none
  n3c : Bool := false
  deriving Repr, DecidableEq

/-- One entry of `mrb-ToAddModList`. -/
structure MrbMod where
  id : Nat
  newId : Option Nat := none
  session : Nat := 0
  reestablishPdcp : Bool := false
  recoverPdcp : Bool := false
  pdcp : Option PdcpCfg := none
  deriving Repr, DecidableEq

/-- The `RadioBearerConfig` IE. -/
structure Config where
  srbRelease : List (Fin 7) := []
  srbAddMod : List SrbMod := []
  drbRelease : List (Fin 32) := []
  drbAddMod : List DrbMod := []
  mrbRelease : List Nat := []
  mrbAddMod : List MrbMod := []
  deriving Repr, DecidableEq

/-- What the procedure reads of the context. -/
structure Ctx where
  securityActivated : Bool
  /-- The UE is connected, or handing over, to E-UTRA/5GC. -/
  e5gc : Bool
  ngenDcCapable : Bool
  dapsConfigured : Bool
  masterKeyUpdate : Bool
  /-- The procedure was initiated by an LTM cell switch that updates the
  master or secondary key. -/
  ltmKeyUpdate : Bool
  keyToUse : KeyToUse
  /-- `eps-BearerIdentity` values of the bearers that E-UTRA RRC had configured
  before this reconfiguration. -/
  eutraEpsBefore : List (Fin 16) := []
  /-- `eps-BearerIdentity` values of the bearers that E-UTRA RRC adds with this
  reconfiguration. -/
  eutraEpsAdded : List (Fin 16) := []
  deriving Repr, DecidableEq

/-- The key derivation alternative of clause 5.3.5.6. -/
def keyPath (c : Ctx) : KeyPath :=
  if c.e5gc then
    if c.ngenDcCapable then .ngenDc else .e5gcNoNgenDc
  else .nrOrEpc

/-- The result of a step: new bearer configuration and instructions. -/
abbrev Step := State × List Action

/-! ## SRB release (5.3.5.6.2) -/

/-- Release the PDCP entity and `srb-Identity` of one SRB, if configured. -/
@[req "REQ-38331-5.3.5.6.2-002" "REQ-38331-5.3.5.6.2-003" "REQ-38331-5.3.5.6.2-004"]
def releaseSrb (s : State) (i : Fin 7) : Step :=
  if i ∈ s.srbs then
    ({ s with srbs := s.srbs.filter (· ≠ i) }, [.releasePdcp (.srb i)])
  else (s, [])

/-- Release each SRB of the list in order (SRB3 to SRB6 in the specification). -/
@[req "REQ-38331-5.3.5.6.2-005" "REQ-38331-5.3.5.6.1-002"]
def releaseSrbs (s : State) (ids : List (Fin 7)) : Step :=
  ids.foldl (fun st i => let r := releaseSrb st.1 i; (r.1, st.2 ++ r.2)) (s, [])

/-! ## SRB addition and reconfiguration (5.3.5.6.3) -/

/-- With a DAPS bearer configured, each SRB gets a PDCP entity for the target
cell group, with the new security keys after a master key update. -/
@[req "REQ-38331-5.3.5.6.3-002" "REQ-38331-5.3.5.6.3-003" "REQ-38331-5.3.5.6.3-004"]
def dapsSrbs (c : Ctx) (s : State) : List Action :=
  if c.dapsConfigured then
    s.srbs.flatMap (fun i => [.establishTargetPdcp (.srb i),
      if c.masterKeyUpdate then .targetNewMasterKeys (.srb i) else .targetContinueState (.srb i)])
  else []

/-- The security configuration of a newly established SRB PDCP entity: with AS
security activated, the keys of the alternative that applies. -/
@[req "REQ-38331-5.3.5.6.3-006" "REQ-38331-5.3.5.6.3-007" "REQ-38331-5.3.5.6.3-008"]
def srbSecurity (c : Ctx) (i : Fin 7) : List Action :=
  if c.securityActivated then
    [.setIntegrity (.srb i) (keyPath c) c.keyToUse, .setCiphering (.srb i) (keyPath c) c.keyToUse]
  else []

/-- SRB establishment, including the change from E-UTRA PDCP to NR PDCP
(`eutra` is the list of SRBs configured by E-UTRA RRC). -/
@[req "REQ-38331-5.3.5.6.3-009" "REQ-38331-5.3.5.6.3-010" "REQ-38331-5.3.5.6.3-011"
  "REQ-38331-5.3.5.6.3-012"]
def establishSrb (c : Ctx) (eutra : List (Fin 7)) (s : State) (m : SrbMod) : Step :=
  let assoc : List Action :=
    if m.id ∈ eutra then [.associateEutraRlc (.srb m.id), .releaseEutraPdcp (.srb m.id)] else []
  let cfg : Action :=
    if m.pdcpConfig then .configurePdcp (.srb m.id) else .configureDefaultPdcp (.srb m.id)
  ({ s with srbs := s.srbs ++ [m.id] },
    [.establishPdcp (.srb m.id)] ++ srbSecurity c m.id ++ assoc ++ [cfg])

/-- The key change of an SRB, only with `reestablishPDCP`: the integrity and
ciphering configurations of the alternative that applies apply to all later
messages, including the completion message. -/
@[req "REQ-38331-5.3.5.6.3-014" "REQ-38331-5.3.5.6.3-015" "REQ-38331-5.3.5.6.3-016"
  "REQ-38331-5.3.5.6.3-017"]
def srbRekey (c : Ctx) (m : SrbMod) : List Action :=
  if m.reestablishPdcp then
    [.setIntegrity (.srb m.id) (keyPath c) c.keyToUse,
      .setCiphering (.srb m.id) (keyPath c) c.keyToUse]
  else []

/-- Reconfiguration of an existing SRB when no DAPS bearer is configured: re-key
and re-establish on `reestablishPDCP`, otherwise discard on `discardOnPDCP`
(not during an LTM cell switch with a key update), then apply `pdcp-Config`. -/
@[req "REQ-38331-5.3.5.6.3-018" "REQ-38331-5.3.5.6.3-019" "REQ-38331-5.3.5.6.3-020"
  "REQ-38331-5.3.5.6.3-021"]
def reconfigureSrb (c : Ctx) (m : SrbMod) : List Action :=
  (if m.reestablishPdcp then srbRekey c m ++ [.reestablishPdcp (.srb m.id)]
   else if m.discardOnPdcp && !c.ltmKeyUpdate then [.discardSdus (.srb m.id)]
   else []) ++
  (if m.pdcpConfig then [.reconfigurePdcp (.srb m.id)] else [])

/-- One entry of the SRB add/mod lists: establishment, DAPS reconfiguration of
the target cell group entity, or ordinary reconfiguration. -/
@[req "REQ-38331-5.3.5.6.3-005" "REQ-38331-5.3.5.6.3-013" "REQ-38331-5.3.5.6.3-022"]
def addModSrb (c : Ctx) (eutra : List (Fin 7)) (s : State) (m : SrbMod) : Step :=
  if m.id ∈ s.srbs then
    if c.dapsConfigured then
      (s, if m.pdcpConfig then [.reconfigureTargetPdcp (.srb m.id)] else [])
    else (s, reconfigureSrb c m)
  else establishSrb c eutra s m

/-! ## DRB release (5.3.5.6.4) -/

/-- The actions that release one DRB of the current configuration. Upper layers
are not told when a bearer with the same `eps-BearerIdentity` is added, by NR
(`adds`) or by E-UTRA (`eutraAdded`). -/
@[req "REQ-38331-5.3.5.6.4-003" "REQ-38331-5.3.5.6.4-004"]
def releaseDrbActions (adds : List DrbMod) (d : Drb) (eutraAdded : List (Fin 16) := []) :
    List Action :=
  [.releasePdcp (.drb d.id)] ++
  (if d.pduSession.isSome then [.sdapReleaseIndication d.id] else []) ++
  (match d.epsBearer with
   | none => []
   | some e =>
     if adds.any (fun m => m.epsBearer = some e) || e ∈ eutraAdded then []
     else [.epsBearerReleased d.id e])

/-- Release the DRBs of `drb-ToReleaseList` that are part of the current
configuration (also used for the DRBs released by full configuration). -/
@[req "REQ-38331-5.3.5.6.4-002" "REQ-38331-5.3.5.6.1-004"]
def releaseDrbs (ids : List (Fin 32)) (adds : List DrbMod) (s : State)
    (eutraAdded : List (Fin 16) := []) : Step :=
  ({ s with drbs := s.drbs.filter (fun d => d.id ∉ ids) },
    (s.drbs.filter (fun d => d.id ∈ ids)).flatMap
      (fun d => releaseDrbActions adds d eutraAdded))

/-! ## DRB addition and reconfiguration (5.3.5.6.5) -/

/-- The user plane security of a newly established DRB: ciphering unless
`cipheringDisabled`, integrity protection when configured. -/
@[req "REQ-38331-5.3.5.6.5-003" "REQ-38331-5.3.5.6.5-004" "REQ-38331-5.3.5.6.5-005"
  "REQ-38331-5.3.5.6.5-006"]
def drbSecurity (c : Ctx) (i : Fin 32) (cipheringDisabled integrity : Bool) : List Action :=
  (if cipheringDisabled then [] else [.setCiphering (.drb i) (keyPath c) c.keyToUse]) ++
  (if integrity then [.setIntegrity (.drb i) (keyPath c) c.keyToUse] else [])

/-- Map the QoS flows of `flows` to DRB `i` of the PDU session `sess`: a QFI
already mapped to another DRB of the same session is released from it. -/
def remapFlows (sess : Option Nat) (i : Fin 32) (flows : List (Fin 64)) (drbs : List Drb) :
    List Drb :=
  drbs.map (fun d =>
    if d.pduSession = sess then
      if d.id = i then { d with flows := d.flows.filter (fun q => q ∉ flows) ++ flows }
      else { d with flows := d.flows.filter (fun q => q ∉ flows) }
    else d)

/-- SDAP entity of a DRB: established when no entity exists for its PDU
session (and then the user plane resources are indicated to upper layers),
configured, and the added QoS flows move to this DRB. -/
@[req "REQ-38331-5.3.5.6.5-007" "REQ-38331-5.3.5.6.5-008" "REQ-38331-5.3.5.6.5-009"]
def applySdap (i : Fin 32) (cfg : SdapCfg) (s : State) : Step :=
  let fresh := cfg.pduSession ∉ s.sdap
  let sdap := if fresh then s.sdap ++ [cfg.pduSession] else s.sdap
  let ind : List Action :=
    if fresh then [.establishSdap cfg.pduSession, .userPlaneEstablished cfg.pduSession] else []
  ({ s with sdap := sdap, drbs := remapFlows (some cfg.pduSession) i cfg.addFlows s.drbs },
    ind ++ [.configureSdap i])

/-- The `eps-BearerIdentity` of a new DRB: associate it when a DRB of NR
(`prior`) or of E-UTRA (`eutraBefore`) already had it before this
reconfiguration, otherwise indicate the establishment to upper layers. -/
@[req "REQ-38331-5.3.5.6.5-010" "REQ-38331-5.3.5.6.5-011"]
def epsActions (prior : List Drb) (m : DrbMod) (eutraBefore : List (Fin 16) := []) :
    List Action :=
  match m.epsBearer with
  | none => []
  | some e =>
    if prior.any (fun d => d.epsBearer = some e) || e ∈ eutraBefore then
      [.associateEpsBearer m.id e]
    else [.epsBearerEstablished m.id e]

/-- DRB establishment (including by full configuration). -/
@[req "REQ-38331-5.3.5.6.5-002" "REQ-38331-5.3.5.6.5-012"]
def establishDrb (c : Ctx) (prior : List Drb) (s : State) (m : DrbMod) : Step :=
  let p := m.pdcp.getD {}
  let d : Drb :=
    { id := m.id, pduSession := m.sdap.map (·.pduSession), epsBearer := m.epsBearer,
      cipheringDisabled := p.cipheringDisabled, integrity := p.integrity }
  let s1 : State := { s with drbs := s.drbs ++ [d] }
  let sd : Step := match m.sdap with
    | some cfg => applySdap m.id cfg s1
    | none => (s1, [])
  (sd.1,
    [.establishPdcp (.drb m.id), .configurePdcp (.drb m.id)] ++
      drbSecurity c m.id p.cipheringDisabled p.integrity ++ sd.2 ++
      epsActions prior m c.eutraEpsBefore ++ (if m.n3c then [.associateN3c (.drb m.id)] else []))

/-- The PDCP re-keying of a DAPS DRB: the target cell group entity gets the new
master key after a `masterKeyUpdate`, otherwise the security configuration of
the source. -/
@[req "REQ-38331-5.3.5.6.5-014" "REQ-38331-5.3.5.6.5-015" "REQ-38331-5.3.5.6.5-016"]
def dapsSecurity (c : Ctx) (d : Drb) : List Action :=
  if !d.daps then []
  else if c.masterKeyUpdate then
    (if d.cipheringDisabled then [] else [.setTargetCiphering (.drb d.id)]) ++
    (if d.integrity then [.setTargetIntegrity (.drb d.id)] else [])
  else [.keepSourceSecurity (.drb d.id)]

/-- Reconfiguration of a DRB configured as DAPS bearer; its SDAP entity is reconfigured only when
the random access to the target cell succeeds. -/
@[req "REQ-38331-5.3.5.6.5-013" "REQ-38331-5.3.5.6.5-017"]
def reconfigureDapsDrb (c : Ctx) (d : Drb) (m : DrbMod) : List Action :=
  if !d.daps then []
  else [.reconfigureTargetPdcp (.drb m.id)] ++ dapsSecurity c d ++
    (if m.sdap.isSome then [.reconfigureSdapAfterRa m.id] else [])

/-- The new keys of a DRB, only with `reestablishPDCP`: ciphering unless
disabled and integrity protection when configured (only for NR and EPC). -/
@[req "REQ-38331-5.3.5.6.5-018" "REQ-38331-5.3.5.6.5-019" "REQ-38331-5.3.5.6.5-020"
  "REQ-38331-5.3.5.6.5-021"]
def drbRekey (c : Ctx) (d : Drb) (m : DrbMod) : List Action :=
  if m.reestablishPdcp then
    (if d.cipheringDisabled then [] else [.setCiphering (.drb d.id) (keyPath c) c.keyToUse]) ++
    (if d.integrity && keyPath c = .nrOrEpc then
      [.setIntegrity (.drb d.id) (keyPath c) c.keyToUse] else [])
  else []

/-- The header compression and UDC continuation indications of `pdcp-Config`,
only with `reestablishPDCP`. -/
@[req "REQ-38331-5.3.5.6.5-022" "REQ-38331-5.3.5.6.5-023" "REQ-38331-5.3.5.6.5-024"
  "REQ-38331-5.3.5.6.5-025"]
def continueIndications (rb : Rb) (reestablish : Bool) (p : Option PdcpCfg) : List Action :=
  match p with
  | none => []
  | some p =>
    if reestablish then
      (if p.continueRohc then [.continueRohc rb] else []) ++
      (if p.continueEhcDl then [.continueEhcDl rb] else []) ++
      (if p.continueEhcUl then [.continueEhcUl rb] else []) ++
      (if p.continueUdc then [.continueUdc rb] else [])
    else []

/-- PDCP actions for a reconfigured DRB that is not a DAPS bearer:
re-establishment (with new keys), or data recovery, then `pdcp-Config`. -/
@[req "REQ-38331-5.3.5.6.5-026" "REQ-38331-5.3.5.6.5-027" "REQ-38331-5.3.5.6.5-028"
  "REQ-38331-5.3.5.6.5-030"]
def reconfigureDrbPdcp (c : Ctx) (d : Drb) (m : DrbMod) : List Action :=
  (if m.reestablishPdcp then
    drbRekey c d m ++ continueIndications (.drb m.id) m.reestablishPdcp m.pdcp ++
      [.reestablishPdcp (.drb m.id)]
   else if m.recoverPdcp then [.recoverData (.drb m.id)] else []) ++
  (if m.pdcp.isSome then [.reconfigurePdcp (.drb m.id)] else []) ++
  (if m.n3c then [.associateN3c (.drb m.id)] else [])

/-- Reconfiguration of an existing DRB. -/
@[req "REQ-38331-5.3.5.6.5-029"]
def reconfigureDrb (c : Ctx) (d : Drb) (s : State) (m : DrbMod) : Step :=
  if d.daps then (s, reconfigureDapsDrb c d m)
  else
    let sd : Step := match m.sdap with
      | some cfg => applySdap m.id cfg s
      | none => (s, [])
    (sd.1, reconfigureDrbPdcp c d m ++ sd.2)

/-- One entry of `drb-ToAddModList`. `prior` is the DRB list before the
reconfiguration. -/
@[req "REQ-38331-5.3.5.6.1-005"]
def addModDrb (c : Ctx) (prior : List Drb) (s : State) (m : DrbMod) : Step :=
  match s.drbs.find? (fun d => d.id = m.id) with
  | some d => reconfigureDrb c d s m
  | none => establishDrb c prior s m

/-! ## Multicast MRBs (5.3.5.6.6, 5.3.5.6.7) -/

/-- Release the listed multicast MRBs that are part of the configuration. -/
@[req "REQ-38331-5.3.5.6.6-002" "REQ-38331-5.3.5.6.1-006"]
def releaseMrbs (ids : List Nat) (s : State) : Step :=
  ({ s with mrbs := s.mrbs.filter (fun m => m.id ∉ ids) },
    (s.mrbs.filter (fun m => m.id ∈ ids)).map (fun m => .releasePdcp (.mrb m.id)))

/-- The `mrb-Identity` of an existing multicast MRB after `mrb-IdentityNew`. -/
@[req "REQ-38331-5.3.5.6.7-002"]
def updateMrbIdentity (s : State) (m : MrbMod) : State :=
  { s with mrbs := s.mrbs.map (fun b =>
      if b.id = m.id then { b with id := m.newId.getD m.id } else b) }

/-- With `reestablishPDCP`: the ROHC and downlink EHC continuation indications
of `pdcp-Config`, then the re-establishment of the PDCP entity. -/
@[req "REQ-38331-5.3.5.6.7-003" "REQ-38331-5.3.5.6.7-004" "REQ-38331-5.3.5.6.7-005"]
def mrbReestablish (id : Nat) (m : MrbMod) : List Action :=
  if m.reestablishPdcp then
    (match m.pdcp with
     | some p =>
       (if p.continueRohc then [.continueRohc (.mrb id)] else []) ++
       (if p.continueEhcDl then [.continueEhcDl (.mrb id)] else [])
     | none => []) ++ [.reestablishPdcp (.mrb id)]
  else []

/-- Data recovery when there is no re-establishment, then the reconfiguration
with a received `pdcp-Config`. -/
@[req "REQ-38331-5.3.5.6.7-006" "REQ-38331-5.3.5.6.7-007"]
def mrbRecoverAndConfigure (id : Nat) (m : MrbMod) : List Action :=
  (if !m.reestablishPdcp && m.recoverPdcp then [.recoverData (.mrb id)] else []) ++
  (if m.pdcp.isSome then [.reconfigurePdcp (.mrb id)] else [])

/-- Reconfiguration of an existing multicast MRB, after a possible change of
`mrb-Identity`. -/
def reconfigureMrb (s : State) (m : MrbMod) : Step :=
  let id := m.newId.getD m.id
  (updateMrbIdentity s m, mrbReestablish id m ++ mrbRecoverAndConfigure id m)

/-- Multicast MRB establishment, with the SDAP entity of its MBS session. -/
@[req "REQ-38331-5.3.5.6.7-008" "REQ-38331-5.3.5.6.7-009" "REQ-38331-5.3.5.6.7-010"
  "REQ-38331-5.3.5.6.7-011"]
def establishMrb (s : State) (m : MrbMod) : Step :=
  let fresh := m.session ∉ s.mbsSdap
  ({ s with mrbs := s.mrbs ++ [⟨m.id, m.session⟩],
            mbsSdap := if fresh then s.mbsSdap ++ [m.session] else s.mbsSdap },
    [.establishPdcp (.mrb m.id), .configurePdcp (.mrb m.id),
      .associateMbsSession (.mrb m.id) m.session] ++
      (if fresh then [.establishMbsSdap m.session, .mbsUserPlaneEstablished m.session] else []))

/-- One entry of `mrb-ToAddModList`. -/
def addModMrb (s : State) (m : MrbMod) : Step :=
  if s.mrbs.any (fun b => b.id = m.id) then reconfigureMrb s m else establishMrb s m

/-! ## The procedure (5.3.5.6.1) -/

/-- Fold a list of configuration entries, concatenating the instructions. -/
def foldSteps {α} (f : State → α → Step) (l : List α) (s : Step) : Step :=
  l.foldl (fun st a => let r := f st.1 a; (r.1, st.2 ++ r.2)) s

/-- The entries of `mrb-ToAddModList`, each in the order of the list. -/
@[req "REQ-38331-5.3.5.6.7-001" "REQ-38331-5.3.5.6.1-007"]
def addModMrbs (l : List MrbMod) (s : Step) : Step := foldSteps addModMrb l s

/-- Release the SDAP entities that are left without any DRB or multicast MRB,
and indicate the release of their user plane resources. -/
@[req "REQ-38331-5.3.5.6.1-008" "REQ-38331-5.3.5.6.1-009"]
def releaseOrphanSdap (s : State) : Step :=
  let used := fun p => s.drbs.any (fun d => d.pduSession = some p)
  let usedMbs := fun p => s.mrbs.any (fun b => b.session = p)
  ({ s with sdap := s.sdap.filter used, mbsSdap := s.mbsSdap.filter usedMbs },
    (s.sdap.filter (fun p => !used p)).flatMap (fun p => [.releaseSdap p, .userPlaneReleased p]) ++
    (s.mbsSdap.filter (fun p => !usedMbs p)).flatMap
      (fun p => [.releaseMbsSdap p, .mbsUserPlaneReleased p]))

/-- Reception of a `RadioBearerConfig` IE (clause 5.3.5.6.1): SRB release, SRB
addition, DRB release, DRB addition, multicast MRB release and addition, then
release of the orphaned SDAP entities. -/
@[req "REQ-38331-5.3.5.6.1-003"]
def apply (c : Ctx) (eutra : List (Fin 7)) (cfg : Config) (s : State) : Step :=
  let r1 := releaseSrbs s cfg.srbRelease
  let r2 := foldSteps (addModSrb c eutra) cfg.srbAddMod (r1.1, r1.2 ++ dapsSrbs c r1.1)
  let d := releaseDrbs cfg.drbRelease cfg.drbAddMod r2.1 c.eutraEpsAdded
  let r3 : Step := (d.1, r2.2 ++ d.2)
  let r4 := foldSteps (addModDrb c s.drbs) cfg.drbAddMod r3
  let m := releaseMrbs cfg.mrbRelease r4.1
  let r5 : Step := (m.1, r4.2 ++ m.2)
  let r6 := addModMrbs cfg.mrbAddMod r5
  let o := releaseOrphanSdap r6.1
  (o.1, r6.2 ++ o.2)

/-! ## Properties -/

/-- Every SDAP entity kept by the procedure still serves a DRB. -/
theorem apply_sdap_served (c : Ctx) (eutra : List (Fin 7)) (cfg : Config) (s : State) :
    ∀ p ∈ (apply c eutra cfg s).1.sdap,
      (apply c eutra cfg s).1.drbs.any (fun d => d.pduSession = some p) = true := by
  intro p hp
  simp only [apply, releaseOrphanSdap, List.mem_filter] at hp ⊢
  exact hp.2

/-- After the release step, no DRB of the release list remains. -/
theorem releaseDrbs_removes (ids : List (Fin 32)) (adds : List DrbMod) (s : State) :
    ∀ d ∈ (releaseDrbs ids adds s).1.drbs, d.id ∉ ids := by
  intro d hd
  simp only [releaseDrbs, List.mem_filter, decide_eq_true_eq] at hd
  exact hd.2

/-- A DRB with `cipheringDisabled` never receives a ciphering configuration,
neither at establishment nor on PDCP re-establishment. -/
theorem no_ciphering_when_disabled (c : Ctx) (d : Drb) (i : Fin 32) (b : Bool)
    (h : d.cipheringDisabled = true) :
    (∀ p k, Action.setCiphering (.drb i) p k ∉ drbSecurity c i true b) ∧
    (∀ (m : DrbMod) p k, Action.setCiphering (.drb d.id) p k ∉ drbRekey c d m) := by
  constructor
  · intro p k; unfold drbSecurity; cases b <;> simp
  · intro m p k; unfold drbRekey; cases m.reestablishPdcp <;> simp [h]

/-- Data recovery and PDCP re-establishment are never both ordered for a DRB. -/
theorem recover_excludes_reestablish (c : Ctx) (d : Drb) (m : DrbMod)
    (h : Action.recoverData (.drb m.id) ∈ reconfigureDrbPdcp c d m) :
    Action.reestablishPdcp (.drb m.id) ∉ reconfigureDrbPdcp c d m := by
  unfold reconfigureDrbPdcp drbRekey continueIndications at h ⊢
  cases hr : m.reestablishPdcp
  · cases m.recoverPdcp <;> cases m.pdcp <;> cases m.n3c <;> simp [hr] at h ⊢
  · exfalso
    revert h
    cases hp : m.pdcp <;> cases m.n3c <;> cases d.cipheringDisabled <;> simp [hr]
    all_goals (cases d.integrity <;> cases keyPath c <;> simp)

/-- A QoS flow of one PDU session is mapped to at most one DRB. -/
def FlowsUnique (drbs : List Drb) : Prop :=
  ∀ d1 ∈ drbs, ∀ d2 ∈ drbs, ∀ q, d1.pduSession = d2.pduSession → q ∈ d1.flows →
    q ∈ d2.flows → d1.id = d2.id

/-- Remapping flows to a DRB keeps every flow on at most one DRB of its PDU
session: the added QFIs are released from the other DRBs of that session. -/
theorem remapFlows_unique (sess : Option Nat) (i : Fin 32) (flows : List (Fin 64))
    (drbs : List Drb) (h : FlowsUnique drbs) : FlowsUnique (remapFlows sess i flows drbs) := by
  intro d1 h1 d2 h2 q hs q1 q2
  simp only [remapFlows, List.mem_map] at h1 h2
  obtain ⟨a, ha, rfl⟩ := h1
  obtain ⟨b, hb, rfl⟩ := h2
  by_cases hsa : a.pduSession = sess
  · by_cases hsb : b.pduSession = sess
    · by_cases hai : a.id = i
      · by_cases hbi : b.id = i
        · simp [hsa, hsb, hai, hbi]
        · simp only [hsa, hsb, hai, hbi, ite_true, ite_false] at hs q1 q2 ⊢
          simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at q1 q2
          rcases q1 with q1 | q1
          · exact absurd (h a ha b hb q (by rw [hsa, hsb]) q1.1 q2.1) (by rw [hai]; exact Ne.symm hbi)
          · exact absurd q1 q2.2
      · by_cases hbi : b.id = i
        · simp only [hsa, hsb, hai, hbi, ite_true, ite_false] at hs q1 q2 ⊢
          simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at q1 q2
          rcases q2 with q2 | q2
          · exact absurd (h a ha b hb q (by rw [hsa, hsb]) q1.1 q2.1) (by rw [hbi]; exact hai)
          · exact absurd q2 q1.2
        · simp only [hsa, hsb, hai, hbi, ite_true, ite_false] at hs q1 q2 ⊢
          simp only [List.mem_filter, decide_eq_true_eq] at q1 q2
          exact h a ha b hb q (by rw [hsa, hsb]) q1.1 q2.1
    · simp only [hsa, hsb, ite_true, ite_false] at hs
      split at hs <;> exact absurd hs.symm hsb
  · by_cases hsb : b.pduSession = sess
    · simp only [hsa, hsb, ite_true, ite_false] at hs
      split at hs <;> exact absurd hs hsa
    · simp only [hsa, hsb, ite_false] at hs q1 q2 ⊢
      exact h a ha b hb q hs q1 q2

/-- A property of the state preserved by every entry of a list is preserved by
`foldSteps`. -/
theorem foldSteps_preserves {α} (P : State → Prop) (f : State → α → Step)
    (hf : ∀ s a, P s → P (f s a).1) (l : List α) (s : Step) (hs : P s.1) :
    P (foldSteps f l s).1 := by
  induction l generalizing s with
  | nil => simpa [foldSteps] using hs
  | cons a l ih =>
    simp only [foldSteps, List.foldl_cons] at ih ⊢
    exact ih _ (hf _ _ hs)

private theorem flowsUnique_snoc (drbs : List Drb) (d : Drb) (hd : d.flows = [])
    (h : FlowsUnique drbs) : FlowsUnique (drbs ++ [d]) := by
  intro d1 h1 d2 h2 q hs q1 q2
  simp only [List.mem_append, List.mem_singleton] at h1 h2
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact h d1 h1 d2 h2 q hs q1 q2
    · simp [hd] at q2
  · simp [hd] at q1

theorem establishDrb_flows_unique (c : Ctx) (prior : List Drb) (s : State) (m : DrbMod)
    (h : FlowsUnique s.drbs) : FlowsUnique (establishDrb c prior s m).1.drbs := by
  unfold establishDrb
  cases m.sdap with
  | none => exact flowsUnique_snoc _ _ rfl h
  | some cfg => exact remapFlows_unique _ _ _ _ (flowsUnique_snoc _ _ rfl h)

theorem addModDrb_flows_unique (c : Ctx) (prior : List Drb) (s : State) (m : DrbMod)
    (h : FlowsUnique s.drbs) : FlowsUnique (addModDrb c prior s m).1.drbs := by
  unfold addModDrb
  split
  · unfold reconfigureDrb
    split
    · exact h
    · cases m.sdap with
      | none => exact h
      | some cfg => exact remapFlows_unique _ _ _ _ h
  · exact establishDrb_flows_unique c prior s m h

/-- The whole procedure keeps every QoS flow of a PDU session on one DRB. -/
theorem apply_flows_unique (c : Ctx) (eutra : List (Fin 7)) (cfg : Config) (s : State)
    (h : FlowsUnique s.drbs) : FlowsUnique (apply c eutra cfg s).1.drbs := by
  have hrel : ∀ (ids : List (Fin 7)) (t : State × List Action),
      (ids.foldl (fun st i => let r := releaseSrb st.1 i; (r.1, st.2 ++ r.2)) t).1.drbs =
        t.1.drbs := by
    intro ids
    induction ids with
    | nil => intro t; rfl
    | cons i ids ih =>
      intro t
      rw [List.foldl_cons, ih]
      simp only [releaseSrb]
      split <;> rfl
  have hsrb : ∀ (s : State) (m : SrbMod), (addModSrb c eutra s m).1.drbs = s.drbs := by
    intro s m
    unfold addModSrb establishSrb
    split
    · split <;> rfl
    · rfl
  have hmrb : ∀ (s : State) (m : MrbMod), (addModMrb s m).1.drbs = s.drbs := by
    intro s m
    unfold addModMrb reconfigureMrb updateMrbIdentity establishMrb
    split <;> rfl
  simp only [apply, addModMrbs, releaseOrphanSdap, releaseMrbs]
  refine foldSteps_preserves (fun t => FlowsUnique t.drbs) _
    (fun t m ht => by rw [hmrb]; exact ht) _ _ ?_
  refine foldSteps_preserves (fun t => FlowsUnique t.drbs) _
    (fun t m ht => addModDrb_flows_unique c s.drbs t m ht) _ _ ?_
  have h2 : FlowsUnique (foldSteps (addModSrb c eutra) cfg.srbAddMod
      ((releaseSrbs s cfg.srbRelease).1,
        (releaseSrbs s cfg.srbRelease).2 ++ dapsSrbs c (releaseSrbs s cfg.srbRelease).1)).1.drbs := by
    refine foldSteps_preserves (fun t => FlowsUnique t.drbs) _
      (fun t m ht => by rw [hsrb]; exact ht) _ _ ?_
    simp only [releaseSrbs, hrel]
    exact h
  intro d1 h1 d2 h2' q hs q1 q2
  simp only [releaseDrbs, List.mem_filter] at h1 h2'
  exact h2 d1 h1.1 d2 h2'.1 q hs q1 q2

/-! ## Executed examples -/

/-- NR context after security activation, master keys. -/
def exCtx : Ctx := ⟨true, false, false, false, false, false, .master, [], []⟩

/-- Establishing DRB 1 of PDU session 5 with flow 9 after SRB2. -/
def exCfg : Config :=
  { srbAddMod := [{ id := 2 }],
    drbAddMod := [{ id := 0, sdap := some ⟨5, [9]⟩, pdcp := some {} }] }

#guard (apply exCtx [] exCfg {}).1.drbs.map (·.flows) = [[9]]
#guard (apply exCtx [] exCfg {}).1.sdap = [5]
-- Releasing that DRB releases the SDAP entity and indicates it upwards.
#guard Action.userPlaneReleased 5 ∈
  (apply exCtx [] { drbRelease := [0] } (apply exCtx [] exCfg {}).1).2
#guard (apply exCtx [] { drbRelease := [0] } (apply exCtx [] exCfg {}).1).1.sdap = []
-- A second DRB of the same session takes flow 9 away from the first.
#guard (apply exCtx [] { drbAddMod := [{ id := 1, sdap := some ⟨5, [9]⟩ }] }
  (apply exCtx [] exCfg {}).1).1.drbs.map (·.flows) = [[], [9]]

end FiveGLean.TS38331.Rbc
