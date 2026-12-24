/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.UeContext.Types

/-!
# The NG-RAN node side of the UE context management procedures (clause 8.3)

`recv` handles a message received from the AMF, `env` an input from the
environment of the node, `expiry` the expiry of the timer `TNGRELOCOverall`.
The node follows the specification for every outcome that it prescribes; every
choice it leaves open is a parameter (`GnbCfg`) or an input (`GnbEnv`).
-/

namespace FiveGLean.TS38413.UeContext

open FiveGLean.ASN1 FiveGLean.Spec FiveGLean.Core

/-- An output of the gNB machine: a message to the AMF or an effect. -/
abbrev GOut := NgMsg ⊕ GnbOut

/-- The result of a handler: new state, timer commands, outputs. -/
abbrev GRes := GnbState × List (TimerCmd Tm) × List GOut

def GnbState.up (s : GnbState) : Bool := s.amfId.isSome && s.ranId.isSome

/-- The identifiers of a message of a procedure initiated by the AMF correspond
to the connection. -/
def GnbState.idsMatch (s : GnbState) (m : NgMsg) : Bool :=
  s.up && m.amfUeId == s.amfId && m.ranUeId == s.ranId

/-- The identifiers of a response to a procedure initiated by the node: the AMF
UE NGAP ID may be the one received in a New AMF UE NGAP ID IE (clause 8.3.4.4). -/
def GnbState.respIdsMatch (s : GnbState) (m : NgMsg) : Bool :=
  s.up && m.ranUeId == s.ranId &&
    (match m.amfUeId with
     | some a => s.amfId == some a || s.oldAmfIds.contains a
     | none => false)

def effOuts (es : List Eff) : List GOut := es.map fun e => .inr (.eff e)

def tr (l : List (Nat × List UInt8)) (i : Nat) : Option (List UInt8) :=
  (l.find? (·.1 == i)).map (·.2)

/-- Reconcile the result of the environment with the PDU sessions requested:
every requested PDU session is reported exactly once, as set up when the
environment reports it as set up and as failed otherwise; the PDU sessions that
were not requested are never reported. `dflt` is the unsuccessful transfer of a
PDU session for which the environment gave none. -/
def reconcile (req : List Nat) (setup failed : List (Nat × List UInt8)) (dflt : List UInt8) :
    List (Nat × List UInt8) × List (Nat × List UInt8) :=
  let ids := req.eraseDups
  ((ids.filter fun i => (tr setup i).isSome).map fun i => (i, (tr setup i).getD []),
   (ids.filter fun i => (tr setup i).isNone).map fun i => (i, (tr failed i).getD dflt))

/-- All the PDU sessions requested are reported as failed. -/
def allFailed (req : List Nat) (failed : List (Nat × List UInt8)) (dflt : List UInt8) :
    List (Nat × List UInt8) :=
  req.eraseDups.map fun i => (i, (tr failed i).getD dflt)

/-! ## Checks of clause 8.3.1.4 -/

/-- The UE capability bit strings that apply to the node: NR for a gNB, E-UTRA
for an ng-eNB: `(encryption, integrity)`. -/
def secCapsOf (cfg : GnbCfg) (m : NgMsg) : Option (Val × Val) :=
  ((m.find? idUESecurityCapabilities).bind Val.secCaps?).map fun (a, b, c, d) =>
    if cfg.isGnb then (a, b) else (c, d)

/-- No allowed encryption algorithm is supported by the UE (plus NEA0). -/
def encMismatch (cfg : GnbCfg) (m : NgMsg) : Bool :=
  match secCapsOf cfg m with
  | some (e, _) => !algMatch cfg.allowedEnc e
  | none => false

/-- No allowed integrity protection algorithm is supported by the UE (plus NIA0). -/
def intMismatch (cfg : GnbCfg) (m : NgMsg) : Bool :=
  match secCapsOf cfg m with
  | some (_, i) => !algMatch cfg.allowedInt i
  | none => false

/-- The UE Security Capabilities contain only the null integrity algorithm and
the node allows it: it is taken into use and the received keys are ignored. -/
def nullIntegrityApplies (cfg : GnbCfg) (m : NgMsg) : Bool :=
  match secCapsOf cfg m with
  | some (_, i) => (algsOf i).isEmpty && cfg.allowedInt.contains 0
  | none => false

/-- The Partially Allowed NSSAI of a message is inconsistent with its Allowed NSSAI. -/
def nssaiBad (m : NgMsg) : Bool :=
  match m.find? idPartiallyAllowedNSSAI with
  | some p => partialNssaiInvalid ((m.find? idAllowedNSSAI).getD (.seqOf [])) p
  | none => false

/-! ## Trace activation and MDT (clauses 8.3.1.2 and 8.3.1.4) -/

def nodeK (n : String) : Key := .node n

/-- The effects of a Trace Activation IE. -/
def traceEffects (cfg : GnbCfg) (tv : TraceView) : List Eff :=
  if !(tv.present && cfg.params.supports (.top idTraceActivation)) then []
  else
    [Eff.use (.top idTraceActivation)] ++
    (match tv.mdtActivation with
     | some 2 => [Eff.use (nodeK "trace-session"), Eff.use (nodeK "mdt-session")]
     | some 0 | some 1 =>
       [Eff.use (nodeK "mdt-session"), Eff.ignore (nodeK "interfaces-to-trace"),
        Eff.ignore (nodeK "trace-depth")]
     | _ => []) ++
    (if tv.locationInfo then [Eff.use (nodeK "mdt-location-information")] else []) ++
    (if tv.sigPlmnList && cfg.params.mayUse (nodeK "mdt-signalling-plmn-list")
     then [Eff.use (nodeK "mdt-signalling-plmn-list")] else []) ++
    (if tv.bluetooth then [Eff.use (nodeK "mdt-bluetooth")] else []) ++
    (if tv.wlan then [Eff.use (nodeK "mdt-wlan")] else []) ++
    (if tv.sensor then [Eff.use (nodeK "mdt-sensor")] else []) ++
    (if tv.mnOnly then [Eff.use (nodeK "mn-only-mdt")] else []) ++
    (if tv.pniNpnAreaScope && cfg.params.supports (nodeK "pni-npn-area-scope") then
       (if tv.areaScopePniNpnBased then
          [Eff.use (nodeK "area-scope-of-mdt"), Eff.ignore (nodeK "pni-npn-area-scope")]
        else [Eff.use (nodeK "pni-npn-area-scope"), Eff.use (nodeK "area-scope-pni-npn-only")])
     else []) ++
    (if tv.netSliceAreaScope && cfg.params.supports (nodeK "network-slice-area-scope") then
       (if tv.mdtActivation == some 1 then [Eff.ignore (nodeK "network-slice-area-scope")]
        else [Eff.use (nodeK "network-slice-area-scope"),
              Eff.use (nodeK "area-scope-network-slice-only")])
     else [])

/-- The MDT configuration of a Trace Activation IE is present as required for
the kind of node: at least the NR one for a gNB, the E-UTRA one for an ng-eNB. -/
def traceWellFormed (isGnb : Bool) (tv : TraceView) : Bool :=
  !tv.mdtConfig || (if isGnb then tv.mdtConfigNr else tv.mdtConfigEutra)

/-! ## Initial Context Setup (clause 8.3.1) -/

/-- The report mode requested by an RRC Inactive Transition Report Request IE. -/
def reportOfIcs (cfg : GnbCfg) (m : NgMsg) : Option ReportReq :=
  if cfg.params.supports (.top idRRCInactiveTransitionReportRequest) then
    match (m.find? idRRCInactiveTransitionReportRequest).bind Val.toReportReq? with
    | some .subsequent => some .subsequent
    | _ => none
  else none

/-- The CE-mode-B Restricted IE is stored when supported and neither the Enhanced
Coverage Restriction IE of the message nor the one held is "restricted". -/
def applyCeModeB (cfg : GnbCfg) (m : NgMsg) (st : Store) : Store × List Eff :=
  match m.find? idCEmodeBrestricted with
  | some v =>
    let restricted := ((m.find? idEnhancedCoverageRestriction).map Val.isRestricted).getD false ||
      ((st.get? (.top idEnhancedCoverageRestriction)).map Val.isRestricted).getD false
    if cfg.params.supports (.top idCEmodeBrestricted) && !restricted then
      (st.put (.top idCEmodeBrestricted) v, [Eff.use (.top idCEmodeBrestricted)])
    else (st, [])
  | none => (st, [])

/-- Marker in the UE context: the UE Radio Capability for Paging received at the context setup
is incomplete, and the indication to the AMF has to carry the completed one. -/
def pagingCapOwedKey : Key := nodeK "paging-capability-owed"

/-- Accept an INITIAL CONTEXT SETUP REQUEST. What the node already holds in the UE context (for
example from a CONNECTION ESTABLISHMENT INDICATION) is kept and consulted. -/
@[req "REQ-38413-8.3.1.2-002" "REQ-38413-8.3.1.2-004" "REQ-38413-8.3.1.2-012"
  "REQ-38413-8.3.1.2-014" "REQ-38413-8.3.1.2-016" "REQ-38413-8.3.1.2-018"
  "REQ-38413-8.3.1.2-019" "REQ-38413-8.3.1.2-021" "REQ-38413-8.3.1.2-030"
  "REQ-38413-8.3.1.2-031" "REQ-38413-8.3.1.2-050" "REQ-38413-8.3.1.2-060"
  "REQ-38413-8.3.1.2-061" "REQ-38413-8.3.1.2-063"
  "REQ-38413-8.3.1.2-066" "REQ-38413-8.3.1.2-069"
  "REQ-38413-8.3.1.4-005" "REQ-38413-8.3.1.4-006"]
def icsAccept (cfg : GnbCfg) (s : GnbState) (m : NgMsg) (a r : Nat) : GnbState × List GnbOut :=
  let req := ((m.find? idPDUSessionResourceSetupListCxtReq).map pduIds).getD []
  let held := (s.ctx.map (·.store)).getD []
  let (st, effs) := applyRules cfg.params icsRules m held
  let nullInt := nullIntegrityApplies cfg m
  let keyV := m.find? idSecurityKey
  let st1 := match keyV with
    | some v => if nullInt then st else st.put (.top idSecurityKey) v
    | none => st
  let (st2, ceEffs) := applyCeModeB cfg m st1
  let keyInUse := keyV.isSome && !nullInt && cfg.activateSecurity
  let capNeeded := !(m.has idUERadioCapability) && !(m.has idUERadioCapabilityID) &&
    cfg.params.supports (nodeK "ue-radio-capability-request")
  -- the UE Radio Capability for Paging, at the top level or inside the Core Network
  -- Assistance Information for RRC INACTIVE (8.3.1.2-030): check and update it
  let pagingUpdate :=
    ((m.has idUERadioCapabilityForPaging && cfg.params.supports (.top idUERadioCapabilityForPaging)) ||
     ((cnaiPagingCapKey.find? m).isSome && cfg.params.supportsKey cnaiPagingCapKey)) &&
    !(cfg.views.pagingCapComplete m)
  let st3 := if pagingUpdate then st2.put pagingCapOwedKey .null else st2
  let ctx : UeCtx :=
    { store := st3, rrc := .connected, report := reportOfIcs cfg m,
      nullIntegrity := nullInt, keyInUse := keyInUse,
      restricted := m.has idMobilityRestrictionList && !(cfg.views.arpExempt m),
      cagAllowed := cfg.views.allowedPniNpn m, pdus := [] }
  let outs : List GnbOut :=
    (match m.find? idNASPDU with | some v => [.passNas v] | none => []) ++
    (if nullInt then [.takeNullIntegrity]
     else if keyInUse then [.takeKeyIntoUse] else []) ++
    (effs ++ ceEffs ++ traceEffects cfg (cfg.views.traceView m)).map GnbOut.eff ++
    (if m.has idPDUSessionResourceSetupListCxtReq then [.attemptPduSetup req] else []) ++
    (if pagingUpdate then [.computePagingCap] else []) ++
    (if capNeeded then [.requestUeRadioCap] else [])
  ({ s with amfId := some a, ranId := some r, ctx := some ctx, ics := some req,
            awaitRadioCap := capNeeded || pagingUpdate },
   outs)

/-- Receive an INITIAL CONTEXT SETUP REQUEST. -/
@[req "REQ-38413-8.3.1.2-002" "REQ-38413-8.3.1.2-066"
  "REQ-38413-8.3.1.3-002" "REQ-38413-8.3.1.4-001" "REQ-38413-8.3.1.4-002"
  "REQ-38413-8.3.1.4-003" "REQ-38413-8.3.1.4-004"]
def recvIcs (cfg : GnbCfg) (s : GnbState) (m : NgMsg) : GRes :=
  match m.amfUeId, m.ranUeId with
  | some a, some r =>
    let req := ((m.find? idPDUSessionResourceSetupListCxtReq).map pduIds).getD []
    let s1 := { s with amfId := some a, ranId := some r }
    let fail (c : Cause) : GRes :=
      ({ s1 with ics := none },
       [], [.inl (icsFailure a r (allFailed req [] (cfg.unsuccessfulTransfer c)) c)])
    if s.ics.isSome || s.relCmd then
      -- Logical error (clause 10.4): the message is not compatible with the state.
      let c : Cause := .protocol .messageNotCompatibleWithReceiverState
      (s, [], [.inl (icsFailure a r (allFailed req [] (cfg.unsuccessfulTransfer c)) c)])
    else if encMismatch cfg m || intMismatch cfg m then fail causeAlgorithmsNotSupported
    else if nssaiBad m then fail cfg.nssaiCause
    else
      let res := icsAccept cfg s m a r
      (res.1, [], res.2.map Sum.inr)
  | _, _ => (s, [], [.inr (.protocolError (.protocol .semanticError))])

/-- The result of the setup of the UE context and PDU session resources. -/
@[req "REQ-38413-8.3.1.2-008" "REQ-38413-8.3.1.3-001"
  "REQ-38413-8.3.1.3-002"]
def icsResultStep (cfg : GnbCfg) (s : GnbState) (r : IcsResult) : GRes :=
  match s.ics, s.amfId, s.ranId with
  | some req, some a, some rn =>
    if r.ok then
      -- a PDU Session ID listed more than once is reported as failed (8.2.1.4)
      let dups := (req.filter fun i => decide (req.count i > 1)).map fun i =>
        (i, cfg.unsuccessfulTransfer (.radioNetwork 28))
      let (ok, ko) := reconcile req (r.setup.filter fun p => decide (req.count p.1 ≤ 1))
        (dups ++ r.failed) (cfg.unsuccessfulTransfer (.radioNetwork 0))
      ({ s with ics := none, ctx := s.ctx.map fun c => { c with pdus := ok.map (·.1) } },
       [], [.inl (icsResponse a rn ok ko)])
    else
      ({ s with ics := none, ctx := none, awaitRadioCap := false }, [],
       [.inl (icsFailure a rn (allFailed req r.failed (cfg.unsuccessfulTransfer r.cause)) r.cause)])
  | _, _, _ => (s, [], [.inr (.notApplicable "initial context setup result")])

/-! ## UE Context Release Request and Command (clauses 8.3.2 and 8.3.3) -/

/-- The NG-RAN node requests the release of the UE-associated logical NG-connection. -/
@[req "REQ-38413-8.3.2.2-001" "REQ-38413-8.3.2.2-006"]
def requestReleaseStep (s : GnbState) (cause : Cause) (pdus : List (Nat × List UInt8)) (gw : Bool)
    (pscell : Option Val) : GRes :=
  match s.amfId, s.ranId with
  | some a, some r =>
    if s.relReq || s.relCmd then (s, [], [.inr (.notApplicable "release request")])
    else
      let ctx := s.ctx.map fun c =>
        match pscell with
        | some v => { c with store := c.store.put (.node "PSCell") v }
        | none => c
      ({ s with relReq := true, ctx := ctx }, [], [.inl (releaseRequest a r pdus cause gw)])
  | _, _ => (s, [], [.inr (.notApplicable "release request")])

/-- Receive a UE CONTEXT RELEASE COMMAND. -/
@[req "REQ-38413-8.3.3.2-002"]
def recvRelCmd (s : GnbState) (m : NgMsg) : GRes :=
  let ok := match (m.find? idUENGAPIDs).bind Val.toUeIds? with
    | some (.pair a r) => s.up && s.amfId == some a && s.ranId == some r
    | some (.amfOnly a) => s.up && s.amfId == some a
    | none => false
  if ok then
    ({ s with relCmd := true, relReq := false, ics := none, mod := none,
              suspendReq := false, resumeReq := false, mtReq := false },
     [.stop .ngRelocOverall], [.inr .releaseAll])
  else (s, [], [.inr (.protocolError (.radioNetwork 14))])

/-- All resources are released: send the UE CONTEXT RELEASE COMPLETE and forget
the UE. -/
@[req "REQ-38413-8.3.3.2-002"]
def releaseDoneStep (s : GnbState) (extra : List NgIE) : GRes :=
  match s.amfId, s.ranId with
  | some a, some r =>
    if s.relCmd then ({}, [.stop .ngRelocOverall], [.inl (releaseComplete a r extra)])
    else (s, [], [.inr (.notApplicable "release complete")])
  | _, _ => (s, [], [.inr (.notApplicable "release complete")])

/-- Expiry of `TNGRELOCOverall` before a UE Context Release procedure was
initiated: the node requests the release of the UE context (clause 8.3.3.4).
The reading is the parameter `relocExpiryReading` (AMB-6401): `requestIfNone` sends no second
request while one is unanswered, `requestAlways` only stays silent after a UE CONTEXT RELEASE
COMMAND. -/
@[req "REQ-38413-8.3.3.4-001" "REQ-38413-8.3.2.2-001"]
def relocExpiry (cfg : GnbCfg) (s : GnbState) : GRes :=
  match s.amfId, s.ranId with
  | some a, some r =>
    if s.relCmd || (cfg.relocExpiryReading == .requestIfNone && s.relReq) then (s, [], [])
    else ({ s with relReq := true }, [], [.inl (releaseRequest a r [] causeNgRelocOverallExpiry false)])
  | _, _ => (s, [], [])

/-- The UE returned before the release command and before the expiry. -/
@[req "REQ-38413-8.3.3.4-002"]
def ueReturnedStep (tc : TCtx Tm) (s : GnbState) : GRes :=
  if tc.timers.isRunning .ngRelocOverall && !s.relCmd then
    (s, [.stop .ngRelocOverall], [.inr .continueServing])
  else (s, [], [.inr (.notApplicable "UE returned")])

/-! ## UE Context Modification (clause 8.3.4) -/

/-- The mode of the RRC Inactive transition reporting after a modification. -/
def reportOfMod (cfg : GnbCfg) (c : UeCtx) (m : NgMsg) : Option ReportReq :=
  if cfg.params.supports (.top idRRCInactiveTransitionReportRequest) then
    match (m.find? idRRCInactiveTransitionReportRequest).bind Val.toReportReq? with
    | some .subsequent => some .subsequent
    | some .single => if c.rrc == .inactive then some .single else none
    | some .cancel => none
    | none => c.report
  else c.report

/-- Receive a UE CONTEXT MODIFICATION REQUEST: the update is executed by the
lower layers and its result is reported by `modResult`. -/
@[req "REQ-38413-8.3.4.2-029" "REQ-38413-8.3.4.4-001"]
def recvMod (_cfg : GnbCfg) (s : GnbState) (m : NgMsg) : GRes :=
  if !s.idsMatch m && !(s.up && m.ranUeId == s.ranId && (m.amfUeId.map s.oldAmfIds.contains).getD false)
  then (s, [], [.inr (.protocolError (.radioNetwork 14))])
  else if s.mod.isSome || s.ctx.isNone || s.relCmd then
    match s.amfId, s.ranId with
    | some a, some r =>
      (s, [], [.inl (modFailure a r (.protocol .messageNotCompatibleWithReceiverState))])
    | _, _ => (s, [], [])
  else
    match (m.find? idNewAMFUENGAPID) with
    | some (.int n) =>
      if 0 ≤ n then
        ({ s with mod := some m, amfId := some n.toNat,
                  oldAmfIds := (s.amfId.toList ++ s.oldAmfIds) },
         [], [.inr (.eff (.use (.top idNewAMFUENGAPID)))])
      else ({ s with mod := some m }, [], [])
    | _ => ({ s with mod := some m }, [], [])

/-- The result of the UE context modification. -/
@[req "REQ-38413-8.3.4.2-025" "REQ-38413-8.3.4.2-026" "REQ-38413-8.3.4.2-027"
  "REQ-38413-8.3.4.3-001" "REQ-38413-8.3.4.3-002"]
def modResultStep (cfg : GnbCfg) (s : GnbState) (r : ModResult) : GRes :=
  match s.mod, s.ctx, s.amfId, s.ranId with
  | some m, some c, some a, some rn =>
    if r.ok then
      let (st, effs) := applyRules cfg.params modRules m c.store
      let reqIe := m.has idRRCInactiveTransitionReportRequest &&
        cfg.params.supports (.top idRRCInactiveTransitionReportRequest)
      let c' := { c with store := deactivateQmc cfg.params m st, report := reportOfMod cfg c m }
      let resp := modResponse a rn (if reqIe then some c.rrc else none) (if reqIe then r.uli else none)
      ({ s with mod := none, ctx := some c' }, [], effOuts effs ++ [.inl resp])
    else
      -- "Old AMF UE NGAP ID" exists only when the request carried a New AMF UE NGAP ID
      let id := if cfg.failureUsesOldAmfId && m.has idNewAMFUENGAPID
        then (s.oldAmfIds.head?.getD a) else a
      ({ s with mod := none }, [], [.inl (modFailure id rn r.cause)])
  | _, _, _, _ => (s, [], [.inr (.notApplicable "modification result")])

/-! ## RRC Inactive Transition Report (clause 8.3.5) -/

/-- A change of the RRC state of the UE. -/
@[req "REQ-38413-8.3.1.2-067" "REQ-38413-8.3.4.2-073" "REQ-38413-8.3.4.2-074"]
def rrcStateStep (s : GnbState) (st : RrcState) (uli : Val) : GRes :=
  match s.ctx, s.amfId, s.ranId with
  | some c, some a, some r =>
    let entersOrLeaves := (c.rrc != .inactive && st == .inactive) ||
      (c.rrc == .inactive && st != .inactive)
    let send : Bool := match c.report with
      | some .subsequent => entersOrLeaves
      | some .single => c.rrc == .inactive && st == .connected
      | _ => false
    let report' := match c.report with
      | some .single => if send then none else some .single
      | x => x
    ({ s with ctx := some { c with rrc := st, report := report' } }, [],
     if send then [.inl (rrcReport a r st uli)] else [])
  | _, _, _ => (s, [], [.inr (.notApplicable "RRC state change")])

/-! ## Connection Establishment Indication (clause 8.3.6) -/

/-- Receive a CONNECTION ESTABLISHMENT INDICATION. -/
@[req "REQ-38413-8.3.6.2-003" "REQ-38413-8.3.6.2-009" "REQ-38413-8.3.6.2-012"
  "REQ-38413-8.3.6.2-017" "REQ-38413-8.3.6.3-001" "REQ-38413-8.3.6.3-002"]
def recvCei (cfg : GnbCfg) (s : GnbState) (m : NgMsg) : GRes :=
  match m.amfUeId, m.ranUeId with
  | some a, some r =>
    if s.ranCpReq && !(m.has idDLCPSecurityInformation) then
      -- authentication failed: fail the RRC re-establishment, release locally
      ({}, [], [.inr .failRrcReestablishment, .inr .localRelease])
    else if nssaiBad m then
      (s, [], [.inr (.procedureFailed .connectionEstablishmentIndication cfg.nssaiCause)])
    else
      let c0 := s.ctx.getD {}
      let (st, effs) := applyRules cfg.params (connEstRulesFor cfg.rangingCei) m c0.store
      let (st2, ceEffs) := applyCeModeB cfg m st
      let capNeeded := !(m.has idUERadioCapability) && !(m.has idUERadioCapabilityID) &&
        cfg.params.supports (nodeK "ue-radio-capability-request")
      let endNoMore := match m.find? idEndIndication with | some (.enum 0) => true | _ => c0.noFurtherNas
      let c1 := { c0 with store := st2, noFurtherNas := endNoMore }
      ({ s with amfId := some a, ranId := some r, ctx := some c1, ranCpReq := false,
                awaitRadioCap := s.awaitRadioCap || capNeeded },
       [],
       effOuts (effs ++ ceEffs) ++
       (match m.find? idDLCPSecurityInformation with
        | some v => [.inr (.forwardDlCpSecurity v)] | none => []) ++
       (if capNeeded then [.inr .requestUeRadioCap] else []))
  | _, _ => (s, [], [.inr (.protocolError (.protocol .semanticError))])

/-- The paging capability of the context setup is still to be sent to the AMF. -/
def pagingCapOwed (s : GnbState) : Bool :=
  (s.ctx.bind fun c => c.store.get? pagingCapOwedKey).isSome

/-- The UE radio capability is received from the lower layer: send it to the AMF. When the
INITIAL CONTEXT SETUP REQUEST carried an incomplete UE Radio Capability for Paging (and the node
supports it, see `icsAccept`), the indication is only sent with the capability for paging that the
node has completed. -/
@[req "REQ-38413-8.3.1.2-068"]
def ueRadioCapStep (s : GnbState) (cap : Val) (forPaging : Option Val) : GRes :=
  match s.amfId, s.ranId with
  | some a, some r =>
    if s.awaitRadioCap && !(pagingCapOwed s && forPaging.isNone) then
      ({ s with
          awaitRadioCap := false
          ctx := s.ctx.map fun c => { c with store := c.store.drop pagingCapOwedKey } },
       [], [.inl (radioCapInfoIndication a r cap forPaging)])
    else (s, [], [.inr (.notApplicable "UE radio capability")])
  | _, _ => (s, [], [.inr (.notApplicable "UE radio capability")])

/-! ## AMF CP Relocation Indication (clause 8.3.7) -/

@[req "REQ-38413-8.3.7.2-001" "REQ-38413-8.3.7.2-002"]
def recvAmfCpReloc (cfg : GnbCfg) (s : GnbState) (m : NgMsg) : GRes :=
  if !s.idsMatch m then (s, [], [.inr (.protocolError (.radioNetwork 14))])
  else
    let c0 := s.ctx.getD {}
    let (st, effs) := applyRules cfg.params amfCpRelocRules m c0.store
    ({ s with ctx := some { c0 with store := st, nasDelivery := false } }, [],
     [.inr .terminateNasDelivery] ++ effOuts effs ++
     (if cfg.reportNonDelivery then [.inr .initiateNasNonDelivery] else []))

/-! ## RAN CP Relocation Indication (clause 8.3.8) -/

def ranCpRelocStep (s : GnbState) (ran : Nat) (stmsi cgi tai ulcp : Val) : GRes :=
  if s.up || s.ranCpReq then (s, [], [.inr (.notApplicable "RAN CP relocation")])
  else ({ s with ranId := some ran, ranCpReq := true }, [], [.inl (ranCpRelocation ran stmsi cgi tai ulcp)])

/-! ## Retrieve UE Information and UE Information Transfer (clauses 8.3.9 and 8.3.10) -/

def retrieveUeInfoStep (s : GnbState) (stmsi : Val) : GRes :=
  if s.retrieveReq then (s, [], [.inr (.notApplicable "retrieve UE information")])
  else ({ s with retrieveReq := true }, [], [.inl (retrieveUeInfo stmsi)])

@[req "REQ-38413-8.3.10.3-001" "REQ-38413-8.3.10.3-002"]
def recvUeInfo (cfg : GnbCfg) (s : GnbState) (m : NgMsg) : GRes :=
  if nssaiBad m then
    (s, [], [.inr (.procedureFailed .ueInformationTransfer cfg.nssaiCause)])
  else
    let c0 := s.ctx.getD {}
    let (st, effs) := applyRules cfg.params ueInfoRules m c0.store
    ({ s with ctx := some { c0 with store := st }, retrieveReq := false }, [], effOuts effs)

/-! ## UE Context Suspend and Resume (clauses 8.3.11 and 8.3.12) -/

def suspendStep (s : GnbState) (extra : List NgIE) : GRes :=
  match s.ctx, s.amfId, s.ranId with
  | some c, some a, some r =>
    if s.suspendReq || s.resumeReq || c.suspended || s.relCmd then
      (s, [], [.inr (.notApplicable "suspend")])
    else ({ s with suspendReq := true }, [], [.inl (suspendRequest a r extra)])
  | _, _, _ => (s, [], [.inr (.notApplicable "suspend")])

/-- The security context received in a response is stored; unused stored {NH, NCC}
are removed. -/
def storeSecCtx (c : UeCtx) (m : NgMsg) : UeCtx :=
  match m.find? idSecurityContext with
  | some v => { c with store := (c.store.put (.top idSecurityContext) v).drop (nodeK "NH-NCC") }
  | none => c

@[req "REQ-38413-8.3.11.2-002" "REQ-38413-8.3.11.2-005"]
def recvSuspendResp (s : GnbState) (m : NgMsg) : GRes :=
  match s.ctx with
  | some c =>
    if s.suspendReq && s.respIdsMatch m then
      ({ s with suspendReq := false, ctx := some { storeSecCtx c m with suspended := true } },
       [], [.inr .suspendCtx, .inr .sendToIdle])
    else (s, [], [.inr (.protocolError (.protocol .messageNotCompatibleWithReceiverState))])
  | none => (s, [], [.inr (.protocolError (.protocol .messageNotCompatibleWithReceiverState))])

def recvSuspendFail (s : GnbState) (m : NgMsg) : GRes :=
  if s.suspendReq && s.respIdsMatch m then
    ({ s with suspendReq := false }, [],
     [.inr (.refused .ueContextSuspend (((m.find? idCause).bind Val.toCause?).getD (.radioNetwork 0)))])
  else (s, [], [.inr (.protocolError (.protocol .messageNotCompatibleWithReceiverState))])

/-- The PDU sessions the node admits on resume (AMB-6402). `flowLevel`: those of `adm.admit`;
`sessionLevel`: those of `adm.admit` none of whose QoS flows failed. -/
def resumeAdmits (cfg : GnbCfg) (adm : ResumeAdmission) (i : Nat) : Bool :=
  adm.admit.contains i &&
    !(cfg.qosResume == .sessionLevel && adm.qosFailed.any fun q => q.1 == i && !q.2.1.isEmpty)

/-- The `UE Context Resume Request Transfer` of one PDU session: its `QoS Flow Failed to Resume
List` holds the QoS flows, each with a cause, that the node cannot admit. -/
def resumeRequestTransfer (failed : List (Nat × Cause)) : Val :=
  .seq [if failed.isEmpty then none else
          some (.seqOf (failed.map fun q => .seq [some (.int (q.1 : Int)), some q.2.toVal, none] [])),
        none] []

/-- The UE CONTEXT RESUME REQUEST. The suspended PDU sessions held in the UE context
(`UeCtx.pdus`) are split by the admission decision of the node (`ResumeAdmission`):
those it cannot admit are indicated, with a cause, in the `PDU Session Resource
Failed to Resume List` (8.3.12.2-001), and the admitted ones are listed in the
`PDU Session Resource Resume List` with the `UE Context Resume Request Transfer`
that carries the `QoS Flow Failed to Resume List` of the QoS flows the node cannot
admit (8.3.12.2-002). The node releases the resources of each PDU session and QoS
flow failed to resume (8.3.12.2-006). The two lists are always the ones derived
from the decision: the `extra` IEs never carry them. -/
@[req "REQ-38413-8.3.12.2-001" "REQ-38413-8.3.12.2-002" "REQ-38413-8.3.12.2-006"]
def resumeStep (cfg : GnbCfg) (s : GnbState) (cause : Val) (adm : ResumeAdmission)
    (extra : List NgIE) : GRes :=
  match s.ctx, s.amfId, s.ranId with
  | some c, some a, some r =>
    if s.suspendReq || s.resumeReq || !c.suspended || s.relCmd then
      (s, [], [.inr (.notApplicable "resume")])
    else
      let canAdmit := resumeAdmits cfg adm
      let admitted := c.pdus.filter canAdmit
      let failed := c.pdus.filter fun i => !canAdmit i
      let resumeList := admitted.map fun i =>
        (i, adm.encodeTransfer (resumeRequestTransfer
          ((adm.qosFailed.filter (·.1 == i)).flatMap fun q => q.2.1.map (·, q.2.2))))
      let qosRel := adm.qosFailed.filter fun q => admitted.contains q.1 && !q.2.1.isEmpty
      let lists : List NgIE :=
        (if resumeList.isEmpty then [] else
          [ie idPDUSessionResourceResumeListRESReq .reject (pduList resumeList)]) ++
        (if failed.isEmpty then [] else
          [ie idPDUSessionResourceFailedToResumeListRESReq .reject
            (pduCauseList (failed.map fun i => (i, adm.cause)))])
      let others := extra.filter fun ie =>
        ie.id != idPDUSessionResourceResumeListRESReq && ie.id != idPDUSessionResourceFailedToResumeListRESReq
      let c1 := { c with pdus := admitted }
      ({ s with resumeReq := true, ctx := some c1 }, [],
       [.inl (resumeRequest a r cause (lists ++ others))] ++
       (if failed.isEmpty then [] else [.inr (.releasePduResources failed)]) ++
       qosRel.map fun q => .inr (.releaseQosFlows q.1 q.2.1))
  | _, _, _ => (s, [], [.inr (.notApplicable "resume")])

@[req "REQ-38413-8.3.12.2-006" "REQ-38413-8.3.12.2-007" "REQ-38413-8.3.12.2-009"
  "REQ-38413-8.3.12.2-012"]
def recvResumeResp (cfg : GnbCfg) (s : GnbState) (m : NgMsg) : GRes :=
  match s.ctx with
  | some c =>
    if s.resumeReq && s.respIdsMatch m then
      let failedIds := ((m.find? idPDUSessionResourceFailedToResumeListRESRes).map pduIds).getD []
      let suspendAgain := m.has idSuspendResponseIndication
      let c1 := storeSecCtx c m
      let c2 := { c1 with suspended := suspendAgain,
                          pdus := c1.pdus.filter fun i => !failedIds.contains i }
      let qosRel := (cfg.views.resumeRespQosFailed m).filter fun q =>
        !q.2.isEmpty && !failedIds.contains q.1
      let ect := if cfg.params.supports (.top idExtendedConnectedTime) && m.has idExtendedConnectedTime
        then [Eff.use (.top idExtendedConnectedTime)] else []
      ({ s with resumeReq := false, ctx := some c2 }, [],
       (if failedIds.isEmpty then [] else [.inr (.releasePduResources failedIds)]) ++
       qosRel.map (fun q => .inr (.releaseQosFlows q.1 q.2)) ++
       effOuts ect ++
       (if suspendAgain then [.inr .suspendCtx, .inr .sendToIdle] else []))
    else (s, [], [.inr (.protocolError (.protocol .messageNotCompatibleWithReceiverState))])
  | none => (s, [], [.inr (.protocolError (.protocol .messageNotCompatibleWithReceiverState))])

@[req "REQ-38413-8.3.12.3-001"]
def recvResumeFail (s : GnbState) (m : NgMsg) : GRes :=
  if s.resumeReq && s.respIdsMatch m then
    ({}, [.stop .ngRelocOverall], [.inr .releaseRrc, .inr .releaseAll])
  else (s, [], [.inr (.protocolError (.protocol .messageNotCompatibleWithReceiverState))])

/-! ## MT Communication Handling (clause 8.3.13) -/

def mtStep (s : GnbState) (act : FiveGAction) (payload : Val) (pdus : List (Nat × List UInt8)) : GRes :=
  match s.ctx, s.amfId, s.ranId with
  | some _, some a, some r =>
    if s.mtReq || s.relCmd then (s, [], [.inr (.notApplicable "MT communication handling")])
    else ({ s with mtReq := true }, [], [.inl (mtRequest a r act pdus payload)])
  | _, _, _ => (s, [], [.inr (.notApplicable "MT communication handling")])

def recvMtResp (s : GnbState) (m : NgMsg) : GRes :=
  if s.mtReq && s.respIdsMatch m then
    ({ s with mtReq := false }, [], [.inr (.confirmed .mtCommunicationHandling)])
  else (s, [], [.inr (.protocolError (.protocol .messageNotCompatibleWithReceiverState))])

def recvMtFail (s : GnbState) (m : NgMsg) : GRes :=
  if s.mtReq && s.respIdsMatch m then
    ({ s with mtReq := false }, [],
     [.inr (.refused .mtCommunicationHandling (((m.find? idCause).bind Val.toCause?).getD (.radioNetwork 0)))])
  else (s, [], [.inr (.protocolError (.protocol .messageNotCompatibleWithReceiverState))])

/-! ## RAN Paging (clause 8.3.14) -/

@[req "REQ-38413-8.3.14.2-001" "REQ-38413-8.3.14.2-002" "REQ-38413-8.3.14.2-003"]
def recvRanPaging (cfg : GnbCfg) (s : GnbState) (m : NgMsg) : GRes :=
  match s.ctx with
  | some c =>
    if s.up && c.rrc == .inactive && !c.suspended then
      let pol := if cfg.params.supports (.top idPagingPolicyDifferentiation)
        then m.find? idPagingPolicyDifferentiation else none
      let dl := if cfg.params.supports (.top idDLSignalling) then m.find? idDLSignalling else none
      (s, [], [.inr (.ranPaging pol dl)])
    else (s, [], [.inr .ranPagingNotApplicable])
  | none => (s, [], [.inr .ranPagingNotApplicable])

/-! ## Dispatch -/

/-- Receive a message from the AMF. -/
def gnbRecv (cfg : GnbCfg) (s : GnbState) (m : NgMsg) : GRes :=
  match m.ep, m.kind with
  | .initialContextSetup, .initiating => recvIcs cfg s m
  | .ueContextRelease, .initiating => recvRelCmd s m
  | .ueContextModification, .initiating => recvMod cfg s m
  | .connectionEstablishmentIndication, .initiating => recvCei cfg s m
  | .amfcpRelocationIndication, .initiating => recvAmfCpReloc cfg s m
  | .ueInformationTransfer, .initiating => recvUeInfo cfg s m
  | .ranPagingRequest, .initiating => recvRanPaging cfg s m
  | .ueContextSuspend, .successful => recvSuspendResp s m
  | .ueContextSuspend, .unsuccessful => recvSuspendFail s m
  | .ueContextResume, .successful => recvResumeResp cfg s m
  | .ueContextResume, .unsuccessful => recvResumeFail s m
  | .mtCommunicationHandling, .successful => recvMtResp s m
  | .mtCommunicationHandling, .unsuccessful => recvMtFail s m
  | _, _ => (s, [], [.inr (.protocolError (.protocol .messageNotCompatibleWithReceiverState))])

/-- An input from the environment of the node. -/
def gnbEnvStep (cfg : GnbCfg) (tc : TCtx Tm) (s : GnbState) : GnbEnv → GRes
  | .tick => (s, [], [])
  | .attach a r => ({ s with amfId := some a, ranId := some r }, [], [])
  | .icsResult r => icsResultStep cfg s r
  | .requestRelease c p g ps => requestReleaseStep s c p g ps
  | .releaseDone x => releaseDoneStep s x
  | .modResult r => modResultStep cfg s r
  | .rrcStateChange st uli => rrcStateStep s st uli
  | .startReloc v =>
    if s.up && !s.relReq && !s.relCmd then (s, [.start .ngRelocOverall v], [])
    else (s, [], [.inr (.notApplicable "relocation timer")])
  | .ueReturned => ueReturnedStep tc s
  | .ueRadioCap cap fp => ueRadioCapStep s cap fp
  | .suspend x => suspendStep s x
  | .resume c adm x => resumeStep cfg s c adm x
  | .mtComm a pl p => mtStep s a pl p
  | .ranCpReloc ran a b c d => ranCpRelocStep s ran a b c d
  | .retrieveUeInfo st => retrieveUeInfoStep s st

end FiveGLean.TS38413.UeContext
