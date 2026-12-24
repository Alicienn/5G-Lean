/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.UeContext.Machine

/-!
# Scenarios of the UE context management machines (clause 8.3)

A gNB and an AMF connected with `Machine.connect` (reliable link). Each scenario
is a schedule: inputs of the environment of either node and deliveries of the
oldest message of either direction. Peer A is the gNB, peer B the AMF.
-/

namespace FiveGLean.TS38413.UeContext.Tests

open FiveGLean.ASN1 FiveGLean.Core FiveGLean.TS38413 FiveGLean.TS38413.UeContext

/-! ## Setup -/

def allSup : Params := ⟨fun _ => true, fun _ => true⟩

def noViews : OpenViews :=
  { traceView := fun _ => {}, allowedPniNpn := fun _ => false, arpExempt := fun _ => false,
    pagingCapComplete := fun _ => true }

def cfg : GnbCfg := { params := allSup, allowedEnc := [0, 1, 2], allowedInt := [1, 2], views := noViews }

abbrev Net' := Net (TState GnbState Tm) AmfState NgMsg NgMsg
abbrev In := NetInput GnbEnv AmfEnv
abbrev Out := GnbOut ⊕ AmfOut

def net (c : GnbCfg := cfg) := Machine.connect .reliable (gnb c .canonical) (amf c.params)

def run (is : List In) (c : GnbCfg := cfg) : Net' × List Out := (net c).run (net c).init is

def gs (r : Net' × List Out) : GnbState := r.1.a.st
def as (r : Net' × List Out) : AmfState := r.1.b
def outs (r : Net' × List Out) : List Out := r.2

def tick : In := .envA .tick
def gEnv (e : GnbEnv) : In := .envA e
def aEnv (e : AmfEnv) : In := .envB e
def toAmf : In := .deliverAB
def toGnb : In := .deliverBA

def hasOut (r : Net' × List Out) (p : Out → Bool) : Bool := (outs r).any p

/-! ## Sample content -/

def bits16 (l : List Nat) : Val := .bits ((List.range 16).map fun i => l.contains i)
def secCaps (enc int : List Nat) : Val :=
  .seq [some (bits16 enc), some (bits16 int), some (bits16 []), some (bits16 []), none] []
def key0 : Val := .bits (List.replicate 256 false)
def ambr : Val := .seq [some (.int 1000), some (.int 2000), none] []
def snssai (sst : Nat) : Val := .seq [some (.octets [UInt8.ofNat sst]), none, none] []
def nssaiList (l : List Nat) : Val := .seqOf (l.map fun x => .seq [some (snssai x), none] [])

def icsIes (pdus : List (Nat × List UInt8)) (int : List Nat := [0]) : List NgIE :=
  [ ie idUEAggregateMaximumBitRate .reject ambr,
    ie idAllowedNSSAI .reject (nssaiList [1]),
    ie idUESecurityCapabilities .reject (secCaps [0] int),
    ie idSecurityKey .reject key0,
    ie idNASPDU .ignore (.octets [1, 2, 3]),
    ie idIndexToRFSP .ignore (.int 5),
    ie idRRCInactiveTransitionReportRequest .ignore (.enum 0) ] ++
  (if pdus.isEmpty then [] else [ie idPDUSessionResourceSetupListCxtReq .reject (pduList pdus)])

def attach : List In := [aEnv (.attach 7 9), gEnv (.attach 7 9)]

def sendIcs (ies : List NgIE) (rfsp : Bool := true) : In :=
  aEnv (.sendIcs 77 ies rfsp true {})

/-! ## Initial Context Setup -/

def icsReq (pdus : List (Nat × List UInt8)) : List In :=
  [aEnv (.attach 7 9), sendIcs (icsIes pdus), toGnb]

/-- Nominal: the request is received, the connection and the context are set up. -/
def ics1 := run (icsReq [(1, []), (2, [])])
#guard (as ics1).icsPending == some [1, 2]
#guard hasOut ics1 (fun | .inr (.prepareUserData [1, 2]) => true | _ => false)
#guard (gs ics1).amfId == some 7 && (gs ics1).ranId == some 9
#guard (gs ics1).ics == some [1, 2]
#guard hasOut ics1 (fun | .inl (.passNas _) => true | _ => false)
#guard hasOut ics1 (fun | .inl (.attemptPduSetup [1, 2]) => true | _ => false)
#guard hasOut ics1 (fun | .inl .takeKeyIntoUse => true | _ => false)
-- stored: UE AMBR, RFSP, security key; restrictions: no MRL, so none apply
#guard ((gs ics1).ctx.map fun c => c.store.get? (.top idUEAggregateMaximumBitRate)) == some (some ambr)
#guard ((gs ics1).ctx.map fun c => c.store.get? (.top idSecurityKey)) == some (some key0)
#guard ((gs ics1).ctx.map (·.restricted)) == some false
#guard ((gs ics1).ctx.map (·.report)) == some (some .subsequent)

/-- The lower layers set up PDU session 1 and fail PDU session 2; the response
reports both; the AMF relays the transfers. -/
def ics2 := run (icsReq [(1, []), (2, [])] ++
  [gEnv (.icsResult { ok := true, setup := [(1, [0xAA])], failed := [(2, [0xBB])] }), toAmf])
#guard (gs ics2).ics == none && (as ics2).icsPending == none
#guard ((gs ics2).ctx.map (·.pdus)) == some [1]
#guard hasOut ics2 (fun | .inr (.smfTransfer [(1, [0xAA])] true) => true | _ => false)
#guard hasOut ics2 (fun | .inr (.smfTransfer [(2, [0xBB])] false) => true | _ => false)
-- the response lists exactly the requested PDU sessions
#guard (reconcile [1, 2] [(1, [0xAA])] [(2, [0xBB])] []) == ([(1, [0xAA])], [(2, [0xBB])])
-- a PDU session that was not requested is never reported; a missing result is a failure
#guard (reconcile [1, 2] [(1, []), (5, [])] [] [9]) == ([(1, [])], [(2, [9])])

/-- A PDU Session ID listed twice is never reported as set up. -/
def ics2d := run (icsReq [(1, []), (1, [])] ++
  [gEnv (.icsResult { ok := true, setup := [(1, [0xAA])] }), toAmf])
#guard ((gs ics2d).ctx.map (·.pdus)) == some []
#guard hasOut ics2d (fun | .inr (.smfTransfer l false) => l.map (·.1) == [1] | _ => false)

/-- The NG UE context cannot be established: ICS FAILURE with the PDU session
resources reported as failed; the AMF may consider the NAS PDU not delivered. -/
def ics3 := run (icsReq [(1, [])] ++
  [gEnv (.icsResult { ok := false, cause := .radioNetwork 22 }), toAmf])
#guard (gs ics3).ics == none && (gs ics3).ctx.isNone
#guard hasOut ics3 (fun | .inr (.smfTransfer l false) => l.map (·.1) == [1] | _ => false)
#guard hasOut ics3 (fun | .inr .nasNotDelivered => true | _ => false)
#guard (as ics3).icsPending == none

/-- Abnormal conditions: no allowed encryption algorithm matches. -/
def ics4 := run (icsReq [(1, [])]) { cfg with allowedEnc := [3] }
#guard (gs ics4).ics == none && (gs ics4).ctx.isNone
#guard (gs ics4).amfId == some 7   -- the connection is established at reception
def ics4' := run (icsReq [(1, [])] ++ [toAmf]) { cfg with allowedEnc := [3] }
#guard hasOut ics4' (fun | .inr (.smfTransfer l false) => l.map (·.1) == [1] | _ => false)

/-- Integrity: no allowed algorithm matches (UE only NIA3, node allows NIA1). -/
def ics5 := run [aEnv (.attach 7 9), sendIcs (icsIes [] [3]), toGnb] { cfg with allowedInt := [1] }
#guard (gs ics5).ctx.isNone && (gs ics5).ics == none

/-- Only the null integrity algorithm: it is taken into use and the keys are ignored. -/
def ics6 := run [aEnv (.attach 7 9), sendIcs (icsIes [] []), toGnb] { cfg with allowedInt := [0, 1] }
#guard hasOut ics6 (fun | .inl .takeNullIntegrity => true | _ => false)
#guard !(hasOut ics6 (fun | .inl .takeKeyIntoUse => true | _ => false))
#guard ((gs ics6).ctx.map fun c => c.store.get? (.top idSecurityKey)) == some none
#guard ((gs ics6).ctx.map (·.nullIntegrity)) == some true

/-- Abnormal conditions: Partially Allowed NSSAI inconsistent with the Allowed NSSAI. -/
def ics7 := run [aEnv (.attach 7 9),
  sendIcs (icsIes [] ++ [ie idPartiallyAllowedNSSAI .ignore (nssaiList [1])]), toGnb]
#guard (gs ics7).ctx.isNone && (gs ics7).ics == none
def ics7' := run [aEnv (.attach 7 9),
  sendIcs (icsIes [] ++ [ie idPartiallyAllowedNSSAI .ignore (nssaiList [2, 3, 4, 5, 6, 7, 8, 9])]), toGnb]
#guard (gs ics7').ctx.isNone
def ics7'' := run [aEnv (.attach 7 9),
  sendIcs (icsIes [] ++ [ie idPartiallyAllowedNSSAI .ignore (nssaiList [2, 3])]), toGnb]
#guard ((gs ics7'').ctx.map fun c => c.store.get? (.top idPartiallyAllowedNSSAI)) ==
  some (some (nssaiList [2, 3]))

/-- A second request while the first is in progress is not compatible with the state. -/
def ics8 := run (icsReq [(1, [])] ++ [sendIcs (icsIes [(1, [])]), toGnb])
#guard (gs ics8).ics == some [1]

/-- The AMF does not send a request without the Index to RAT/Frequency Selection
Priority when it has one, nor without a RAN UE NGAP ID. -/
def ics9 := run [aEnv (.attach 7 9), aEnv (.sendIcs 77 [] true true {})]
#guard hasOut ics9 (fun | .inr (.cannotSend _) => true | _ => false)
def ics10 := run [aEnv (.sendIcs 77 [ie idIndexToRFSP .ignore (.int 1)] true true {})]
#guard hasOut ics10 (fun | .inr (.cannotSend _) => true | _ => false)
-- MDT Configuration without the configuration of the node type
def ics11 := run [aEnv (.attach 7 9), aEnv (.sendIcs 77 [ie idIndexToRFSP .ignore (.int 1)] true true
  { present := true, mdtConfig := true, mdtConfigEutra := true })]
#guard hasOut ics11 (fun | .inr (.cannotSend _) => true | _ => false)

/-- The identifiers of the request are those of the connection, even if the RAN UE
NGAP ID had been allocated on another interface instance (the gNB takes them from
the message). -/
def ics12 := run [aEnv (.attach 7 9), gEnv (.attach 1 2), sendIcs (icsIes []), toGnb]
#guard (gs ics12).amfId == some 7 && (gs ics12).ranId == some 9

/-! ## UE Context Release Request and Command -/

def rel1 := run (icsReq [(1, [])] ++
  [gEnv (.icsResult { ok := true, setup := [(1, [])] }), toAmf,
   gEnv (.requestRelease causeRedirection [] false (some (.int 5))), toAmf])
#guard (gs rel1).relReq == true
#guard hasOut rel1 (fun | .inr (.releaseRequested c true) => c == causeRedirection | _ => false)
#guard ((gs rel1).ctx.map fun c => c.store.get? (.node "PSCell")) == some (some (.int 5))

/-- The AMF orders the release; the node releases and completes; both are clean. -/
def rel2 := run (icsReq [(1, [])] ++
  [gEnv (.icsResult { ok := true, setup := [(1, [])] }), toAmf,
   aEnv (.sendRelease (.radioNetwork 4)), toGnb])
#guard (gs rel2).relCmd == true
#guard hasOut rel2 (fun | .inl .releaseAll => true | _ => false)
def rel3 := run (icsReq [(1, [])] ++
  [gEnv (.icsResult { ok := true, setup := [(1, [])] }), toAmf,
   aEnv (.sendRelease (.radioNetwork 4)), toGnb,
   gEnv (.releaseDone [ie idUserLocationInformation .ignore (.int 3)]), toAmf])
#guard (gs rel3).amfId == none && (gs rel3).ctx.isNone && !(gs rel3).relCmd
#guard (as rel3).amfId == none && !(as rel3).relPending
#guard hasOut rel3 (fun | .inr (.eff (.use (.top _idUserLocationInformation))) => true | _ => false)
-- the command carries both identifiers when the RAN UE NGAP ID is available
#guard (releaseCommand (.pair 7 9) (.radioNetwork 4)).ranUeId == some 9
#guard (releaseCommand (.amfOnly 7) (.radioNetwork 4)).ranUeId == none
def rel4 := run [aEnv (.attach 7 9), aEnv (.sendRelease (.radioNetwork 4))]
#guard (as rel4).relPending

/-- User inactivity with downlink signalling pending: the release may wait. -/
def rel5 := run [aEnv (.attach 7 9), gEnv (.attach 7 9), aEnv (.dlSignalling true),
  gEnv (.requestRelease causeUserInactivity [] false none), toAmf]
#guard hasOut rel5 (fun | .inr (.releaseRequested c false) => c == causeUserInactivity | _ => false)

/-! ## TNGRELOCOverall (clause 8.3.3.4) -/

def reloc1 := run (attach ++ [gEnv (.startReloc 3), tick, tick])
#guard (gs reloc1).relReq == false
def reloc2 := run (attach ++ [gEnv (.startReloc 3), tick, tick, tick, toAmf])
#guard (gs reloc2).relReq == true
#guard hasOut reloc2 (fun | .inr (.releaseRequested c _) => c == causeNgRelocOverallExpiry | _ => false)
-- the UE returns: the timer is stopped and no request is made
def reloc3 := run (attach ++ [gEnv (.startReloc 3), tick, gEnv .ueReturned, tick, tick, tick, toAmf])
#guard (gs reloc3).relReq == false
#guard hasOut reloc3 (fun | .inl .continueServing => true | _ => false)
-- the release command arrives before the expiry: the timer is stopped
def reloc4 := run (attach ++ [gEnv (.startReloc 3), tick, aEnv (.sendRelease (.radioNetwork 4)), toGnb,
  tick, tick, tick, toAmf])
#guard (gs reloc4).relReq == false && (gs reloc4).relCmd == true

/-- AMB-6401, both readings: the node asked for the release itself, the AMF did not answer, then
the timer expires. `requestIfNone`: no second request; `requestAlways`: a second request. -/
def relocTwice (rd : ExpiryReading) :=
  run (attach ++ [gEnv (.startReloc 3), gEnv (.requestRelease (.radioNetwork 4) [] false none),
    tick, tick, tick, toAmf, toAmf]) { cfg with relocExpiryReading := rd }
def nRelReq (r : Net' × List Out) : Nat :=
  ((outs r).filter fun | .inr (.releaseRequested _ _) => true | _ => false).length
#guard nRelReq (relocTwice .requestIfNone) == 1
#guard nRelReq (relocTwice .requestAlways) == 2
#guard hasOut (relocTwice .requestAlways)
  (fun | .inr (.releaseRequested c _) => c == causeNgRelocOverallExpiry | _ => false)
-- after a release command both readings are silent at the expiry
def relocCmd (rd : ExpiryReading) :=
  run (attach ++ [gEnv (.startReloc 3), tick, aEnv (.sendRelease (.radioNetwork 4)), toGnb,
    tick, tick, tick, toAmf]) { cfg with relocExpiryReading := rd }
#guard (gs (relocCmd .requestIfNone)).relReq == false && (gs (relocCmd .requestAlways)).relReq == false
-- with no request pending both readings agree
#guard nRelReq (run (attach ++ [gEnv (.startReloc 3), tick, tick, tick, toAmf])
  { cfg with relocExpiryReading := .requestAlways }) == 1

/-! ## UE Context Modification -/

def modIes : List NgIE :=
  [ ie idSecurityKey .reject key0,
    ie idUEAggregateMaximumBitRate .ignore ambr,
    ie idRRCInactiveTransitionReportRequest .ignore (.enum 0),
    ie idNRV2XServicesAuthorized .ignore (.seq [some (.enum 1), none, none] []) ]

def ctxUp : List In :=
  icsReq [(1, [])] ++ [gEnv (.icsResult { ok := true, setup := [(1, [])] }), toAmf]

def mod1 := run (ctxUp ++ [aEnv (.sendMod modIes), toGnb])
#guard (gs mod1).mod.isSome
def mod2 := run (ctxUp ++ [aEnv (.sendMod modIes), toGnb,
  gEnv (.modResult { ok := true, uli := some (.int 3) }), toAmf])
#guard (gs mod2).mod.isNone && (as mod2).modPending == none
#guard ((gs mod2).ctx.map (·.report)) == some (some .subsequent)
#guard hasOut mod2 (fun | .inl (.eff (.stop (.top id))) => id == idNRV2XServicesAuthorized | _ => false)
#guard ((gs mod2).ctx.map fun c => c.store.get? (.top idNRV2XServicesAuthorized)).isSome
-- the response carries the RRC state and the user location information
#guard (modResponse 7 9 (some .connected) (some (.int 3))).ies.length == 2

def mod3 := run (ctxUp ++ [aEnv (.sendMod modIes), toGnb,
  gEnv (.modResult { ok := false, cause := .radioNetwork 24 }), toAmf])
#guard (gs mod3).mod.isNone && (as mod3).modPending == none
-- a failed update leaves the context unchanged
#guard ((gs mod3).ctx.map (·.report)) == some (some .subsequent)  -- from the initial setup, unchanged

/-- New AMF UE NGAP ID: used for future signalling; the old one stays acceptable
for the responses of procedures initiated by the node. -/
def mod4 := run (ctxUp ++ [aEnv (.sendMod [ie idNewAMFUENGAPID .reject (.int 70)]), toGnb])
#guard (gs mod4).amfId == some 70 && (gs mod4).oldAmfIds == [7]
def mod5 := run (ctxUp ++ [aEnv (.sendMod [ie idNewAMFUENGAPID .reject (.int 70)]), toGnb,
  gEnv (.modResult { ok := true }), toAmf])
#guard (as mod5).amfId == some 70
-- the gNB initiates suspend before the modification result; the AMF answers with the new ID
def mod6 := run (ctxUp ++ [aEnv (.sendMod [ie idNewAMFUENGAPID .reject (.int 70)]), toGnb,
  gEnv (.suspend []), toAmf])
#guard (gs mod6).suspendReq
-- failure: the node may use the old or the new AMF UE NGAP ID
def mod7 (old : Bool) := run (ctxUp ++ [aEnv (.sendMod [ie idNewAMFUENGAPID .reject (.int 70)]), toGnb,
  gEnv (.modResult { ok := false })]) { cfg with failureUsesOldAmfId := old }
#guard (gs (mod7 true)).mod.isNone
#guard ((mod7 true).1.ab.head?.bind (·.amfUeId)) == some 7
#guard ((mod7 false).1.ab.head?.bind (·.amfUeId)) == some 70
-- a later modification without a New AMF UE NGAP ID never answers with a stale old one
def mod7b := run (ctxUp ++ [aEnv (.sendMod [ie idNewAMFUENGAPID .reject (.int 70)]), toGnb,
  gEnv (.modResult { ok := true }), toAmf,
  aEnv (.sendMod []), toGnb, gEnv (.modResult { ok := false })])
  { cfg with failureUsesOldAmfId := true }
#guard ((mod7b).1.ab.head?.bind (·.amfUeId)) == some 70

-- a "not authorized" value in an extension IE (iE-Extensions) is seen; the criticality is not
#guard (Val.seq [none, some (.seqOf [.seq [some (.int 379), some (.enum 0), some (.enum 1)] []])]
  []).anyEnum1
#guard !(Val.seq [none, some (.seqOf [.seq [some (.int 379), some (.enum 1), some (.enum 0)] []])]
  []).anyEnum1

/-- QMC deactivation and Management Based MDT PLMN modification list. -/
def qoeRef (n : UInt8) : Val := .octets [0, 0, 0, 0, 0, n]
def qmcConfig (refs : List UInt8) : Val :=
  .seq [some (.seqOf (refs.map fun n => .seq [some (.seq [some (qoeRef n)] [])] []))] []
def qmcDeactivate (refs : List UInt8) : Val := .seq [some (.seqOf (refs.map qoeRef))] []

def mod8 := run (ctxUp ++ [aEnv (.sendMod [ie idQMCConfigInfo .ignore (qmcConfig [1])]), toGnb,
  gEnv (.modResult { ok := true }), toAmf,
  aEnv (.sendMod [ie idQMCDeactivation .ignore (qmcDeactivate [1]),
                  ie idManagementBasedMDTPLMNModificationList .ignore (.int 4)]), toGnb,
  gEnv (.modResult { ok := true }), toAmf])
#guard ((gs mod8).ctx.map fun c => c.store.get? (.top idQMCConfigInfo)) == some none
#guard ((gs mod8).ctx.map fun c => c.store.get? (.top idManagementBasedMDTPLMNList)) == some (some (.int 4))
-- only the listed configurations are deactivated
#guard qmcRemaining (qmcConfig [1, 2]) (qmcDeactivate [1]) == some (qmcConfig [2])

/-! ## RRC Inactive Transition Report -/

def rrc1 := run (ctxUp ++ [gEnv (.rrcStateChange .inactive (.int 1)), toAmf,
  gEnv (.rrcStateChange .connected (.int 2)), toAmf])
#guard (as rrc1).rrc == some .connected
#guard hasOut rrc1 (fun | .inr (.rrcStateReport .inactive) => true | _ => false)
-- cancel report: no further report
def rrc2 := run (ctxUp ++ [aEnv (.sendMod [ie idRRCInactiveTransitionReportRequest .ignore (.enum 2)]), toGnb,
  gEnv (.modResult { ok := true, uli := some (.int 3) }), toAmf,
  gEnv (.rrcStateChange .inactive (.int 1)), toAmf])
#guard (as rrc2).rrc == none
-- single report: only on return to RRC_CONNECTED, from RRC_INACTIVE
def rrc3 := run (ctxUp ++ [gEnv (.rrcStateChange .inactive (.int 1)), toAmf,
  aEnv (.sendMod [ie idRRCInactiveTransitionReportRequest .ignore (.enum 1)]), toGnb,
  gEnv (.modResult { ok := true, uli := some (.int 3) }), toAmf,
  gEnv (.rrcStateChange .connected (.int 2)), toAmf,
  gEnv (.rrcStateChange .inactive (.int 3)), toAmf, gEnv (.rrcStateChange .connected (.int 4)), toAmf])
#guard (as rrc3).rrc == some .connected && ((gs rrc3).ctx.map (·.report)) == some none

/-! ## Core Network Assistance Information for RRC INACTIVE -/

/-- A Core Network Assistance Information whose `TAI List for RRC Inactive` (root
component 4) is present, with the extension IEs `exts` (identifier, value). -/
def cnaiVal (exts : List (Nat × Val)) : Val :=
  .seq [none, none, none, none, some (.seqOf []), none,
    some (.seqOf (exts.map fun e => .seq [some (.int e.1), some (.enum 0), some e.2] []))] []

def cnaiMsg (exts : List (Nat × Val)) : NgMsg :=
  mkMsg .initialContextSetup .initiating (some 7) (some 9)
    [ie idCoreNetworkAssistanceInformationForInactive .ignore (cnaiVal exts)]

-- 8.3.1.2-031 / 8.3.4.2-015: MICO All PLMN: full PLMN registration area, TAI List ignored
#guard (effectsOf allSup cnaiRules (cnaiMsg [(idMicoAllPLMN, .enum 0)])).contains (.ignore taiListForInactiveKey)
#guard (effectsOf allSup cnaiRules (cnaiMsg [(idMicoAllPLMN, .enum 0)])).contains (.use fullPlmnRegistrationArea)
#guard !(effectsOf allSup cnaiRules (cnaiMsg [(idNRPagingeDRXInformation, .enum 0)])).contains (.ignore taiListForInactiveKey)
#guard !(effectsOf allSup cnaiRules (cnaiMsg [(idNRPagingeDRXInformation, .enum 0)])).contains (.use fullPlmnRegistrationArea)
-- not supported: nothing is done
#guard (effectsOf ⟨fun _ => false, fun _ => false⟩ cnaiRules (cnaiMsg [(idMicoAllPLMN, .enum 0)])).isEmpty
-- the same through the node: INITIAL CONTEXT SETUP REQUEST and UE CONTEXT MODIFICATION REQUEST
def mico1 := run [aEnv (.attach 7 9),
  aEnv (.sendIcs 77 (icsIes [] ++ [ie idCoreNetworkAssistanceInformationForInactive .ignore
    (cnaiVal [(idMicoAllPLMN, .enum 0)])]) true true {}), toGnb]
#guard hasOut mico1 (fun | .inl (.eff (.ignore k)) => k == taiListForInactiveKey | _ => false)
#guard hasOut mico1 (fun | .inl (.eff (.use k)) => k == fullPlmnRegistrationArea | _ => false)
def mico2 := run (ctxUp ++ [aEnv (.sendMod [ie idCoreNetworkAssistanceInformationForInactive .ignore
    (cnaiVal [(idMicoAllPLMN, .enum 0)])]), toGnb, gEnv (.modResult { ok := true }), toAmf])
#guard hasOut mico2 (fun | .inl (.eff (.ignore k)) => k == taiListForInactiveKey | _ => false)

-- 8.3.1.2-030: the UE Radio Capability for Paging inside the Core Network Assistance
-- Information is checked and updated like the top-level IE
def incompleteViews : OpenViews := { noViews with pagingCapComplete := fun _ => false }
def pag1 := run (c := { cfg with views := incompleteViews }) [aEnv (.attach 7 9),
  aEnv (.sendIcs 77 (icsIes [] ++ [ie idCoreNetworkAssistanceInformationForInactive .ignore
    (cnaiVal [(idUERadioCapabilityForPaging, .octets [1])])]) true true {}), toGnb]
#guard hasOut pag1 (fun | .inl .computePagingCap => true | _ => false)
#guard (gs pag1).awaitRadioCap
-- complete capability: nothing to update
def pag2 := run [aEnv (.attach 7 9),
  aEnv (.sendIcs 77 (icsIes [] ++ [ie idCoreNetworkAssistanceInformationForInactive .ignore
    (cnaiVal [(idUERadioCapabilityForPaging, .octets [1])])]) true true {}), toGnb]
#guard !hasOut pag2 (fun | .inl .computePagingCap => true | _ => false)
-- 8.3.1.2-068: the indication waits for the completed capability for paging
#guard (ueRadioCapStep (gs pag1) (.octets [2]) none).2.2.all fun
  | .inl _ => false | _ => true
#guard (ueRadioCapStep (gs pag1) (.octets [2]) (some (.octets [3]))).2.2.any fun
  | .inl m => m.ep == .ueRadioCapabilityInfoIndication | _ => false
#guard !pagingCapOwed (ueRadioCapStep (gs pag1) (.octets [2]) (some (.octets [3]))).1

/-! ## Suspend and resume -/

def susp1 := run (ctxUp ++ [gEnv (.suspend [ie idPDUSessionResourceSuspendListSUSReq .reject (pduList [(1, [])])]),
  toAmf])
#guard (as susp1).suspendIn
#guard hasOut susp1 (fun | .inr (.smfSuspend [1]) => true | _ => false)
def susp2 := run (ctxUp ++ [gEnv (.suspend []), toAmf,
  aEnv (.suspendDecision true (some (.int 8)) (.radioNetwork 0)), toGnb])
#guard ((gs susp2).ctx.map (·.suspended)) == some true && (as susp2).suspended
#guard hasOut susp2 (fun | .inl .sendToIdle => true | _ => false)
#guard ((gs susp2).ctx.map fun c => c.store.get? (.top idSecurityContext)) == some (some (.int 8))
def susp3 := run (ctxUp ++ [gEnv (.suspend []), toAmf,
  aEnv (.suspendDecision false none (.radioNetwork 20)), toGnb])
#guard ((gs susp3).ctx.map (·.suspended)) == some false && !(gs susp3).suspendReq
#guard hasOut susp3 (fun | .inl (.refused .ueContextSuspend c) => c == .radioNetwork 20 | _ => false)

def ctxUp3 : List In :=
  icsReq [(1, []), (2, []), (3, [])] ++
  [gEnv (.icsResult { ok := true, setup := [(1, []), (2, []), (3, [])] }), toAmf]
def suspended3 : List In :=
  ctxUp3 ++ [gEnv (.suspend []), toAmf, aEnv (.suspendDecision true none (.radioNetwork 0)), toGnb]

/-- The node admits PDU session 1, cannot admit session 2, and admits session 3 but
not its QoS flows 4 and 5. The request lists what the node decided (8.3.12.2-001/002),
and the node releases the sessions and QoS flows that failed (8.3.12.2-006). -/
def res1 := run (suspended3 ++ [
  gEnv (.resume (.enum 0)
    { admit := [1, 3], cause := .radioNetwork 26, qosFailed := [(3, [4, 5], .radioNetwork 26)] } []), toAmf,
  aEnv (.resumeDecision { ok := true, resumed := [(1, [])], failed := [(2, .radioNetwork 0)], sec := some (.int 9) }), toGnb])
#guard ((gs res1).ctx.map (·.suspended)) == some false
#guard hasOut res1 (fun | .inl (.releasePduResources [2]) => true | _ => false)
#guard hasOut res1 (fun | .inl (.releaseQosFlows 3 [4, 5]) => true | _ => false)
#guard ((gs res1).ctx.map (·.pdus)) == some [1, 3]
#guard ((gs res1).ctx.map fun c => c.store.get? (.top idSecurityContext)) == some (some (.int 9))
-- the request carries the lists derived from the decision, not what `extra` says
/-- A stand-in encoder: the failed QoS flow identifiers of the transfer, one octet each. -/
def qfiOctets : Val → List UInt8
  | .seq (some (.seqOf l) :: _) _ => l.filterMap fun
    | .seq (some (.int q) :: _) _ => some q.toNat.toUInt8
    | _ => none
  | _ => []
def resReq (adm : ResumeAdmission) (extra : List NgIE := []) : Option NgMsg :=
  (resumeStep cfg (gs (run suspended3)) (.enum 0) adm extra).2.2.findSome?
    fun | .inl m => if m.ep == .ueContextResume then some m else none | _ => none
#guard (resReq { admit := [1, 3], cause := .radioNetwork 26, qosFailed := [(3, [4], .radioNetwork 26)] }).map
  (fun m => ((m.find? idPDUSessionResourceResumeListRESReq).map pduIds, 
             (m.find? idPDUSessionResourceFailedToResumeListRESReq).map pduIds)) ==
  some (some [1, 3], some [2])
#guard (resReq { admit := [] }).map
  (fun m => (m.has idPDUSessionResourceResumeListRESReq, (m.find? idPDUSessionResourceFailedToResumeListRESReq).map pduIds)) ==
  some (false, some [1, 2, 3])
#guard (resReq { admit := [1, 2, 3] }).map
  (fun m => (m.has idPDUSessionResourceResumeListRESReq, m.has idPDUSessionResourceFailedToResumeListRESReq)) ==
  some (true, false)
-- a failed list supplied through `extra` is replaced by the derived one
#guard (resReq { admit := [1, 2, 3] }
  [ie idPDUSessionResourceFailedToResumeListRESReq .reject (pduCauseList [(9, .radioNetwork 0)])]).map
  (fun m => m.has idPDUSessionResourceFailedToResumeListRESReq) == some false
-- immediate return to RRC_IDLE with suspend
def res2 := run (ctxUp ++ [gEnv (.suspend []), toAmf,
  aEnv (.suspendDecision true none (.radioNetwork 0)), toGnb,
  gEnv (.resume (.enum 0) {} []), toAmf,
  aEnv (.resumeDecision { ok := true, suspendResponse := true }), toGnb])
#guard ((gs res2).ctx.map (·.suspended)) == some true
-- the AMF cannot resume any PDU session: the connection is released
def res3 := run (ctxUp ++ [gEnv (.suspend []), toAmf,
  aEnv (.suspendDecision true none (.radioNetwork 0)), toGnb,
  gEnv (.resume (.enum 0) {} []), toAmf,
  aEnv (.resumeDecision { ok := false, cause := .radioNetwork 22 }), toGnb])
#guard (gs res3).ctx.isNone && (gs res3).amfId == none && (as res3).amfId == none
#guard hasOut res3 (fun | .inl .releaseRrc => true | _ => false)
-- 8.3.12.2-008: the Suspend Request Indication is read by the AMF
def res5 := run (suspended3 ++ [gEnv (.resume (.enum 0) { admit := [1, 2, 3] } [ie idSuspendRequestIndication .ignore (.enum 0)]), toAmf])
#guard (as res5).suspendRequested
#guard hasOut res5 (fun | .inr .considerSuspendRequest => true | _ => false)
def res6 := run (suspended3 ++ [gEnv (.resume (.enum 0) { admit := [1, 2, 3] } []), toAmf])
#guard !(as res6).suspendRequested
#guard !hasOut res6 (fun | .inr .considerSuspendRequest => true | _ => false)
def res7 := run (suspended3 ++ [gEnv (.resume (.enum 0) { admit := [1, 2, 3] } [ie idSuspendRequestIndication .ignore (.enum 0)]),
  toAmf, aEnv (.resumeDecision { ok := true, suspendResponse := true }), toGnb])
#guard !(as res7).suspendRequested
-- a resume without a suspended context is not applicable
def res4 := run (ctxUp ++ [gEnv (.resume (.enum 0) {} [])])
#guard hasOut res4 (fun | .inl (.notApplicable _) => true | _ => false)

/-! ## MT Communication Handling and RAN paging -/

def mt1 := run (ctxUp ++ [gEnv (.mtComm .activate (.bits [true]) [(1, [])]), toAmf, aEnv (.mtDecision true (.radioNetwork 0)), toGnb])
#guard hasOut mt1 (fun | .inr (.mtHandling .activate [1] _ (some (.bits [true]))) => true | _ => false)
#guard !(gs mt1).mtReq && (as mt1).mtIn == none
def mt2 := run (ctxUp ++ [gEnv (.mtComm .activate (.bits [true]) [(1, [])]), toAmf, aEnv (.mtDecision false (.radioNetwork 5)), toGnb])
#guard hasOut mt2 (fun | .inl (.refused .mtCommunicationHandling c) => c == .radioNetwork 5 | _ => false)

-- "HLCom Deactivate": the eDRX information is not taken into account
def mt3 := run (ctxUp ++ [gEnv (.mtComm .deactivate (.enum 0) [(1, [])]), toAmf])
#guard hasOut mt3 (fun | .inr (.mtHandling .deactivate [1] _ none) => true | _ => false)

def page1 := run (ctxUp ++ [gEnv (.rrcStateChange .inactive (.int 1)), toAmf,
  aEnv (.ranPage [ie idDLSignalling .ignore (.enum 0)]), toGnb])
#guard hasOut page1 (fun | .inl (.ranPaging none (some _)) => true | _ => false)
def page2 := run (ctxUp ++ [aEnv (.ranPage []), toGnb])
#guard hasOut page2 (fun | .inl .ranPagingNotApplicable => true | _ => false)

/-! ## Control plane CIoT procedures (ng-eNB) -/

/-- RAN CP Relocation: authentication succeeds. -/
def cp1 := run [gEnv (.ranCpReloc 11 (.int 1) (.int 2) (.int 3) (.int 4)), toAmf,
  aEnv (.authDecision true 50 (.int 5)), toGnb]
#guard (gs cp1).amfId == some 50 && (gs cp1).ranId == some 11 && !(gs cp1).ranCpReq
#guard hasOut cp1 (fun | .inl (.forwardDlCpSecurity _) => true | _ => false)
#guard (as cp1).amfId == some 50 && (as cp1).ranId == some 11
/-- Authentication fails: no security information, the RRC re-establishment fails
and both nodes release locally. -/
def cp2 := run [gEnv (.ranCpReloc 11 (.int 1) (.int 2) (.int 3) (.int 4)), toAmf,
  aEnv (.authDecision false 50 (.int 5)), toGnb]
#guard hasOut cp2 (fun | .inl .failRrcReestablishment => true | _ => false)
#guard hasOut cp2 (fun | .inl .localRelease => true | _ => false)
#guard hasOut cp2 (fun | .inr .localRelease => true | _ => false)
#guard (gs cp2).ranId == none && (as cp2).ranId == none

/-- Connection Establishment Indication outside a RAN CP relocation: the information is
stored, the end indication is noted, the radio capability is requested. -/
def cei1 := run [aEnv (.attach 7 9),
  aEnv (.establishConn 60 [ie idEndIndication .ignore (.enum 0), ie idSNSSAI .ignore (snssai 1)]), toGnb]
#guard (gs cei1).amfId == some 7 && ((gs cei1).ctx.map (·.noFurtherNas)) == some true
#guard hasOut cei1 (fun | .inl .requestUeRadioCap => true | _ => false)
def cei2 := run [aEnv (.attach 7 9),
  aEnv (.establishConn 60 [ie idAllowedNSSAI .ignore (nssaiList [1]),
    ie idPartiallyAllowedNSSAI .ignore (nssaiList [1])]), toGnb]
#guard hasOut cei2 (fun | .inl (.procedureFailed .connectionEstablishmentIndication _) => true | _ => false)
-- the AMF allocates an AMF UE NGAP ID only when none is allocated
-- 8.3.1.2-050: a "restricted" Enhanced Coverage Restriction already held in the UE context
-- keeps the node from storing CE-mode-B Restricted at the context setup
def icsCeModeB (before : List In) : Option Val :=
  (icsAccept cfg (gs (run ([aEnv (.attach 7 9)] ++ before)))
    (mkMsg .initialContextSetup .initiating (some 7) (some 9)
      (icsIes [] ++ [ie idCEmodeBrestricted .ignore (.enum 0)])) 7 9).1.ctx.bind
    fun c => c.store.get? (.top idCEmodeBrestricted)
#guard icsCeModeB [] == some (.enum 0)
#guard icsCeModeB [aEnv (.establishConn 60 [ie idEnhancedCoverageRestriction .ignore (.enum 0)]),
  toGnb] == none

def cei3 := run [aEnv (.attach 7 9), aEnv (.establishConn 60 [])]
#guard (as cei3).amfId == some 7
def cei4 := run [aEnv (.attach 7 9), gEnv (.attach 7 9), aEnv (.establishConn 60 []), toGnb,
  gEnv (.ueRadioCap (.int 1) none), toAmf]
#guard hasOut cei4 (fun | .inr (.ueRadioCapInfo _) => true | _ => false)

/-- AMF CP Relocation: the delivery of NAS messages stops. -/
def cpr1 := run [aEnv (.attach 7 9), gEnv (.attach 7 9), aEnv (.sendAmfCpReloc []), toGnb]
#guard ((gs cpr1).ctx.map (·.nasDelivery)) == some false
#guard !(hasOut cpr1 (fun | .inl .initiateNasNonDelivery => true | _ => false))
def cpr2 := run [aEnv (.attach 7 9), gEnv (.attach 7 9), aEnv (.sendAmfCpReloc []), toGnb] { cfg with reportNonDelivery := true }
#guard hasOut cpr2 (fun | .inl .initiateNasNonDelivery => true | _ => false)

/-- Retrieve UE Information and UE Information Transfer. -/
def ui1 := run [gEnv (.retrieveUeInfo (.int 1)), toAmf, aEnv (.sendUeInfo (.int 1) [ie idNBIoTUEPriority .ignore (.int 5)]), toGnb]
#guard hasOut ui1 (fun | .inr (.provideUeInfo _) => true | _ => false)
#guard !(gs ui1).retrieveReq
#guard ((gs ui1).ctx.map fun c => c.store.get? (.top idNBIoTUEPriority)) == some (some (.int 5))
def ui2 := run [aEnv (.sendUeInfo (.int 1) [ie idAllowedNSSAI .ignore (nssaiList [1]),
  ie idPartiallyAllowedNSSAI .ignore (nssaiList [1])]), toGnb]
#guard hasOut ui2 (fun | .inl (.procedureFailed .ueInformationTransfer _) => true | _ => false)

/-! ## QoS flow level admission of the resume (AMB-6402) -/

-- 8.3.12.2-002: the transfer of each resumed session lists the QoS flows that failed
def admQfi : ResumeAdmission :=
  { admit := [1, 3], qosFailed := [(3, [4, 5], .radioNetwork 26)], encodeTransfer := qfiOctets }
#guard ((resReq admQfi).bind (·.find? idPDUSessionResourceResumeListRESReq)) ==
  some (pduList [(1, []), (3, [4, 5])])

def resQos (q : QosResumeReading) :=
  run (suspended3 ++ [
    gEnv (.resume (.enum 0)
      { admit := [1, 3], cause := .radioNetwork 26, qosFailed := [(3, [4, 5], .radioNetwork 26)] } []), toAmf])
    { cfg with qosResume := q }
#guard hasOut (resQos .flowLevel) (fun | .inl (.releasePduResources [2]) => true | _ => false)
#guard hasOut (resQos .flowLevel) (fun | .inl (.releaseQosFlows 3 [4, 5]) => true | _ => false)
#guard ((gs (resQos .flowLevel)).ctx.map (·.pdus)) == some [1, 3]
#guard hasOut (resQos .sessionLevel) (fun | .inl (.releasePduResources [2, 3]) => true | _ => false)
#guard !hasOut (resQos .sessionLevel) (fun | .inl (.releaseQosFlows _ _) => true | _ => false)
#guard ((gs (resQos .sessionLevel)).ctx.map (·.pdus)) == some [1]
def resReqQ (q : QosResumeReading) : Option NgMsg :=
  (resumeStep { cfg with qosResume := q } (gs (run suspended3)) (.enum 0)
    { admit := [1, 3], cause := .radioNetwork 26, qosFailed := [(3, [4], .radioNetwork 26)] } []).2.2.findSome?
    fun | .inl m => if m.ep == .ueContextResume then some m else none | _ => none
#guard (resReqQ .flowLevel).map
  (fun m => ((m.find? idPDUSessionResourceResumeListRESReq).map pduIds,
             (m.find? idPDUSessionResourceFailedToResumeListRESReq).map pduIds)) == some (some [1, 3], some [2])
#guard (resReqQ .sessionLevel).map
  (fun m => ((m.find? idPDUSessionResourceResumeListRESReq).map pduIds,
             (m.find? idPDUSessionResourceFailedToResumeListRESReq).map pduIds)) == some (some [1], some [2, 3])
-- without a failed QoS flow the readings agree
#guard resumeAdmits { cfg with qosResume := .sessionLevel } { admit := [1] } 1 == true

/-! ## Ranging and Sidelink Positioning IE in the CONNECTION ESTABLISHMENT INDICATION (AMB-6403) -/

def ceiRanging (rd : RangingReading) :=
  run [aEnv (.attach 7 9), aEnv (.establishConn 60 [ie idSLPositioningRangingServiceInfo .ignore (.int 1)]),
    toGnb] { cfg with rangingCei := rd }
#guard ((gs (ceiRanging .ceiIe)).ctx.map fun c => c.store.get? (.top idSLPositioningRangingServiceInfo)) ==
  some (some (.int 1))
#guard hasOut (ceiRanging .ceiIe)
  (fun | .inl (.eff (.use k)) => k == .top idSLPositioningRangingServiceInfo | _ => false)
#guard ((gs (ceiRanging .asWritten)).ctx.map fun c => c.store.get? (.top idSLPositioningRangingServiceInfo)) ==
  some none
#guard !hasOut (ceiRanging .asWritten)
  (fun | .inl (.eff (.use k)) => k == .top idSLPositioningRangingServiceInfo | _ => false)
-- a node that does not support the IE ignores it under both readings
#guard ((gs (run [aEnv (.attach 7 9), aEnv (.establishConn 60 [ie idSLPositioningRangingServiceInfo .ignore (.int 1)]),
    toGnb] { cfg with rangingCei := .ceiIe, params := ⟨fun _ => false, fun _ => false⟩ })).ctx.map
    fun c => c.store.get? (.top idSLPositioningRangingServiceInfo)) == some none

/-! ## Support and choices are parameters -/

/-- A node that supports nothing stores no optional information and uses none. -/
def noSup : GnbCfg := { cfg with params := ⟨fun _ => false, fun _ => false⟩ }
def ics20 := run (icsReq []) noSup
#guard ((gs ics20).ctx.map fun c => c.store.get? (.top idRRCInactiveTransitionReportRequest)) == some none
#guard ((gs ics20).ctx.map fun c => c.store.get? (.top idUEAggregateMaximumBitRate)).isSome

end FiveGLean.TS38413.UeContext.Tests
