/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.General.Rules
import FiveGLean.TS38413.General.Syntax
import FiveGLean.TS38413.General.Values
import FiveGLean.TS38413.General.Clause8

/-! Scenarios for the general rules of TS 38.413 clauses 4, 6 and 9. -/

namespace FiveGLean.TS38413.General

open FiveGLean.ASN1 FiveGLean.Core

private def gbr : Facts := fun k => k == "gbrFlow"
private def nonGbr : Facts := fun _ => false

/-! ## Presence rules over values -/

private def monDl (thr : Bool) : Val :=
  .seq [some (.enum 1), if thr then some (.seqOf []) else none, none, none] []

#guard monitorDlThresholdsRule.violated nonGbr (monDl false)
#guard !monitorDlThresholdsRule.violated nonGbr (monDl true)
#guard !monitorUlThresholdsRule.violated nonGbr (monDl false)
-- "both" requires both lists
#guard monitorUlThresholdsRule.violated nonGbr (.seq [some (.enum 2), some (.seqOf []), none, none] [])

private def qosParams (gbrInfo : Bool) : Val :=
  .seq [some (.choice 0 (.seq [] [])), some (.seq [] []), if gbrInfo then some (.seq [] []) else none,
        none, none, none] []

#guard gbrInfoRule.violated gbr (qosParams false)
#guard !gbrInfoRule.violated gbr (qosParams true)
-- for a non-GBR flow the GBR information is ignored (not an error)
#guard !gbrInfoRule.violated nonGbr (qosParams true) && gbrInfoRule.ignored nonGbr (qosParams true)
-- a GBR flow with a dynamic 5QI needs delay critical and averaging window
private def dynGbrParams (complete : Bool) : Val :=
  .seq [some (.choice 1 (.seq [none, none, none, none, if complete then some (.enum 1) else none,
                                if complete then some (.int 100) else none, none, none] [])),
        some (.seq [] []), some (.seq [] []), none, none, none] []
#guard dynDelayCriticalRule.violated nonGbr (dynGbrParams false)
#guard !dynDelayCriticalRule.violated nonGbr (dynGbrParams true)

-- extension IE looked up by ProtocolIE-ID
private def idCnDl : Nat := (lDynamic5QIDescriptor.idOf "CNPacketDelayBudgetDL").getD 0
private def dynWithCnPdb : Val :=
  .seq [none, none, none, none, none, none, none,
        some (.seqOf [.seq [some (.int idCnDl), some (.enum 1), some (.int 100)] []])] []
#guard idCnDl == 189 || idCnDl != 0
#guard lDynamic5QIDescriptor.get dynWithCnPdb "CNPacketDelayBudgetDL" == some (.int 100)
#guard dynCnPdbDlRule.ignored nonGbr dynWithCnPdb
#guard !dynCnPdbDlRule.ignored gbr dynWithCnPdb

-- security indication (integrity "required" needs the UL maximum rate)
#guard maxIpRateUlRule.violated nonGbr (.seq [some (.enum 0), some (.enum 2), none, none] [])
#guard !maxIpRateUlRule.violated nonGbr (.seq [some (.enum 2), some (.enum 2), none, none] [])
#guard !maxIpRateUlRule.violated nonGbr (.seq [some (.enum 0), some (.enum 2), some (.int 5), none] [])
#guard maxIpRateUlRule.erroneous nonGbr (.seq [some (.enum 2), some (.enum 2), some (.int 5), none] [])

-- MDT: the third bit of Measurements to Activate (M4)
private def mdt (bits : List Bool) (m4 : Bool) : Val :=
  .seq [some (.bits bits), none, if m4 then some (.seq [] []) else none, none, none, none, none, none, none,
        none, none] []
#guard mdtM4Rule.violated nonGbr (mdt [false, false, true, false, false, false, false, false] false)
#guard !mdtM4Rule.violated nonGbr (mdt [false, false, true, false, false, false, false, false] true)
#guard !mdtM1Rule.violated nonGbr (mdt [false, false, true, false, false, false, false, false] false)
#guard mdtM6Rule.violated nonGbr (mdt [false, false, false, false, true, false, false, false] false)

-- location reporting: "stop UE presence in the area of interest" is event type 4
#guard locReportCancelRule.violated nonGbr (.seq [some (.enum 4), some (.enum 0), none, none, none] [])
#guard !locReportCancelRule.violated nonGbr (.seq [some (.enum 3), some (.enum 0), none, none, none] [])

-- time sync
#guard timeSyncBudgetRule.violated nonGbr (.seq [some (.enum 0), none, none] [])
#guard !timeSyncBudgetRule.violated nonGbr (.seq [some (.enum 1), none, none] [])

-- messages as IE containers
private def mkIe (L : Layout) (n : String) (v : Val) : NgIE := ⟨(L.idOf n).getD 0, .reject, v⟩
private def hoCmd (typ : Nat) (nas : Bool) : NgMsg :=
  { ep := .handoverPreparation, kind := .successful,
    ies := [mkIe lHandoverCommand "HandoverType" (.enum typ)] ++
           (if nas then [mkIe lHandoverCommand "NASSecurityParametersFromNGRAN" (.octets [1])] else []) }
#guard hoCommandNasSecRule.violated nonGbr (msgVal (hoCmd 1 false))
#guard hoCommandNasSecRule.violated nonGbr (msgVal (hoCmd 3 false))
#guard !hoCommandNasSecRule.violated nonGbr (msgVal (hoCmd 0 false))
#guard !hoCommandNasSecRule.violated nonGbr (msgVal (hoCmd 1 true))
#guard hoCommandNasSecRule.erroneous nonGbr (msgVal (hoCmd 0 true))

private def relocation (ie : String) : NgMsg :=
  { ep := .rancpRelocationIndication, kind := .initiating,
    ies := [mkIe lAMFCPRelocationIndication ie (.null)] }
#guard relocSnssaiRule.ignored nonGbr (msgVal (relocation "S-NSSAI"))
#guard relocAllowedNssaiRule.ignored nonGbr (msgVal (relocation "AllowedNSSAI"))
#guard !relocAllowedNssaiRule.ignored nonGbr (msgVal (relocation "S-NSSAI"))

private def errInd (tmsi : Bool) : NgMsg :=
  { ep := .errorIndication, kind := .initiating,
    ies := if tmsi then [mkIe lErrorIndication "FiveG-S-TMSI" .null] else [] }
#guard errorIndication5gSTmsiRule.violated (fun k => k == "nbIotCpCiotOnlySTmsi") (msgVal (errInd false))
#guard !errorIndication5gSTmsiRule.violated (fun k => k == "nbIotCpCiotOnlySTmsi") (msgVal (errInd true))
#guard !errorIndication5gSTmsiRule.violated nonGbr (msgVal (errInd false))

-- SON: request for Xn TNL configuration info
#guard sonXnTnlRule.violated nonGbr (.seq [none, none, some (.choice 0 (.enum 0)), none, none] [])
#guard !sonXnTnlRule.violated nonGbr (.seq [none, none, some (.choice 1 .null), none, none] [])

-- handover report
#guard hoReportReestablishmentRule.violated nonGbr
  (.seq [some (.enum 1), none, none, none, none, none, none, none, none, none] [])
#guard hoReportEutraRule.violated nonGbr
  (.seq [some (.enum 2), none, none, none, none, none, none, none, none, none] [])

/-! ## Values -/

#guard shouldTrace [true, false, true, false, false, false, false, false] .uu
#guard !shouldTrace [true, false, true, false, false, false, false, false] .xnC
#guard preempts 1 1 && !preempts 0 1 && !preempts 1 0
#guard upIntegrityApply 0 == some .shall && upCipheringApply 1 == some .should &&
  upIntegrityApply 2 == some .shallNot
#guard pdbMicroseconds 1023 == 511500 && extPdbMicroseconds 109999 == 1099990
#guard (⟨5, 7⟩ : PdcpCount 12).valid && !(⟨4096, 0⟩ : PdcpCount 12).valid
#guard (⟨5, 7⟩ : PdcpCount 12).count == 7 * 4096 + 5
#guard shouldDiscardForwarded (⟨5, 7⟩ : PdcpCount 12) 100
#guard scheduledTimeFollowed (some 10) (some 20) && !scheduledTimeFollowed (some 20) (some 10)
#guard ranShouldKeepConnected 30 29 && !ranShouldKeepConnected 30 30
#guard loggedCagListOk true ((List.range 20).map fun i => (i % 12, i)) &&
  !loggedCagListOk true ((List.range 13).map fun i => (i, i)) &&
  loggedCagListOk false ((List.range 13).map fun i => (i, i))
#guard dataForwardingResponseOk [(1, [true]), (2, [true])]
#guard securityCapabilitiesComplete
  (.seq ((List.range 4).map fun _ => some (.bits (List.replicate 16 false))) [])

/-! ## Clauses 4.1, 6, 9.1 -/

#guard decideFunctionality .class1 .shall true true false false (.protocol .semanticError) == .reportUnsuccessful (.protocol .semanticError)
#guard decideFunctionality .class2 .shall true true false false (.protocol .semanticError) == .skipLocally
#guard decideFunctionality .class1 .shallIfSupported true false false true (.protocol .semanticError) == .proceedInforming
#guard decideFunctionality .class1 .shallIfSupported true false false false (.protocol .semanticError) == .proceedSilently
#guard decideFunctionality .class1 .shall false false false false (.protocol .semanticError) == .notRequired

private def specs : List IESpec :=
  [⟨10, .reject, .mandatory, true, true⟩, ⟨19, .ignore, .optional, true, true⟩,
   ⟨20, .ignore, .optional, true, true⟩, ⟨30, .reject, .conditional, true, true⟩]
private def resp (ids : List Nat) : NgMsg :=
  { ep := .ngSetup, kind := .successful, ies := ids.map fun i => ⟨i, .ignore, .null⟩ }
#guard responseOptionalOk specs [] (resp [10, 19])
#guard !responseOptionalOk specs [] (resp [10, 20])
#guard responseOptionalOk specs [20] (resp [10, 20])
#guard msgPresenceOk specs (resp [10, 30])
#guard !msgPresenceOk specs (resp [])
#guard !msgPresenceOk (specs.map fun s => if s.id == 30 then { s with condHolds := false } else s)
  (resp [10, 30])
#guard (outcomeAfterRequest .ngSetup).check [resp [] |> fun m => { m with kind := .initiating }, resp []]
#guard !(outcomeAfterRequest .ngSetup).check [resp []]

#guard signallingConnection.step true .breaks == (false, [.connectionBroken])
#guard (signallingConnection.step (signallingConnection.step true .breaks).1 .breaks).2 == []

#guard criticalityColumnUsable .yes false && !criticalityColumnUsable .global false &&
  criticalityColumnUsable .each true && !criticalityColumnUsable .yes true
#guard eachConsistent [.reject, .reject] && !eachConsistent [.reject, .ignore]
#guard reportMinimal [19] (resp [19, 20])

/-! ## Clause 9.4 and 9.5 -/

private def rx (ids : List Nat) : List RxIE := ids.map fun i => ⟨i, .reject⟩
#guard wellConstructed specs (rx [10, 19, 20])
#guard !wellConstructed specs (rx [19, 10])            -- wrong order
#guard !wellConstructed specs (rx [10, 10])            -- mandatory twice
#guard !wellConstructed specs (rx [19, 20])            -- mandatory absent
#guard constructionError specs (rx [20, 19, 10])
#guard oneKindOnly [.seq [some (.int 1), some (.enum 0), some .null] [], .seq [some (.int 1), some (.enum 0), some .null] []]
#guard !oneKindOnly [.seq [some (.int 1), some (.enum 0), some .null] [], .seq [some (.int 2), some (.enum 0), some .null] []]
#guard !privateMessageAllowed .vendorResearch true && privateMessageAllowed .operatorSpecific false

-- Aligned PER: SEQUENCE { a INTEGER (0..3), b INTEGER (0..255) } puts b on an octet boundary.
private def toySeq : Ty :=
  .sequence [("a", .integer ⟨some 0, some 3, false⟩, .mandatory),
             ("b", .integer ⟨some 0, some 255, false⟩, .mandatory)] none
private def toyTs : TransferSyntax := ⟨{}, toySeq⟩
private def toyVal : Val := .seq [some (.int 1), some (.int 255)] []
#guard toyTs.encode toyVal == some [0x40, 0xFF]
#guard PER.uperEncode toyTs.env toySeq toyVal == some [0x7F, 0xC0]
#guard toyTs.decode [0x40, 0xFF] == some toyVal

/-! ## Clause 8 -/

#guard smfAdditionalTnlKept [1] (.seq [some .null, none, none, none, none] []) == []
#guard smfAdditionalTnlKept [1] (.seq [some .null, some (.seqOf []), none, none, none] []) == [1]
#guard failedToResume [1, 2, 3] [2] == [1, 3]
#guard (lUEContextResumeResponseTransfer.get (resumeResponseTransfer [1, 2] [1, 2] (.radioNetwork 0))
  "qosFlowFailedToResumeList").isNone
#guard (lUEContextResumeResponseTransfer.get (resumeResponseTransfer [1, 2] [1] (.radioNetwork 0))
  "qosFlowFailedToResumeList").isSome
#guard targetGnbIdentity true (.seq [some (.int 1), some (.int 2),
  some (.seqOf [.seq [some (.int 45), some (.enum 1), some (.int 9)] []])] []) == .byNrCgi (.int 9)
#guard targetGnbIdentity false (.seq [some (.int 1), some (.int 2), none] []) == .byGlobalRanNodeId (.int 1)

#guard decideFunctionality .class2 .shallIfSupported true true false false (.protocol .semanticError) == .skipLocally
#guard decideFunctionality .class1 .shallIfSupported true true false false (.protocol .semanticError) == .reportUnsuccessful (.protocol .semanticError)
#guard !errorIndication5gSTmsiRule.erroneous nonGbr (msgVal (errInd true))

/-! ## CAG access in the handover and context setup requests (8.4.2.2, 8.3.1.2) -/

private def mrlWithPniNpn : Val :=
  .seq [some (.octets [0, 0xF1, 0x10]), none, none, none, none,
    some (.seqOf [.seq [some (.int 261), some (.enum 0),
      some (.choice 1 (.seq [some (.seqOf []), none] []))] []])] []

private def reqWith (ep : EP) (mrl : Bool) : NgMsg :=
  { ep := ep, kind := .initiating, ies := if mrl then [⟨36, .ignore, mrlWithPniNpn⟩] else [] }

#guard requestAllowsCag (reqWith .handoverResourceAllocation true)
#guard requestAllowsCag (reqWith .initialContextSetup true)
#guard !requestAllowsCag (reqWith .initialContextSetup false)
#guard !requestAllowsCag (reqWith .downlinkNASTransport true)

end FiveGLean.TS38413.General
