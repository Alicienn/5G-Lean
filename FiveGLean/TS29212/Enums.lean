/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Avp

/-!
# TS 29.212 clause 5.3: enumerated AVP values

Each enumeration has its wire value (`code`) and a decoder (`ofCode`) which inverts it. The
theorems under `@[req]` pin down the value of each enumerator named by the clause.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- `Bearer-Usage` (AVP 1000): absent means no information, and a value holds until the next one. -/
inductive BearerUsage where
  | general
  | imsSignalling
  deriving DecidableEq, Repr

/-- Wire value. -/
def BearerUsage.code : BearerUsage → Nat
  | .general => 0
  | .imsSignalling => 1

/-- Decoder of the wire value. -/
def BearerUsage.ofCode (n : Nat) : Option BearerUsage :=
  [.general, .imsSignalling].find? (fun x => x.code == n)

theorem BearerUsage.ofCode_code (x : BearerUsage) : BearerUsage.ofCode x.code = some x := by
  cases x <;> rfl

@[req "REQ-29212-5.3.1-004" "REQ-29212-5.3.1-005"]
theorem BearerUsage.values_1 :
    BearerUsage.ofCode 0 = some .general ∧
    BearerUsage.ofCode 1 = some .imsSignalling := ⟨rfl, rfl⟩

/-- `Metering-Method` (AVP 1007): what offline charging measures. -/
inductive MeteringMethod where
  | duration
  | volume
  | durationVolume
  | event
  deriving DecidableEq, Repr

/-- Wire value. -/
def MeteringMethod.code : MeteringMethod → Nat
  | .duration => 0
  | .volume => 1
  | .durationVolume => 2
  | .event => 3

/-- Decoder of the wire value. -/
def MeteringMethod.ofCode (n : Nat) : Option MeteringMethod :=
  [.duration, .volume, .durationVolume, .event].find? (fun x => x.code == n)

theorem MeteringMethod.ofCode_code (x : MeteringMethod) : MeteringMethod.ofCode x.code = some x := by
  cases x <;> rfl

@[req "REQ-29212-5.3.8-003" "REQ-29212-5.3.8-004" "REQ-29212-5.3.8-005" "REQ-29212-5.3.8-006"]
theorem MeteringMethod.values_1 :
    MeteringMethod.ofCode 0 = some .duration ∧
    MeteringMethod.ofCode 1 = some .volume ∧
    MeteringMethod.ofCode 2 = some .durationVolume ∧
    MeteringMethod.ofCode 3 = some .event := ⟨rfl, rfl, rfl, rfl⟩

/-- `Offline` (AVP 1008). -/
inductive OfflineValue where
  | disable
  | enable
  deriving DecidableEq, Repr

/-- Wire value. -/
def OfflineValue.code : OfflineValue → Nat
  | .disable => 0
  | .enable => 1

/-- Decoder of the wire value. -/
def OfflineValue.ofCode (n : Nat) : Option OfflineValue :=
  [.disable, .enable].find? (fun x => x.code == n)

theorem OfflineValue.ofCode_code (x : OfflineValue) : OfflineValue.ofCode x.code = some x := by
  cases x <;> rfl

@[req "REQ-29212-5.3.9-004" "REQ-29212-5.3.9-005"]
theorem OfflineValue.values_1 :
    OfflineValue.ofCode 0 = some .disable ∧
    OfflineValue.ofCode 1 = some .enable := ⟨rfl, rfl⟩

/-- `Online` (AVP 1009). -/
inductive OnlineValue where
  | disable
  | enable
  deriving DecidableEq, Repr

/-- Wire value. -/
def OnlineValue.code : OnlineValue → Nat
  | .disable => 0
  | .enable => 1

/-- Decoder of the wire value. -/
def OnlineValue.ofCode (n : Nat) : Option OnlineValue :=
  [.disable, .enable].find? (fun x => x.code == n)

theorem OnlineValue.ofCode_code (x : OnlineValue) : OnlineValue.ofCode x.code = some x := by
  cases x <;> rfl

@[req "REQ-29212-5.3.10-004" "REQ-29212-5.3.10-005"]
theorem OnlineValue.values_1 :
    OnlineValue.ofCode 0 = some .disable ∧
    OnlineValue.ofCode 1 = some .enable := ⟨rfl, rfl⟩

/-- `Reporting-Level` (AVP 1011). -/
inductive ReportingLevel where
  | serviceIdentifier
  | ratingGroup
  | sponsoredConnectivity
  deriving DecidableEq, Repr

/-- Wire value. -/
def ReportingLevel.code : ReportingLevel → Nat
  | .serviceIdentifier => 0
  | .ratingGroup => 1
  | .sponsoredConnectivity => 2

/-- Decoder of the wire value. -/
def ReportingLevel.ofCode (n : Nat) : Option ReportingLevel :=
  [.serviceIdentifier, .ratingGroup, .sponsoredConnectivity].find? (fun x => x.code == n)

theorem ReportingLevel.ofCode_code (x : ReportingLevel) : ReportingLevel.ofCode x.code = some x := by
  cases x <;> rfl

@[req "REQ-29212-5.3.12-001" "REQ-29212-5.3.12-002" "REQ-29212-5.3.12-003"]
theorem ReportingLevel.values_1 :
    ReportingLevel.ofCode 0 = some .serviceIdentifier ∧
    ReportingLevel.ofCode 1 = some .ratingGroup ∧
    ReportingLevel.ofCode 2 = some .sponsoredConnectivity := ⟨rfl, rfl, rfl⟩

/-- `QoS-Class-Identifier` (AVP 1028): the standardized QCI values of TS 23.203. -/
@[req "REQ-29212-5.3.17-001" "REQ-29212-5.3.17-004"]
inductive Qci where
  | qci1
  | qci2
  | qci3
  | qci4
  | qci5
  | qci6
  | qci7
  | qci8
  | qci9
  | qci65
  | qci66
  | qci67
  | qci69
  | qci70
  | qci71
  | qci72
  | qci73
  | qci74
  | qci75
  | qci76
  | qci79
  | qci80
  | qci82
  | qci83
  | qci84
  | qci85
  deriving DecidableEq, Repr

/-- Wire value. -/
def Qci.code : Qci → Nat
  | .qci1 => 1
  | .qci2 => 2
  | .qci3 => 3
  | .qci4 => 4
  | .qci5 => 5
  | .qci6 => 6
  | .qci7 => 7
  | .qci8 => 8
  | .qci9 => 9
  | .qci65 => 65
  | .qci66 => 66
  | .qci67 => 67
  | .qci69 => 69
  | .qci70 => 70
  | .qci71 => 71
  | .qci72 => 72
  | .qci73 => 73
  | .qci74 => 74
  | .qci75 => 75
  | .qci76 => 76
  | .qci79 => 79
  | .qci80 => 80
  | .qci82 => 82
  | .qci83 => 83
  | .qci84 => 84
  | .qci85 => 85

/-- Decoder of the wire value. -/
def Qci.ofCode (n : Nat) : Option Qci :=
  [.qci1, .qci2, .qci3, .qci4, .qci5, .qci6, .qci7, .qci8, .qci9, .qci65, .qci66, .qci67, .qci69, .qci70, .qci71, .qci72, .qci73, .qci74, .qci75, .qci76, .qci79, .qci80, .qci82, .qci83, .qci84, .qci85].find? (fun x => x.code == n)

theorem Qci.ofCode_code (x : Qci) : Qci.ofCode x.code = some x := by
  cases x <;> rfl

@[req "REQ-29212-5.3.17-002" "REQ-29212-5.3.17-003"]
theorem Qci.values_1 :
    Qci.ofCode 1 = some .qci1 ∧
    Qci.ofCode 2 = some .qci2 ∧
    Qci.ofCode 3 = some .qci3 ∧
    Qci.ofCode 4 = some .qci4 := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.17-005" "REQ-29212-5.3.17-006" "REQ-29212-5.3.17-007" "REQ-29212-5.3.17-008"]
theorem Qci.values_2 :
    Qci.ofCode 5 = some .qci5 ∧
    Qci.ofCode 6 = some .qci6 ∧
    Qci.ofCode 7 = some .qci7 ∧
    Qci.ofCode 8 = some .qci8 := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.17-009" "REQ-29212-5.3.17-010" "REQ-29212-5.3.17-011" "REQ-29212-5.3.17-012"]
theorem Qci.values_3 :
    Qci.ofCode 9 = some .qci9 ∧
    Qci.ofCode 65 = some .qci65 ∧
    Qci.ofCode 66 = some .qci66 ∧
    Qci.ofCode 67 = some .qci67 := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.17-013" "REQ-29212-5.3.17-014" "REQ-29212-5.3.17-015" "REQ-29212-5.3.17-016"]
theorem Qci.values_4 :
    Qci.ofCode 69 = some .qci69 ∧
    Qci.ofCode 70 = some .qci70 ∧
    Qci.ofCode 71 = some .qci71 ∧
    Qci.ofCode 72 = some .qci72 := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.17-017" "REQ-29212-5.3.17-018" "REQ-29212-5.3.17-019" "REQ-29212-5.3.17-020"]
theorem Qci.values_5 :
    Qci.ofCode 73 = some .qci73 ∧
    Qci.ofCode 74 = some .qci74 ∧
    Qci.ofCode 75 = some .qci75 ∧
    Qci.ofCode 76 = some .qci76 := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.17-021" "REQ-29212-5.3.17-022" "REQ-29212-5.3.17-023" "REQ-29212-5.3.17-024"]
theorem Qci.values_6 :
    Qci.ofCode 79 = some .qci79 ∧
    Qci.ofCode 80 = some .qci80 ∧
    Qci.ofCode 82 = some .qci82 ∧
    Qci.ofCode 83 = some .qci83 := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.17-025" "REQ-29212-5.3.17-026"]
theorem Qci.values_7 :
    Qci.ofCode 84 = some .qci84 ∧
    Qci.ofCode 85 = some .qci85 := ⟨rfl, rfl⟩

/-- `Bearer-Operation` (AVP 1021). -/
inductive BearerOperation where
  | termination
  | establishment
  | modification
  deriving DecidableEq, Repr

/-- Wire value. -/
def BearerOperation.code : BearerOperation → Nat
  | .termination => 0
  | .establishment => 1
  | .modification => 2

/-- Decoder of the wire value. -/
def BearerOperation.ofCode (n : Nat) : Option BearerOperation :=
  [.termination, .establishment, .modification].find? (fun x => x.code == n)

theorem BearerOperation.ofCode_code (x : BearerOperation) : BearerOperation.ofCode x.code = some x := by
  cases x <;> rfl

/-- `Bearer-Control-Mode` (AVP 1023). -/
inductive BearerControlValue where
  | ueOnly
  | reserved
  | ueNw
  deriving DecidableEq, Repr

/-- Wire value. -/
def BearerControlValue.code : BearerControlValue → Nat
  | .ueOnly => 0
  | .reserved => 1
  | .ueNw => 2

/-- Decoder of the wire value. -/
def BearerControlValue.ofCode (n : Nat) : Option BearerControlValue :=
  [.ueOnly, .reserved, .ueNw].find? (fun x => x.code == n)

theorem BearerControlValue.ofCode_code (x : BearerControlValue) : BearerControlValue.ofCode x.code = some x := by
  cases x <;> rfl

@[req "REQ-29212-5.3.23-001" "REQ-29212-5.3.23-002"]
theorem BearerControlValue.values_1 :
    BearerControlValue.ofCode 0 = some .ueOnly ∧
    BearerControlValue.ofCode 2 = some .ueNw := ⟨rfl, rfl⟩

/-- `Network-Request-Support` (AVP 1024): absent means not supported. -/
inductive NetworkRequestSupport where
  | notSupported
  | supported
  deriving DecidableEq, Repr

/-- Wire value. -/
def NetworkRequestSupport.code : NetworkRequestSupport → Nat
  | .notSupported => 0
  | .supported => 1

/-- Decoder of the wire value. -/
def NetworkRequestSupport.ofCode (n : Nat) : Option NetworkRequestSupport :=
  [.notSupported, .supported].find? (fun x => x.code == n)

theorem NetworkRequestSupport.ofCode_code (x : NetworkRequestSupport) : NetworkRequestSupport.ofCode x.code = some x := by
  cases x <;> rfl

/-- `PCC-Rule-Status` (AVP 1019). -/
inductive PccRuleStatus where
  | active
  | inactive
  | temporarilyInactive
  deriving DecidableEq, Repr

/-- Wire value. -/
def PccRuleStatus.code : PccRuleStatus → Nat
  | .active => 0
  | .inactive => 1
  | .temporarilyInactive => 2

/-- Decoder of the wire value. -/
def PccRuleStatus.ofCode (n : Nat) : Option PccRuleStatus :=
  [.active, .inactive, .temporarilyInactive].find? (fun x => x.code == n)

theorem PccRuleStatus.ofCode_code (x : PccRuleStatus) : PccRuleStatus.ofCode x.code = some x := by
  cases x <;> rfl

/-- `IP-CAN-Type` (AVP 1027): the type of connectivity access network. -/
inductive IpCanType where
  | gprs
  | docsis
  | xdsl
  | wimax
  | threeGpp2
  | eps
  | non3gppEps
  | fba
  | threeGpp5gs
  | non3gpp5gs
  deriving DecidableEq, Repr

/-- Wire value. -/
def IpCanType.code : IpCanType → Nat
  | .gprs => 0
  | .docsis => 1
  | .xdsl => 2
  | .wimax => 3
  | .threeGpp2 => 4
  | .eps => 5
  | .non3gppEps => 6
  | .fba => 7
  | .threeGpp5gs => 8
  | .non3gpp5gs => 9

/-- Decoder of the wire value. -/
def IpCanType.ofCode (n : Nat) : Option IpCanType :=
  [.gprs, .docsis, .xdsl, .wimax, .threeGpp2, .eps, .non3gppEps, .fba, .threeGpp5gs, .non3gpp5gs].find? (fun x => x.code == n)

theorem IpCanType.ofCode_code (x : IpCanType) : IpCanType.ofCode x.code = some x := by
  cases x <;> rfl

@[req "REQ-29212-5.3.27-005" "REQ-29212-5.3.27-006" "REQ-29212-5.3.27-007" "REQ-29212-5.3.27-008"]
theorem IpCanType.values_1 :
    IpCanType.ofCode 0 = some .gprs ∧
    IpCanType.ofCode 1 = some .docsis ∧
    IpCanType.ofCode 2 = some .xdsl ∧
    IpCanType.ofCode 3 = some .wimax := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.27-009" "REQ-29212-5.3.27-010" "REQ-29212-5.3.27-011" "REQ-29212-5.3.27-012"]
theorem IpCanType.values_2 :
    IpCanType.ofCode 4 = some .threeGpp2 ∧
    IpCanType.ofCode 5 = some .eps ∧
    IpCanType.ofCode 6 = some .non3gppEps ∧
    IpCanType.ofCode 7 = some .fba := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.27-013" "REQ-29212-5.3.27-014"]
theorem IpCanType.values_3 :
    IpCanType.ofCode 8 = some .threeGpp5gs ∧
    IpCanType.ofCode 9 = some .non3gpp5gs := ⟨rfl, rfl⟩

/-- `RAT-Type`: the radio access technology (possibly detailed by `AN-Trusted`). -/
@[req "REQ-29212-5.3.31-001"]
inductive RatType where
  | wlan
  | virtual_
  | trustedN3ga
  | wireline
  | wirelineCable
  | wirelineBbf
  | utran
  | geran
  | gan
  | hspaEvolution
  | eutran
  | eutranNbIot
  | nr
  | lteM
  | nrU
  | eutranLeo
  | eutranMeo
  | eutranGeo
  | eutranOtherSat
  | nbIotLeo
  | nbIotMeo
  | nbIotGeo
  | nbIotOtherSat
  | lteMLeo
  | lteMMeo
  | lteMGeo
  | lteMOtherSat
  | nrLeo
  | nrMeo
  | nrGeo
  | nrOtherSat
  | nrRedCap
  | nrERedCap
  | cdma2000
  | hrpd
  | umb
  | ehrpd
  deriving DecidableEq, Repr

/-- Wire value. -/
def RatType.code : RatType → Nat
  | .wlan => 0
  | .virtual_ => 1
  | .trustedN3ga => 2
  | .wireline => 3
  | .wirelineCable => 4
  | .wirelineBbf => 5
  | .utran => 1000
  | .geran => 1001
  | .gan => 1002
  | .hspaEvolution => 1003
  | .eutran => 1004
  | .eutranNbIot => 1005
  | .nr => 1006
  | .lteM => 1007
  | .nrU => 1008
  | .eutranLeo => 1011
  | .eutranMeo => 1012
  | .eutranGeo => 1013
  | .eutranOtherSat => 1014
  | .nbIotLeo => 1021
  | .nbIotMeo => 1022
  | .nbIotGeo => 1023
  | .nbIotOtherSat => 1024
  | .lteMLeo => 1031
  | .lteMMeo => 1032
  | .lteMGeo => 1033
  | .lteMOtherSat => 1034
  | .nrLeo => 1035
  | .nrMeo => 1036
  | .nrGeo => 1037
  | .nrOtherSat => 1038
  | .nrRedCap => 1039
  | .nrERedCap => 1040
  | .cdma2000 => 2000
  | .hrpd => 2001
  | .umb => 2002
  | .ehrpd => 2003

/-- Decoder of the wire value. -/
def RatType.ofCode (n : Nat) : Option RatType :=
  [.wlan, .virtual_, .trustedN3ga, .wireline, .wirelineCable, .wirelineBbf, .utran, .geran, .gan, .hspaEvolution, .eutran, .eutranNbIot, .nr, .lteM, .nrU, .eutranLeo, .eutranMeo, .eutranGeo, .eutranOtherSat, .nbIotLeo, .nbIotMeo, .nbIotGeo, .nbIotOtherSat, .lteMLeo, .lteMMeo, .lteMGeo, .lteMOtherSat, .nrLeo, .nrMeo, .nrGeo, .nrOtherSat, .nrRedCap, .nrERedCap, .cdma2000, .hrpd, .umb, .ehrpd].find? (fun x => x.code == n)

theorem RatType.ofCode_code (x : RatType) : RatType.ofCode x.code = some x := by
  cases x <;> rfl

@[req "REQ-29212-5.3.31-002" "REQ-29212-5.3.31-003" "REQ-29212-5.3.31-004" "REQ-29212-5.3.31-005"]
theorem RatType.values_1 :
    RatType.ofCode 0 = some .wlan ∧
    RatType.ofCode 1 = some .virtual_ ∧
    RatType.ofCode 2 = some .trustedN3ga ∧
    RatType.ofCode 3 = some .wireline := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.31-006" "REQ-29212-5.3.31-007" "REQ-29212-5.3.31-008" "REQ-29212-5.3.31-009"]
theorem RatType.values_2 :
    RatType.ofCode 4 = some .wirelineCable ∧
    RatType.ofCode 5 = some .wirelineBbf ∧
    RatType.ofCode 1000 = some .utran ∧
    RatType.ofCode 1001 = some .geran := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.31-010" "REQ-29212-5.3.31-011" "REQ-29212-5.3.31-012" "REQ-29212-5.3.31-013"]
theorem RatType.values_3 :
    RatType.ofCode 1002 = some .gan ∧
    RatType.ofCode 1003 = some .hspaEvolution ∧
    RatType.ofCode 1004 = some .eutran ∧
    RatType.ofCode 1005 = some .eutranNbIot := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.31-014" "REQ-29212-5.3.31-015" "REQ-29212-5.3.31-016" "REQ-29212-5.3.31-017"]
theorem RatType.values_4 :
    RatType.ofCode 1006 = some .nr ∧
    RatType.ofCode 1007 = some .lteM ∧
    RatType.ofCode 1008 = some .nrU ∧
    RatType.ofCode 1011 = some .eutranLeo := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.31-018" "REQ-29212-5.3.31-019" "REQ-29212-5.3.31-020" "REQ-29212-5.3.31-021"]
theorem RatType.values_5 :
    RatType.ofCode 1012 = some .eutranMeo ∧
    RatType.ofCode 1013 = some .eutranGeo ∧
    RatType.ofCode 1014 = some .eutranOtherSat ∧
    RatType.ofCode 1021 = some .nbIotLeo := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.31-022" "REQ-29212-5.3.31-023" "REQ-29212-5.3.31-024" "REQ-29212-5.3.31-025"]
theorem RatType.values_6 :
    RatType.ofCode 1022 = some .nbIotMeo ∧
    RatType.ofCode 1023 = some .nbIotGeo ∧
    RatType.ofCode 1024 = some .nbIotOtherSat ∧
    RatType.ofCode 1031 = some .lteMLeo := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.31-026" "REQ-29212-5.3.31-027" "REQ-29212-5.3.31-028" "REQ-29212-5.3.31-029"]
theorem RatType.values_7 :
    RatType.ofCode 1032 = some .lteMMeo ∧
    RatType.ofCode 1033 = some .lteMGeo ∧
    RatType.ofCode 1034 = some .lteMOtherSat ∧
    RatType.ofCode 1035 = some .nrLeo := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.31-030" "REQ-29212-5.3.31-031" "REQ-29212-5.3.31-032" "REQ-29212-5.3.31-033"]
theorem RatType.values_8 :
    RatType.ofCode 1036 = some .nrMeo ∧
    RatType.ofCode 1037 = some .nrGeo ∧
    RatType.ofCode 1038 = some .nrOtherSat ∧
    RatType.ofCode 1039 = some .nrRedCap := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.31-034" "REQ-29212-5.3.31-035" "REQ-29212-5.3.31-036" "REQ-29212-5.3.31-037"]
theorem RatType.values_9 :
    RatType.ofCode 1040 = some .nrERedCap ∧
    RatType.ofCode 2000 = some .cdma2000 ∧
    RatType.ofCode 2001 = some .hrpd ∧
    RatType.ofCode 2002 = some .umb := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.31-038"]
theorem RatType.values_10 :
    RatType.ofCode 2003 = some .ehrpd := rfl

/-- `Rule-Failure-Code` (AVP 1031). -/
inductive RuleFailureCode where
  | unknownRuleName
  | ratingGroupError
  | serviceIdentifierError
  | resourcesLimitation
  | maxBearersReached
  | unknownBearerId
  | missingBearerId
  | missingFlowInformation
  | resourceAllocationFailure
  | unsuccessfulQosValidation
  | incorrectFlowInformation
  | psToCsHandover
  | tdfAppIdError
  | noBearerBound
  | filterRestrictions
  | anGwFailed
  | missingRedirectAddress
  | cmEndUserServiceDenied
  | cmNotApplicable
  | cmAuthorizationRejected
  | cmUserUnknown
  | cmRatingFailed
  | routingRuleRejection
  | unknownRoutingAccess
  | noNbifomSupport
  | ueStateSuspend
  | trafficSteeringError
  | sameTimeError
  deriving DecidableEq, Repr

/-- Wire value. -/
def RuleFailureCode.code : RuleFailureCode → Nat
  | .unknownRuleName => 1
  | .ratingGroupError => 2
  | .serviceIdentifierError => 3
  | .resourcesLimitation => 5
  | .maxBearersReached => 6
  | .unknownBearerId => 7
  | .missingBearerId => 8
  | .missingFlowInformation => 9
  | .resourceAllocationFailure => 10
  | .unsuccessfulQosValidation => 11
  | .incorrectFlowInformation => 12
  | .psToCsHandover => 13
  | .tdfAppIdError => 14
  | .noBearerBound => 15
  | .filterRestrictions => 16
  | .anGwFailed => 17
  | .missingRedirectAddress => 18
  | .cmEndUserServiceDenied => 19
  | .cmNotApplicable => 20
  | .cmAuthorizationRejected => 21
  | .cmUserUnknown => 22
  | .cmRatingFailed => 23
  | .routingRuleRejection => 24
  | .unknownRoutingAccess => 25
  | .noNbifomSupport => 26
  | .ueStateSuspend => 27
  | .trafficSteeringError => 28
  | .sameTimeError => 29

/-- Decoder of the wire value. -/
def RuleFailureCode.ofCode (n : Nat) : Option RuleFailureCode :=
  [.unknownRuleName, .ratingGroupError, .serviceIdentifierError, .resourcesLimitation, .maxBearersReached, .unknownBearerId, .missingBearerId, .missingFlowInformation, .resourceAllocationFailure, .unsuccessfulQosValidation, .incorrectFlowInformation, .psToCsHandover, .tdfAppIdError, .noBearerBound, .filterRestrictions, .anGwFailed, .missingRedirectAddress, .cmEndUserServiceDenied, .cmNotApplicable, .cmAuthorizationRejected, .cmUserUnknown, .cmRatingFailed, .routingRuleRejection, .unknownRoutingAccess, .noNbifomSupport, .ueStateSuspend, .trafficSteeringError, .sameTimeError].find? (fun x => x.code == n)

theorem RuleFailureCode.ofCode_code (x : RuleFailureCode) : RuleFailureCode.ofCode x.code = some x := by
  cases x <;> rfl

/-- `Pre-emption-Capability` and `Pre-emption-Vulnerability`: enabled is 0. -/
inductive PreEmption where
  | enabled
  | disabled
  deriving DecidableEq, Repr

/-- Wire value. -/
def PreEmption.code : PreEmption → Nat
  | .enabled => 0
  | .disabled => 1

/-- Decoder of the wire value. -/
def PreEmption.ofCode (n : Nat) : Option PreEmption :=
  [.enabled, .disabled].find? (fun x => x.code == n)

theorem PreEmption.ofCode_code (x : PreEmption) : PreEmption.ofCode x.code = some x := by
  cases x <;> rfl

/-- `Resource-Allocation-Notification` (AVP 1063). -/
inductive ResourceAllocationNotification where
  | enableNotification
  deriving DecidableEq, Repr

/-- Wire value. -/
def ResourceAllocationNotification.code : ResourceAllocationNotification → Nat
  | .enableNotification => 0

/-- Decoder of the wire value. -/
def ResourceAllocationNotification.ofCode (n : Nat) : Option ResourceAllocationNotification :=
  [.enableNotification].find? (fun x => x.code == n)

theorem ResourceAllocationNotification.ofCode_code (x : ResourceAllocationNotification) : ResourceAllocationNotification.ofCode x.code = some x := by
  cases x <;> rfl

@[req "REQ-29212-5.3.50-001"]
theorem ResourceAllocationNotification.values_1 :
    ResourceAllocationNotification.ofCode 0 = some .enableNotification := rfl

/-- `Usage-Monitoring-Level` (AVP 1068): absent means `PCC_RULE_LEVEL`. -/
inductive UsageMonitoringLevel where
  | session
  | pccRule
  | adcRule
  deriving DecidableEq, Repr

/-- Wire value. -/
def UsageMonitoringLevel.code : UsageMonitoringLevel → Nat
  | .session => 0
  | .pccRule => 1
  | .adcRule => 2

/-- Decoder of the wire value. -/
def UsageMonitoringLevel.ofCode (n : Nat) : Option UsageMonitoringLevel :=
  [.session, .pccRule, .adcRule].find? (fun x => x.code == n)

theorem UsageMonitoringLevel.ofCode_code (x : UsageMonitoringLevel) : UsageMonitoringLevel.ofCode x.code = some x := by
  cases x <;> rfl

/-- `Usage-Monitoring-Report` (AVP 1069). -/
inductive UsageMonitoringReport where
  | required
  deriving DecidableEq, Repr

/-- Wire value. -/
def UsageMonitoringReport.code : UsageMonitoringReport → Nat
  | .required => 0

/-- Decoder of the wire value. -/
def UsageMonitoringReport.ofCode (n : Nat) : Option UsageMonitoringReport :=
  [.required].find? (fun x => x.code == n)

theorem UsageMonitoringReport.ofCode_code (x : UsageMonitoringReport) : UsageMonitoringReport.ofCode x.code = some x := by
  cases x <;> rfl

@[req "REQ-29212-5.3.62-001"]
theorem UsageMonitoringReport.values_1 :
    UsageMonitoringReport.ofCode 0 = some .required := rfl

/-- `Usage-Monitoring-Support` (AVP 1070). -/
inductive UsageMonitoringSupport where
  | disabled
  deriving DecidableEq, Repr

/-- Wire value. -/
def UsageMonitoringSupport.code : UsageMonitoringSupport → Nat
  | .disabled => 0

/-- Decoder of the wire value. -/
def UsageMonitoringSupport.ofCode (n : Nat) : Option UsageMonitoringSupport :=
  [.disabled].find? (fun x => x.code == n)

theorem UsageMonitoringSupport.ofCode_code (x : UsageMonitoringSupport) : UsageMonitoringSupport.ofCode x.code = some x := by
  cases x <;> rfl

/-- `Flow-Direction` (AVP 1080). -/
inductive FlowDirection where
  | unspecified
  | downlink
  | uplink
  | bidirectional
  deriving DecidableEq, Repr

/-- Wire value. -/
def FlowDirection.code : FlowDirection → Nat
  | .unspecified => 0
  | .downlink => 1
  | .uplink => 2
  | .bidirectional => 3

/-- Decoder of the wire value. -/
def FlowDirection.ofCode (n : Nat) : Option FlowDirection :=
  [.unspecified, .downlink, .uplink, .bidirectional].find? (fun x => x.code == n)

theorem FlowDirection.ofCode_code (x : FlowDirection) : FlowDirection.ofCode x.code = some x := by
  cases x <;> rfl

/-- `Packet-Filter-Usage` (AVP 1072): the filter is to be sent to the UE. -/
inductive PacketFilterUsage where
  | sendToUe
  deriving DecidableEq, Repr

/-- Wire value. -/
def PacketFilterUsage.code : PacketFilterUsage → Nat
  | .sendToUe => 1

/-- Decoder of the wire value. -/
def PacketFilterUsage.ofCode (n : Nat) : Option PacketFilterUsage :=
  [.sendToUe].find? (fun x => x.code == n)

theorem PacketFilterUsage.ofCode_code (x : PacketFilterUsage) : PacketFilterUsage.ofCode x.code = some x := by
  cases x <;> rfl

@[req "REQ-29212-5.3.66-003"]
theorem PacketFilterUsage.values_1 :
    PacketFilterUsage.ofCode 1 = some .sendToUe := rfl

/-- `Charging-Correlation-Indicator` (AVP 1073). -/
inductive ChargingCorrelationIndicator where
  | identifierRequired
  deriving DecidableEq, Repr

/-- Wire value. -/
def ChargingCorrelationIndicator.code : ChargingCorrelationIndicator → Nat
  | .identifierRequired => 0

/-- Decoder of the wire value. -/
def ChargingCorrelationIndicator.ofCode (n : Nat) : Option ChargingCorrelationIndicator :=
  [.identifierRequired].find? (fun x => x.code == n)

theorem ChargingCorrelationIndicator.ofCode_code (x : ChargingCorrelationIndicator) : ChargingCorrelationIndicator.ofCode x.code = some x := by
  cases x <;> rfl

@[req "REQ-29212-5.3.67-001"]
theorem ChargingCorrelationIndicator.values_1 :
    ChargingCorrelationIndicator.ofCode 0 = some .identifierRequired := rfl

/-- `Mute-Notification` (AVP 2809). -/
inductive MuteNotificationValue where
  | mute
  deriving DecidableEq, Repr

/-- Wire value. -/
def MuteNotificationValue.code : MuteNotificationValue → Nat
  | .mute => 0

/-- Decoder of the wire value. -/
def MuteNotificationValue.ofCode (n : Nat) : Option MuteNotificationValue :=
  [.mute].find? (fun x => x.code == n)

theorem MuteNotificationValue.ofCode_code (x : MuteNotificationValue) : MuteNotificationValue.ofCode x.code = some x := by
  cases x <;> rfl

@[req "REQ-29212-5.3.98-001"]
theorem MuteNotificationValue.values_1 :
    MuteNotificationValue.ofCode 0 = some .mute := rfl

/-- `Routing-Rule-Failure-Code`: why an NBIFOM routing rule is refused. -/
inductive RoutingRuleFailureCode where
  | subscription
  | operatorPolicy
  | resources
  | accessNotAllowed
  | unspecified
  deriving DecidableEq, Repr

/-- Wire value. -/
def RoutingRuleFailureCode.code : RoutingRuleFailureCode → Nat
  | .subscription => 0
  | .operatorPolicy => 1
  | .resources => 2
  | .accessNotAllowed => 3
  | .unspecified => 4

/-- Decoder of the wire value. -/
def RoutingRuleFailureCode.ofCode (n : Nat) : Option RoutingRuleFailureCode :=
  [.subscription, .operatorPolicy, .resources, .accessNotAllowed, .unspecified].find? (fun x => x.code == n)

theorem RoutingRuleFailureCode.ofCode_code (x : RoutingRuleFailureCode) : RoutingRuleFailureCode.ofCode x.code = some x := by
  cases x <;> rfl

@[req "REQ-29212-5.3.119-001" "REQ-29212-5.3.119-002" "REQ-29212-5.3.119-003" "REQ-29212-5.3.119-004"]
theorem RoutingRuleFailureCode.values_1 :
    RoutingRuleFailureCode.ofCode 0 = some .subscription ∧
    RoutingRuleFailureCode.ofCode 1 = some .operatorPolicy ∧
    RoutingRuleFailureCode.ofCode 2 = some .resources ∧
    RoutingRuleFailureCode.ofCode 3 = some .accessNotAllowed := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.119-005"]
theorem RoutingRuleFailureCode.values_2 :
    RoutingRuleFailureCode.ofCode 4 = some .unspecified := rfl

/-- `Access-Availability-Change-Reason`. -/
inductive AccessChangeReason where
  | accessStratum
  | unusableOrUsable
  deriving DecidableEq, Repr

/-- Wire value. -/
def AccessChangeReason.code : AccessChangeReason → Nat
  | .accessStratum => 0
  | .unusableOrUsable => 1

/-- Decoder of the wire value. -/
def AccessChangeReason.ofCode (n : Nat) : Option AccessChangeReason :=
  [.accessStratum, .unusableOrUsable].find? (fun x => x.code == n)

theorem AccessChangeReason.ofCode_code (x : AccessChangeReason) : AccessChangeReason.ofCode x.code = some x := by
  cases x <;> rfl

@[req "REQ-29212-5.3.121-001" "REQ-29212-5.3.121-002"]
theorem AccessChangeReason.values_1 :
    AccessChangeReason.ofCode 0 = some .accessStratum ∧
    AccessChangeReason.ofCode 1 = some .unusableOrUsable := ⟨rfl, rfl⟩

/-- `Presence-Reporting-Area-Status`. -/
inductive PresenceAreaStatus where
  | inside
  | outside
  | inactive
  deriving DecidableEq, Repr

/-- Wire value. -/
def PresenceAreaStatus.code : PresenceAreaStatus → Nat
  | .inside => 0
  | .outside => 1
  | .inactive => 2

/-- Decoder of the wire value. -/
def PresenceAreaStatus.ofCode (n : Nat) : Option PresenceAreaStatus :=
  [.inside, .outside, .inactive].find? (fun x => x.code == n)

theorem PresenceAreaStatus.ofCode_code (x : PresenceAreaStatus) : PresenceAreaStatus.ofCode x.code = some x := by
  cases x <;> rfl

@[req "REQ-29212-5.3.110-001" "REQ-29212-5.3.110-002" "REQ-29212-5.3.110-003"]
theorem PresenceAreaStatus.values_1 :
    PresenceAreaStatus.ofCode 0 = some .inside ∧
    PresenceAreaStatus.ofCode 1 = some .outside ∧
    PresenceAreaStatus.ofCode 2 = some .inactive := ⟨rfl, rfl, rfl⟩

/-- `RAN-Rule-Support`. -/
inductive RanRuleSupport where
  | supported
  deriving DecidableEq, Repr

/-- Wire value. -/
def RanRuleSupport.code : RanRuleSupport → Nat
  | .supported => 0

/-- Decoder of the wire value. -/
def RanRuleSupport.ofCode (n : Nat) : Option RanRuleSupport :=
  [.supported].find? (fun x => x.code == n)

theorem RanRuleSupport.ofCode_code (x : RanRuleSupport) : RanRuleSupport.ofCode x.code = some x := by
  cases x <;> rfl

@[req "REQ-29212-5.3.122-001"]
theorem RanRuleSupport.values_1 :
    RanRuleSupport.ofCode 0 = some .supported := rfl

/-- `Resource-Release-Notification`. -/
inductive ResourceReleaseNotification where
  | enableNotification
  deriving DecidableEq, Repr

/-- Wire value. -/
def ResourceReleaseNotification.code : ResourceReleaseNotification → Nat
  | .enableNotification => 0

/-- Decoder of the wire value. -/
def ResourceReleaseNotification.ofCode (n : Nat) : Option ResourceReleaseNotification :=
  [.enableNotification].find? (fun x => x.code == n)

theorem ResourceReleaseNotification.ofCode_code (x : ResourceReleaseNotification) : ResourceReleaseNotification.ofCode x.code = some x := by
  cases x <;> rfl

@[req "REQ-29212-5.3.125-001"]
theorem ResourceReleaseNotification.values_1 :
    ResourceReleaseNotification.ofCode 0 = some .enableNotification := rfl

/-- `Removal-Of-Access` (AVP 2842). -/
@[req "REQ-29212-5.3.126-001"]
inductive RemovalOfAccess where
  | removalOfAccess
  deriving DecidableEq, Repr

/-- Wire value. -/
def RemovalOfAccess.code : RemovalOfAccess → Nat
  | .removalOfAccess => 0

/-- Decoder of the wire value. -/
def RemovalOfAccess.ofCode (n : Nat) : Option RemovalOfAccess :=
  [.removalOfAccess].find? (fun x => x.code == n)

theorem RemovalOfAccess.ofCode_code (x : RemovalOfAccess) : RemovalOfAccess.ofCode x.code = some x := by
  cases x <;> rfl

@[req "REQ-29212-5.3.126-002"]
theorem RemovalOfAccess.values_1 :
    RemovalOfAccess.ofCode 0 = some .removalOfAccess := rfl

/-- `Default-Bearer-Indication` (AVP 2844). -/
@[req "REQ-29212-5.3.132-001"]
inductive DefaultBearerValue where
  | bindToDefault
  | bindToApplicable
  deriving DecidableEq, Repr

/-- Wire value. -/
def DefaultBearerValue.code : DefaultBearerValue → Nat
  | .bindToDefault => 0
  | .bindToApplicable => 1

/-- Decoder of the wire value. -/
def DefaultBearerValue.ofCode (n : Nat) : Option DefaultBearerValue :=
  [.bindToDefault, .bindToApplicable].find? (fun x => x.code == n)

theorem DefaultBearerValue.ofCode_code (x : DefaultBearerValue) : DefaultBearerValue.ofCode x.code = some x := by
  cases x <;> rfl

@[req "REQ-29212-5.3.132-002" "REQ-29212-5.3.132-003"]
theorem DefaultBearerValue.values_1 :
    DefaultBearerValue.ofCode 0 = some .bindToDefault ∧
    DefaultBearerValue.ofCode 1 = some .bindToApplicable := ⟨rfl, rfl⟩

end FiveGLean.TS29212
