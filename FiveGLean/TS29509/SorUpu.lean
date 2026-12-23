/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29509.Operations
import FiveGLean.TS33501.HomeCounters
import FiveGLean.TS29571.Subscription

/-!
# TS 29.509: `Nausf_SoRProtection` and `Nausf_UPUProtection` (clauses 5.3, 5.4,
6.2 and 6.3)

The UDM asks the AUSF that authenticated the UE to protect Steering of Roaming
or UE Parameters Update information with K_AUSF. The MACs are those of TS 33.501
annexes A.17 to A.20 (`FiveGLean.Crypto.Kdf`), the counters those of
`FiveGLean.TS33501.KausfCounters`. The octet encodings of the SoR header, the
steering list and the UPU data (TS 24.501 clause 9.11.3.51 and 9.11.3.53A) are
parameters.
-/

namespace FiveGLean.TS29509

open FiveGLean.Spec FiveGLean.TS29500 FiveGLean.TS29518.Api
open FiveGLean.TS33501 FiveGLean.Crypto.Kdf
open FiveGLean.TS29571 (SupportedFeatures)

/-! ## State shared by both services -/

/-- The AUSF keeps K_AUSF and its counters per SUPI. -/
abbrev HomeState := List (Octets × KausfCounters)

def HomeState.find (s : HomeState) (supi : Octets) : Option KausfCounters :=
  (s.find? (·.1 == supi)).map (·.2)

def HomeState.set (s : HomeState) (supi : Octets) (k : KausfCounters) : HomeState :=
  (supi, k) :: s.filter (·.1 != supi)

/-- A successful authentication stores the latest K_AUSF and restarts the
counters. -/
def HomeState.onNewKausf (s : HomeState) (supi k : Octets) : HomeState :=
  s.set supi (ausfOnNewKausf k)

theorem HomeState.find_set (s : HomeState) (supi : Octets) (k : KausfCounters) :
    (s.set supi k).find supi = some k := by simp [HomeState.set, HomeState.find]

/-- Two big-endian octets of a counter. -/
def counterOctets (c : Nat) : Octets := [UInt8.ofNat (c / 256), UInt8.ofNat (c % 256)]

/-! ## Steering of Roaming: data (clause 6.2.6) -/

/-- `SteeringInfo`: a preferred PLMN, with its access technologies (none means
all are equivalent). -/
structure SteeringInfo where
  plmnId : FiveGLean.TS29571.PlmnId
  accessTechList : List String := []

/-- `SteeringContainer`: the priority list (highest first) or a secured packet. -/
inductive SteeringContainer where
  | list (infos : List SteeringInfo)
  | securedPacket (packet : Octets)

/-- `SorInfo` (Table 6.2.6.2.2-1). -/
@[req "REQ-29509-6.2.6.2.2-001" "REQ-29509-6.2.6.2.2-002" "REQ-29509-5.3.2.2.1-003"]
structure SorInfo where
  /-- True: the UDM requests an acknowledgement, so SoR-XMAC-IUE is computed. -/
  ackInd : Bool
  steeringContainer : Option SteeringContainer := none
  /-- SOR header, octet 4 of the SOR transparent container. -/
  sorHeader : Option Octets := none
  sorTransparentInfo : Option Octets := none
  supportedFeatures : Option SupportedFeatures := none

/-- The container is absent when the list in the USIM needs no change, and the
list is not empty when present. -/
@[req "REQ-29509-6.2.6.2.2-003" "REQ-29509-6.2.6.2.2-006" "REQ-29509-6.2.6.3.2-001" "REQ-29509-6.2.3.2.4.2.2-002"]
def sorInfoOk (listChangeNeeded : Bool) (i : SorInfo) : Bool :=
  (listChangeNeeded || (i.steeringContainer.isNone && i.sorTransparentInfo.isNone)) &&
    match i.steeringContainer with
    | some (.list l) => !l.isEmpty
    | _ => true

/-- An AUSF that accepts transparent containers gets the SOR header, and possibly
the transparent information; `supportedFeatures` follows clause 6.2.9. -/
@[req "REQ-29509-6.2.6.2.2-004" "REQ-29509-6.2.6.2.2-005" "REQ-29509-6.2.6.2.2-007"]
def sorTransparentOk (ausfTransparent consumerHasFeatures : Bool) (i : SorInfo) : Bool :=
  (!ausfTransparent || i.sorHeader.isSome) && (ausfTransparent || i.sorTransparentInfo.isNone) &&
    requestFeaturesOk sorApi "SorProtection" i.supportedFeatures consumerHasFeatures

/-- `SorSecurityInfo` (Table 6.2.6.2.3-1). -/
@[req "REQ-29509-6.2.6.2.3-001"]
structure SorSecurityInfo where
  sorMacIausf : Octets
  counterSor : Octets
  sorXmacIue : Option Octets := none
  deriving DecidableEq, Repr

/-! ## Steering of Roaming: the operation -/

structure SorEnv where
  /-- Build the SOR header from the request (TS 24.501 clause 9.11.3.51). -/
  buildHeader : SorInfo → Octets
  encodeList : List SteeringInfo → Octets

/-- The SOR header of the MAC input: the one of the request, else built by the
AUSF. -/
@[req "REQ-29509-5.3.2.2.1-006" "REQ-29509-5.3.2.2.1-007"]
def sorHeaderOf (env : SorEnv) (i : SorInfo) : Octets := i.sorHeader.getD (env.buildHeader i)

/-- The optional P2 input of Annex A.17: the same parameters as the input of the
`Nausf_SoRProtection` request. -/
@[req "REQ-33501-A.17-003"]
def sorExtra (env : SorEnv) (i : SorInfo) : Octets :=
  match i.sorTransparentInfo, i.steeringContainer with
  | some t, _ => t
  | none, some (.list l) => env.encodeList l
  | none, some (.securedPacket p) => p
  | none, none => []

/-- `POST /{supi}/ue-sor`: compute SoR-MAC-IAUSF with the current counter, and
SoR-XMAC-IUE when an acknowledgement is requested. A counter about to wrap
around suspends the service; an unknown SUPI has no K_AUSF. -/
@[req "REQ-29509-5.3.2.2.1-002" "REQ-29509-5.3.2.2.1-004" "REQ-29509-5.3.2.2.1-005" "REQ-29509-5.3.2.2.1-010"]
def ueSor (env : SorEnv) (supi : Octets) (i : SorInfo) (s : HomeState) :
    HomeState × Reply SorSecurityInfo :=
  match s.find supi with
  | none => (s, contextNotFound)
  | some k =>
    match ausfSorUse k.sor with
    | none => (s, .problem 503 "COUNTER_WRAP")
    | some (c, ctr) =>
      let cnt := counterOctets c
      (s.set supi { k with sor := ctr },
        .ok 200 none
          { sorMacIausf := sorMacIAusf k.kausf (sorHeaderOf env i) cnt (sorExtra env i),
            counterSor := cnt,
            sorXmacIue := if i.ackInd then some (sorMacIUe k.kausf cnt) else none })

/-- The UDM may ask for SoR-XMAC-IUE: it is returned exactly when asked. -/
@[req "REQ-29509-5.3.2.2.1-001" "REQ-29509-6.2.3.2.4.1-001" "REQ-29509-6.2.3.2.4.2.2-003"]
theorem ueSor_xmac_iff_ack (env : SorEnv) (supi : Octets) (i : SorInfo) (s : HomeState)
    (st : Nat) (l : Option String) (b : SorSecurityInfo)
    (h : (ueSor env supi i s).2 = .ok st l b) : b.sorXmacIue.isSome = i.ackInd := by
  unfold ueSor at h
  split at h
  · simp [contextNotFound] at h
  · split at h
    · simp at h
    · simp at h; obtain ⟨_, _, rfl⟩ := h; cases i.ackInd <;> rfl

/-- `POST /{supi}/ue-sor`. -/
@[req "REQ-29509-6.2.3.2.2-001" "REQ-29509-6.2.3.2.4.2.2-001" "REQ-29509-5.3.2.2.1-008"]
def opUeSor : Op :=
  { method := .post, path := "/{supi}/ue-sor", variables := ["apiRoot", "supi"],
    request := some "SorInfo", success := [200], causes := [(503, "COUNTER_WRAP")] }

/-- The application error of the table. -/
@[req "REQ-29509-6.2.3.2.4.2.2-004" "REQ-29509-5.3.2.2.1-009"]
theorem opUeSor_causes : opUeSor.causes.all (fun c => causeOk sorApi c.1 c.2) = true := by decide

theorem ueSor_allowed (env : SorEnv) (supi : Octets) (i : SorInfo) (s : HomeState) :
    opUeSor.allowsReply (ueSor env supi i s).2 = true := by
  unfold ueSor
  repeat' split
  all_goals first
    | exact contextNotFound_allowed _
    | rfl

/-! ## UE Parameters Update: data (clause 6.3.6) -/

/-- `UpuData` (Table 6.3.6.2.4-1). -/
structure UpuSet where
  secPacket : Option Octets := none
  defaultConfNssai : List Nat := []
  routingId : Option String := none
  drei : Option Bool := none
  dreiEps : Option Bool := none
  aol : Option Bool := none
  disasterCondPlmnIds : List FiveGLean.TS29571.PlmnId := []

/-- The default configured S-NSSAIs are among the subscribed ones (identified
here by numbers); preferably only the default ones. -/
@[req "REQ-29509-6.3.6.2.4-001"]
def nssaiOk (single defaultSingle : List Nat) (d : UpuSet) : Bool :=
  d.defaultConfNssai.all fun n => single.contains n || defaultSingle.contains n

@[req "REQ-29509-6.3.6.2.4-002"]
def nssaiPreferred (defaultSingle : List Nat) (d : UpuSet) : Bool :=
  d.defaultConfNssai.all defaultSingle.contains

theorem preferred_is_ok (single defaultSingle : List Nat) (d : UpuSet)
    (h : nssaiPreferred defaultSingle d = true) : nssaiOk single defaultSingle d = true := by
  simp only [nssaiPreferred, nssaiOk, List.all_eq_true] at *
  intro n hn
  rw [h n hn, Bool.or_true]

/-- The UDM turns a routing indicator into a secured packet with the Nspaf
service before it reaches the AUSF and AMF. -/
@[req "REQ-29509-6.3.6.2.4-003"]
def udmSecureRoutingId (nspaf : String → Octets) (d : UpuSet) : UpuSet :=
  match d.routingId with
  | some r => { d with secPacket := some (nspaf r), routingId := none }
  | none => d

theorem secured_routingId_not_clear (nspaf : String → Octets) (d : UpuSet) :
    (udmSecureRoutingId nspaf d).routingId = none := by
  unfold udmSecureRoutingId
  split <;> simp [*]

/-- `UpuInfo` (Table 6.3.6.2.2-1). -/
@[req "REQ-29509-6.3.6.3.2-001" "REQ-29509-5.4.2.2.1-003" "REQ-29509-6.3.3.2.4.2.2-002"]
structure UpuInfo where
  upuDataList : List UpuSet
  /-- Two hexadecimal characters: one octet. -/
  upuHeader : Option UInt8 := none
  upuAckInd : Bool
  supportedFeatures : Option SupportedFeatures := none
  upuTransparentInfo : Option Octets := none

/-- `supportedFeatures` follows clause 6.3.9, transparent information is only
sent to an AUSF with `upuTransparentSupport`, and the data list is not empty. -/
@[req "REQ-29509-6.3.6.2.2-002" "REQ-29509-6.3.6.2.2-003"]
def upuInfoOk (ausfTransparent consumerHasFeatures : Bool) (i : UpuInfo) : Bool :=
  !i.upuDataList.isEmpty && (ausfTransparent || i.upuTransparentInfo.isNone) &&
    requestFeaturesOk upuApi "UpuProtection" i.supportedFeatures consumerHasFeatures

/-- `UpuSecurityInfo` (Table 6.3.6.2.3-1). -/
@[req "REQ-29509-6.3.6.2.3-001"]
structure UpuSecurityInfo where
  upuMacIausf : Octets
  counterUpu : Octets
  upuXmacIue : Option Octets := none
  deriving DecidableEq, Repr

/-! ## UE Parameters Update: the operation -/

/-- The MAC input data: the transparent information when present, so that
`upuDataList` is ignored, else the encoding of the list. -/
@[req "REQ-29509-6.3.6.2.2-001"]
def upuBytes (encode : Option UInt8 → List UpuSet → Octets) (i : UpuInfo) : Octets :=
  i.upuTransparentInfo.getD (encode i.upuHeader i.upuDataList)

theorem upuBytes_ignores_list (encode : Option UInt8 → List UpuSet → Octets) (i : UpuInfo)
    (t : Octets) (h : i.upuTransparentInfo = some t) (l : List UpuSet) :
    upuBytes encode { i with upuDataList := l } = upuBytes encode i := by simp [upuBytes, h]

/-- `POST /{supi}/ue-upu`. -/
@[req "REQ-29509-5.4.2.2.1-002" "REQ-29509-5.4.2.2.1-004" "REQ-29509-5.4.2.2.1-005" "REQ-29509-5.4.2.2.1-008"]
def ueUpu (encode : Option UInt8 → List UpuSet → Octets) (supi : Octets) (i : UpuInfo)
    (s : HomeState) : HomeState × Reply UpuSecurityInfo :=
  match s.find supi with
  | none => (s, contextNotFound)
  | some k =>
    match ausfUpuUse k.upu with
    | none => (s, .problem 503 "COUNTER_WRAP")
    | some (c, ctr) =>
      let cnt := counterOctets c
      (s.set supi { k with upu := ctr },
        .ok 200 none
          { upuMacIausf := upuMacIAusf k.kausf (upuBytes encode i) cnt,
            counterUpu := cnt,
            upuXmacIue := if i.upuAckInd then some (upuMacIUe k.kausf cnt) else none })

@[req "REQ-29509-5.4.2.2.1-001" "REQ-29509-6.3.3.2.4.1-001" "REQ-29509-6.3.3.2.4.2.2-003"]
theorem ueUpu_xmac_iff_ack (encode : Option UInt8 → List UpuSet → Octets) (supi : Octets)
    (i : UpuInfo) (s : HomeState) (st : Nat) (l : Option String) (b : UpuSecurityInfo)
    (h : (ueUpu encode supi i s).2 = .ok st l b) : b.upuXmacIue.isSome = i.upuAckInd := by
  unfold ueUpu at h
  split at h
  · simp [contextNotFound] at h
  · split at h
    · simp at h
    · simp at h; obtain ⟨_, _, rfl⟩ := h; cases i.upuAckInd <;> rfl

@[req "REQ-29509-6.3.3.2.2-001" "REQ-29509-6.3.3.2.4.2.2-001" "REQ-29509-5.4.2.2.1-006"]
def opUeUpu : Op :=
  { method := .post, path := "/{supi}/ue-upu", variables := ["apiRoot", "supi"],
    request := some "UpuInfo", success := [200], causes := [(503, "COUNTER_WRAP")] }

@[req "REQ-29509-6.3.3.2.4.2.2-004" "REQ-29509-5.4.2.2.1-007"]
theorem opUeUpu_causes : opUeUpu.causes.all (fun c => causeOk upuApi c.1 c.2) = true := by decide

theorem ueUpu_allowed (encode : Option UInt8 → List UpuSet → Octets) (supi : Octets)
    (i : UpuInfo) (s : HomeState) : opUeUpu.allowsReply (ueUpu encode supi i s).2 = true := by
  unfold ueUpu
  repeat' split
  all_goals first
    | exact contextNotFound_allowed _
    | rfl

end FiveGLean.TS29509
