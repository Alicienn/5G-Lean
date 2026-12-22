/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29518.DataRules
import FiveGLean.TS24501.Msg.Dispatch
import FiveGLean.TS24501.IE.Mm2D

/-!
# TS 29.518: simple types, enumerations and binary parts of `Namf_Communication`

Clauses 6.1.6.3 and 6.1.6.4. The N1 message content and the UE security
capability are decoded with the TS 24.501 codecs of this repository.
-/

namespace FiveGLean.TS29518.Data.CommValues

open FiveGLean.Spec

/-! ## Simple data types (Table 6.1.6.3.2-1) -/

@[req "REQ-29518-6.1.6.3.2-001"]
def simpleTypes : List String :=
  ["EpsBearerId", "Ppi", "NasCount", "5GMmCapability", "UeSecurityCapability",
   "S1UeNetworkCapability", "DrxParameter", "OmcIdentifier", "MSClassmark2", "SupportedCodec",
   "UePolicyContainer"]

def epsBearerIdOk (n : Nat) : Bool := n ≤ 15
def ppiOk (n : Nat) : Bool := n ≤ 7

/-- The OMC identifier names the centre that receives Trace Records (1 to 20 characters). -/
@[req "REQ-29518-6.1.6.3.2-002"]
def omcIdentifierOk (s : String) : Bool := 1 ≤ s.length && s.length ≤ 20

/-! ## `PolicyReqTrigger` (Table 6.1.6.3.15-1) -/

/-- Which policy request a trigger causes. -/
inductive PolicyKind | am | ue | either
  deriving DecidableEq, Repr

structure Trigger where
  name : String
  kind : PolicyKind
  deriving DecidableEq, Repr

@[req "REQ-29518-6.1.6.3.15-001"]
def locationChange : Trigger := ⟨"LOCATION_CHANGE", .am⟩
@[req "REQ-29518-6.1.6.3.15-002"]
def praChange : Trigger := ⟨"PRA_CHANGE", .am⟩
/-- The sentence does not say which policy is requested. -/
@[req "REQ-29518-6.1.6.3.15-003"]
def allowedNssaiChange : Trigger := ⟨"ALLOWED_NSSAI_CHANGE", .either⟩
@[req "REQ-29518-6.1.6.3.15-004"]
def nwdafDataChange : Trigger := ⟨"NWDAF_DATA_CHANGE", .am⟩
@[req "REQ-29518-6.1.6.3.15-005"]
def plmnChange : Trigger := ⟨"PLMN_CHANGE", .ue⟩
@[req "REQ-29518-6.1.6.3.15-006"]
def conStateChange : Trigger := ⟨"CON_STATE_CHANGE", .ue⟩
@[req "REQ-29518-6.1.6.3.15-007"]
def smfSelectChange : Trigger := ⟨"SMF_SELECT_CHANGE", .am⟩
@[req "REQ-29518-6.1.6.3.15-008"]
def accessTypeChange : Trigger := ⟨"ACCESS_TYPE_CHANGE", .am⟩
@[req "REQ-29518-6.1.6.3.15-009"]
def satBackhaulChange : Trigger := ⟨"SAT_BACKHAUL_CHANGE", .ue⟩
@[req "REQ-29518-6.1.6.3.15-010"]
def confNssaiChange : Trigger := ⟨"CONF_NSSAI_CHANGE", .ue⟩
@[req "REQ-29518-6.1.6.3.15-011"]
def lboInfoChange : Trigger := ⟨"LBO_INFO_CHANGE", .ue⟩

def triggers : List Trigger :=
  [locationChange, praChange, allowedNssaiChange, nwdafDataChange, plmnChange, conStateChange,
   smfSelectChange, accessTypeChange, satBackhaulChange, confNssaiChange, lboInfoChange]

theorem trigger_names_unique : (triggers.map (·.name)).Nodup := by decide

/-! ## `RatSelector` (Table 6.1.6.3.16-1) -/

inductive RatSelector | eutra | nr
  deriving DecidableEq, Repr

inductive RanNode | ngEnb | gnb
  deriving DecidableEq, Repr

/-- The nodes an N2 information transfer reaches under a RAT selector. -/
@[req "REQ-29518-6.1.6.3.16-001" "REQ-29518-6.1.6.3.16-002"]
def selected : RatSelector → RanNode → Bool
  | .eutra, n => n == .ngEnb
  | .nr, n => n == .gnb

theorem selected_exclusive (n : RanNode) : selected .eutra n ≠ selected .nr n := by
  cases n <;> decide

/-! ## Binary data (clause 6.1.6.4) -/

/-- The binary parts that a multipart body of this API can carry. -/
inductive Binary | n1Message | n2Information | mobileTerminatedData | gtpcMessage
  deriving DecidableEq, Repr

@[req "REQ-29518-6.1.6.4.1-001"]
def binaries : List Binary := [.n1Message, .n2Information, .mobileTerminatedData, .gtpcMessage]

@[req "REQ-29518-6.1.6.4.2-001" "REQ-29518-6.1.6.4.3.1-001" "REQ-29518-6.1.6.4.4-001"
  "REQ-29518-6.1.6.4.5-001"]
def contentType : Binary → String
  | .n1Message => "application/vnd.3gpp.5gnas"
  | .n2Information => "application/vnd.3gpp.ngap"
  | .mobileTerminatedData => "application/vnd.3gpp.5gnas"
  | .gtpcMessage => "application/vnd.3gpp.gtpc"

/-- Decode an N1 message part as a 5GS NAS message of TS 24.501. -/
@[req "REQ-29518-6.1.6.4.2-001"]
def decodeN1 (bs : List UInt8) : Except FiveGLean.Core.DecodeError FiveGLean.TS24501.Msg.NasPdu :=
  FiveGLean.TS24501.Msg.NasPdu.decode bs

theorem decodeN1_encode (m : FiveGLean.TS24501.Msg.NasPdu) (h : m.WellFormed) :
    decodeN1 m.encode = .ok m :=
  FiveGLean.TS24501.Msg.NasPdu.decode_encode m h

/-- Decode the `ueSecurityCapability` bytes of an MM context. -/
def decodeSecurityCapability := FiveGLean.TS24501.IE.Mm2.UeSecurityCapability.decode

/-- Messages that an N1 part may carry (examples of the specification). -/
@[req "REQ-29518-6.1.6.4.2-002" "REQ-29518-6.1.6.4.2-003" "REQ-29518-6.1.6.4.2-004"
  "REQ-29518-6.1.6.4.2-005"]
def n1SmExamples : List String :=
  ["PDU SESSION MODIFICATION COMMAND", "PDU SESSION RELEASE COMMAND",
   "PDU SESSION ESTABLISHMENT ACCEPT"]

@[req "REQ-29518-6.1.6.4.2-006" "REQ-29518-6.1.6.4.2-007" "REQ-29518-6.1.6.4.2-008"
  "REQ-29518-6.1.6.4.2-009"]
def n1MmAndPolicyExamples : List String :=
  ["UE Positioning Request", "REGISTRATION REQUEST", "MANAGE UE POLICY COMMAND",
   "MANAGE UE POLICY COMPLETE", "MANAGE UE POLICY REJECT", "UE STATE INDICATION"]

@[req "REQ-29518-6.1.6.4.2-010" "REQ-29518-6.1.6.4.2-011" "REQ-29518-6.1.6.4.2-012"
  "REQ-29518-6.1.6.4.2-013"]
def n1OtherExamples : List String :=
  ["UE POLICY PROVISIONING REQUEST", "UE POLICY PROVISIONING REJECT",
   "lcs-PeriodicTriggeredInvoke", "lcs-EventReport", "lcs-CancelDeferredLocation",
   "PRU association and disassociation", "CP-DATA", "CP-ACK", "CP-ERROR"]

@[req "REQ-29518-6.1.6.4.2-014"]
def n1UppExamples : List String := ["UPP-CM"]

/-! ### N2 information content (clauses 6.1.6.4.3.2 and 6.1.6.4.3.3) -/

/-- NGAP IEs that each N2 information class may encode. -/
@[req "REQ-29518-6.1.6.4.3.2-001" "REQ-29518-6.1.6.4.3.2-002" "REQ-29518-6.1.6.4.3.2-003"]
def smRanNrppaIes (cls : String) : List String :=
  if cls = "SM" then
    ["PDU Session Resource Setup Request Transfer",
     "PDU Session Resource Release Command Transfer",
     "PDU Session Resource Modify Request Transfer", "Handover Command Transfer",
     "Handover Required Transfer", "Handover Preparation Unsuccessful Transfer",
     "Secondary RAT Data Usage Report Transfer"]
  else if cls = "RAN" then
    ["Source to Target Transparent Container", "Target to Source Transparent Container",
     "Target to Source Failure Transparent Container", "UE Radio Capability",
     "UE Radio Capability for Paging", "SON Configuration Transfer",
     "RAN Status Transfer Transparent Container",
     "Early Status Transfer Transparent Container", "RIM Information Transfer"]
  else if cls = "NRPPa" then ["NRPPa-PDU"]
  else []

@[req "REQ-29518-6.1.6.4.3.2-004" "REQ-29518-6.1.6.4.3.2-005" "REQ-29518-6.1.6.4.3.2-006"
  "REQ-29518-6.1.6.4.3.2-007"]
def sidelinkIes (cls : String) : List String :=
  if cls = "V2X" then ["PC5 QoS Parameters"]
  else if cls = "PROSE" then
    ["5G ProSe PC5 QoS Parameters", "5G ProSe Authorized",
     "5G ProSe UE PC5 Aggregate Maximum Bit Rate"]
  else if cls = "RANGING_SL" then ["Ranging and Sidelink Positioning Service Information"]
  else if cls = "A2X" then ["PC5 QoS Parameters"]
  else []

/-- NGAP messages that the message-based classes encode. -/
@[req "REQ-29518-6.1.6.4.3.3-001" "REQ-29518-6.1.6.4.3.3-002" "REQ-29518-6.1.6.4.3.3-008"
  "REQ-29518-6.1.6.4.3.3-011"]
def classMessages (cls : String) : List String :=
  if cls = "PWS" then ["WRITE-REPLACE WARNING REQUEST", "PWS CANCEL REQUEST"]
  else if cls = "PWS-BCAL" then ["WRITE-REPLACE WARNING RESPONSE", "PWS CANCEL RESPONSE"]
  else if cls = "PWS-RF" then ["PWS RESTART INDICATION", "PWS FAILURE INDICATION"]
  else if cls = "TSS" then
    ["TIMING SYNCHRONISATION STATUS REQUEST", "TIMING SYNCHRONISATION STATUS RESPONSE",
     "TIMING SYNCHRONISATION STATUS FAILURE", "TIMING SYNCHRONISATION STATUS REPORT"]
  else []

/-- Class `RAN` carries any UE specific uplink NGAP message. -/
@[req "REQ-29518-6.1.6.4.3.3-010"]
def ranMessageAllowed (ueSpecificUplink : Bool) : Bool := ueSpecificUplink

/-! ### PWS processing by the AMF -/

/-- The area lists an AMF received from each NG-RAN node for one warning message
(`none` when the node's response carried no list). -/
abbrev AreaLists := List (String × Option (List Nat))

structure PwsNotify where
  areas : List Nat
  bcEmptyAreaList : List String
  deriving DecidableEq, Repr

/-- Aggregate Broadcast Completed (or Cancelled) Area Lists before notifying: the
areas are merged and the nodes that sent no list are named. -/
@[req "REQ-29518-6.1.6.4.3.3-003" "REQ-29518-6.1.6.4.3.3-004" "REQ-29518-6.1.6.4.3.3-005"]
def aggregate (l : AreaLists) : PwsNotify where
  areas := l.flatMap fun p => p.2.getD []
  bcEmptyAreaList := (l.filter fun p => p.2.isNone).map Prod.fst

theorem mem_bcEmptyAreaList (l : AreaLists) (n : String) :
    n ∈ (aggregate l).bcEmptyAreaList ↔ (n, none) ∈ l := by
  simp [aggregate, Option.isNone_iff_eq_none]

theorem mem_areas (l : AreaLists) (a : Nat) :
    a ∈ (aggregate l).areas ↔ ∃ n as, (n, some as) ∈ l ∧ a ∈ as := by
  simp only [aggregate, List.mem_flatMap, Prod.exists]
  constructor
  · rintro ⟨n, o, h, ha⟩
    cases o with
    | none => simp at ha
    | some as => exact ⟨n, as, h, ha⟩
  · rintro ⟨n, as, h, ha⟩
    exact ⟨n, some as, h, ha⟩

/-- Restart and failure indications are forwarded unchanged, after the Message Type. -/
@[req "REQ-29518-6.1.6.4.3.3-006" "REQ-29518-6.1.6.4.3.3-007" "REQ-29518-6.1.6.4.3.3-009"]
def pwsIndicationIes (messageType : String) (encoded : List String) : List String :=
  messageType :: encoded

theorem messageType_first (m : String) (e : List String) :
    (pwsIndicationIes m e).head? = some m := rfl

/-! ### GTP-C messages (clause 6.1.6.4.5) -/

/-- The carried GTP-C message keeps its UDP and IP headers. -/
structure GtpcPart where
  ipHeader : List UInt8
  udpHeader : List UInt8
  message : List UInt8

@[req "REQ-29518-6.1.6.4.5-002"]
def GtpcPart.bytes (p : GtpcPart) : List UInt8 := p.ipHeader ++ p.udpHeader ++ p.message

@[req "REQ-29518-6.1.6.4.5-003" "REQ-29518-6.1.6.4.5-004" "REQ-29518-6.1.6.4.5-005"]
def gtpcExamples : List String := ["Forward Relocation Request", "Relocation Cancel Request"]

end FiveGLean.TS29518.Data.CommValues
