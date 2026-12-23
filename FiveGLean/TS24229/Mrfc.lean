/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24229.Sip

/-!
# TS 24.229 clauses 5.8 and 5.8A: the MRFC and the MRB

Tones and announcements, ad hoc conferences and transcoding at the MRFC, plus the common
priority and logging rules of the MRB.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

@[req "REQ-24229-5.8.1-001" "REQ-24229-5.8.1-002" "REQ-24229-5.8A-001"
  "REQ-24229-5.8A-002"]
def mediaPriority (supported : Bool) (previous latest : Option Nat) : Nat :=
  if supported then (latest.or previous).getD 0 else 0

@[req "REQ-24229-5.8.1-003" "REQ-24229-5.8.1-004"]
def mrfcInsertsSaved (method : String) (addresses : Bool) : Bool :=
  method != "CANCEL" && (!addresses || method != "ACK")

/-- The GRUU of the MRFC contact is valid for the dialog and handled outside it. -/
@[req "REQ-24229-5.8.1-005" "REQ-24229-5.8.1-006" "REQ-24229-5.8.1-007"]
def mrfcHandlesGruu (live : List String) (ruri : String) : Bool := live.contains ruri

@[req "REQ-24229-5.8.1-008" "REQ-24229-5.8A-003"]
def mediaMustLog (policy : Bool) (m : Msg) : Bool :=
  policy && m.headers.any fun h => h.name == "Session-ID" && h.hasParam "logme"

@[req "REQ-24229-5.8.1-009"]
def mrfcResponseSource (policy : Bool) (feParam : String) (m : Msg) : Msg :=
  let source : Header :=
    { name := "Response-Source", params := [pv "fe" ("urn:3gpp:fe:mrfc" ++ feParam)] }
  if policy then m.add [source] else m

/-! ## MRFC as terminating UA (clause 5.8.2) -/

/-- Responses and requests of the MRFC carry P-Asserted-Identity. -/
@[req "REQ-24229-5.8.2.1.1.1-001" "REQ-24229-5.8.2.1.2-001"]
def mrfcAssert (identity : String) (m : Msg) : Msg := m.add [hdr "P-Asserted-Identity" identity]

/-- Charging values stored from the initial INVITE. -/
@[req "REQ-24229-5.8.2.1.1.1-002" "REQ-24229-5.8.2.1.1.1-003"
  "REQ-24229-5.8.2.1.1.1-004"]
def mrfcStore (keepFe : Bool) (m : Msg) : Option String × Option String × List String :=
  let v := m.header? "P-Charging-Vector"
  (v.bind (·.paramValue? "icid-value"),
    if keepFe then v.bind (·.paramValue? "fe-identifier") else none,
    m.values "P-Charging-Function-Addresses")

/-- The stored "fe-identifier" and an own "fe-addr" go into the vector. -/
@[req "REQ-24229-5.8.2.1.1.1-005"]
def mrfcFeParams (stored : Option String) (own : String) : List Param :=
  (stored.map fun s => [pv "fe-identifier" s]).getD [] ++ [pv "fe-identifier" ("fe-addr=" ++ own)]

/-- What an INVITE asks of the MRFC. -/
inductive MrfcService where
  | toneOrAnnouncement
  | adHocConference
  | addParty
  | transcodingWithSdp
  | transcodingWithoutSdp
  deriving DecidableEq, Repr

/-- First responses: 100 (Trying), or 183 with the supported codecs for a transcoding request
without SDP. -/
@[req "REQ-24229-5.8.2.1.1.2-001" "REQ-24229-5.8.2.1.1.2-002"
  "REQ-24229-5.8.2.1.1.3-001" "REQ-24229-5.8.2.1.1.3-003"]
def mrfcFirstResponse (codecs : String) : MrfcService → Msg
  | .transcodingWithoutSdp => { start := .response 183, bodies := [("application/sdp", codecs)] }
  | _ => { start := .response 100 }

@[req "REQ-24229-5.8.2.1.1.3-004" "REQ-24229-5.8.2.1.1.4-001"
  "REQ-24229-5.8.2.1.1.4-002" "REQ-24229-5.8.2.1.1.4-003"]
theorem mrfcTrying (c : String) :
    (mrfcFirstResponse c .adHocConference).code? = some 100 ∧
    (mrfcFirstResponse c .addParty).code? = some 100 ∧
    (mrfcFirstResponse c .transcodingWithSdp).code? = some 100 := ⟨rfl, rfl, rfl⟩

@[req "REQ-24229-5.8.2.1.1.4-004" "REQ-24229-5.8.2.1.1.4-005"]
theorem mrfcCodecList (c : String) :
    (mrfcFirstResponse c .transcodingWithoutSdp).code? = some 183 ∧
    (mrfcFirstResponse c .transcodingWithoutSdp).bodies = [("application/sdp", c)] :=
  ⟨rfl, rfl⟩

@[req "REQ-24229-5.8.2.1.2-002"]
def mrfcInitialRequest (method uri identity icid : String) : Msg :=
  let v : Header := { name := "P-Charging-Vector", params := [pv "icid-value" icid] }
  { start := .request method uri, headers := [hdr "P-Asserted-Identity" identity, v] }

/-- An ACK may start the tone or announcement. -/
@[req "REQ-24229-5.8.2.2.1-001"]
def startsPlaying (ackReceived : Bool) : Bool := ackReceived

@[req "REQ-24229-5.8.2.1.1.3-002"]
theorem mrfcAdHoc (c : String) :
    mrfcFirstResponse c .adHocConference = { start := .response 100 } := rfl

/-- After the PRACK the 200 (OK) waits for the MRFP grant. -/
@[req "REQ-24229-5.8.2.2.2-001" "REQ-24229-5.8.2.2.2-002"]
def prackAnswer (granted : Bool) : Option Nat := if granted then some 200 else none

/-! ## Release, re-INVITE and OPTIONS (clauses 5.8.3 to 5.8.5) -/

/-- A timed session that expires, or a released tone resource, ends with a BYE. -/
@[req "REQ-24229-5.8.3.2.1-001" "REQ-24229-5.8.3.2.1-003" "REQ-24229-5.8.3.2.1-004"]
def releaseTone (expired resourceReleased : Bool) (uri : String) : Option Msg :=
  if expired || resourceReleased then some { start := .request "BYE" uri } else none

@[req "REQ-24229-5.8.3.2.1-002"]
theorem releaseTone_expired (r : Bool) (u : String) :
    releaseTone true r u = some { start := .request "BYE" u } := rfl

/-- A conferencing re-INVITE: 100, optionally 183, then 200 once the MRFP grants it. -/
@[req "REQ-24229-5.8.4.1.1.1-001" "REQ-24229-5.8.4.1.1.1-002"
  "REQ-24229-5.8.4.1.1.1-003" "REQ-24229-5.8.4.1.1.1-004"]
def conferenceResponses (progress granted : Bool) : List Nat :=
  [100] ++ (if progress then [183] else []) ++ (if granted then [200] else [])

@[req "REQ-24229-5.8.5-001"]
def mrfcOptionsBody (include_ : Bool) (capabilities : String) : List (String × String) :=
  if include_ then [("application/sdp", capabilities)] else []

#guard conferenceResponses true true = [100, 183, 200]

end FiveGLean.TS24229
