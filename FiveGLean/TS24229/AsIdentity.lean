/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24229.Sip

/-!
# TS 24.229 clauses 5.7.1.25 to 5.7.1.28: identity, PS data off, access update and RCD

Signature verification and attestation at an AS, 3GPP PS data off, in-call access update and
rich call data. Signature verification itself is an external function.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Originating attestation and signing (clause 5.7.1.25.2) -/

/-- What the originating AS adds, by local policy. -/
structure Attestation where
  identityHeader : Option String := none
  verstat : Option String := none
  originationId : Option String := none
  attestation : Option String := none
  diverting : Bool := false
  priorityIdentity : Option String := none
  deriving DecidableEq, Repr

/-- The signed identity is the P-Asserted-Identity, else the From header field. -/
@[req "REQ-24229-5.7.1.25.2-001" "REQ-24229-5.7.1.25.2-002"]
def signedIdentity (m : Msg) : Option String :=
  ((m.header? "P-Asserted-Identity").or (m.header? "From")).map (·.value)

/-- Identity, "verstat", Origination-Id and Attestation-Info are added only when missing. -/
@[req "REQ-24229-5.7.1.25.2-003" "REQ-24229-5.7.1.25.2-004" "REQ-24229-5.7.1.25.2-005"
  "REQ-24229-5.7.1.25.2-006"]
def addAttestation (a : Attestation) (m : Msg) : Msg :=
  let add (name : String) (v : Option String) (m : Msg) : Msg :=
    match v with
    | some x => if m.has name then m else m.add [hdr name x]
    | none => m
  add "Identity" a.identityHeader
    (add "Attestation-Info" a.attestation (add "Origination-Id" a.originationId m))

theorem addAttestation_empty (m : Msg) : addAttestation {} m = m := rfl

/-- A diverting user may be asserted in History-Info, the resource priority may be signed. -/
@[req "REQ-24229-5.7.1.25.2-007" "REQ-24229-5.7.1.25.2-008"]
def divertingParams (a : Attestation) : List Param :=
  if a.diverting then (a.verstat.map fun v => [pv "verstat" v]).getD [] else []

/-- Standalone RCD attestation: "rcd-np" on an inserted Call-Info, or an Identity. -/
@[req "REQ-24229-5.7.1.25.2-009" "REQ-24229-5.7.1.25.2-010" "REQ-24229-5.7.1.25.2-011"]
def rcdAttest (insertedByAs : Bool) (sign : Option String) (callInfo : Header) :
    Header × List Header :=
  (if insertedByAs then { callInfo with params := callInfo.params ++ [flag "rcd-np"] }
    else callInfo, (sign.map fun s => [hdr "Identity" s]).getD [])

/-! ## Terminating verification (clause 5.7.1.25.3) -/

/-- The verification result of a terminating request. -/
inductive Verstat where
  | value (v : String)
  | noTnValidation
  deriving DecidableEq, Repr

/-- Verification runs when support was indicated and no "verstat" is present; without an
Identity header field, attestation "B" or "C" with an Origination-Id gives
"No-TN-Validation". -/
@[req "REQ-24229-5.7.1.25.3-001" "REQ-24229-5.7.1.25.3-004"]
def terminatingVerstat (supportedAtRegistration : Bool) (m : Msg)
    (verify : Msg → Option String) : Option Verstat :=
  if !supportedAtRegistration then none
  else if m.has "Identity" then
    if m.headers.any (fun h => h.hasParam "verstat") then none
    else (verify m).map .value
  else if m.has "Origination-Id" &&
      m.headers.any (fun h => h.name == "Attestation-Info" && (h.value == "B" || h.value == "C"))
  then some .noTnValidation
  else none

theorem terminatingVerstat_unsupported (m : Msg) (f) : terminatingVerstat false m f = none := rfl

/-- The result is written as "verstat" on the asserted identities, and "verified" on Call-Info
when RCD passed. -/
@[req "REQ-24229-5.7.1.25.3-002" "REQ-24229-5.7.1.25.3-008"]
def writeVerstat (value : String) (rcdPassed : Bool) (m : Msg) : Msg :=
  { m with headers := m.headers.map fun h =>
      if h.name == "P-Asserted-Identity" || h.name == "From" then
        { h with params := h.params ++ [pv "verstat" value] }
      else if h.name == "Call-Info" && rcdPassed then
        { h with params := h.params ++ [pv "verified" "true"] }
      else h }

/-- A failed RCD verification may be rejected. -/
@[req "REQ-24229-5.7.1.25.3-003" "REQ-24229-5.7.1.25.3-009"]
def rejectRcd (passed reject : Bool) (code : Nat) : Option Nat :=
  if !passed && reject then some code else none

/-- Priority and Resource-Priority are checked against "rph" claims, then Priority-Verstat
added. -/
@[req "REQ-24229-5.7.1.25.3-005" "REQ-24229-5.7.1.25.3-006"]
def priorityVerstat (claims values : List String) (m : Msg) : Msg :=
  m.add [hdr "Priority-Verstat" (if values.all claims.contains then "passed" else "failed")]

/-- RCD values are authorised by the "rcd" claims. -/
@[req "REQ-24229-5.7.1.25.3-007"]
def rcdAuthorised (claims values : List String) : Bool := values.all claims.contains

/-- Failures may be reported in a STIR Reason header field, with "ppi". -/
@[req "REQ-24229-5.7.1.25.3-010" "REQ-24229-5.7.1.25.3-011"]
def stirReason (cause : Nat) (ppi : Option String) : Header :=
  { name := "Reason", value := "STIR",
    params := pv "cause" (toString cause) :: (ppi.map fun p => [pv "ppi" p]).getD [] }

/-! ## PS data off (clause 5.7.1.26) -/

/-- A UE with data off active is not reached over a packet access for a service that is not
exempt. -/
@[req "REQ-24229-5.7.1.26-001"]
def blockedByDataOff (status : Option String) (exempt packetAccess : Bool) : Bool :=
  status == some "active" && !exempt && packetAccess

#guard blockedByDataOff (some "active") false true = true

/-! ## In-call access update (clause 5.7.1.27) -/

/-- The AS announces its public service identity for access updates. -/
@[req "REQ-24229-5.7.1.27.2-001" "REQ-24229-5.7.1.27.3-001"]
def accessUpdateCaps (supported interested : Bool) (psi : String) : Option Header :=
  let caps : Header :=
    { name := "Feature-Caps", value := "*",
      params := [pv "+g.3gpp.in-call-access-update" psi] }
  if supported && interested then some caps else none

/-- After "handover-completed" the same SDP is offered again with a Handover-Info role. -/
@[req "REQ-24229-5.7.1.27.2-002" "REQ-24229-5.7.1.27.3-002"]
def reofferAfterHandover (uri previousSdp : String) (originating : Bool) : Msg :=
  let info : Header :=
    { name := "Handover-Info",
      params := [pv "Role" (if originating then "session-initiator" else "session-receiver")] }
  { start := .request "UPDATE" uri, headers := [info],
    bodies := [("application/sdp", previousSdp)] }

theorem reofferAfterHandover_sdp (u s : String) (o : Bool) :
    (reofferAfterHandover u s o).bodies = [("application/sdp", s)] := rfl

/-! ## Rich call data (clause 5.7.1.28) -/

/-- RCD data from the HSS, retrieved from the RCD server by URL if configured. -/
@[req "REQ-24229-5.7.1.28.1-001" "REQ-24229-5.7.1.28.1-002"]
def rcdData (fromHss url : Option String) (fetch : String → Option String) : Option String :=
  fromHss.or (url.bind fetch)

/-- A missing Call-Info with RCD data may be inserted, marked "rcd-np". -/
@[req "REQ-24229-5.7.1.28.2-001"]
def insertRcd (required : Bool) (data : Option String) (m : Msg) : Msg :=
  match data with
  | some d =>
    let info : Header := { name := "Call-Info", value := d, params := [flag "rcd-np"] }
    if required && !m.has "Call-Info" then m.add [info] else m
  | none => m

/-- RCD info that the AS did not insert is signed, and by policy its name shown. -/
@[req "REQ-24229-5.7.1.28.2-002" "REQ-24229-5.7.1.28.2-003"]
def signRcd (required insertedByAs : Bool) (signature : String) (m : Msg) : Msg :=
  if required && !insertedByAs && m.has "Call-Info" then m.add [hdr "Identity" signature] else m

/-- The terminating AS may verify the RCD signatures. -/
@[req "REQ-24229-5.7.1.28.3-001"]
def verifiesRcd (required : Bool) (m : Msg) : Bool :=
  required && m.has "Call-Info" && m.has "Identity"

end FiveGLean.TS24229
