/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.UeEmergency

/-!
# TS 24.229 clauses 5.1.6.11, 5.1.6.12, 5.1.6A and 5.1.6B: eCall and current location

eCall over IMS with its minimum set of data (MSD, RFC 8147), test eCall, transfer of an
updated MSD during a PSAP callback, and the provision of the current location on request.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-- How the eCall was initiated. -/
inductive EcallKind where
  | manual | automatic
  deriving DecidableEq, Repr

/-- The service URN of each kind (RFC 8147). -/
@[req "REQ-24229-5.1.6.11.1-001" "REQ-24229-5.1.6.11.1-002" "REQ-24229-5.1.6.11.2-002"]
def ecallUrn : EcallKind → String
  | .manual => "urn:service:sos.ecall.manual"
  | .automatic => "urn:service:sos.ecall.automatic"

theorem ecallUrn_sos (k : EcallKind) : ecallUrn k ∈ sosUrns := by
  cases k <;> simp [ecallUrn, sosUrns]

/-- The largest MSD, in octets. -/
def maxMsdOctets : Nat := 140

/-- The body and header fields added to an INVITE carrying an MSD: the MSD body part (at most
140 octets, "handling" optional), Accept for the control data and Recv-Info. -/
@[req "REQ-24229-5.1.6.11.2-003" "REQ-24229-5.1.6.11.2-004" "REQ-24229-5.1.6.11.2-005"
  "REQ-24229-5.1.6.11.2-006"]
def addMsd (indicated : Bool) (msd : String) (length : Nat) (m : Msg) : Option Msg :=
  if !indicated then some m
  else if maxMsdOctets < length then none
  else
    let m := m.add
      [hdr "Accept" "application/EmergencyCallData.Control+xml",
       hdr "Recv-Info" "EmergencyCallData.eCall.MSD",
       { name := "Content-Disposition", value := "by-reference",
         params := [pv "handling" "optional"] }]
    some { m with bodies := m.bodies ++ [("application/EmergencyCallData.eCall.MSD", msd)] }

/-- An MSD longer than 140 octets is never sent. -/
theorem addMsd_bounded (msd : String) (n : Nat) (m : Msg) (h : maxMsdOctets < n) :
    addMsd true msd n m = none := by
  simp [addMsd, h]

/-- The "ack" element of the control data of a response: whether it refers to the MSD sent
and whether it was received. -/
structure MsdAck where
  refersToMsd : Bool
  received : Option Bool
  deriving DecidableEq, Repr

/-- What the UE concludes from the final response to the INVITE. -/
inductive MsdOutcome where
  | success
  /-- Successful transfer, but the call failed: select a domain again if in limited service. -/
  | successCallFailed (reselect : Bool)
  | failure
  /-- Send the MSD in-band (TS 26.267) if the PSAP asks. -/
  | inBandOnRequest
  /-- Try the eCall again in a selected domain. -/
  | reselectDomain
  deriving DecidableEq, Repr

/-- The outcome from the response code and the "ack" element. -/
@[req "REQ-24229-5.1.6.11.2-007" "REQ-24229-5.1.6.11.2-008" "REQ-24229-5.1.6.11.2-009"
  "REQ-24229-5.1.6.11.2-010"]
def msdOutcome (code : Nat) (ack : Option MsdAck) (limitedService : Bool) : MsdOutcome :=
  let valid := ack.bind fun a => if a.refersToMsd then a.received else none
  if code = 200 then
    match valid with
    | some true => .success
    | some false => .failure
    | none => .inBandOnRequest
  else if (code = 486 ∨ code = 600 ∨ code = 603) ∧ valid = some true then
    .successCallFailed limitedService
  else .reselectDomain

@[req "REQ-24229-5.1.6.11.2-011" "REQ-24229-5.1.6.11.2-012"]
theorem msd_ack_decides (l : Bool) :
    msdOutcome 200 (some ⟨true, some true⟩) l = .success ∧
      msdOutcome 200 (some ⟨true, some false⟩) l = .failure := ⟨rfl, rfl⟩

theorem busy_with_ack :
    msdOutcome 486 (some ⟨true, some true⟩) true = .successCallFailed true ∧
      msdOutcome 500 none true = .reselectDomain := ⟨rfl, rfl⟩

/-- The attributes of the "actionResult" element refusing to send data. -/
def refusalResult (reason : String) : List (String × String) :=
  [("action", "send-data"), ("success", "false"), ("reason", reason)]

def renderAttrs (l : List (String × String)) : String :=
  String.intercalate " " (l.map fun a => a.1 ++ "=" ++ a.2)

/-- The INFO request answering a request for an updated MSD: the new MSD, or a control body
saying it cannot be provided. -/
@[req "REQ-24229-5.1.6.11.3-001" "REQ-24229-5.1.6.11.3-002" "REQ-24229-5.1.6.11.3-007"
  "REQ-24229-5.1.6.11.3-008"]
def updatedMsdInfo (target : String) (msd : Option String) (requestContentId : String)
    (reason : String := "unable to provide MSD") : Msg :=
  { start := .request "INFO" target
    headers := [hdr "Info-Package" "EmergencyCallData.eCall.MSD",
      hdr "Content-Disposition" "Info-Package"]
    bodies := match msd with
      | some d => [("application/EmergencyCallData.eCall.MSD", d)]
      | none => [("application/EmergencyCallData.Control+xml",
          "ack ref=" ++ requestContentId ++ " " ++ renderAttrs (refusalResult reason))] }

theorem updatedMsdInfo_body (t d r : String) :
    (updatedMsdInfo t (some d) r).bodies = [("application/EmergencyCallData.eCall.MSD", d)] ∧
      (updatedMsdInfo t none r).bodies.map (·.1) = ["application/EmergencyCallData.Control+xml"] :=
  ⟨rfl, rfl⟩

/-- Without a new MSD the answer is a control body, not an MSD. -/
theorem no_msd_answer (t r : String) :
    (updatedMsdInfo t none r).bodies.length = 1 := rfl

/-- The refusal names the action, says it did not succeed and why. -/
@[req "REQ-24229-5.1.6.11.3-010" "REQ-24229-5.1.6.11.3-011" "REQ-24229-5.1.6.11.3-012"]
theorem refusalResult_attributes (reason : String) :
    (refusalResult reason).lookup "action" = some "send-data" ∧
      (refusalResult reason).lookup "success" = some "false" ∧
      (refusalResult reason).lookup "reason" = some reason := ⟨rfl, rfl, rfl⟩

/-- The MIME parts of the multipart body, each with its "Content-Disposition" value. -/
def msdParts (m : Msg) : List (String × String) := m.bodies.map fun b => (b.1, "By-Reference")

/-- The control part is referenced by the Info-Package, and the multipart body is the
Info-Package body. -/
@[req "REQ-24229-5.1.6.11.3-014"]
theorem updatedMsdInfo_disposition (t r why : String) :
    msdParts (updatedMsdInfo t none r why) =
        [("application/EmergencyCallData.Control+xml", "By-Reference")] ∧
      hdr "Content-Disposition" "Info-Package" ∈ (updatedMsdInfo t none r why).headers := by
  refine ⟨rfl, ?_⟩
  simp [updatedMsdInfo]

/-! ## Current location (clause 5.1.6.12) -/

/-- The UE answers the INFO request, and after a 200 (OK) provides the location. -/
@[req "REQ-24229-5.1.6.12.2-002"]
def onLocationRequest (announced confirmed : Bool) : Option (Nat × Bool) :=
  if announced && confirmed then some (200, true) else none

/-- The PUBLISH request carrying the current location, or saying it is not available. -/
@[req "REQ-24229-5.1.6.12.3-007" "REQ-24229-5.1.6.12.3-008"]
def locationPublish (target : String) (location : Option String) : Msg :=
  { start := .request "PUBLISH" target
    bodies := [("application/pidf+xml", location.getD "location not available")] }

/-- The location is provided when available, at once or later; if the UE gives up obtaining
it, it says so. -/
@[req "REQ-24229-5.1.6.12.3-001" "REQ-24229-5.1.6.12.3-003" "REQ-24229-5.1.6.12.3-004"]
def locationReport (target : String) (location : Option String) (stillTrying : Bool) :
    Option Msg :=
  match location with
  | some l => some (locationPublish target (some l))
  | none => if stillTrying then none else some (locationPublish target none)

/-! ## Test eCall (clause 5.1.6A) -/

/-- How a test eCall is attempted: rejected in limited service, otherwise as a normal
(non-emergency) voice call. -/
inductive TestEcall where
  | rejected
  | circuitSwitched
  | ims (registerFirst : Bool)
  deriving DecidableEq, Repr

@[req "REQ-24229-5.1.6A-001" "REQ-24229-5.1.6A-002" "REQ-24229-5.1.6A-003"
  "REQ-24229-5.1.6A-004"]
def testEcallPlan (limitedService imsSelected registered : Bool) : TestEcall :=
  if limitedService then .rejected
  else if imsSelected then .ims (!registered)
  else .circuitSwitched

/-- The INVITE of a test eCall goes to a non-emergency URN named in To, with the identity of
the user in From and the MSD. -/
@[req "REQ-24229-5.1.6A-005" "REQ-24229-5.1.6A-006" "REQ-24229-5.1.6A-007"
  "REQ-24229-5.1.6A-008"]
def testEcallInvite (urn impu msd : String) (length : Nat) : Option Msg :=
  addMsd true msd length
    { start := .request "INVITE" urn, headers := [hdr "From" impu, hdr "To" urn] }

@[req "REQ-24229-5.1.6A-009" "REQ-24229-5.1.6A-011" "REQ-24229-5.1.6A-012"]
def testEcallHeaders (urn impu msd : String) (length : Nat) : List Header :=
  (testEcallInvite urn impu msd length).elim [] (·.headers)

/-- The outcome of a test eCall: as for an eCall, except that any other failure leads to a
normal redial. -/
@[req "REQ-24229-5.1.6A-013" "REQ-24229-5.1.6A-014" "REQ-24229-5.1.6A-015"
  "REQ-24229-5.1.6A-016"]
def testEcallOutcome (code : Nat) (ack : Option MsdAck) : MsdOutcome :=
  msdOutcome code ack false

@[req "REQ-24229-5.1.6A-020"]
def redialAfterTest (o : MsdOutcome) : Bool := o == .reselectDomain

/-! ## Updated MSD during a callback (clauses 5.1.6A and 5.1.6B) -/

/-- What the INVITE of an incoming call shows. -/
structure CallbackInvite where
  /-- Time since the eCall. -/
  elapsed : Nat
  assertedUrn : Option String := none
  psapCallback : Bool := false
  acceptsControl : Bool
  recvInfoMsd : Bool
  deriving DecidableEq, Repr

/-- After a test eCall: within the regulatory window, from the tested URN, with Accept and
Recv-Info. -/
@[req "REQ-24229-5.1.6A-022" "REQ-24229-5.1.6A-023" "REQ-24229-5.1.6A-024"
  "REQ-24229-5.1.6A-025"]
def testCallbackConditions (window : Nat) (testUrns : List String) (i : CallbackInvite) :
    Bool :=
  decide (i.elapsed ≤ window) && i.assertedUrn.any testUrns.contains && i.acceptsControl &&
    i.recvInfoMsd

/-- The header fields of the 200 (OK) to such a call. -/
@[req "REQ-24229-5.1.6A-027" "REQ-24229-5.1.6A-028" "REQ-24229-5.1.6A-029" "REQ-24229-5.1.6B-009"]
def msdCapableOk (ok : Bool) : List Header :=
  if ok then
    [hdr "Recv-Info" "EmergencyCallData.eCall.MSD",
     hdr "Accept" "application/EmergencyCallData.Control+xml"]
  else []

/-- A test eCall, and a later call meeting the conditions, support the updated MSD by SIP
INFO; in-band transfer needs only the first two conditions. -/
@[req "REQ-24229-5.1.6A-031"]
def inBandUpdateSupported (window : Nat) (testUrns : List String) (i : CallbackInvite) :
    Bool :=
  decide (i.elapsed ≤ window) && i.assertedUrn.any testUrns.contains

/-- PSAP callback after a real eCall: the window is at least one hour and the INVITE has
Priority "psap-callback". -/
@[req "REQ-24229-5.1.6B-001" "REQ-24229-5.1.6B-002" "REQ-24229-5.1.6B-003"
  "REQ-24229-5.1.6B-004"]
def psapCallbackConditions (madeEcall : Bool) (window : Nat) (i : CallbackInvite) : Bool :=
  madeEcall && decide (i.elapsed ≤ max window 3600) && i.psapCallback && i.acceptsControl &&
    i.recvInfoMsd

@[req "REQ-24229-5.1.6B-005" "REQ-24229-5.1.6B-006" "REQ-24229-5.1.6B-007"
  "REQ-24229-5.1.6B-008"]
def psapCallbackOk (madeEcall : Bool) (window : Nat) (i : CallbackInvite) : List Header :=
  msdCapableOk (psapCallbackConditions madeEcall window i)

/-- In-band transfer on PSAP request needs conditions 1 and 2, and optionally 3. -/
@[req "REQ-24229-5.1.6B-011"]
def psapInBandSupported (madeEcall checkPriority : Bool) (window : Nat) (i : CallbackInvite) :
    Bool :=
  madeEcall && decide (i.elapsed ≤ max window 3600) && (!checkPriority || i.psapCallback)

#guard msdOutcome 200 none false = .inBandOnRequest
#guard testEcallPlan false true false = .ims true
#guard (addMsd true "x" 141 { start := .request "INVITE" "u" }) = none

/-- The INFO with an updated MSD has the eCall Info-Package and the "Info-Package" disposition. -/
@[req "REQ-24229-5.1.6.11.3-003" "REQ-24229-5.1.6.11.3-006"]
theorem updatedMsdInfo_headers (t : String) (msd : Option String) (cid r : String) :
    hdr "Info-Package" "EmergencyCallData.eCall.MSD" ∈
      (updatedMsdInfo t msd cid r).headers ∧
    hdr "Content-Disposition" "Info-Package" ∈ (updatedMsdInfo t msd cid r).headers := by
  simp [updatedMsdInfo]

/-- Without an MSD to send, the acknowledgement refers to the request of the PSAP. -/
@[req "REQ-24229-5.1.6.11.3-009"]
theorem updatedMsdInfo_ack_ref (t cid r : String) :
    (updatedMsdInfo t none cid r).bodies = [("application/EmergencyCallData.Control+xml",
      "ack ref=" ++ cid ++ " " ++ renderAttrs (refusalResult r))] := rfl

/-- Test eCall: the acknowledgement of the PSAP decides whether the MSD was transferred. -/
@[req "REQ-24229-5.1.6A-017" "REQ-24229-5.1.6A-018" "REQ-24229-5.1.6A-019"]
theorem testEcall_msd_ack :
    testEcallOutcome 200 (some ⟨true, some true⟩) = .success ∧
    testEcallOutcome 200 (some ⟨true, some false⟩) = .failure ∧
    ∀ code ∈ [486, 600, 603],
      testEcallOutcome code (some ⟨true, some true⟩) = .successCallFailed false := by decide

/-- The call after a test eCall is only accepted as such with the MSD "Recv-Info". -/
@[req "REQ-24229-5.1.6A-026"]
theorem testCallback_requires_recvInfo (w : Nat) (u : List String) (i : CallbackInvite)
    (h : testCallbackConditions w u i = true) : i.recvInfoMsd = true := by
  simp only [testCallbackConditions, Bool.and_eq_true] at h
  exact h.2

end FiveGLean.TS24229
