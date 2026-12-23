/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24229.Sip

/-!
# TS 24.229 clause 5.5: the MGCF

The MGCF is a user agent without registration. Circuit-switched signalling and the media
gateway are external: their indications and codec results are inputs.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## General (clause 5.5.1) -/

/-- Table A.4/1 registration capabilities, Path and Service-Route are not used. -/
def mgcfRegisters : Bool := false

@[req "REQ-24229-5.5.1-004"]
def mgcfPriority (supported : Bool) (previous latest : Option Nat) : Nat :=
  if supported then (latest.or previous).getD 0 else 0

/-- Saved charging header fields may be inserted again. -/
@[req "REQ-24229-5.5.1-005"]
def mgcfInsertSaved (saved : List Header) (m : Msg) : Msg := m.add saved

/-- The MGCF contact is a GRUU of its own, valid for the dialog, without calling party data,
and requests to it outside the dialog are handled. -/
structure MgcfGruu where
  uri : String
  live : Bool := true
  deriving DecidableEq, Repr

@[req "REQ-24229-5.5.1-006"]
def mgcfContact (g : MgcfGruu) (m : Msg) : Msg :=
  let contact := hdr "Contact" g.uri
  (m.remove "Contact").add [contact]

@[req "REQ-24229-5.5.1-009"]
def mgcfHandlesGruu (dialogGruus : List MgcfGruu) (ruri : String) : Bool :=
  dialogGruus.any fun g => g.live && g.uri == ruri

/-- NP data: retrieval by policy, "npdi" and "rn" added when retrieved. -/
@[req "REQ-24229-5.5.1-011"]
def needsNpLookup (international : Bool) (params : List Param) (policy : Bool) : Bool :=
  international && (policy || !params.any (·.name == "npdi"))

@[req "REQ-24229-5.5.1-012"]
def addNpData (params : List Param) (ported : Option String) : List Param :=
  params.filter (fun p => p.name != "npdi" && p.name != "rn") ++
    flag "npdi" :: (ported.map fun n => [pv "rn" n]).getD []

@[req "REQ-24229-5.5.1-013"]
def mustLog (policy : Bool) (m : Msg) : Bool :=
  policy && m.headers.any fun h => h.name == "Session-ID" && h.hasParam "logme"

@[req "REQ-24229-5.5.1-014"]
def mgcfResponseSource (policy : Bool) (feParam : String) (m : Msg) : Msg :=
  let source : Header :=
    { name := "Response-Source", params := [pv "fe" ("urn:3gpp:fe:mgcf" ++ feParam)] }
  if policy then m.add [source] else m

/-! ## Calls from the circuit-switched network (clause 5.5.3.1.1) -/

/-- What the MGCF knows when it builds an INVITE for an incoming CS call. -/
structure CsCall where
  number : String
  useTel : Bool
  domain : String
  icid : String
  network : String
  preconditions : Bool
  feAddr : Option String := none
  priority : Option String := none
  deriving DecidableEq, Repr

def mgcfRequestUri (c : CsCall) : String :=
  if c.useTel then "tel:" ++ c.number
  else "sip:" ++ c.number ++ "@" ++ c.domain ++ ";user=phone"

def mgcfInviteVector (c : CsCall) : Header :=
  { name := "P-Charging-Vector",
    params := [pv "icid-value" c.icid, pv "orig-ioi" c.network] ++
      (c.feAddr.map fun a => [pv "fe-identifier" ("fe-addr=" ++ a)]).getD [] }

/-- The INVITE: "100rel" and (if supported) "precondition" offered but never required, a new
"icid-value", a type 2 "orig-ioi" and no "term-ioi", Resource-Priority when required. -/
@[req "REQ-24229-5.5.3.1.1-002" "REQ-24229-5.5.3.1.1-001" "REQ-24229-5.5.3.1.1-013"]
def mgcfInvite (c : CsCall) : Msg :=
  let supported : List Header :=
    hdr "Supported" "100rel" ::
      (if c.preconditions then [hdr "Supported" "precondition"] else [])
  let priority : List Header := (c.priority.map fun p => [hdr "Resource-Priority" p]).getD []
  { start := .request "INVITE" (mgcfRequestUri c),
    headers := supported ++ [mgcfInviteVector c] ++ priority }

theorem mgcfInvite_requires_nothing (c : CsCall) : (mgcfInvite c).has "Require" = false := by
  obtain ⟨n, t, d, i, w, p, f, pr⟩ := c
  cases p <;> cases pr <;>
    simp [mgcfInvite, mgcfInviteVector, Msg.has, hdr]

@[req "REQ-24229-5.5.3.1.1-004" "REQ-24229-5.5.3.2.1-004"]
def mgcfStoreTermIoi (stored : Option String) (v : Header) : Option String :=
  (v.paramValue? "term-ioi").or stored

/-- A 199 releases only the resources of its early dialog. -/
@[req "REQ-24229-5.5.3.1.1-005"]
def releaseEarlyDialog (dialogs : List String) (tag : String) : List String :=
  dialogs.filter (· != tag)

/-- Carrier identification code interworking by local policy. -/
@[req "REQ-24229-5.5.3.1.1-006" "REQ-24229-5.5.3.1.1-007"]
def carrierParam (policy : Bool) (cic : Option String) : List Param :=
  if policy then (cic.map fun c => [pv "cic" c]).getD [] else []

/-- Overlapping INVITE requests of a call use the same next hop. -/
def mgcfOverlapHop (previous : Option String) (fresh : String) : String := previous.getD fresh

/-! ## Calls terminating in the circuit-switched network (clause 5.5.3.1.2) -/

/-- What the MGCF stores from the INVITE. -/
structure MgcfDialog where
  feIdentifier : Option String := none
  origIoi : Option String := none
  icid : Option String := none
  chargingAddresses : List String := []
  deriving DecidableEq, Repr

@[req "REQ-24229-5.5.3.1.2-002" "REQ-24229-5.5.3.1.2-003" "REQ-24229-5.5.3.2.2-002"
  "REQ-24229-5.5.3.2.2-001"]
def mgcfStore (keepFe : Bool) (m : Msg) : MgcfDialog :=
  let v := m.header? "P-Charging-Vector"
  { feIdentifier := if keepFe then v.bind (·.paramValue? "fe-identifier") else none
    origIoi := v.bind (·.paramValue? "orig-ioi")
    icid := v.bind (·.paramValue? "icid-value")
    chargingAddresses := m.values "P-Charging-Function-Addresses" }

/-- The vector of a response: the stored "orig-ioi" and "icid-value", a type 2 "term-ioi" of
this network and, by policy, the stored "fe-identifier" plus an own "fe-addr". -/
@[req "REQ-24229-5.5.3.1.2-004" "REQ-24229-5.5.3.1.2-005" "REQ-24229-5.5.3.2.2-003"]
def mgcfResponseVector (d : MgcfDialog) (network : String) (ownFe : Option String) : Header :=
  { name := "P-Charging-Vector",
    params := (d.origIoi.map fun o => [pv "orig-ioi" o]).getD [] ++
      [pv "term-ioi" network] ++
      (d.icid.map fun i => [pv "icid-value" i]).getD [] ++
      (d.feIdentifier.map fun f => [pv "fe-identifier" f]).getD [] ++
      (ownFe.map fun a => [pv "fe-identifier" ("fe-addr=" ++ a)]).getD [] }

@[req "REQ-24229-5.5.3.2.2-004" "REQ-24229-5.5.3.2.2-005" "REQ-24229-5.5.3.2.2-006"
  "REQ-24229-5.5.3.2.2-007"]
theorem mgcfResponseVector_values (d : MgcfDialog) (n o i : String) (a : Option String)
    (ho : d.origIoi = some o) (hi : d.icid = some i) :
    pv "orig-ioi" o ∈ (mgcfResponseVector d n a).params ∧
    pv "term-ioi" n ∈ (mgcfResponseVector d n a).params ∧
    pv "icid-value" i ∈ (mgcfResponseVector d n a).params := by
  simp [mgcfResponseVector, ho, hi]

/-- Outcome of the codec search. -/
inductive CodecResult where
  | matched
  | noneAvailable (overloaded : Bool)
  | unsupported
  deriving DecidableEq, Repr

/-- 100 and 183 with "Require: 100rel" on a match, else 503, 500 or 488. -/
@[req "REQ-24229-5.5.3.1.2-006" "REQ-24229-5.5.3.1.2-007" "REQ-24229-5.5.3.1.2-008"
  "REQ-24229-5.5.3.1.2-009"]
def mgcfInviteResponses : CodecResult → List Nat
  | .matched => [100, 183]
  | .noneAvailable true => [100, 503]
  | .noneAvailable false => [100, 500]
  | .unsupported => [100, 488]

/-- Carrier access and resource priority: compatible with the CS network. -/
@[req "REQ-24229-5.5.3.1.2-012"]
def csPriority (cs : List (String × Nat)) (namespace_ : String) (level : Nat) : Bool :=
  cs.contains (namespace_, level)

/-! ## Subsequent requests (clause 5.5.3.2) -/

/-- A subsequent request of the MGCF: the initial "icid-value", a type 2 "orig-ioi", no
"term-ioi". -/
@[req "REQ-24229-5.5.3.2.1-001" "REQ-24229-5.5.3.2.1-002"]
def mgcfSubsequent (method uri icid network : String) : Msg :=
  let v : Header :=
    { name := "P-Charging-Vector",
      params := [pv "icid-value" icid, pv "orig-ioi" network] }
  { start := .request method uri, headers := [v] }

@[req "REQ-24229-5.5.3.2.1-005" "REQ-24229-5.5.3.2.1-006"]
def mgcfStoreAddresses (m : Msg) : List String := m.values "P-Charging-Function-Addresses"

/-- UPDATE after the 200 of the PRACK when TS 29.163 conditions hold. -/
@[req "REQ-24229-5.5.3.2.1-007" "REQ-24229-5.5.3.2.1-009"]
def sendsUpdate (interworkingCondition prackAnswered : Bool) : Bool :=
  interworkingCondition && prackAnswered

/-- CS indications of ringing and answer give 180 and 200, the latter with the asserted
identity if received. -/
inductive CsIndication where
  | ringing
  | answer (identity : Option String)
  | release
  | bearerLost
  deriving DecidableEq, Repr

@[req "REQ-24229-5.5.3.2.2-008" "REQ-24229-5.5.3.2.2-009" "REQ-24229-5.5.3.2.2-010"
  "REQ-24229-5.5.3.2.2-011"]
def onCsIndication (uri : String) : CsIndication → Msg
  | .ringing => { start := .response 180 }
  | .answer i =>
    let identity : List Header := (i.map fun p => [hdr "P-Asserted-Identity" p]).getD []
    { start := .response 200, headers := identity }
  | .release => { start := .request "BYE" uri }
  | .bearerLost => { start := .request "BYE" uri }

@[req "REQ-24229-5.5.3.2.2-012"]
theorem answer_identity (u p : String) :
    (onCsIndication u (.answer (some p))).header? "P-Asserted-Identity" =
      some (hdr "P-Asserted-Identity" p) := rfl

/-! ## Release and session modification (clauses 5.5.4 and 5.5.5) -/

@[req "REQ-24229-5.5.4.1-001" "REQ-24229-5.5.4.1-002" "REQ-24229-5.5.4.3-001"
  "REQ-24229-5.5.4.3-002"]
theorem release_sends_bye (u : String) :
    (onCsIndication u .release).start = .request "BYE" u ∧
    (onCsIndication u .bearerLost).start = .request "BYE" u := ⟨rfl, rfl⟩

/-- The BYE request for a lost bearer may point to information about the loss in an
Error-Info header field. -/
@[req "REQ-24229-5.5.4.3-003"]
def bearerLostBye (uri : String) (pointer : Option String) : Msg :=
  (onCsIndication uri .bearerLost).add (pointer.toList.map (hdr "Error-Info"))

/-- Preconditions are indicated in a modification exactly when they were used at setup, never
with Require; a re-INVITE also offers "100rel". -/
@[req "REQ-24229-5.5.5.1.1-001" "REQ-24229-5.5.5.1.1-002" "REQ-24229-5.5.5.1.1-003"
  "REQ-24229-5.5.5.1.1-004"]
def mgcfModificationHeaders (usedAtSetup reInvite : Bool) : List Header :=
  (if usedAtSetup then [hdr "Supported" "precondition"] else []) ++
    (if reInvite then [hdr "Supported" "100rel"] else [])

@[req "REQ-24229-5.5.5.1.1-005"]
theorem mgcfModification_never_requires (u r : Bool) :
    ∀ h ∈ mgcfModificationHeaders u r, h.name ≠ "Require" := by
  cases u <;> cases r <;> decide

/-- A hold or resume re-INVITE gets 100 and, after the MGW, 200. -/
@[req "REQ-24229-5.5.5.1.2-001" "REQ-24229-5.5.5.1.2-002" "REQ-24229-5.5.5.1.2-003"]
def holdResumeResponses (mgwDone : Bool) : List Nat := if mgwDone then [100, 200] else [100]

/-- Precondition handling of a modification: rejected with 420 when required but not used at
setup. -/
@[req "REQ-24229-5.5.5.1.2-004"]
def onModification (usedAtSetup required supported : Bool) : Option Nat × List Header :=
  if usedAtSetup && (required || supported) then (none, [hdr "Require" "precondition"])
  else if required then (some 420, [])
  else (none, [])

def optionsBody (include_ : Bool) (codecs : String) : List (String × String) :=
  if include_ then [("application/sdp", codecs)] else []

#guard onModification false true false = (some 420, [])
#guard mgcfInviteResponses (.noneAvailable true) = [100, 503]

/-! ## Header fields of the INVITE and of the responses -/

@[req "REQ-24229-5.5.3.1.1-010" "REQ-24229-5.5.3.1.1-011" "REQ-24229-5.5.3.1.1-012"]
theorem mgcfInvite_options (c : CsCall) :
    hdr "Supported" "100rel" ∈ (mgcfInvite c).headers ∧
      (c.preconditions = true → hdr "Supported" "precondition" ∈ (mgcfInvite c).headers) ∧
      (mgcfInvite c).has "Require" = false := by
  refine ⟨?_, fun h => ?_, mgcfInvite_requires_nothing c⟩
  · simp [mgcfInvite]
  · simp [mgcfInvite, h]

@[req "REQ-24229-5.5.3.1.1-014" "REQ-24229-5.5.3.1.1-015"]
theorem mgcfInvite_vector (c : CsCall) :
    mgcfInviteVector c ∈ (mgcfInvite c).headers ∧
      pv "icid-value" c.icid ∈ (mgcfInviteVector c).params ∧
      pv "orig-ioi" c.network ∈ (mgcfInviteVector c).params ∧
      ∀ a, c.feAddr = some a →
        pv "fe-identifier" ("fe-addr=" ++ a) ∈ (mgcfInviteVector c).params := by
  refine ⟨?_, ?_, ?_, fun a h => ?_⟩
  · simp [mgcfInvite]
  · simp [mgcfInviteVector]
  · simp [mgcfInviteVector]
  · simp [mgcfInviteVector, h]

/-- The responses to an initial INVITE that offers "100rel", once a codec is available: 100
(Trying), then 183 (Session Progress) sent reliably with the charging vector. -/
@[req "REQ-24229-5.5.3.1.2-001"]
def mgcfProgress (d : MgcfDialog) (network : String) (ownFe : Option String) : List Msg :=
  [{ start := .response 100 },
   { start := .response 183,
     headers := [hdr "Require" "100rel", mgcfResponseVector d network ownFe] }]

@[req "REQ-24229-5.5.3.1.2-014" "REQ-24229-5.5.3.1.2-015" "REQ-24229-5.5.3.1.2-018"]
theorem mgcfProgress_order (d : MgcfDialog) (n : String) (a : Option String) :
    (mgcfProgress d n a).map (·.code?) = [some 100, some 183] ∧
      ∀ r ∈ (mgcfProgress d n a).getLast?,
        hdr "Require" "100rel" ∈ r.headers ∧ mgcfResponseVector d n a ∈ r.headers := by
  refine ⟨rfl, fun r hr => ?_⟩
  simp only [mgcfProgress, List.getLast?_cons_cons, List.getLast?_singleton,
    Option.mem_def, Option.some.injEq] at hr
  subst hr
  simp

@[req "REQ-24229-5.5.3.1.2-016" "REQ-24229-5.5.3.1.2-017"]
theorem mgcfStore_charging (keep : Bool) (m : Msg) :
    (mgcfStore keep m).chargingAddresses = m.values "P-Charging-Function-Addresses" ∧
      (mgcfStore keep m).icid =
        (m.header? "P-Charging-Vector").bind (·.paramValue? "icid-value") := ⟨rfl, rfl⟩

/-- The INVITE of the MGCF names its network in "orig-ioi" and has no "term-ioi". -/
@[req "REQ-24229-5.5.3.1.1-003"]
theorem mgcfInvite_ioi (c : CsCall) :
    pv "orig-ioi" c.network ∈ (mgcfInviteVector c).params ∧
      (mgcfInviteVector c).hasParam "term-ioi" = false := by
  cases h : c.feAddr <;> simp [mgcfInviteVector, h, Header.hasParam, Header.param?, pv]

/-- A subsequent request of the MGCF names its network in "orig-ioi" and has no "term-ioi". -/
@[req "REQ-24229-5.5.3.2.1-003"]
theorem mgcfSubsequent_ioi (method uri icid network : String) :
    ∀ h ∈ (mgcfSubsequent method uri icid network).headers,
      pv "orig-ioi" network ∈ h.params ∧ h.hasParam "term-ioi" = false := by
  intro h hh
  simp only [mgcfSubsequent, List.mem_singleton] at hh
  subst hh
  simp [Header.hasParam, Header.param?, pv]

/-- The type 2 identifiers of a TRF response: "term-ioi" names the TRF network and the received
"orig-ioi" is returned. -/
@[req "REQ-24229-I.4.2-031"]
def trfType2ResponseVector (d : MgcfDialog) (network : String) : Header :=
  mgcfResponseVector d network none

end FiveGLean.TS24229
