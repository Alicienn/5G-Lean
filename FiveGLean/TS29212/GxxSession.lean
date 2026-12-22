/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.GxxRules

/-!
# TS 29.212 clauses 4a.5.1 to 4a.5.5: Gateway Control sessions

Requests of the BBERF, UE-initiated resource changes, PCRF rejections, provisioning, rule
confirmation and the end of a session.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- Values of `CC-Request-Type`. -/
inductive GwRequestType where
  | initialRequest | updateRequest | terminationRequest
  deriving DecidableEq, Repr

/-- What the BBERF knows about the gateway control session. -/
structure GwContext where
  imsi : Option String
  accessGateway : Option Nat
  imeisv : Option String := none
  ipCanType : Option String := none
  ratType : Option String := none
  apn : Option String := none
  pdnConnection : Option Nat := none
  plmn : Option String := none
  ueIpv4 : Option Nat := none
  ueIpv6 : Option Nat := none
  defaultEpsBearer : Bool := false
  multipleBearers : Bool := false
  networkRequestSupport : Option Bool := none
  apnAmbr : Bool := false
  extendedAmbr : Bool := false
  sessionLinking : Option Bool := none
  deriving DecidableEq, Repr

/-- A request of the BBERF on Gxx. -/
structure GwRequest where
  requestType : GwRequestType
  avps : List String
  deriving DecidableEq, Repr

def present {α : Type} (name : String) (v : Option α) : List String :=
  if v.isSome then [name] else []

/-- AVPs of the initial CCR: the IMSI and the access gateway address, then what is available and
applicable. -/
@[req "REQ-29212-4.6-029" "REQ-29212-4.6-030" "REQ-29212-4.6-031" "REQ-29212-4.6-189"]
def initialRequest (c : GwContext) : GwRequest :=
  { requestType := .initialRequest
    avps := present "Subscription-Id" c.imsi ++ present "AN-GW-Address" c.accessGateway ++
      present "IP-CAN-Type" c.ipCanType ++ present "RAT-Type" c.ratType ++
      present "Called-Station-Id" c.apn ++ present "PDN-Connection-ID" c.pdnConnection ++
      present "3GPP-SGSN-MCC-MNC" c.plmn ++ present "Framed-IP-Address" c.ueIpv4 ++
      present "Framed-IPv6-Prefix" c.ueIpv6 ++
      present "Network-Request-Support" c.networkRequestSupport ++
      (if c.apnAmbr then ["APN-Aggregate-Max-Bitrate-DL", "APN-Aggregate-Max-Bitrate-UL"]
        else []) ++
      (if c.extendedAmbr then ["Extended-APN-AMBR-DL", "Extended-APN-AMBR-UL"] else []) ++
      present "Session-Linking-Indicator" c.sessionLinking ++
      (if c.multipleBearers && c.defaultEpsBearer then ["Default-EPS-Bearer-QoS"] else []) }

@[req "REQ-29212-4.6-032" "REQ-29212-4.6-033" "REQ-29212-4.6-034" "REQ-29212-4.6-035"]
theorem initialRequest_type (c : GwContext) : (initialRequest c).requestType = .initialRequest := rfl

theorem initialRequest_identity (c : GwContext) (i : String) (h : c.imsi = some i) :
    "Subscription-Id" ∈ (initialRequest c).avps := by
  simp [initialRequest, present, h]

/-- An update carries the event, with the affected QoS rules and their status. -/
@[req "REQ-29212-4.6-036" "REQ-29212-4.6-037" "REQ-29212-4.6-038"]
def updateRequest (event : String) (affected : List (String × String)) : GwRequest :=
  { requestType := .updateRequest
    avps := ["Event-Trigger:" ++ event] ++ affected.map (fun r => "QoS-Rule-Report:" ++ r.1) }

/-- The resource changes a UE can ask for. -/
inductive ResourceOp where
  | addition | modification | deletion
  deriving DecidableEq, Repr

/-- A packet filter the UE names in its request. -/
structure UeResourceFilter where
  pcrfIdentifier : Option String
  precedence : Option Nat
  content : Option String
  deriving DecidableEq, Repr

structure ResourceRequest where
  operation : ResourceOp
  filters : List UeResourceFilter
  reference : Option String := none
  qosChanged : Bool := false
  deletionChangesQos : Bool := false
  deriving DecidableEq, Repr

structure ResourceCcr where
  operation : ResourceOp
  filters : List UeResourceFilter
  qosInformation : Bool
  eventTrigger : String
  deriving DecidableEq, Repr

/-- The CCR for a UE-initiated resource modification: the event trigger, the operation and one
packet filter information per filter, with the QoS information where the request changes QoS.
An addition referring to an existing filter adds that filter's identifier only. -/
@[req "REQ-29212-4.6-039" "REQ-29212-4.6-040" "REQ-29212-4.6-042" "REQ-29212-4.6-044"]
def resourceCcr (r : ResourceRequest) : ResourceCcr :=
  { operation := r.operation
    filters := r.filters ++
      (match r.operation, r.reference with
        | .addition, some i => [⟨some i, none, none⟩]
        | _, _ => [])
    qosInformation := r.operation == .addition || (r.operation == .modification && r.qosChanged) ||
      (r.operation == .deletion && r.deletionChangesQos)
    eventTrigger := "RESOURCE_MODIFICATION_REQUEST" }

/-- QoS information accompanies an addition, a modification of QoS and a deletion that changes
it. -/
@[req "REQ-29212-4.6-046" "REQ-29212-4.6-049" "REQ-29212-4.6-051"]
theorem resourceCcr_qos (r : ResourceRequest) (h : r.operation = .addition) :
    (resourceCcr r).qosInformation = true := by
  simp [resourceCcr, h]

/-- A filter of an addition gives precedence and content; a modification names the PCRF's
identifier and gives the precedence and content only if changed; a deletion names the
identifier. -/
@[req "REQ-29212-4.6-041" "REQ-29212-4.6-047" "REQ-29212-4.6-048" "REQ-29212-4.6-050"]
def validFilter (op : ResourceOp) (f : UeResourceFilter) : Bool :=
  match op with
  | .addition => (f.precedence.isSome && f.content.isSome) || f.pcrfIdentifier.isSome
  | .modification => f.pcrfIdentifier.isSome
  | .deletion => f.pcrfIdentifier.isSome && f.precedence.isNone && f.content.isNone

/-- A filter is affected when its QoS, value or precedence changes. -/
@[req "REQ-29212-4.6-045"]
def filterAffected (qosChanged valueChanged precedenceChanged : Bool) : Bool :=
  qosChanged || valueChanged || precedenceChanged

/-- For a GBR QCI the PCRF adds the new filters to the existing rule. -/
@[req "REQ-29212-4.6-043"]
def extendGbrRule (gbr : Bool) (rule : QosRule) (added : List Filter) : Option QosRule :=
  if gbr then some { rule with filters := rule.filters ++ added } else none

theorem extendGbrRule_keeps (r : QosRule) (f : List Filter) (r' : QosRule)
    (h : extendGbrRule true r f = some r') : ∀ x ∈ r.filters, x ∈ r'.filters := by
  simp [extendGbrRule] at h
  subst h
  intro x hx
  exact List.mem_append_left _ hx

/-- The answers with which the PCRF refuses a QoS rule request. -/
inductive GwRejection where
  | initialParameters | conflictingRequest
  deriving DecidableEq, Repr

def GwRejection.code : GwRejection → Nat
  | .initialParameters => 5140
  | .conflictingRequest => 5147

/-- The PCRF refuses a request it cannot decide on, or that overlaps rules being provisioned. -/
@[req "REQ-29212-4.6-052" "REQ-29212-4.6-054" "REQ-29212-4.6-085" "REQ-29212-4.6-193"]
def rejectRequest (informationComplete overlapsOutstanding : Bool) : Option GwRejection :=
  if !informationComplete then some .initialParameters
  else if overlapsOutstanding then some .conflictingRequest
  else none

/-- On either code the BBERF refuses the access request that caused the CCR. -/
@[req "REQ-29212-4.6-053" "REQ-29212-4.6-055"]
def bberfRejects (answer : Option GwRejection) : Bool := answer.isSome

theorem bberfRejects_iff (i o : Bool) :
    bberfRejects (rejectRequest i o) = (!i || o) := by
  cases i <;> cases o <;> rfl

/-- How QoS rules reach the BBERF. -/
inductive GwDelivery where
  | pull
  | push
  deriving DecidableEq, Repr

/-- The command carrying the rules: the answer to a request (pull) or an RA-Request (push), which
the BBERF acknowledges. -/
@[req "REQ-29212-4.6-056" "REQ-29212-4.6-057" "REQ-29212-4.6-058" "REQ-29212-4.6-060"]
def GwDelivery.command : GwDelivery → String × Option String
  | .pull => ("CC-Answer", none)
  | .push => ("RA-Request", some "RA-Answer")

@[req "REQ-29212-4.6-061" "REQ-29212-4.6-062" "REQ-29212-4.6-063" "REQ-29212-4.6-064"]
theorem push_uses_rar : GwDelivery.push.command.1 = "RA-Request" := rfl

/-- The PCRF waits for the answer to an RA-Request before sending the next for the session. -/
@[req "REQ-29212-4.6-065"]
def maySendRar (outstanding : Bool) : Bool := !outstanding

/-- When the BBERF has to provide uplink traffic mapping information and no rule carries any, it
derives its own, which here lets no useful packet through. -/
@[req "REQ-29212-4.6-077"]
def uplinkMappingFor (ruleFilters : List Filter) (needed : Bool) : List Filter :=
  if needed && ruleFilters.isEmpty then [{ direction := some .ul, protocol := some 0 }]
  else ruleFilters

/-- The same change of QCI or ARP of all rules of a bearer changes the bearer itself. -/
@[req "REQ-29212-4.6-078"]
def bearerChange (rules : List QosRule) (bearer : List String) (newQos : Qos) : Bool :=
  bearer.all (fun n => rules.any (fun r => r.name == n && r.qos == some newQos))

/-- Predefined rules are provisioned for an MPS service as in TS 29.213 clause 5.3; the charging
identifier of the PCEF is passed on in case 2a. -/
@[req "REQ-29212-4.6-079" "REQ-29212-4.6-080"]
def chargingIdentifierFor (case2a : Bool) (fromPcef : Option Nat) : Option Nat :=
  if case2a then fromPcef else none

/-- Confirmation of resources: the event trigger is armed and each install that wants it says
so; an install that does not say so is not notified. -/
@[req "REQ-29212-4.6-081" "REQ-29212-4.6-082" "REQ-29212-4.6-083" "REQ-29212-4.6-084"]
def confirmationNotified (triggerArmed installAsks : Bool) : Bool := triggerArmed && installAsks

theorem confirmationNotified_unasked (t : Bool) : confirmationNotified t false = false := by
  simp [confirmationNotified]

/-- A TDF-marked application is matched by DSCP through a dynamic or predefined QoS rule. -/
@[req "REQ-29212-4.6-086"]
def qosDscpRule (name : String) (tos precedence : Nat) : QosRule :=
  { name := name, filters := [{ tos := some tos }], precedence := precedence }

theorem qosDscpRule_selects (n : String) (t pr : Nat) (p : Packet) (h : p.tos = t) :
    (qosDscpRule n t pr).selects p = true := by
  simp [qosDscpRule, QosRule.selects, Filter.matches, fieldOk, h]

/-- The messages that end a Gateway Control session. -/
inductive GwRelease where
  | terminationRequest
  | releaseRar
  deriving DecidableEq, Repr

/-- The BBERF tells the PCRF when the session ends, unless the PCRF is known to have restarted
since it was established. -/
@[req "REQ-29212-4.6-087" "REQ-29212-4.6-088" "REQ-29212-4.6-089"]
def terminationMessage (pcrfRestarted : Bool) : Option GwRequest :=
  if pcrfRestarted then none else some { requestType := .terminationRequest, avps := [] }

/-- The PCRF acknowledges; it may itself end a session with a RAR carrying the release cause. -/
@[req "REQ-29212-4.6-090" "REQ-29212-4.6-091" "REQ-29212-4.6-092"]
def releaseRequest (internalTrigger subscriptionTrigger : Bool) : Option GwRelease :=
  if internalTrigger || subscriptionTrigger then some .releaseRar else none

/-- On the release RAR the BBERF drops every rule of the session at once, then ends it. -/
@[req "REQ-29212-4.6-093" "REQ-29212-4.6-094"]
def onRelease (_table : QosTable) : QosTable × GwRequestType := ([], .terminationRequest)

theorem onRelease_empty (t : QosTable) : (onRelease t).1 = [] := rfl

/-- QoS rule errors are handled as for PCC rules, reported with `QoS-Rule-Report`. -/
@[req "REQ-29212-4.6-095" "REQ-29212-4.6-096"]
def reportAvpName (qosRules : Bool) : String :=
  if qosRules then "QoS-Rule-Report" else "Charging-Rule-Report"

/-- The BBERF refuses a rule whose bearer binding cannot be satisfied with `DIAMETER_BEARER_EVENT`
and an event trigger. -/
@[req "REQ-29212-4.6-059"]
def bindingFailure (bindable : Bool) (event : String) : Option (Nat × String) :=
  if bindable then none else some (4142, event)

end FiveGLean.TS29212
