/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23273.Requests

/-!
# TS 23.273 clauses 6.2 and 6.13: mobile originated requests and EPC interworking

The 5GC-MO-LR, by which a UE asks for its own location, for assistance data, or for its
location to be sent to an LCS client or AF, and the MT-LR through the EPC interworking.

Main properties: `assured_needs_accuracy` (an assured QoS result that misses the accuracy is
never sent to the client) and `transfer_needs_vgmlc` (a transfer is accepted only with a
VGMLC address).
-/

namespace FiveGLean.TS23273.MoLr

open FiveGLean.Spec
open FiveGLean.TS23273.Requests

/-! ## The request of the UE (6.2 steps 1 to 4) -/

/-- What the UE asks for. -/
inductive Service where
  | ownLocation
  | toClient
  | assistanceData
  deriving DecidableEq, Repr

/-- The MO-LR request in the UL NAS transport: up to three LPP messages, the client and
GMLC, the service type, a pseudonym indicator and integrity requirements. -/
@[req "REQ-23273-6.2-001" "REQ-23273-6.2-002" "REQ-23273-6.2-003" "REQ-23273-6.2-004"]
structure Request where
  service : Service
  lpp : List String := []
  clientId : Option String := none
  gmlcAddress : Option String := none
  serviceType : Option Nat := none
  pseudonym : Bool := false
  qos : Option (QosClass × Nat) := none
  /-- Time-to-Alert, Target Integrity Risk and Alert Limit. -/
  integrity : Option (Nat × Nat × Nat) := none
  deriving Repr

/-- A well formed request has at most three LPP messages and, when the location goes to a
client, the identity of that client. -/
@[req "REQ-23273-6.2-005"]
def Request.wellFormed (r : Request) : Bool :=
  decide (r.lpp.length ≤ 3) && (r.service != .toClient || r.clientId.isSome)

/-- A transfer to a client names it. -/
theorem transfer_names_client (r : Request) (h : r.wellFormed = true)
    (hs : r.service = .toClient) : r.clientId.isSome = true := by
  simp [Request.wellFormed, hs] at h
  exact h.2

/-- Why the AMF rejects a request. -/
inductive Reject where
  | noVgmlc
  | notSubscribed
  deriving DecidableEq, Repr

/-- For a transfer the AMF assigns a VGMLC address, which it stores; without one it may
reject the request. -/
@[req "REQ-23273-6.2-006" "REQ-23273-6.2-007"]
def assignGmlc (service : Service) (vgmlc : Option String) : Except Reject (Option String) :=
  if service = .toClient then
    match vgmlc with
    | some a => .ok (some a)
    | none => .error .noVgmlc
  else .ok none

/-- An accepted transfer always has a VGMLC address. -/
theorem transfer_needs_vgmlc (v : Option String) (a : Option String)
    (h : assignGmlc .toClient v = .ok a) : a.isSome = true := by
  cases v with
  | none => simp [assignGmlc] at h
  | some x =>
    simp only [assignGmlc, ite_true, Except.ok.injEq] at h
    subst h
    rfl

/-- The AMF may hold a local table from UE identities to LMF addresses. -/
@[req "REQ-23273-6.2-008"]
def localLmf (table : List (String × String)) (identity : String) : Option String :=
  table.lookup identity

/-- The DetermineLocation request: whether location or assistance is wanted, and, when
location is wanted, LPP support, QoS, shapes and a scheduled time. -/
@[req "REQ-23273-6.2-009"]
structure LmfRequest where
  correlationId : Nat
  location : Bool
  lppSupported : Bool := false
  qos : Option (QosClass × Nat) := none
  shapes : List String := []
  scheduledTime : Option Nat := none
  supi : Option String := none
  deriving Repr

/-- When the UE supports user plane positioning, the AMF gives its SUPI. -/
@[req "REQ-23273-6.2-010"]
def withSupi (supportsUpp : Bool) (supi : String) (r : LmfRequest) : LmfRequest :=
  if supportsUpp then { r with supi := some supi } else r

/-- The SUPI is given exactly when the UE supports user plane positioning. -/
theorem supi_iff_upp (b : Bool) (s : String) (r : LmfRequest) (h : r.supi = none) :
    (withSupi b s r).supi.isSome = b := by
  cases b <;> simp [withSupi, h]

/-- When the LMF knows the UE is served by an MBSR or a MWAB, it may run the relay steps. -/
@[req "REQ-23273-6.2-011" "REQ-23273-6.2-012"]
def relaySteps (mbsr mwab : Bool) : List String :=
  (if mbsr then ["6.1.4 steps 5-7 or 8-10"] else []) ++
    (if mwab then ["6.1.5 steps 5-7 or 8-10"] else [])

/-! ## The response of the LMF (6.2 step 6) -/

/-- The answer of the LMF to the AMF. -/
@[req "REQ-23273-6.2-013" "REQ-23273-6.2-014"]
structure LmfResponse where
  correlationId : Nat
  estimate : Option (Int × Int) := none
  ageSeconds : Option Nat := none
  accuracyMet : Bool := true
  method : Option String := none
  /-- UE capability learned in this session, non variable, not from the AMF. -/
  newCapability : Option String := none
  failure : Option String := none
  deriving Repr

/-- A failure cause is present exactly when there is nothing to return. -/
def LmfResponse.wellFormed (r : LmfResponse) (location : Bool) : Bool :=
  if location then r.estimate.isSome != r.failure.isSome else true

/-! ## Transfer to the client through the GMLCs (6.2 steps 7 to 13) -/

/-- What the AMF hands to the VGMLC: identity, the event, the estimate, its accuracy and the
requested class, with the pseudonym indicator and client data if any. -/
@[req "REQ-23273-6.2-015"]
structure LocationUpdate where
  identity : String
  estimate : Int × Int
  qosClass : QosClass
  accuracyMet : Bool
  ageSeconds : Nat := 0
  timestamp : Option Nat := none
  pseudonym : Bool := false
  clientId : Option String := none
  afId : Option String := none
  gmlcAddress : Option String := none
  serviceType : Option Nat := none
  deriving Repr

/-- The VGMLC forwards to the HGMLC unless it is the same instance. -/
@[req "REQ-23273-6.2-016"]
def forwardToHome (vgmlc hgmlc : String) (u : LocationUpdate) : Option LocationUpdate :=
  if vgmlc = hgmlc then none else some u

/-- Whether the GMLC sends the result to the client: with assured class only when the
accuracy is met; with best effort whatever came, marked. -/
def sendToClient (u : LocationUpdate) : Option (LocationUpdate × Bool) :=
  if u.qosClass = .assured && !u.accuracyMet then none
  else some (u, u.accuracyMet)

/-- An assured result that misses the accuracy is never sent. -/
theorem assured_needs_accuracy (u : LocationUpdate) (h : u.qosClass = .assured)
    (hm : u.accuracyMet = false) : sendToClient u = none := by
  simp [sendToClient, h, hm]

/-- A best effort result is always sent. -/
theorem bestEffort_always_sent (u : LocationUpdate) (h : u.qosClass = .bestEffort) :
    sendToClient u = some (u, u.accuracyMet) := by
  simp [sendToClient, h]

/-- The LCS client or AF acknowledges success or returns an error cause, for instance when it
does not know the service or the UE did not register. -/
@[req "REQ-23273-6.2-017" "REQ-23273-6.2-018" "REQ-23273-6.2-019"]
def clientAck (knowsService registered hasData : Bool) : Except String Unit :=
  if knowsService && registered && hasData then .ok () else .error "cannot handle location"

/-- Without registration the client returns an error. -/
theorem unregistered_errors (a b : Bool) : clientAck a false b = .error "cannot handle location" := by
  simp [clientAck]

/-- The HGMLC and the VGMLC answer with the outcome for the client, and may record charging
data. -/
@[req "REQ-23273-6.2-020" "REQ-23273-6.2-021" "REQ-23273-6.2-022" "REQ-23273-6.2-023"]
def gmlcResponse (accessible : Bool) (outcome : Except String Unit) :
    Except String Unit :=
  if accessible then outcome else .error "client not accessible"

/-- A response to the MO-LR keeps the outcome of the client. -/
@[req "REQ-23273-6.2-024" "REQ-23273-6.2-025"]
def vgmlcWithoutClient (noClient : Bool) : Except String Unit :=
  if noClient then .ok () else .error "client expected"

/-- The MO-LR response of the AMF says, for a successful transfer, whether the client handled
the location, and the AMF may record charging data. -/
@[req "REQ-23273-6.2-026" "REQ-23273-6.2-027"]
structure MoLrResponse where
  estimate : Option (Int × Int) := none
  accuracyMet : Option Bool := none
  transferred : Option (Except String Unit) := none

/-! ## MT-LR over EPC interworking (6.13) -/

/-- The 5GC GMLC derives the address of an EPC or combined GMLC from the UDM or HSS, from
configuration or from the NRF. -/
@[req "REQ-23273-6.13.1-001"]
def epcGmlc (fromUdm configured fromNrf : Option String) : Option String :=
  fromUdm.orElse (fun _ => configured.orElse (fun _ => fromNrf))

/-- The initial and second requests of the interworking: location first without notification,
additional check afterwards. -/
@[req "REQ-23273-6.13.1-002" "REQ-23273-6.13.1-003"]
def interworkingPlan (needsCheckOnCurrent : Bool) : List String :=
  if needsCheckOnCurrent then
    ["positioning allowed without notification", "additional privacy check"]
  else ["location request"]

/-- When roaming and a notification is needed after the location, the 5GC GMLC asks the EPC
GMLC, or the combined GMLC, for a notification only. -/
@[req "REQ-23273-6.13.1-004" "REQ-23273-6.13.1-005"]
def notificationOnlyTarget (roaming needsNotification combined : Bool) : Option String :=
  if roaming && needsNotification then
    some (if combined then "5GC+EPC GMLC" else "EPC GMLC")
  else none

/-- A response to the GMLC acknowledges, or says whether the client handled the estimate
and if not why. -/
@[req "REQ-23273-6.13.2-001" "REQ-23273-6.13.2-002"]
def interworkingAck (handled : Bool) (cause : String) : Except String Unit :=
  if handled then .ok () else .error cause

/-- A response that was not handled carries the cause. -/
theorem unhandled_has_cause (c : String) : interworkingAck false c = .error c := rfl

end FiveGLean.TS23273.MoLr
