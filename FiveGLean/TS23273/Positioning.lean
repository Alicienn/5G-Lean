/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.273 clauses 6.11, 6.14 and 6.15: positioning procedures and assistance data

The LPP and NRPPa exchanges between LMF, UE and NG-RAN, routed through the AMF, the
broadcast of assistance data with ciphering keys, and the GNSS assistance data from an AF.

Main properties: `response_returns_to_lmf` (an uplink message carrying the routing
identifier of the request reaches the LMF that sent it), `unaware_idle_rejected` (the AMF
does not page a UE that is not to be made aware), `usable_key_valid` (a ciphering key is
only used in its validity period and in an applicable tracking area).
-/

namespace FiveGLean.TS23273.Positioning

open FiveGLean.Spec

/-! ## Routing identifiers (6.11) -/

/-- A correlation entry at the AMF: the routing identifier it put on a downlink message and
the LMF it came from. -/
structure Routes where
  entries : List (Nat × String) := []

/-- The AMF records the LMF behind a routing identifier when it forwards a message. -/
def Routes.open_ (r : Routes) (id : Nat) (lmf : String) : Routes :=
  { r with entries := (id, lmf) :: r.entries }

/-- The LMF to which an uplink message with a routing identifier goes. -/
def Routes.lmfOf (r : Routes) (id : Nat) : Option String := r.entries.lookup id

/-- An uplink message with the routing identifier of the downlink one reaches the LMF that
sent it. -/
@[req "REQ-23273-6.11.1-003" "REQ-23273-6.11.2-007" "REQ-23273-6.11.3-004"]
theorem response_returns_to_lmf (r : Routes) (id : Nat) (l : String) :
    (r.open_ id l).lmfOf id = some l := by
  simp [Routes.open_, Routes.lmfOf]

/-! ## UE assisted and UE based positioning (6.11.1, 6.11.0, 6.11.4) -/

/-- The target of a procedure: a UE, or a PRU in its place. -/
@[req "REQ-23273-6.11.0-001"]
inductive Subject where
  | ue (id : String)
  | pru (id : String)
  deriving DecidableEq, Repr

/-- What a downlink positioning message carries: a location request, assistance data or a
capability query, and what it asks the UE to answer. -/
@[req "REQ-23273-6.11.1-001" "REQ-23273-6.11.1-002"]
structure DownlinkPositioning where
  requestLocation : Bool := false
  assistanceData : Bool := false
  queryCapabilities : Bool := false
  wantAck : Bool := false
  deriving DecidableEq, Repr

/-- The LMF queries capabilities only when the AMF did not give them. -/
def initialDownlink (capabilityFromAmf : Option String) : DownlinkPositioning :=
  { requestLocation := true, queryCapabilities := capabilityFromAmf.isNone }

/-- With the capability known, no query is sent. -/
theorem no_query_when_known (c : String) :
    (initialDownlink (some c)).queryCapabilities = false := rfl

/-- Steps may be repeated: several uplink messages answering one request, then new assistance
data and further requests. -/
@[req "REQ-23273-6.11.1-004" "REQ-23273-6.11.1-005"]
structure LppSession where
  downlinks : List DownlinkPositioning := []
  uplinks : List String := []
  deriving Repr

/-- A further uplink answer. -/
def LppSession.reply (s : LppSession) (m : String) : LppSession :=
  { s with uplinks := s.uplinks ++ [m] }

/-- The LMF may start LPP by asking the UE, or the UE by asking for assistance or giving its
location; messages may also go over the secure user plane transfer. -/
@[req "REQ-23273-6.11.4-001" "REQ-23273-6.11.4-002"]
inductive LppStart where
  | byLmf (requestLocation provideAssistance queryCapabilities : Bool)
  | byUe (requestAssistance provideLocation provideCapabilities : Bool) (viaUserPlane : Bool)
  deriving DecidableEq, Repr

/-! ## Network assisted and network based positioning (6.11.2, 6.11.3) -/

/-- The NRPPa based exchange is associated with a UE or not. -/
@[req "REQ-23273-6.11.2-001" "REQ-23273-6.11.2-002" "REQ-23273-6.11.3-001"
  "REQ-23273-6.11.3-002"]
inductive Nrppa where
  | ueAssociated
  | nonUeAssociated
  deriving DecidableEq, Repr

/-- The N1N2 transfer towards the NG-RAN: the message, a PRU indication and the
correlation identifier; the message may request location information and carry the UE
unaware indication, and LPHAP assistance. -/
@[req "REQ-23273-6.11.2-003" "REQ-23273-6.11.2-004" "REQ-23273-6.11.2-005"]
structure NetworkPositioning where
  correlationId : Nat
  forPru : Bool := false
  ueUnaware : Bool := false
  lphapAssistance : Bool := false
  requestLocation : Bool := true
  deriving DecidableEq, Repr

/-- What the AMF does with a forwarding request towards an idle or connected UE. -/
inductive Forwarding where
  | forward
  | pageThenForward
  | reject (cause : String)
  deriving DecidableEq, Repr

/-- An idle UE is paged, unless the UE must stay unaware, in which case the request is
rejected and the next steps skipped. -/
@[req "REQ-23273-6.11.2-006"]
def amfForward (idle unaware : Bool) : Forwarding :=
  if !idle then .forward else if unaware then .reject "UE cannot be paged" else .pageThenForward

/-- An unaware UE in idle mode is never paged. -/
@[req "REQ-23273-6.11.2-006"]
theorem unaware_idle_rejected : amfForward true true = .reject "UE cannot be paged" := rfl

/-- The steps may be repeated to get further location information and capabilities. -/
@[req "REQ-23273-6.11.2-008" "REQ-23273-6.11.3-005"]
def repeated (info : List (List String)) : List String := info.flatten

/-- A non UE associated message asks the NG-RAN for position related information. -/
@[req "REQ-23273-6.11.3-003"]
structure NonUeRequest where
  ranNode : String
  wanted : List String
  deriving Repr

/-! ## Broadcast assistance data and ciphering keys (6.14) -/

/-- What the LMF subscribes to at the AMF: the number of UEs in a tracking area list that
subscribe to keys for a data type, with a reporting threshold. -/
@[req "REQ-23273-6.14.1-001" "REQ-23273-6.14.1-002"]
structure CountSubscription where
  dataType : String
  area : List Nat
  threshold : Option Nat := none
  deriving Repr

/-- The AMF checks whether the number of subscribed UEs reached the threshold: equal or
above reports and initiates broadcasting; below does not. -/
@[req "REQ-23273-6.14.1-003"]
def thresholdReached (threshold : Option Nat) (count : Nat) : Bool :=
  threshold.all (fun t => decide (t ≤ count))

/-- The LMF may also count the UEs asking for data through MO-LR and then decide to enable
broadcast, and which data to broadcast. -/
@[req "REQ-23273-6.14.1-004" "REQ-23273-6.14.1-005"]
def broadcastTypes (requests : List String) (threshold : Nat) : List String :=
  requests.eraseDups.filter (fun t => decide (threshold ≤ requests.count t))

/-- The data types broadcast were requested at least as often as the threshold. -/
theorem broadcast_requested (r : List String) (t : Nat) (d : String)
    (h : d ∈ broadcastTypes r t) : t ≤ r.count d := by
  simp [broadcastTypes] at h
  exact h.2

/-- The message to a RAN node: one or more sets of assistance data, possibly ciphered; the
node may answer with feedback carrying the routing identifier. -/
@[req "REQ-23273-6.14.1-006" "REQ-23273-6.14.1-007" "REQ-23273-6.14.1-008"
  "REQ-23273-6.14.1-009"]
structure NetworkAssistanceData where
  ranNode : String
  sets : List String
  cipheringKeyId : Option Nat := none
  routingId : Nat
  deriving Repr

/-- A ciphering key: validity period, applicable tracking areas and assistance data types. -/
structure CipheringKey where
  id : Nat
  validFrom : Nat
  validUntil : Nat
  tais : List Nat
  types : List String
  deriving DecidableEq, Repr

/-- The key may be used once its validity period has started, in an applicable tracking area
and before it expires. -/
@[req "REQ-23273-6.14.2-002"]
def usable (k : CipheringKey) (now tai : Nat) : Bool :=
  decide (k.validFrom ≤ now) && decide (now < k.validUntil) && k.tais.contains tai

/-- A used key is inside its validity period and area. -/
theorem usable_key_valid (k : CipheringKey) (now tai : Nat) (h : usable k now tai = true) :
    k.validFrom ≤ now ∧ now < k.validUntil ∧ tai ∈ k.tais := by
  simp only [usable, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, by simpa using h.2⟩

/-- A UE stops using a key when it enters a tracking area where it does not apply. -/
@[req "REQ-23273-6.14.2-003"]
theorem not_usable_outside (k : CipheringKey) (now tai : Nat) (h : tai ∉ k.tais) :
    usable k now tai = false := by
  simp [usable, h]

/-- At expiry the UE stops using the key and deletes it. -/
@[req "REQ-23273-6.14.2-004"]
def expire (now : Nat) (keys : List CipheringKey) : List CipheringKey :=
  keys.filter (fun k => decide (now < k.validUntil))

/-- No expired key is kept. -/
theorem expired_deleted (now : Nat) (ks : List CipheringKey) (k : CipheringKey)
    (h : k ∈ expire now ks) : now < k.validUntil := by
  simp [expire] at h
  exact h.2

/-- The registration request, possibly sent just to get keys; the AMF answers with the keys
applicable to the current tracking area, not expired, for the subscribed types. -/
@[req "REQ-23273-6.14.2-001"]
def keysForRegistration (stored : List CipheringKey) (now tai : Nat) (subscribed : List String)
    (asked : Bool) : List CipheringKey :=
  if !asked then []
  else stored.filter (fun k => decide (now < k.validUntil) && k.tais.contains tai &&
    k.types.any subscribed.contains)

/-- The keys sent apply to the tracking area and are not expired. -/
theorem sent_keys_apply (s : List CipheringKey) (now tai : Nat) (sub : List String)
    (k : CipheringKey) (h : k ∈ keysForRegistration s now tai sub true) :
    now < k.validUntil ∧ tai ∈ k.tais := by
  simp [keysForRegistration] at h
  exact ⟨h.2.1.1, h.2.1.2⟩

/-! ## Assistance data from an AF (6.15) -/

/-- The AF should give its serving area to the NEF, which should map it into tracking areas
and put it in its NF profile. -/
@[req "REQ-23273-6.15.1-001" "REQ-23273-6.15.1-002" "REQ-23273-6.15.1-003"]
def mapServingArea (toTais : List (Int × Int) → List Nat) (shape : Option (List (Int × Int)))
    (tais : List Nat) : List Nat :=
  match shape with
  | some s => toTais s
  | none => tais

/-- An LMF subscribing for GNSS assistance data may filter by tracking areas, which the NEF
may map into a geographical location. -/
@[req "REQ-23273-6.15.1-004" "REQ-23273-6.15.1-005" "REQ-23273-6.15.2-001"]
structure AssistanceFilter where
  tais : List Nat
  deriving Repr

/-- The filter as geographical points, mapped by the NEF. -/
def AssistanceFilter.toGeo (f : AssistanceFilter) (g : Nat → Int × Int) : List (Int × Int) :=
  f.tais.map g

end FiveGLean.TS23273.Positioning
