/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23273.Privacy

/-!
# TS 23.273 clauses 5.3.2, 6.1, 6.5.1, 6.8 and 6.9.2: mobile terminated location requests

The regulatory and commercial MT-LR, the checks of the (H)GMLC and NEF, the privacy checks
along the procedure, the handling of pseudonyms, bulk requests to groups and the choice of
AMF when the UE is served by several PLMNs.

Main properties: `admit_ok` (an accepted request respects the target limit, the authorised
UE list and the access barring list of the client), `serviceResponse_safe` (a location
reaches the client only if the privacy rules let it through), `serviceResponse_pseudonym`
(the response to a request made with a pseudonym does not depend on the verinym),
`nefRoute_direct` (no direct AMF query when the UE must be asked) and
`bulk_privacy_checked` (in a bulk request every located UE passed its own check).
-/

namespace FiveGLean.TS23273.MtLr

open FiveGLean.Spec
open FiveGLean.TS23273.Privacy

/-! ## The request at the (H)GMLC or NEF (6.1.1, 6.1.2) -/

/-- The target of a request: an SUPI, a GPSI, or a pseudonym of the UE. -/
@[req "REQ-23273-6.1.2-001" "REQ-23273-6.1.4-001" "REQ-23273-6.1.5-001"]
inductive Target where
  | supi (s : String)
  | gpsi (g : String)
  | pseudonym (p : String)
  deriving DecidableEq, Repr

/-- The request an LCS client, NF or AF sends to the (H)GMLC: location and possibly
velocity, QoS, shapes, service identity, codeword, coverage, integrity requirements and a
scheduled location time. -/
@[req "REQ-23273-6.1.2-003" "REQ-23273-6.1.2-004" "REQ-23273-6.1.2-005"
  "REQ-23273-6.1.2-008" "REQ-23273-6.1.2-009"]
structure LcsRequest where
  targets : List Target
  clientId : String
  wantVelocity : Bool := false
  supportedShapes : List String := []
  serviceIdentity : Option Nat := none
  codeword : Option String := none
  /-- Service coverage: the country codes where the client wants the service. -/
  coverage : List String := []
  scheduledTime : Option Nat := none
  /-- Time-to-Alert, Target Integrity Risk and Alert Limit. -/
  integrity : Option (Nat × Nat × Nat) := none
  deriving Repr

/-- Why a request is rejected. -/
inductive Reject where
  | serviceIdentity
  | noVerinym
  | tooManyTargets
  | notAuthorised
  | privacy
  deriving DecidableEq, Repr

/-- The service identity of the request must be one of those allowed for the client; a
request without service identity has nothing to verify. -/
@[req "REQ-23273-6.1.2-006" "REQ-23273-6.1.2-007"]
def serviceIdentityAllowed (info : ClientInfo) : Option Nat → Bool
  | none => true
  | some s => info.allowedServices.contains s

/-- The SUPI or GPSI behind a target; a pseudonym must be resolved. -/
def verinym (resolve : String → Option String) : Target → Option String
  | .supi s => some s
  | .gpsi g => some g
  | .pseudonym p => resolve p

/-- The verinyms of all targets, or a cancellation when one cannot be obtained. -/
@[req "REQ-23273-6.1.2-010"]
def verinyms (resolve : String → Option String) : List Target → Option (List String)
  | [] => some []
  | t :: ts =>
    match verinym resolve t, verinyms resolve ts with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- A request resolved into verinyms has exactly as many targets. -/
theorem verinyms_length (r : String → Option String) (l : List Target) (vs : List String)
    (h : verinyms r l = some vs) : vs.length = l.length := by
  induction l generalizing vs with
  | nil => simp [verinyms] at h; simp [← h]
  | cons t ts ih =>
    simp only [verinyms] at h
    split at h
    · rename_i hv hs
      cases h
      simp [ih _ hs]
    · simp at h

/-- The maximum number of targets of one request, which may depend on the service type. -/
@[req "REQ-23273-7.2.1-005"]
def targetLimit (info : ClientInfo) (service : Option Nat) : Nat :=
  (service.bind (info.maxTargetsByService.lookup ·)).getD info.maxTargetUes

/-- The number of targets must not exceed the maximum of the client; beyond it the request
is rejected and the positioning steps are skipped. -/
@[req "REQ-23273-6.1.1-002" "REQ-23273-6.1.1-003" "REQ-23273-6.1.2-013"
  "REQ-23273-6.1.2-014"]
def withinTargetLimit (info : ClientInfo) (targets : List Target)
    (service : Option Nat := none) : Bool :=
  decide (targets.length ≤ targetLimit info service)

/-- The client may ask for this UE: neither the UE nor one of its groups is on the access
barring list, and the authorised UE list, where there is one, has one of them. -/
@[req "REQ-23273-7.2.1-003"]
def ueAuthorised (info : ClientInfo) (supiOf : String → String)
    (groupsOf : String → List String) (ue : String) : Bool :=
  let names := supiOf ue :: groupsOf (supiOf ue)
  !(names.any info.barredUes.contains) &&
    info.authorisedUes.all (fun l => names.any l.contains)

/-- The checks of the (H)GMLC before it locates anyone. `supiOf` gives the SUPI behind a
verinym, `groupsOf` the groups of a SUPI and `typeOf` the service type of a service
identity. -/
def admit (info : ClientInfo) (resolve : String → Option String) (r : LcsRequest)
    (supiOf : String → String := id) (groupsOf : String → List String := fun _ => [])
    (typeOf : Nat → Nat := id) : Except Reject (List String) :=
  if !(withinTargetLimit info r.targets (r.serviceIdentity.map typeOf)) then
    .error .tooManyTargets
  else if !(serviceIdentityAllowed info r.serviceIdentity) then .error .serviceIdentity
  else
    match verinyms resolve r.targets with
    | some vs =>
      if vs.all (ueAuthorised info supiOf groupsOf) then .ok vs else .error .notAuthorised
    | none => .error .noVerinym

/-- What an accepted request guarantees: the target limit holds, and every target is one the
client may ask for. -/
theorem admit_ok (i : ClientInfo) (f : String → Option String) (r : LcsRequest)
    (supiOf : String → String) (groupsOf : String → List String) (typeOf : Nat → Nat)
    (vs : List String) (h : admit i f r supiOf groupsOf typeOf = .ok vs) :
    vs.length ≤ targetLimit i (r.serviceIdentity.map typeOf) ∧
      ∀ v ∈ vs, ueAuthorised i supiOf groupsOf v = true := by
  unfold admit at h
  split at h
  · simp at h
  · rename_i hl
    split at h
    · simp at h
    · split at h
      · rename_i hv
        split at h
        · rename_i ha
          cases h
          refine ⟨?_, List.all_eq_true.mp ha⟩
          have := verinyms_length f r.targets _ hv
          simp [withinTargetLimit] at hl
          omega
        · simp at h
      · simp at h

/-- An accepted request has at most as many targets as the client is allowed. -/
@[req "REQ-23273-6.1.1-002" "REQ-23273-6.1.2-013"]
theorem accepted_within_limit (i : ClientInfo) (f : String → Option String) (r : LcsRequest)
    (supiOf : String → String) (groupsOf : String → List String) (typeOf : Nat → Nat)
    (vs : List String) (h : admit i f r supiOf groupsOf typeOf = .ok vs) :
    vs.length ≤ targetLimit i (r.serviceIdentity.map typeOf) :=
  (admit_ok i f r supiOf groupsOf typeOf vs h).1

/-- A UE that is on the access barring list is never among the targets of an accepted
request. -/
theorem barred_never_admitted (i : ClientInfo) (f : String → Option String) (r : LcsRequest)
    (supiOf : String → String) (groupsOf : String → List String) (typeOf : Nat → Nat)
    (vs : List String) (h : admit i f r supiOf groupsOf typeOf = .ok vs) (v : String)
    (hb : supiOf v ∈ i.barredUes) : v ∉ vs := by
  intro hv
  have ha := (admit_ok i f r supiOf groupsOf typeOf vs h).2 v hv
  simp [ueAuthorised, hb] at ha

/-- A request over the limit is rejected before any step of the procedure. -/
theorem over_limit_rejected (i : ClientInfo) (f : String → Option String) (r : LcsRequest)
    (supiOf : String → String) (groupsOf : String → List String) (typeOf : Nat → Nat)
    (h : targetLimit i (r.serviceIdentity.map typeOf) < r.targets.length) :
    admit i f r supiOf groupsOf typeOf = .error .tooManyTargets := by
  have : withinTargetLimit i r.targets (r.serviceIdentity.map typeOf) = false := by
    simp [withinTargetLimit]; omega
  simp [admit, this]

/-! ## The identity in the answer (6.1.2) -/

/-- The identity put in the response to an external LCS client: a request made with a
pseudonym is answered with that pseudonym, never the resolved verinym. -/
@[req "REQ-23273-6.1.2-034"]
def responseIdentity (asked : Target) (resolved : String) : Target :=
  match asked with
  | .pseudonym p => .pseudonym p
  | .supi _ => .supi resolved
  | .gpsi _ => .gpsi resolved

/-- A request made with a pseudonym is answered with the pseudonym, whatever the verinym. -/
@[req "REQ-23273-6.1.2-034"]
theorem pseudonym_hides_verinym (p v w : String) :
    responseIdentity (.pseudonym p) v = responseIdentity (.pseudonym p) w := rfl

/-! ## The privacy check and the location request (6.1.1, 6.1.2) -/

/-- The check of the privacy profile may be required before the location request. -/
@[req "REQ-23273-6.1.2-002"]
def privacyCheckRequired (regulatory : Bool) : Bool := !regulatory

/-- Only a check that says "allowed without notification", with no area restriction, needs
no interaction with the UE and no further check. -/
def stepsSkippable (d : Decision) : Bool :=
  match d with
  | .forward .allowedWithoutNotification none => true
  | _ => false

/-- A location estimate that the (H)GMLC stored earlier, with its accuracy in metres and
its age in seconds. -/
structure StoredEstimate where
  accuracy : Nat
  age : Nat
  deriving DecidableEq, Repr

/-- Steps 3 to 23 may be skipped, and the stored estimate returned, only for an unscheduled
request whose privacy check allows it silently and whose required accuracy and maximum age
the estimate meets. -/
@[req "REQ-23273-6.1.2-011"]
def storedAnswer (d : Decision) (scheduled requiredAccuracy maxAge : Option Nat)
    (stored : Option StoredEstimate) : Option StoredEstimate :=
  if stepsSkippable d && scheduled.isNone then
    stored.filter (fun e =>
      requiredAccuracy.all (fun a => decide (e.accuracy ≤ a)) &&
        maxAge.any (fun m => decide (e.age ≤ m)))
  else none

/-- A stored estimate is only returned when no interaction with the UE is due, for an
unscheduled request, and when it is as fresh as asked. -/
@[req "REQ-23273-6.1.2-011"]
theorem storedAnswer_sound (d : Decision) (s q m : Option Nat) (x : Option StoredEstimate)
    (e : StoredEstimate) (h : storedAnswer d s q m x = some e) :
    d = .forward .allowedWithoutNotification none ∧ s = none ∧
      ∃ limit, m = some limit ∧ e.age ≤ limit := by
  unfold storedAnswer at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
    obtain ⟨hd, hs⟩ := hc
    refine ⟨?_, hs, ?_⟩
    · unfold stepsSkippable at hd
      split at hd
      · rfl
      · simp at hd
    · rw [Option.filter_eq_some_iff] at h
      cases m with
      | none => simp at h
      | some limit =>
        simp at h
        exact ⟨limit, rfl, h.2.2⟩
  · simp at h

/-- When the check needs the current location first, the HGMLC asks the VGMLC or AMF for it
"allowed without notification". -/
@[req "REQ-23273-6.1.2-019"]
def firstIndication (d : Decision) : Option Indication :=
  match d with
  | .refused => none
  | .forward ind area => some (initialIndication ind area false)

/-- With an area restriction, the first request is silent. -/
theorem firstIndication_silent (ind : Indication) (a : Area) :
    firstIndication (.forward ind (some a)) = some .allowedWithoutNotification := rfl

/-- After the location is known, the (H)GMLC does its additional check: deliver, ask the UE
(a second request "notification only" or "notification and verification only"), or drop. -/
@[req "REQ-23273-6.1.2-032" "REQ-23273-6.1.2-033"]
def afterLocation (d : Decision) (cell : Nat) : Option (Option SecondRequest) :=
  match d with
  | .refused => none
  | .forward ind area =>
    if area.all (fun a => a.cells.contains cell) then
      some (secondRequest ind area false true)
    else none

/-- Outside the permitted area nothing is delivered and nobody is asked. -/
theorem outside_area_dropped (ind : Indication) (a : Area) (cell : Nat)
    (h : cell ∉ a.cells) : afterLocation (.forward ind (some a)) cell = none := by
  simp [afterLocation, h]

/-! ## Choosing the GMLC in the visited network (6.1.2) -/

/-- The network function that receives the location request of the HGMLC. -/
inductive Next where
  | amf (address : String)
  | vgmlc (address : String)
  deriving DecidableEq, Repr

/-- For a roaming UE the VGMLC comes from the UDM, else from the NRF of the HPLMN; without
roaming the request goes to the AMF. -/
@[req "REQ-23273-6.1.2-018"]
def nextHop (roaming : Bool) (amf : String) (fromUdm : Option String) (fromNrf : String) :
    Next :=
  if roaming then .vgmlc (fromUdm.getD fromNrf) else .amf amf

/-- The request to the AMF: SUPI, client type and the optional QoS, shapes, scheduled time,
service type and other attributes. -/
@[req "REQ-23273-6.1.1-001" "REQ-23273-6.1.1-004" "REQ-23273-6.1.2-020"]
structure ProvidePositioningInfo where
  supi : String
  clientType : ClientType
  indication : Indication
  qosHorizontal : Option Nat := none
  ueUnaware : Bool := false
  supportedShapes : List String := []
  scheduledTime : Option Nat := none
  serviceType : Option Nat := none
  deriving Repr

/-- The LMF identity the GMLC may determine from the data of the client, or a configured one
for all clients. -/
@[req "REQ-23273-6.1.2-016" "REQ-23273-6.1.2-017"]
def lmfId (perClient : List (String × String)) (global : Option String) (client : String) :
    Option String :=
  (perClient.lookup client).orElse (fun _ => global)

/-- The UDM may answer with the LPHAP indication, and the LMF may take it into account when
it picks a positioning method: a low power one is then preferred. Which methods are low
power is left to the implementation. -/
@[req "REQ-23273-6.1.2-015" "REQ-23273-6.1.2-029"]
def lphapMethod (lphap : Bool) (lowPower : String → Bool) (methods : List String) :
    Option String :=
  if lphap then (methods.find? lowPower).orElse (fun _ => methods.head?) else methods.head?

/-- The LPHAP indication never leads to a method the LMF does not have. -/
theorem lphapMethod_mem (b : Bool) (f : String → Bool) (l : List String) (m : String)
    (h : lphapMethod b f l = some m) : m ∈ l := by
  unfold lphapMethod at h
  split at h
  · cases hf : l.find? f with
    | some x =>
      rw [hf] at h
      cases h
      exact List.mem_of_find?_eq_some hf
    | none =>
      rw [hf] at h
      exact List.mem_of_head? h
  · exact List.mem_of_head? h

/-- The NEF uses the GMLC when more than cell identity accuracy is needed. For a lower
accuracy it may do so as an implementation option, or for a scheduled location time. -/
@[req "REQ-23273-6.1.2-012"]
def nefMayUseGmlc (lowerThanCellId : Bool) (scheduledTime : Option Nat)
    (localOption : Bool := false) : Bool :=
  !lowerThanCellId || scheduledTime.isSome || localOption

/-- A scheduled location time always lets the NEF use the GMLC. -/
theorem nefMayUseGmlc_scheduled (l o : Bool) (t : Nat) :
    nefMayUseGmlc l (some t) o = true := by
  simp [nefMayUseGmlc]

/-! ## Notification, verification and the Location Privacy Indication (6.1.2) -/

/-- The AMF infers "no response" after a predetermined time. -/
@[req "REQ-23273-6.1.2-021"]
def ueAnswer (answer : Option UeResponse) (elapsed limit : Nat) : Option UeResponse :=
  match answer with
  | some a => some a
  | none => if limit ≤ elapsed then some .noResponse else none

/-- After the time limit there is always an answer. -/
theorem answer_after_limit (a : Option UeResponse) (e l : Nat) (h : l ≤ e) :
    (ueAnswer a e l).isSome = true := by
  cases a <;> simp [ueAnswer, h]

/-- The AMF returns an error when verification was asked and the user refused, or did not
answer while the request is barred in that case; the positioning steps are skipped. -/
@[req "REQ-23273-6.1.2-022"]
def amfAnswer (ind : Indication) (u : UeResponse) : Except String Unit :=
  if permits ind u then .ok () else .error "privacy verification failed"

/-- The positioning goes ahead exactly when the privacy rule permits it. -/
theorem amfAnswer_ok (ind : Indication) (u : UeResponse) :
    amfAnswer ind u = .ok () ↔ permits ind u = true := by
  unfold amfAnswer
  split <;> simp_all

/-- The answer of the user may also set the Location Privacy Indication for later requests,
possibly with a time during which they are disallowed. -/
@[req "REQ-23273-6.1.2-023" "REQ-23273-6.1.2-024"]
structure NotificationResult where
  answer : UeResponse
  lpi : Option Lpi := none
  deriving Repr

/-- A later request is checked against the LPI given in the answer. -/
def laterBlocked (r : NotificationResult) (t : Nat) : Bool := r.lpi.any (fun l => l.blocks t)

/-- Disallowing without a period blocks every later request. -/
theorem lpi_without_period_blocks (a : UeResponse) (t : Nat) :
    laterBlocked { answer := a, lpi := some { disallowed := true } } t = true := rfl

/-! ## Positioning at the AMF and LMF (6.1.1) -/

/-- The AMF may use an NRF query to choose the LMF. -/
@[req "REQ-23273-6.1.1-005"]
def chooseLmf (configured : Option String) (fromNrf : List String) : Option String :=
  configured.orElse (fun _ => fromNrf.head?)

/-- The DetermineLocation request of the AMF: correlation identifier, serving cells of the
primary cell groups, client type and, optionally, LPP support, QoS, capability, the UE
unaware indication and the shapes. -/
@[req "REQ-23273-6.1.1-006"]
structure DetermineLocation where
  correlationId : Nat
  primaryCell : Nat
  secondaryCell : Option Nat := none
  clientType : ClientType
  lppSupported : Bool := false
  qosHorizontal : Option Nat := none
  ueCapability : Option String := none
  ueUnaware : Bool := false
  shapes : List String := []
  deriving Repr

/-- The LMF asks the AMF to transfer a positioning message to the UE or to the RAN node. -/
@[req "REQ-23273-6.1.1-007"]
inductive N1N2Transfer where
  | toUe (correlation : Nat) (lpp : String)
  | toRan (correlation : Nat) (nrppa : String)
  deriving DecidableEq, Repr

/-- The result of positioning: an estimate with its age and accuracy, optionally the method
and the time, in geographical and possibly local co-ordinates. -/
@[req "REQ-23273-6.1.1-008" "REQ-23273-6.1.1-009" "REQ-23273-6.1.1-010"
  "REQ-23273-6.1.2-031"]
structure PositioningResult where
  geographical : Int × Int
  localPoint : Option (Int × Int) := none
  ageSeconds : Nat
  accuracy : Nat
  method : Option String := none
  timestamp : Option Nat := none
  deriving Repr

/-- The LMF determines a geographical location when the shapes were not received or do not
include local co-ordinates; else it may determine either or both. -/
@[req "REQ-23273-6.1.2-026" "REQ-23273-6.1.2-027"]
def mustBeGeographical (supportedShapes : Option (List String)) : Bool :=
  match supportedShapes with
  | none => true
  | some s => !s.contains "LocalCoordinates"

/-- Without local co-ordinates in the supported shapes the result is geographical. -/
theorem no_local_means_geographical (s : List String) (h : "LocalCoordinates" ∉ s) :
    mustBeGeographical (some s) = true := by
  simp [mustBeGeographical, h]

/-- The AMF passes the SUPI to the LMF when the UE supports user plane positioning. -/
@[req "REQ-23273-6.1.2-028"]
def supiForUserPlane (supportsUpp : Bool) (supi : String) : Option String :=
  if supportsUpp then some supi else none

/-- The LMF may include the scheduled location time in the request to the UE. -/
@[req "REQ-23273-6.1.2-030"]
def ueRequestTime (scheduled : Option Nat) : Option Nat := scheduled

/-- When the AMF skips positioning (UE unaware and state, or an LMF rejection), it may answer
with the last known cell or tracking area converted into geography, with its age. -/
@[req "REQ-23273-6.1.1-011"]
def lastKnownAnswer (skip : Bool) (lastKnown : Option (Nat × Nat)) (toGeo : Nat → Int × Int)
    (radius : Nat → Nat) (now : Nat) : Option PositioningResult :=
  if skip then
    lastKnown.map fun (cell, seen) =>
      { geographical := toGeo cell, ageSeconds := now - seen, accuracy := radius cell }
  else none

/-- A last known answer carries the age of the sighting, and is no more accurate than the
cell it comes from. -/
theorem lastKnown_age (c seen now : Nat) (f : Nat → Int × Int) (g : Nat → Nat)
    (r : PositioningResult) (h : lastKnownAnswer true (some (c, seen)) f g now = some r) :
    r.ageSeconds = now - seen ∧ r.accuracy = g c := by
  simp [lastKnownAnswer] at h
  subst h
  exact ⟨rfl, rfl⟩

/-! ## The response (6.1.2, 6.1.3) -/

/-- The (H)GMLC may convert co-ordinates to a local reference system. -/
@[req "REQ-23273-6.1.2-035"]
def toLocal (wanted : Bool) (convert : Int × Int → Int × Int) (p : Int × Int) : Int × Int :=
  if wanted then convert p else p

/-- The response may name the method and say whether the requested accuracy was met. -/
@[req "REQ-23273-6.1.2-037"]
structure ServiceResponse where
  identity : Target
  estimate : Option (Int × Int)
  method : Option String := none
  accuracyMet : Option Bool := none
  deriving Repr

/-- The answer to the LCS client: the location only if the privacy rules let it through,
under the identity the client is allowed to see. -/
@[req "REQ-23273-6.1.2-034"]
def serviceResponse (asked : Target) (resolved : String) (d : Decision) (u : UeResponse)
    (cell : Nat) (toGeo : Nat → Int × Int) : ServiceResponse :=
  { identity := responseIdentity asked resolved, estimate := (deliver d u cell).map toGeo }

/-- A response with a location comes from an accepted check, with the consent of the user
where needed, and from inside the permitted area. -/
theorem serviceResponse_safe (a : Target) (v : String) (d : Decision) (u : UeResponse)
    (cell : Nat) (f : Nat → Int × Int) (p : Int × Int)
    (h : (serviceResponse a v d u cell f).estimate = some p) :
    ∃ ind area, d = .forward ind area ∧ permits ind u = true ∧
      (∀ x, area = some x → cell ∈ x.cells) ∧ p = f cell := by
  simp only [serviceResponse, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨ind, area, hd, rfl, hp, ha⟩ := deliver_safe d u cell c hc
  exact ⟨ind, area, hd, hp, ha, rfl⟩

/-- Nothing in the response to a request made with a pseudonym depends on the verinym. -/
@[req "REQ-23273-6.1.2-034"]
theorem serviceResponse_pseudonym (p v w : String) (d : Decision) (u : UeResponse)
    (cell : Nat) (f : Nat → Int × Int) :
    serviceResponse (.pseudonym p) v d u cell f = serviceResponse (.pseudonym p) w d u cell f :=
  rfl

/-- The charging information the (H)GMLC may record, for the client and for the network of
the AMF. -/
@[req "REQ-23273-6.1.2-036"]
structure ChargingRecord where
  clientId : String
  amfPlmn : String
  deriving DecidableEq, Repr

/-- An external client may accept intermediate responses, with a maximum response time; the
GMLC and AMF forward that acceptance with their contact address and reference number. -/
@[req "REQ-23273-6.1.3-001" "REQ-23273-6.1.3-002" "REQ-23273-6.1.3-003"]
structure IntermediateAcceptance where
  accept : Bool
  maxResponseTime : Nat
  gmlcContact : Option String := none
  lirReference : Option Nat := none
  deriving Repr

/-- The intermediate response is possible only within the maximum response time. -/
def intermediateDue (a : IntermediateAcceptance) (elapsed : Nat) : Bool :=
  a.accept && decide (elapsed < a.maxResponseTime)

/-! ## NEF exposure (6.5.1) -/

/-- What the NEF does with a request of an AF when no GMLC handles it yet. -/
inductive NefRoute where
  | directToAmf
  | viaGmlc
  | error
  deriving DecidableEq, Repr

/-- A direct query to the AMF supports neither notification nor verification: when either is
or may be required, the NEF goes through a GMLC or returns an error (NOTE 2 of 5.4.5). -/
def nefRoute (d : Decision) (gmlcAvailable : Bool) : NefRoute :=
  match d with
  | .refused => .error
  | .forward .allowedWithoutNotification none => .directToAmf
  | .forward _ _ => if gmlcAvailable then .viaGmlc else .error

/-- The NEF only queries the AMF directly when no interaction with the UE is due and there is
no area restriction. -/
theorem nefRoute_direct (d : Decision) (g : Bool) (h : nefRoute d g = .directToAmf) :
    d = .forward .allowedWithoutNotification none := by
  unfold nefRoute at h
  split at h
  · cases h
  · rfl
  · split at h <;> cases h

/-- The service the NEF maps a location request to. -/
inductive Mapping where
  | gmlc
  | amfEvent
  deriving DecidableEq, Repr

/-- The NEF uses the mapping that is supported, and if both are, its own preference. -/
@[req "REQ-23273-6.5.1-001"]
def nefMapping (gmlcOk amfOk : Bool) (preferGmlc : Bool) : Option Mapping :=
  match gmlcOk, amfOk with
  | true, true => some (if preferGmlc then .gmlc else .amfEvent)
  | true, false => some .gmlc
  | false, true => some .amfEvent
  | false, false => none

/-- The chosen mapping is always a supported one. -/
theorem nefMapping_supported (g a p : Bool) (m : Mapping) (h : nefMapping g a p = some m) :
    (m = .gmlc → g = true) ∧ (m = .amfEvent → a = true) := by
  cases g <;> cases a <;> cases p <;> cases m <;> simp [nefMapping] at h ⊢

/-- The NEF forwards to the GMLC all it received from the AF or NF. -/
@[req "REQ-23273-6.5.1-002"]
def forwardToGmlc (request : LcsRequest) : LcsRequest := request

/-- The AMF may convert a cell or tracking area into geographical information, for each
location it reports. -/
@[req "REQ-23273-6.5.1-003" "REQ-23273-6.5.1-005"]
def convertLocations (toGeo : Nat → Int × Int) (cells : List Nat) : List (Int × Int) :=
  cells.map toGeo

/-- If the first AMF cannot meet the QoS and another AMF serves the UE, the NEF may forward
the request to it. -/
@[req "REQ-23273-6.5.1-004"]
def nextAmf (qosMet : Bool) (amfs : List String) (current : String) : Option String :=
  if qosMet then none else amfs.find? (· != current)

/-! ## Bulk requests to a group of UEs (6.8) -/

/-- The GMLC maps a group identifier into the SUPIs of its members. -/
@[req "REQ-23273-6.8-001"]
def members (groups : List (String × List String)) (g : String) : List String :=
  (groups.lookup g).getD []

/-- The NEF indicates a deferred bulk request with an event type and a reference; an
immediate one with a reference only. -/
@[req "REQ-23273-6.8-002" "REQ-23273-6.8-003" "REQ-23273-6.8-004" "REQ-23273-6.8-005"]
structure BulkRequest where
  groupId : String
  eventType : Option String
  notificationId : Nat
  deriving Repr

/-- A request is deferred exactly when it carries an event type. -/
def BulkRequest.deferred (r : BulkRequest) : Bool := r.eventType.isSome

/-- The GMLC may reject the request completely or for part of the group; it then subscribes
to privacy updates of each member. -/
@[req "REQ-23273-6.8-006" "REQ-23273-6.8-007"]
def selectBulk (allowed : String → Bool) (supis : List String) : List String × List String :=
  (supis.filter allowed, supis.filter (fun s => !allowed s))

/-- Every UE the bulk procedure locates is permitted by its privacy. -/
@[req "REQ-23273-6.8-006"]
theorem bulk_only_permitted (a : String → Bool) (l : List String) (s : String)
    (h : s ∈ (selectBulk a l).1) : a s = true ∧ s ∈ l := by
  simp [selectBulk] at h
  exact ⟨h.2, h.1⟩

/-- With the privacy check of each UE's own profile as the selection, every UE that the bulk
procedure locates has passed it. -/
theorem bulk_privacy_checked (u : Udm) (r : Requester) (t : Nat) (l : List String)
    (s : String)
    (h : s ∈ (selectBulk (fun x => authorize (u.profile x) r t != .refused) l).1) :
    authorize (u.profile s) r t ≠ .refused := by
  have := (bulk_only_permitted _ l s h).1
  simpa using this

/-- The per UE request targets one SUPI and leaves out the notification correlation
identifier of the NEF. -/
@[req "REQ-23273-6.8-008"]
def perUeRequest (_r : BulkRequest) (supi : String) : String × Option Nat :=
  (supi, none)

/-- The per UE request never leaks the identifier of the group request. -/
theorem perUe_no_correlation (r : BulkRequest) (s : String) : (perUeRequest r s).2 = none := rfl

/-- The GMLC may group several estimates or reports into each message to the NEF. -/
@[req "REQ-23273-6.8-009" "REQ-23273-6.8-011"]
def aggregateReports {α : Type} (size : Nat) : List α → List (List α)
  | [] => []
  | r :: rest =>
    (r :: rest.take (size - 1)) :: aggregateReports size (rest.drop (size - 1))
  termination_by l => l.length
  decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- Aggregation loses no report and keeps their order. -/
theorem aggregate_keeps {α : Type} (size : Nat) (l : List α) :
    (aggregateReports size l).flatten = l := by
  fun_induction aggregateReports size l with
  | case1 => rfl
  | case2 r rest ih => simp [ih]

/-- For a deferred request, a UE without serving AMF is stored, when the GMLC supports it. -/
@[req "REQ-23273-6.8-010"]
def storeForLater (deferred supportsStorage : Bool) (amf : Option String) : Bool :=
  deferred && supportsStorage && amf.isNone

/-! ## A UE served by several PLMNs (5.3.2, 6.9.2) -/

/-- A candidate AMF of the UE, for one access type. -/
structure Candidate where
  amfId : String
  plmn : String
  nonThreeGpp : Bool
  connected : Bool := false
  deriving DecidableEq, Repr

/-- The GMLC selects the only AMF the UDM gives, and otherwise one by operator policy; it may
use the connectivity state retrieved from the UDM or the AMFs. -/
@[req "REQ-23273-5.3.2-001" "REQ-23273-6.9.2-001"]
def selectAmf (policy : Candidate → Bool) (cands : List Candidate) : Option Candidate :=
  match cands with
  | [c] => some c
  | _ => (cands.find? (fun c => policy c && c.connected)).orElse (fun _ => cands.find? policy)

/-- A single AMF is selected whatever the policy says. -/
theorem selectAmf_single (p : Candidate → Bool) (c : Candidate) :
    selectAmf p [c] = some c := rfl

/-- The selected AMF is one of the candidates and, where there was a choice, satisfies the
policy. -/
theorem selectAmf_sound (p : Candidate → Bool) (l : List Candidate) (c : Candidate)
    (h : selectAmf p l = some c) : c ∈ l ∧ (l.length = 1 ∨ p c = true) := by
  unfold selectAmf at h
  split at h
  · cases h
    simp
  cases hf : l.find? (fun c => p c && c.connected) with
  | some x =>
    rw [hf] at h
    simp only [Option.orElse_some, Option.some.injEq] at h
    subst h
    have := List.find?_some hf
    simp only [Bool.and_eq_true] at this
    exact ⟨List.mem_of_find?_eq_some hf, Or.inr this.1⟩
  | none =>
    rw [hf] at h
    simp only [Option.orElse_none] at h
    exact ⟨List.mem_of_find?_eq_some h, Or.inr (List.find?_some h)⟩

/-- If the result of this AMF does not meet the QoS, another access type and AMF of the list
may be tried. -/
@[req "REQ-23273-5.3.2-002" "REQ-23273-6.9.2-003" "REQ-23273-6.9.2-004"]
def reselectAmf (qosMet : Bool) (tried : List Candidate) (cands : List Candidate) :
    Option Candidate :=
  if qosMet then none else cands.find? (fun c => !tried.contains c)

/-- A reselected AMF has not been tried before. -/
theorem reselect_new (q : Bool) (t l : List Candidate) (c : Candidate)
    (h : reselectAmf q t l = some c) : c ∉ t := by
  unfold reselectAmf at h
  split at h
  · simp at h
  · have := List.find?_some h
    simpa using this

/-- The AMF gives the LMF the connectivity state per access type and the QoS received from
the GMLC, also after an event report of a periodic or triggered request, where the AMF may
select a new LMF. -/
@[req "REQ-23273-5.3.2-003" "REQ-23273-5.3.2-004"]
structure LmfAccessInfo where
  threeGppConnected : Bool
  nonThreeGppConnected : Bool
  qosHorizontal : Option Nat := none
  deriving DecidableEq, Repr

/-- The HGMLC may forward to the VGMLC the identity of the AMF and the identity of the UE. -/
@[req "REQ-23273-6.9.2-002"]
structure ForwardToVgmlc where
  amfId : Option String
  supi : String
  deriving Repr

/-- When the HGMLC prefers the home PLMN, the two branches of the procedure swap. -/
@[req "REQ-23273-6.9.2-005"]
def plmnOrder (homeFirst : Bool) (home visited : String) : List String :=
  if homeFirst then [home, visited] else [visited, home]

/-- The LMF uses the access type the AMF provides for positioning. -/
@[req "REQ-23273-6.9.4-001"]
def lmfAccessType (provided : Option Bool) (chosen : Bool) : Bool := provided.getD chosen

end FiveGLean.TS23273.MtLr
