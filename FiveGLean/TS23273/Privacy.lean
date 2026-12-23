/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.273 clauses 5.4, 6.12 and 7: location privacy

The UE LCS privacy profile, the Location Privacy Indication (LPI), the Privacy Override
Indicator (POI), the privacy check of the GMLC, the notification and verification by the UE
user, and the change notifications of the UDM.

The central safety property is `deliver_safe`: a location reaches an LCS client only if the
privacy check accepted the request, the UE user did not refuse it, and the location lies in
the permitted geographic area.
-/

namespace FiveGLean.TS23273.Privacy

open FiveGLean.Spec

/-! ## LCS client types and the POI (5.4.4, 7.2.1) -/

/-- The LCS client types of the GMLC client information. -/
@[req "REQ-23273-7.2.1-001"]
inductive ClientType where
  | emergency | valueAdded | plmnOperator | lawfulIntercept
  deriving DecidableEq, Repr

/-- The POI value of a client profile follows from the type of the client. Only regulatory
services, emergency and lawful interception, can override the privacy profile. -/
@[req "REQ-23273-5.4.4-002"]
def poiOf : ClientType → Bool
  | .emergency | .lawfulIntercept => true
  | .valueAdded | .plmnOperator => false

/-- What the GMLC stores for an external LCS client (table 7.2.1-1). -/
@[req "REQ-23273-7.2.1-002" "REQ-23273-7.2.1-004"]
structure ClientInfo where
  clientType : ClientType
  /-- E.164 identifiers, usable for MT-LR and MO-LR. -/
  externalIds : List String := []
  /-- The UEs for which the client may request a location; `none` means any. -/
  authorisedUes : Option (List String) := none
  /-- The access barring list: SUPIs or groups for which a location request is barred. -/
  barredUes : List String := []
  /-- The co-ordinate system, per service type, in which estimates are provided. -/
  coordinateSystem : List (Nat × String) := []
  /-- The service identities allowed for the client. -/
  allowedServices : List Nat := []
  /-- The maximum number of target UEs in one request. -/
  maxTargetUes : Nat := 1
  /-- The same maximum, where it differs for a service type. -/
  maxTargetsByService : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-! ## The privacy profile (5.4.2, 7.1) -/

/-- A validity period in seconds. -/
structure Window where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

/-- The period covers the instant `t`. -/
def Window.contains (w : Window) (t : Nat) : Bool :=
  decide (w.start ≤ t) && decide (t ≤ w.stop)

/-- A geographic area, abstracted as the set of cells it covers. -/
structure Area where
  cells : List Nat
  deriving DecidableEq, Repr

/-- The options a subscription may give to an LCS client or a service type. -/
@[req "REQ-23273-5.4.2.2.3-002" "REQ-23273-5.4.2.2.3-003" "REQ-23273-5.4.2.2.3-004"
  "REQ-23273-5.4.2.2.3-005"]
inductive PrivacyOption where
  /-- Positioning allowed without notifying the user (default for an identified client). -/
  | withoutNotification
  | withNotification
  /-- Notification and verification; allowed if granted or if there is no response. -/
  | verifyAllowIfNoResponse
  /-- Notification and verification; allowed only if granted. -/
  | verifyDenyIfNoResponse
  /-- Positioning not allowed (default for an unidentified client). -/
  | notAllowed
  deriving DecidableEq, Repr

/-- How a codeword is checked, when the profile demands one. -/
@[req "REQ-23273-5.4.2.2.3-009" "REQ-23273-7.1-002"]
inductive Codeword where
  | notRequired
  | checkInUe
  | checkInGmlc (codes : List String)
  deriving DecidableEq, Repr

/-- One entry of the profile: the option, the valid time period and geographic area, and the
codeword requirement. -/
@[req "REQ-23273-5.4.2.2.3-006" "REQ-23273-5.4.2.2.3-007" "REQ-23273-5.4.2.2.3-008"
  "REQ-23273-7.1-003"]
structure Entry where
  option : PrivacyOption
  period : Option Window := none
  area : Option Area := none
  codeword : Codeword := .notRequired
  deriving DecidableEq, Repr

/-- The default entry of an identified client or service type. -/
def Entry.identifiedDefault : Entry := { option := .withoutNotification }

/-- The default entry of any client not otherwise identified: positioning not allowed. -/
@[req "REQ-23273-7.1-001" "REQ-23273-7.1-004"]
def Entry.unidentifiedDefault : Entry := { option := .notAllowed }

/-- The Location Privacy Indication: location allowed (default) or disallowed, for all
clients, possibly only during a period. -/
@[req "REQ-23273-5.4.3-003"]
structure Lpi where
  disallowed : Bool := false
  period : Option Window := none
  deriving DecidableEq, Repr

/-- The LPI disallows location at instant `t`. -/
def Lpi.blocks (l : Lpi) (t : Nat) : Bool :=
  l.disallowed && (match l.period with | none => true | some w => w.contains t)

/-- The generic classes of PLMN operator clients, including the two NWDAF cases. -/
inductive OperatorClass where
  | broadcasting | omHplmn | omVplmn | anonymous | supportingService
  | nwdafHplmn | nwdafVplmn
  deriving DecidableEq, Repr

/-- The UE LCS privacy profile stored by the UDM, possibly in the UDR. -/
@[req "REQ-23273-5.4.1-002" "REQ-23273-5.4.2.1-001" "REQ-23273-5.4.2.2.3-001"]
structure Profile where
  lpi : Lpi := {}
  /-- Identified value added clients, AFs and client groups. -/
  clients : List (String × Entry) := []
  serviceTypes : List (Nat × Entry) := []
  unidentified : Entry := Entry.unidentifiedDefault
  operatorClasses : List OperatorClass := []
  deriving Repr

/-- The alternatives of the default subscription, for a client not otherwise identified:
"without notification" is not one of them. -/
@[req "REQ-23273-7.1-008" "REQ-23273-7.1-009" "REQ-23273-7.1-010" "REQ-23273-7.1-011"]
def unidentifiedOptions : List PrivacyOption :=
  [.notAllowed, .withNotification, .verifyAllowIfNoResponse, .verifyDenyIfNoResponse]

/-- The alternatives for an identified client, client group or service type: "not allowed"
is not one of them. -/
@[req "REQ-23273-7.1-014" "REQ-23273-7.1-015" "REQ-23273-7.1-016" "REQ-23273-7.1-017"]
def identifiedOptions : List PrivacyOption :=
  [.withoutNotification, .withNotification, .verifyAllowIfNoResponse, .verifyDenyIfNoResponse]

/-- Every entry of the profile uses an alternative of its kind, and only the unidentified
and service type entries ask for a codeword. -/
def Profile.wellFormed (p : Profile) : Bool :=
  p.clients.all (fun x => x.2.codeword == .notRequired) &&
    p.clients.all (fun x => identifiedOptions.contains x.2.option) &&
    p.serviceTypes.all (fun x => identifiedOptions.contains x.2.option) &&
    unidentifiedOptions.contains p.unidentified.option

/-! ## The privacy check of the GMLC (5.4.5) -/

/-- What the GMLC puts into the location request that it forwards to the AMF. -/
inductive Indication where
  | allowedWithoutNotification
  | allowedWithNotification
  | verifyAllowIfNoResponse
  | verifyRestrictIfNoResponse
  deriving DecidableEq, Repr

/-- The result of the privacy check: refused, or forwarded with an indication and possibly
an area restriction that the GMLC applies to the result. -/
inductive Decision where
  | refused
  | forward (indication : Indication) (area : Option Area)
  deriving DecidableEq, Repr

/-- The party asking for a location. -/
structure Requester where
  clientId : String
  /-- The LCS client groups the client belongs to. -/
  groups : List String := []
  clientType : ClientType
  serviceType : Option Nat := none
  operatorClass : Option OperatorClass := none
  codeword : Option String := none
  deriving DecidableEq, Repr

-- see AMB-2327301
/-- The entry that applies: the client itself, else one of its groups, else its service
type, else the default for unidentified clients. -/
def Profile.entryFor (p : Profile) (r : Requester) : Entry :=
  match p.clients.lookup r.clientId with
  | some e => e
  | none =>
    match r.groups.findSome? (fun g => p.clients.lookup g) with
    | some e => e
    | none =>
      match r.serviceType.bind (fun s => p.serviceTypes.lookup s) with
      | some e => e
      | none => p.unidentified

-- see AMB-2327302
/-- A client of an entry that asks for a codeword must supply one. The GMLC checks it against
the codewords of the profile, or leaves the value to the UE. -/
@[req "REQ-23273-5.4.2.2.3-009" "REQ-23273-5.5-006"]
def codewordAccepted (c : Codeword) (supplied : Option String) : Bool :=
  match c with
  | .notRequired => true
  | .checkInUe => supplied.isSome
  | .checkInGmlc codes =>
    match supplied with
    | some w => codes.contains w
    | none => false

/-- The indication matching an allowed option. -/
def PrivacyOption.indication : PrivacyOption → Option Indication
  | .withoutNotification => some .allowedWithoutNotification
  | .withNotification => some .allowedWithNotification
  | .verifyAllowIfNoResponse => some .verifyAllowIfNoResponse
  | .verifyDenyIfNoResponse => some .verifyRestrictIfNoResponse
  | .notAllowed => none

/-- A PLMN operator client is permitted if its class is in the profile; the NWDAF of the
HPLMN only while the UE is served by the HPLMN. -/
def operatorPermitted (p : Profile) (r : Requester) (inHplmn : Bool) : Bool :=
  match r.operatorClass with
  | some .nwdafHplmn => inHplmn && p.operatorClasses.contains .nwdafHplmn
  | some c => p.operatorClasses.contains c
  | none => false

/-- The privacy check at instant `t`: POI first, then the LPI, then the class of the client. -/
@[req "REQ-23273-4.1-004" "REQ-23273-5.4.4-001" "REQ-23273-5.4.1-001"]
def authorize (p : Profile) (r : Requester) (t : Nat) (inHplmn : Bool := true) : Decision :=
  if poiOf r.clientType then .forward .allowedWithoutNotification none
  else if p.lpi.blocks t then .refused
  else if r.clientType = .plmnOperator then
    if operatorPermitted p r inHplmn then .forward .allowedWithoutNotification none
    else .refused
  else
    let e := p.entryFor r
    if !(e.period.all (fun w => w.contains t)) then .refused
    else if !(codewordAccepted e.codeword r.codeword) then .refused
    else
      match e.option.indication with
      | some ind => .forward ind e.area
      | none => .refused

/-- A regulatory service with POI is never refused and needs no notification. -/
@[req "REQ-23273-5.4.4-001"]
theorem authorize_poi (p : Profile) (r : Requester) (t : Nat) (h : Bool)
    (hp : poiOf r.clientType = true) :
    authorize p r t h = .forward .allowedWithoutNotification none := by
  simp [authorize, hp]

/-- The LPI takes precedence over the subscribed classes for every client without POI. -/
theorem authorize_lpi_blocks (p : Profile) (r : Requester) (t : Nat) (h : Bool)
    (hp : poiOf r.clientType = false) (hl : p.lpi.blocks t = true) :
    authorize p r t h = .refused := by
  simp [authorize, hp, hl]

/-- A value added client that is not in the profile is refused under the default
subscription. -/
theorem authorize_unidentified_default (p : Profile) (r : Requester) (t : Nat) (h : Bool)
    (hc : r.clientType = .valueAdded) (hcl : p.clients = []) (hs : p.serviceTypes = [])
    (hu : p.unidentified = Entry.unidentifiedDefault) :
    authorize p r t h = .refused := by
  have hf : r.groups.findSome? (fun g => p.clients.lookup g) = none := by
    rw [List.findSome?_eq_none_iff]
    simp [hcl]
  have hb : r.serviceType.bind (fun x => p.serviceTypes.lookup x) = none := by
    cases r.serviceType <;> simp [hs]
  have he : p.entryFor r = Entry.unidentifiedDefault := by
    unfold Profile.entryFor
    rw [hf, hb, hcl, hu]
    rfl
  unfold authorize
  rw [he]
  simp [poiOf, hc, Entry.unidentifiedDefault, codewordAccepted, PrivacyOption.indication]

/-- Under a well formed profile, a value added client that is not identified can never
locate the UE without the user being notified. -/
theorem unidentified_never_silent (p : Profile) (r : Requester) (t : Nat) (h : Bool)
    (a : Option Area) (hw : p.wellFormed = true) (hc : r.clientType = .valueAdded)
    (he : p.entryFor r = p.unidentified) :
    authorize p r t h ≠ .forward .allowedWithoutNotification a := by
  have ho : unidentifiedOptions.contains p.unidentified.option = true := by
    simp only [Profile.wellFormed, Bool.and_eq_true] at hw
    exact hw.2
  intro hf
  unfold authorize at hf
  simp only [hc, poiOf, he, Bool.false_eq_true, ite_false, reduceCtorEq] at hf
  split at hf
  · cases hf
  · split at hf
    · cases hf
    · split at hf
      · cases hf
      · split at hf
        · rename_i ind hi
          cases hf
          revert ho hi
          cases p.unidentified.option <;> simp [unidentifiedOptions, PrivacyOption.indication]
        · cases hf

/-- A value added client of an entry that asks for a codeword is never admitted without
supplying one. -/
@[req "REQ-23273-5.4.2.2.3-009"]
theorem codeword_required (p : Profile) (r : Requester) (t : Nat) (h : Bool)
    (hc : r.clientType = .valueAdded) (ha : authorize p r t h ≠ .refused)
    (hw : (p.entryFor r).codeword ≠ .notRequired) : r.codeword.isSome = true := by
  cases hs : r.codeword with
  | some w => rfl
  | none =>
    refine absurd ?_ ha
    have hn : codewordAccepted (p.entryFor r).codeword r.codeword = false := by
      cases hk : (p.entryFor r).codeword with
      | notRequired => exact absurd hk hw
      | checkInUe => simp [codewordAccepted, hs]
      | checkInGmlc codes => simp [codewordAccepted, hs]
    simp [authorize, hc, poiOf, hn]

/-- Outside the valid time period of its entry, a client without POI is refused. -/
@[req "REQ-23273-7.1-012" "REQ-23273-7.1-018"]
theorem authorize_outside_period (p : Profile) (r : Requester) (t : Nat) (h : Bool)
    (w : Window) (hc : r.clientType = .valueAdded) (hp : (p.entryFor r).period = some w)
    (ho : w.contains t = false) : authorize p r t h = .refused := by
  simp [authorize, hc, poiOf, hp, ho]

/-- A forwarded request carries the geographical area of the entry, which `deliver_safe`
then enforces on the location. -/
@[req "REQ-23273-7.1-013" "REQ-23273-7.1-019"]
theorem authorize_area (p : Profile) (r : Requester) (t : Nat) (h : Bool)
    (ind : Indication) (a : Option Area) (hc : r.clientType = .valueAdded)
    (hf : authorize p r t h = .forward ind a) : a = (p.entryFor r).area := by
  unfold authorize at hf
  simp only [hc, poiOf, Bool.false_eq_true, ite_false, reduceCtorEq] at hf
  split at hf
  · cases hf
  · split at hf
    · cases hf
    · split at hf
      · cases hf
      · split at hf
        · cases hf; rfl
        · cases hf

/-! ## Notification and verification by the UE user (5.4.2, 5.4.5, 6.1.2) -/

/-- The answer of the UE user. A response that does not arrive in time is `noResponse`. -/
inductive UeResponse where
  | granted | denied | noResponse
  deriving DecidableEq, Repr

/-- Whether the positioning may proceed after the notification. -/
def permits : Indication → UeResponse → Bool
  | .allowedWithoutNotification, _ => true
  | .allowedWithNotification, _ => true
  | .verifyAllowIfNoResponse, .denied => false
  | .verifyAllowIfNoResponse, _ => true
  | .verifyRestrictIfNoResponse, .granted => true
  | .verifyRestrictIfNoResponse, _ => false

/-- With "restricted if no response", only an explicit grant lets the location through. -/
theorem permits_restrict (u : UeResponse) :
    permits .verifyRestrictIfNoResponse u = true ↔ u = .granted := by
  cases u <;> simp [permits]

/-- With "allowed if no response", only an explicit denial blocks. -/
theorem permits_allow (u : UeResponse) :
    permits .verifyAllowIfNoResponse u = true ↔ u ≠ .denied := by
  cases u <;> simp [permits]

/-- The request the (H)GMLC sends to the AMF when an area restriction forces it to locate
first and ask the user afterwards. -/
inductive SecondRequest where
  | notificationOnly
  | notificationAndVerificationOnly
  deriving DecidableEq, Repr

/-- The indication of the first request. For an immediate request with an area restriction
the GMLC first locates without notification; for a deferred request it puts the notification
in the initial request. -/
def initialIndication (ind : Indication) (area : Option Area) (deferred : Bool) :
    Indication :=
  if area.isSome && !deferred then .allowedWithoutNotification else ind

/-- The second request, if any, given whether the first estimate is in the permitted area.
A result outside the area is discarded, without asking the user. -/
def secondRequest (ind : Indication) (area : Option Area) (deferred : Bool) (inArea : Bool) :
    Option SecondRequest :=
  if area.isNone || deferred || !inArea then none
  else
    match ind with
    | .allowedWithoutNotification => none
    | .allowedWithNotification => some .notificationOnly
    | .verifyAllowIfNoResponse | .verifyRestrictIfNoResponse =>
      some .notificationAndVerificationOnly

/-- The location estimate, as the cell it lies in, that reaches the client. -/
def deliver (d : Decision) (u : UeResponse) (cell : Nat) : Option Nat :=
  match d with
  | .refused => none
  | .forward ind area =>
    if area.all (fun a => a.cells.contains cell) && permits ind u then some cell else none

/-- Safety: a delivered location comes from an accepted check, with the user's consent where
it was needed, inside the permitted area. -/
@[req "REQ-23273-5.4.5-001"]
theorem deliver_safe (d : Decision) (u : UeResponse) (cell loc : Nat)
    (h : deliver d u cell = some loc) :
    ∃ ind area, d = .forward ind area ∧ loc = cell ∧ permits ind u = true ∧
      ∀ a, area = some a → cell ∈ a.cells := by
  cases d with
  | refused => simp [deliver] at h
  | forward ind area =>
    simp only [deliver] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      refine ⟨ind, area, rfl, (Option.some.inj h).symm, hc.2, ?_⟩
      intro a ha
      subst ha
      simpa using hc.1
    · simp at h

/-- The location of a UE whose profile disallows it never reaches a client without POI. -/
theorem no_delivery_when_lpi_blocks (p : Profile) (r : Requester) (t cell : Nat)
    (u : UeResponse) (h : Bool) (hp : poiOf r.clientType = false)
    (hl : p.lpi.blocks t = true) :
    deliver (authorize p r t h) u cell = none := by
  rw [authorize_lpi_blocks p r t h hp hl]
  rfl

/-! ## Changes of the LPI and of the profile (5.4.3, 6.12) -/

/-- The UDM side of privacy: the stored profile per UE and the consumers subscribed to its
changes. -/
structure Udm where
  profiles : List (String × Profile) := []
  subscribers : List (String × String) := []

/-- The stored profile of a UE, the default if none. -/
def Udm.profile (u : Udm) (supi : String) : Profile := (u.profiles.lookup supi).getD {}

/-- An NF, for instance GMLC or NEF, subscribes to updates of a UE's privacy profile. -/
@[req "REQ-23273-6.12.1-001"]
def Udm.subscribe (u : Udm) (nf supi : String) : Udm :=
  { u with subscribers := (nf, supi) :: u.subscribers }

/-- The NF unsubscribes, for instance when the deferred procedure is cancelled. -/
@[req "REQ-23273-6.12.1-003" "REQ-23273-6.12.2-001"]
def Udm.unsubscribe (u : Udm) (nf supi : String) : Udm :=
  { u with subscribers := u.subscribers.filter (fun s => s != (nf, supi)) }

/-- The consumers to notify of a change for a UE. -/
def Udm.watchers (u : Udm) (supi : String) : List String :=
  (u.subscribers.filter (fun s => s.2 == supi)).map Prod.fst

/-- An authorised source provides a new LPI: the UE itself, through the AMF, or an AF
through the NEF. -/
inductive LpiSource where
  | ue | authorisedAf
  deriving DecidableEq, Repr

/-- The UDM stores the new LPI and returns the consumers to notify. The update of the UE may
happen at any time, including during a 5GC-MT-LR. -/
@[req "REQ-23273-5.4.3-002" "REQ-23273-6.1.2-025" "REQ-23273-6.12.1-002"
  "REQ-23273-4.3.10-001"]
def Udm.updateLpi (u : Udm) (supi : String) (l : Lpi) (_src : LpiSource) :
    Udm × List String :=
  let p := { u.profile supi with lpi := l }
  ({ u with profiles := (supi, p) :: u.profiles }, u.watchers supi)

/-- After an update the stored profile carries the new LPI. -/
@[req "REQ-23273-5.4.3-001"]
theorem updateLpi_profile (u : Udm) (supi : String) (l : Lpi) (s : LpiSource) :
    (u.updateLpi supi l s).1.profile supi = { u.profile supi with lpi := l } := by
  simp [Udm.updateLpi, Udm.profile]

/-- Once the UE disallows location without a time limit, every later check against the stored
profile refuses every client without POI. -/
@[req "REQ-23273-5.4.3-001"]
theorem updateLpi_disallow_refuses (u : Udm) (supi : String) (s : LpiSource) (r : Requester)
    (t : Nat) (h : Bool) (hp : poiOf r.clientType = false) :
    authorize ((u.updateLpi supi { disallowed := true } s).1.profile supi) r t h
      = .refused := by
  apply authorize_lpi_blocks _ _ _ _ hp
  rw [updateLpi_profile]
  rfl

/-- A subscribed consumer is notified of the change. -/
theorem updateLpi_notifies (u : Udm) (nf supi : String) (l : Lpi) (s : LpiSource) :
    nf ∈ ((u.subscribe nf supi).updateLpi supi l s).2 := by
  simp [Udm.updateLpi, Udm.watchers, Udm.subscribe]

/-- An unsubscribed consumer is not notified. -/
theorem updateLpi_not_notified (u : Udm) (nf supi : String) (l : Lpi) (s : LpiSource) :
    nf ∉ ((u.unsubscribe nf supi).updateLpi supi l s).2 := by
  simp only [Udm.updateLpi, Udm.watchers, Udm.unsubscribe, List.mem_map, List.mem_filter]
  rintro ⟨⟨a, b⟩, ⟨⟨_, hne⟩, hb⟩, ha⟩
  simp_all

end FiveGLean.TS23273.Privacy
