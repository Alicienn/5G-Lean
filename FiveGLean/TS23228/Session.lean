/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.Deregistration

/-!
# TS 23.228 clauses 5.4.1 to 5.4.6: session control concepts

Media gateway transcoding, interworking with the Internet and PSTN, session path information,
bearer establishment and the resources a forked session may need.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-! ## 5.4.1 to 5.4.3: interworking -/

/-- What the media gateway does between the IM CN subsystem and another network: it may transcode
between the codecs of the two sides and generate (and may detect) tones under MGCF control. -/
@[req "REQ-23228-5.4.1-001" "REQ-23228-5.4.1-002" "REQ-23228-5.4.1-003"]
structure MgwCapability where
  codecs : List String
  generatesTones : Bool := true
  detectsTones : Bool := false
  deriving DecidableEq, Repr

/-- Whether transcoding is needed between the two sides' codecs. -/
def needsTranscoding (ue far : List String) : Bool := !ue.any far.contains

theorem no_transcoding_with_common_codec (ue far : List String) (c : String) (h : c ∈ ue)
    (h' : c ∈ far) : needsTranscoding ue far = false := by
  simp only [needsTranscoding, Bool.not_eq_false']
  exact List.any_eq_true.2 ⟨c, h, List.contains_iff_mem.2 h'⟩

/-- The S-CSCF may forward to a SIP server of an ISP domain, by operator policy. -/
@[req "REQ-23228-5.4.2-001"]
def mayForwardExternal (operatorAllows : Bool) : Bool := operatorAllows

/-- An external SIP client that lacks IMS extensions (Preconditions, Update, 100rel) is handled by
falling back to SIP procedures it supports, when the operator does not restrict such sessions. -/
@[req "REQ-23228-5.4.2-002" "REQ-23228-5.4.2-003"]
def fallback (externalExtensions : List String) (restricted : Bool) : Option (List String) :=
  let imsExtensions := ["precondition", "update", "100rel"]
  if externalExtensions.length < imsExtensions.length && restricted then none
  else some (imsExtensions.filter externalExtensions.contains)

theorem restriction_rejects (e : List String) (h : e.length < 3) : fallback e true = none := by
  simp [fallback, h]

theorem fallback_uses_common (e l : List String) (h : fallback e false = some l) (x : String)
    (hx : x ∈ l) : x ∈ e := by
  simp only [fallback, Bool.and_false, Bool.false_eq_true, ite_false, Option.some.injEq] at h
  subst h
  exact List.contains_iff_mem.1 (List.mem_filter.1 hx).2

/-- Users on the other IP version or in a separate addressing range are reached through
interworking at the border (e.g. NA(P)T). -/
@[req "REQ-23228-5.4.2-004"]
def needsBorderInterworking (localVersion remoteVersion : Nat) (separateRange : Bool) : Bool :=
  localVersion != remoteVersion || separateRange

/-- The S-CSCF, maybe with an AS, decides to send a session to the PSTN; the BGCF picks the
interworking network by local policy and, if it is its own, the MGCF, else forwards to the BGCF
there. -/
@[req "REQ-23228-5.4.3-001" "REQ-23228-5.4.3-002" "REQ-23228-5.4.3-003"]
def breakoutStep (b : Bgcf) (localPolicy : Option String) (selector : Nat) : Breakout :=
  b.route localPolicy selector

theorem remote_network_forwards (b : Bgcf) (n : String) (s : Nat) :
    breakoutStep b (some n) s = .otherNetwork n := rfl

/-! ## 5.4.4: multimedia session control -/

/-- A session negotiates which media must be reserved before the destination is alerted, and the
signalling keeps the destination from ringing until those resources are reserved, both in the
IP-CAN and in the backbone. The UE may still let the user accept or reject components first. -/
structure MediaLine where
  name : String
  requiredBeforeAlert : Bool := false
  reservedAccess : Bool := false
  reservedBackbone : Bool := false
  accepted : Bool := true
  deriving DecidableEq, Repr

@[req "REQ-23228-5.4.4-001" "REQ-23228-5.4.4-002" "REQ-23228-5.4.4-003"
  "REQ-23228-5.4.4-004"]
def mayRing (media : List MediaLine) : Bool :=
  media.all fun m => !m.accepted || !m.requiredBeforeAlert ||
    (m.reservedAccess && m.reservedBackbone)

theorem no_ring_without_reservation (media : List MediaLine) (m : MediaLine) (hm : m ∈ media)
    (ha : m.accepted = true) (hr : m.requiredBeforeAlert = true)
    (hb : m.reservedBackbone = false) : mayRing media = false := by
  simp only [mayRing, List.all_eq_false]
  exact ⟨m, hm, by simp [ha, hr, hb]⟩

/-- Charging: the originating party (or, with reverse charging, the terminating party) pays for the
IP-CAN service on both sides, and the CDRs of the IP-CAN are correlated with the session. -/
inductive Payer where
  | originating | terminating
  deriving DecidableEq, Repr

@[req "REQ-23228-5.4.4-005" "REQ-23228-5.4.4-006"]
def ipCanPayer (reverseCharging : Bool) : Payer :=
  if reverseCharging then .terminating else .originating

structure IpCanCdr where
  session : Nat
  bytes : Nat
  deriving DecidableEq, Repr

def correlate (cdrs : List IpCanCdr) (session : Nat) : Nat :=
  ((cdrs.filter (·.session == session)).map (·.bytes)).sum

/-- A packet flow of a session, as seen by strict control. -/
structure Flow where
  source : String
  destination : String
  qci : Nat
  deriving DecidableEq, Repr

/-- The CSCF may be the final decision point of strict control on flows (addresses and QoS)
enforced by the IP-CAN gateway, according to operator choice. -/
@[req "REQ-23228-5.4.4-007" "REQ-23228-5.4.4-008"]
def permitFlow (strict : Bool) (authorized : List Flow) (f : Flow) : Bool :=
  !strict || authorized.contains f

theorem strict_blocks_unauthorized (a : List Flow) (f : Flow) (h : f ∉ a) :
    permitFlow true a f = false := by
  simp [permitFlow, h]

/-- The session control decides when user plane traffic may start and stop. -/
@[req "REQ-23228-5.4.4-009"]
inductive Gate where
  | closed | open_
  deriving DecidableEq, Repr

def gateFor (sessionAllows : Bool) : Gate := if sessionAllows then .open_ else .closed

/-- Bearer events reported by the IP-CAN to the session control. -/
@[req "REQ-23228-5.4.4-010"]
inductive BearerNotification where
  | modified | suspended | released
  deriving DecidableEq, Repr

/-- Bearer level, session control level and service level stay separate: each has its own state
and only the listed events cross. -/
@[req "REQ-23228-5.4.4-011"]
structure Layers where
  bearer : List Flow := []
  session : List Nat := []
  service : List String := []
  deriving Repr

def Layers.notifyBearer (l : Layers) (_e : BearerNotification) : Layers := { l with bearer := [] }

theorem bearer_events_keep_other_levels (l : Layers) (e : BearerNotification) :
    (l.notifyBearer e).session = l.session ∧ (l.notifyBearer e).service = l.service :=
  ⟨rfl, rfl⟩

/-! ## 5.4.5: session path information -/

/-- The P-CSCF checks the header values a UE builds from the path information: it may reject a
wrong request, or overwrite the headers with the stored ones when policy enforces the route. -/
inductive HeaderDecision where
  | pass (route : List String)
  | rewrite (route : List String)
  | reject
  deriving DecidableEq, Repr

@[req "REQ-23228-5.4.5.1-001" "REQ-23228-5.4.5.1-002" "REQ-23228-5.4.5.1-003"]
def checkRoute (enforce : Bool) (stored fromUe : List String) : HeaderDecision :=
  if fromUe == stored then .pass fromUe
  else if enforce then .rewrite stored else .reject

theorem correct_route_passes (e : Bool) (s : List String) : checkRoute e s s = .pass s := by
  simp [checkRoute]

theorem wrong_route_overwritten (s u : List String) (h : u ≠ s) :
    checkRoute true s u = .rewrite s := by
  simp [checkRoute, h]

/-- The S-CSCF may leave the path of subsequent requests (no record-route) when Application
Servers under operator control guarantee home control. -/
@[req "REQ-23228-5.4.5.3-001" "REQ-23228-5.4.5.3-002"]
def recordRoute (asGuaranteesHome operatorChoosesOut : Bool) : Bool :=
  !(asGuaranteesHome && operatorChoosesOut)

theorem stays_without_guarantee (b : Bool) : recordRoute false b = true := rfl

/-! ## 5.4.6: bearer establishment -/

/-- Terminal capabilities shape the SDP and change when devices (a camera) are attached. -/
@[req "REQ-23228-5.4.6.1-001" "REQ-23228-5.4.6.1-002"]
structure Terminal where
  media : List String
  codecs : List String
  deriving DecidableEq, Repr

def Terminal.attach (t : Terminal) (media codec : String) : Terminal :=
  { media := t.media ++ [media], codecs := t.codecs ++ [codec] }

theorem attached_offered (t : Terminal) (m c : String) : m ∈ (t.attach m c).media :=
  List.mem_append_right _ List.mem_cons_self

/-- The preferences of the destination depend on the originator and the situation, on cost (time of
day or week) and on available resources, which may refuse bandwidth hungry streams. -/
structure Preference where
  caller : Option String
  situation : String
  maxCost : Nat
  deriving DecidableEq, Repr

@[req "REQ-23228-5.4.6.0-001" "REQ-23228-5.4.6.1-003" "REQ-23228-5.4.6.1-004"
  "REQ-23228-5.4.6.1-005"]
def acceptsMedia (p : Preference) (caller : String) (cost bandwidth available : Nat) : Bool :=
  (p.caller.all (· == caller)) && decide (cost ≤ p.maxCost) && decide (bandwidth ≤ available)

theorem over_budget_rejected (p : Preference) (c : String) (cost b a : Nat)
    (h : p.maxCost < cost) : acceptsMedia p c cost b a = false := by
  simp [acceptsMedia, Nat.not_le.2 h]

/-- A user may state preferences after alerting too, which modifies the initial reservation. -/
@[req "REQ-23228-5.4.6.1-006"]
def changeAfterAlert (reserved wanted : Nat) : Nat × Bool :=
  (wanted, wanted != reserved)

/-- End-to-end QoS may be guaranteed or best effort; the network may not be able to guarantee it
(e.g. over the public Internet), and a session may proceed without the guarantee when both
ends agree. -/
@[req "REQ-23228-5.4.6.1-007" "REQ-23228-5.4.6.1-008" "REQ-23228-5.4.6.1-009"
  "REQ-23228-5.4.6.1-010"]
def mayProceed (guaranteeRequired guaranteeAvailable originatorAgrees terminatorAgrees : Bool) :
    Bool :=
  !guaranteeRequired || guaranteeAvailable || (originatorAgrees && terminatorAgrees)

theorem agreement_allows_best_effort : mayProceed true false true true = true := rfl

/-! ### 5.4.6.2 and 5.4.6.3 -/

/-- The parameters a user fixes before a session: some pre-configured, some per session; the user
may not want every capability, and QoS may be assured, optional or not wanted per stream. -/
inductive StreamQos where
  | assured | optional | bestEffort
  deriving DecidableEq, Repr

@[req "REQ-23228-5.4.6.2-001" "REQ-23228-5.4.6.2-002" "REQ-23228-5.4.6.2-003"
  "REQ-23228-5.4.6.2-004"]
structure UserPreferences where
  preconfigured : List (String × StreamQos) := []
  perSession : List (String × StreamQos) := []
  unwanted : List String := []
  deriving Repr

/-- The QoS wish for a stream: the session setting wins over the pre-configured one. -/
@[req "REQ-23228-5.4.6.2-005"]
def UserPreferences.qosFor (p : UserPreferences) (stream : String) : Option StreamQos :=
  if p.unwanted.contains stream then none
  else (p.perSession.lookup stream).or (p.preconfigured.lookup stream)

/-- On several provisional responses of a forked session the UE may process a pre-configured
number; the resources it requests are the least upper bound over the responses, never more than
offered in the original INVITE. -/
@[req "REQ-23228-5.4.6.3-002" "REQ-23228-5.4.6.3-003" "REQ-23228-5.4.6.3-004"]
def ueRequest (maxResponses offered : Nat) (responses : List Nat) : Nat :=
  min offered ((responses.take maxResponses).foldl Nat.max 0)

theorem never_more_than_offered (m o : Nat) (r : List Nat) : ueRequest m o r ≤ o :=
  Nat.min_le_left _ _

theorem le_foldl_max (l : List Nat) : ∀ (a x : Nat), x ∈ l → x ≤ l.foldl Nat.max a := by
  induction l with
  | nil => intro _ _ h; exact absurd h List.not_mem_nil
  | cons b l ih =>
    intro a x h
    have mono : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl Nat.max a := by
      intro l
      induction l with
      | nil => intro a; exact Nat.le_refl _
      | cons c l ih => intro a; exact Nat.le_trans (Nat.le_max_left a c) (ih _)
    rcases List.mem_cons.1 h with rfl | h'
    · exact Nat.le_trans (Nat.le_max_right a _) (mono l _)
    · exact ih _ _ h'

/-- Within what was offered, the request covers each processed response. -/
theorem covers_each_response (m o x : Nat) (r : List Nat) (hx : x ∈ r.take m) (ho : x ≤ o) :
    x ≤ ueRequest m o r :=
  Nat.le_min.2 ⟨ho, le_foldl_max _ _ _ hx⟩

/-- The optional steps of the establishment flow (pre-alerting, external reservation, user
interaction, modification) depend on the terminal. -/
structure FlowOptions where
  userInteraction : Bool := false
  preAlertIndication : Bool := false
  externalReservation : Bool := false
  bearerModification : Bool := false
  deriving DecidableEq, Repr

/-- The steps after the initial offer, in order; the user at B may interact, after which the
bearers of either UE and the external network are modified when what was reserved differs. -/
@[req "REQ-23228-5.4.6.3-001" "REQ-23228-5.4.6.3-005" "REQ-23228-5.4.6.3-006"
  "REQ-23228-5.4.6.3-007"]
def establishmentSteps (o : FlowOptions) (reserved wanted : Nat) : List String :=
  ["offer"] ++ (if o.preAlertIndication then ["preAlert"] else []) ++ ["reserve"] ++
    (if o.externalReservation then ["reserveExternal"] else []) ++
    (if o.userInteraction then ["interact"] else []) ++
    (if o.userInteraction && reserved != wanted then ["modifyBearers"] else [])

@[req "REQ-23228-5.4.6.3-008" "REQ-23228-5.4.6.3-009" "REQ-23228-5.4.6.3-010"
  "REQ-23228-5.4.6.3-011"]
theorem modification_after_interaction (r w : Nat) (h : r ≠ w) :
    "modifyBearers" ∈ establishmentSteps { userInteraction := true } r w := by
  simp [establishmentSteps, h]

theorem unchanged_wishes_no_modification (r : Nat) :
    "modifyBearers" ∉ establishmentSteps { userInteraction := true } r r := by
  simp [establishmentSteps]

/-- The pre-alerting or alerting indication lets the originating UE tell the caller about progress
before media arrives, for example by synthesising ringing. -/
@[req "REQ-23228-5.4.6.4-001"]
def localProgress (indication mediaArriving : Bool) : String :=
  if mediaArriving then "play media" else if indication then "local ringing" else "silence"

theorem ringing_before_media : localProgress true false = "local ringing" := rfl

end FiveGLean.TS23228
