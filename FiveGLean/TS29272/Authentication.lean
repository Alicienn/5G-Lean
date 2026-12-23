/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29272.SubscriberData

/-!
# TS 29.272 clause 5.2.3: Authentication Information Retrieval

The request of the MME or SGSN, the processing of the HSS and the use of the vectors in the node
(lower item numbers and earlier requests first).
-/

namespace FiveGLean.TS29272

open FiveGLean.Spec

/-! ## The request -/

/-- One Requested-EUTRAN- or Requested-UTRAN-GERAN-Authentication-Info AVP. -/
structure AuthRequest where
  numberOfVectors : Nat
  immediateResponse : Bool := false
  resync : Option (List UInt8) := none
  deriving DecidableEq, Repr

/-- An Authentication Information Request. -/
structure Air where
  imsi : String
  originRealm : String
  visitedPlmn : String
  eutran : Option AuthRequest := none
  utranGeran : Option AuthRequest := none
  flags : Nat := 0
  deriving DecidableEq, Repr

/-- The procedure gets vectors from the HSS for the MME and SGSN, for E-UTRAN or UTRAN/GERAN,
with the visited PLMN. -/
@[req "REQ-29272-5.2.3.1.1-001" "REQ-29272-5.2.3.1.1-002" "REQ-29272-5.2.3.1.1-003"
  "REQ-29272-5.2.3.1.1-004"]
def airRequester : NodeKind → Bool := fun _ => true

/-- The request fields: E-UTRAN information, UTRAN/GERAN information, visited PLMN. -/
@[req "REQ-29272-5.2.3.1.1-005" "REQ-29272-5.2.3.1.1-006" "REQ-29272-7.3.11-001"
  "REQ-29272-7.3.12-001"]
def Air.wantsBoth (a : Air) : Bool := a.eutran.isSome && a.utranGeran.isSome

/-- Number-Of-Requested-Vectors is what the node is prepared to receive. -/
@[req "REQ-29272-7.3.14-001"]
def preparedToReceive (a : AuthRequest) : Nat := a.numberOfVectors

/-- No Authentication Information Retrieval for an emergency UE in limited service without a
usable IMSI (not available, or marked unauthenticated). -/
@[req "REQ-29272-5.2.3.1.2-001" "REQ-29272-5.2.3.1.2-002"]
def mayRetrieve (supportsEmergencyLimited imsiAvailable imsiUnauthenticated : Bool) : Bool :=
  !(supportsEmergencyLimited && (!imsiAvailable || imsiUnauthenticated))

/-- The request a node may build: a standalone MME asks E-UTRAN information only, a standalone
SGSN UTRAN/GERAN only, a combined node may ask both; Immediate-Response-Preferred is not in both
AVPs and the Re-Synchronization-Info not in both. -/
@[req "REQ-29272-5.2.3.1.2-006" "REQ-29272-5.2.3.1.2-008" "REQ-29272-5.2.3.1.2-010"]
def Air.allowedFor (node : NodeKind) (a : Air) : Bool :=
  match node with
  | .mme => a.eutran.isSome && a.utranGeran.isNone
  | .sgsn => a.utranGeran.isSome && a.eutran.isNone
  | .combined => true

/-- Immediate-Response-Preferred and Re-Synchronization-Info each appear in at most one of the
two AVPs. -/
@[req "REQ-29272-5.2.3.1.2-005" "REQ-29272-5.2.3.1.2-013"]
def Air.exclusive (a : Air) : Bool :=
  !(a.eutran.any (·.resync.isSome) && a.utranGeran.any (·.resync.isSome)) &&
  !(a.eutran.any (·.immediateResponse) && a.utranGeran.any (·.immediateResponse))

/-- After a synchronization failure in E-UTRAN the MME puts the Re-Synchronization Information
(RAND and AUTS) in the E-UTRAN AVP, the SGSN in the UTRAN/GERAN one. -/
@[req "REQ-29272-5.2.3.1.2-003" "REQ-29272-5.2.3.1.2-004"]
def Air.withResync (eutranFailure : Bool) (info : List UInt8) (a : Air) : Air :=
  if eutranFailure then { a with eutran := a.eutran.map fun r => { r with resync := some info } }
  else { a with utranGeran := a.utranGeran.map fun r => { r with resync := some info } }

theorem withResync_exclusive (b : Bool) (i : List UInt8) (a : Air)
    (h : a.eutran.all (·.resync.isNone)) (h' : a.utranGeran.all (·.resync.isNone)) :
    (Air.withResync b i a).exclusive || (a.eutran.any (·.immediateResponse) &&
      a.utranGeran.any (·.immediateResponse)) := by
  cases he : a.eutran <;> cases hu : a.utranGeran <;> cases b <;>
    simp_all [Air.withResync, Air.exclusive, Option.all, Option.any] <;>
    (rename_i x y; cases x.immediateResponse <;> cases y.immediateResponse <;> simp)

/-- Immediate-Response-Preferred: present when a vector is needed for immediate use, in the AVP
of the access the UE is being authenticated on; it means just that. -/
@[req "REQ-29272-5.2.3.1.2-007" "REQ-29272-5.2.3.1.2-009" "REQ-29272-5.2.3.1.2-012"
  "REQ-29272-5.2.3.1.2-014"]
def immediateResponse (neededNow onEutran : Bool) : Bool × Bool :=
  (neededNow && onEutran, neededNow && !onEutran)

theorem immediateResponse_one_access (n o : Bool) :
    ((immediateResponse n o).1 && (immediateResponse n o).2) = false := by
  cases n <;> cases o <;> rfl

/-- With both AVPs, the presence of the Immediate-Response-Preferred AVP says which vectors are
for immediate use. -/
@[req "REQ-29272-5.2.3.1.2-011" "REQ-29272-5.2.3.1.2-015" "REQ-29272-7.3.16-001"
  "REQ-29272-7.3.16-002"]
def immediateFor (a : Air) : List String :=
  (if a.eutran.any (·.immediateResponse) then ["EUTRAN"] else []) ++
  (if a.utranGeran.any (·.immediateResponse) then ["UTRAN/GERAN"] else [])

/-- The HSS may use it to choose how many vectors to fetch from the AuC. -/
@[req "REQ-29272-5.2.3.1.2-016"]
def vectorsToFetch (requested stored : Nat) (immediate : Bool) : Nat :=
  if immediate then requested - stored else requested

/-- The "Send UE Usage Type" flag when the node uses dedicated core networks and needs the
value, and the disaster roaming flag for a disaster roaming attach. -/
@[req "REQ-29272-5.2.3.1.2-017" "REQ-29272-5.2.3.1.2-024"]
def airFlags (needsUsageType disasterRoaming : Bool) : Nat :=
  maskOf ((if needsUsageType then [AirFlag.sendUeUsageType.bit] else []) ++
    (if disasterRoaming then [AirFlag.disasterRoaming.bit] else []))

theorem airFlags_usage (u d : Bool) :
    (airFlags u d).testBit AirFlag.sendUeUsageType.bit = u := by
  cases u <;> cases d <;> decide

/-! ## Vectors in the node -/

/-- A vector with its Item-Number, as received in one answer. -/
structure Vector where
  item : Nat
  request : Nat
  deriving DecidableEq, Repr

/-- The order of use: earlier requests first, then lower item numbers. -/
def Vector.before (a b : Vector) : Bool :=
  a.request < b.request || (a.request == b.request && a.item ≤ b.item)

/-- The node uses the received vectors in that order. -/
@[req "REQ-29272-5.2.3.1.2-022" "REQ-29272-5.2.3.1.2-023"]
def usageOrder (vs : List Vector) : List Vector := vs.mergeSort Vector.before

theorem Vector.before_total (a b : Vector) : (a.before b || b.before a) = true := by
  simp only [Vector.before, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  omega

theorem Vector.before_trans (a b c : Vector) (h1 : a.before b = true) (h2 : b.before c = true) :
    a.before c = true := by
  simp only [Vector.before, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    at h1 h2 ⊢
  omega

/-- The order of use really is sorted: no vector is used before one of an earlier request or of
a lower item number of the same request. -/
theorem usageOrder_sorted (vs : List Vector) :
    (usageOrder vs).Pairwise (fun a b => a.before b = true) :=
  List.pairwise_mergeSort Vector.before_trans Vector.before_total vs

theorem usageOrder_perm (vs : List Vector) : (usageOrder vs).Perm vs :=
  List.mergeSort_perm vs _

/-- The node checks the Result Code and uses the vectors on success. -/
@[req "REQ-29272-5.2.3.1.2-018" "REQ-29272-5.2.3.1.2-019"]
def vectorsAccepted (result : ResultCode) (vectors : List Vector) : List Vector :=
  if result == .success then vectors else []

/-- With emergency service support a failed retrieval does not block, and the IMSI is marked
unauthenticated. -/
@[req "REQ-29272-5.2.3.1.2-020" "REQ-29272-5.2.3.1.2-021"]
def afterFailedRetrieval (supportsEmergencyLimited : Bool) : Bool × Bool :=
  (supportsEmergencyLimited, supportsEmergencyLimited)

/-! ## The HSS -/

/-- What the AuC can do for a request. -/
inductive AucResult where | ok (vectors : Nat) | attachNotAllowed | failure
  deriving DecidableEq, Repr

/-- The HSS answer. -/
structure Aia where
  result : ResultCode
  diagnostic : Option ErrorDiagnostic := none
  eutranVectors : Nat := 0
  utranVectors : Nat := 0
  usageType : Option Nat := none
  deriving DecidableEq, Repr

/-- The subscription checks of an AIR: unknown user; E-UTRAN only without APN configuration;
UTRAN/GERAN only without APN configuration nor GPRS data; both, E-UTRAN immediate, without APN
configuration. -/
@[req "REQ-29272-5.2.3.1.3-001" "REQ-29272-5.2.3.1.3-002" "REQ-29272-5.2.3.1.3-003"
  "REQ-29272-5.2.3.1.3-004"]
def airCheck (r : HssRecord) (a : Air) : Option ResultCode :=
  if !r.anySubscription then some .userUnknown
  else match a.eutran, a.utranGeran with
    | some _, none => if r.apnProfile.isNone then some .unknownEpsSubscription else none
    | none, some _ =>
      if r.apnProfile.isNone && r.gprsData.isNone then some .unknownEpsSubscription else none
    | some e, some _ =>
      if e.immediateResponse && r.apnProfile.isNone then some .unknownEpsSubscription else none
    | none, none => none

/-- With both AVPs, E-UTRAN information without immediate response and no APN configuration:
no E-UTRAN vectors, but no error. -/
@[req "REQ-29272-5.2.3.1.3-005" "REQ-29272-5.2.3.1.3-006"]
def eutranWithheld (r : HssRecord) (a : Air) : Bool :=
  r.apnProfile.isNone && a.eutran.isSome && a.utranGeran.isSome &&
    !(a.eutran.any (·.immediateResponse))

/-- The HSS may return fewer vectors than requested, never more. -/
@[req "REQ-29272-5.2.3.1.3-009" "REQ-29272-5.2.3.1.3-010" "REQ-29272-5.2.3.1.3-018"]
def generate (requested available : Nat) : Nat := min requested available

theorem generate_le (r a : Nat) : generate r a ≤ r := Nat.min_le_left _ _

/-- When both AVPs are present and only one asks for immediate response, the other one may be
omitted. -/
@[req "REQ-29272-5.2.3.1.3-019" "REQ-29272-5.2.3.1.3-020"]
def omittedForNow (a : Air) : Bool × Bool :=
  let e := a.eutran.any (·.immediateResponse)
  let u := a.utranGeran.any (·.immediateResponse)
  (a.wantsBoth && !e && u, a.wantsBoth && !u && e)

/-- Re-Synchronization-Info in both AVPs is refused without checking AUTS or sending vectors. -/
@[req "REQ-29272-5.2.3.1.3-022" "REQ-29272-5.2.3.1.3-023"]
def doubleResync (a : Air) : Bool :=
  a.eutran.any (·.resync.isSome) && a.utranGeran.any (·.resync.isSome)

/-- The processing of an AIR. `realmAllowed` is the check that the Origin-Realm may ask vectors
for the Visited-PLMN-Id, `auc` the outcome of the generation (vectors it can produce). -/
@[req "REQ-29272-5.2.3.1.3-007" "REQ-29272-5.2.3.1.3-008"]
def authenticate (r : HssRecord) (a : Air) (realmAllowed : Bool) (auc : AucResult)
    (usageType : Option Nat) : Aia :=
  match airCheck r a with
  | some c => { result := c, diagnostic :=
      if c == .unknownEpsSubscription then some (epsDiagnostic r.gprsData.isSome) else none }
  | none =>
    if a.eutran.isSome && !realmAllowed then { result := .authorizationRejected }
    else if doubleResync a then { result := .unableToComply }
    else
      let usage := if a.flags.testBit AirFlag.sendUeUsageType.bit then usageType else none
      match auc with
      | .attachNotAllowed => { result := .authorizationRejected }
      | .failure => { result := .authenticationDataUnavailable, usageType := usage }
      | .ok n =>
        { result := .success
          eutranVectors := if eutranWithheld r a then 0
            else (a.eutran.map (generate ·.numberOfVectors n)).getD 0
          utranVectors := (a.utranGeran.map (generate ·.numberOfVectors n)).getD 0
          usageType := usage }

/-- No vector is returned with an error. -/
theorem no_vectors_on_error (r : HssRecord) (a : Air) (b : Bool) (auc : AucResult) (u : Option Nat)
    (h : (authenticate r a b auc u).result ≠ .success) :
    (authenticate r a b auc u).eutranVectors = 0 ∧ (authenticate r a b auc u).utranVectors = 0 := by
  unfold authenticate at *
  split <;> rename_i hc <;> simp only [hc] at h
  · exact ⟨rfl, rfl⟩
  · split at h <;> rename_i h1
    · simp [h1]
    · split at h <;> rename_i h2
      · simp [h1, h2]
      · cases auc <;> simp [h1, h2] at h ⊢

/-- Never more vectors than asked. -/
theorem vectors_le_requested (r : HssRecord) (a : Air) (b : Bool) (auc : AucResult) (u : Option Nat)
    (e : AuthRequest) (h : a.eutran = some e) :
    (authenticate r a b auc u).eutranVectors ≤ e.numberOfVectors := by
  unfold authenticate
  repeat' split
  all_goals first | exact Nat.zero_le _ | (simp [h]; exact generate_le _ _)

/-- A UTRAN-only request from a subscriber without APN configuration nor GPRS data is refused
as "unknown EPS subscription", with the diagnostic. -/
@[req "REQ-29272-5.2.3.1.1-007" "REQ-29272-5.2.3.1.1-008" "REQ-29272-5.2.3.1.1-009"
  "REQ-29272-5.2.3.1.1-010"]
def aiaResultAvps (c : ResultCode) : ResultAvps := c.avps

/-- The answer carries the diagnostic of "unknown EPS subscription" and the vectors. -/
@[req "REQ-29272-5.2.3.1.1-011" "REQ-29272-5.2.3.1.1-012" "REQ-29272-5.2.3.1.1-013"]
def aiaContents (a : Aia) : Option ErrorDiagnostic × Nat := (a.diagnostic,
  a.eutranVectors + a.utranVectors)

/-- UE-Usage-Type: present with the feature when asked and known, on success or when
authentication data are unavailable; if unknown, as if not asked. -/
@[req "REQ-29272-5.2.3.1.1-014" "REQ-29272-5.2.3.1.1-015" "REQ-29272-5.2.3.1.3-026"
  "REQ-29272-5.2.3.1.3-027"]
def usageTypeIncluded (supports asked : Bool) (result : ResultCode) (value : Option Nat) :
    Option Nat :=
  if supports && asked &&
      (result == .success || result == .authenticationDataUnavailable) then value else none

theorem usage_unknown (s a : Bool) (c : ResultCode) : usageTypeIncluded s a c none = none := by
  simp [usageTypeIncluded]

/-- The HSS asks the AuC for vectors, and computes K_ASME for E-UTRAN ones before answering. -/
@[req "REQ-29272-5.2.3.1.3-011"]
def kasmeBeforeAnswer (eutran : Bool) : Bool := eutran

/-- An AuC refusing the attachment (for instance a SIM instead of a USIM on E-UTRAN) gives
DIAMETER_AUTHORIZATION_REJECTED and no vector; other failures DATA_UNAVAILABLE; the node may
ask again. -/
@[req "REQ-29272-5.2.3.1.3-012" "REQ-29272-5.2.3.1.3-013" "REQ-29272-5.2.3.1.3-014"]
def aucError : AucResult → Option ResultCode
  | .attachNotAllowed => some .authorizationRejected
  | .failure => some .authenticationDataUnavailable
  | .ok _ => none

/-- E-UTRAN vectors go to the MME, UTRAN or GERAN ones to the SGSN; the number of stored
vectors and requested ones decides how many the AuC produces. -/
@[req "REQ-29272-5.2.3.1.3-015" "REQ-29272-5.2.3.1.3-016" "REQ-29272-5.2.3.1.3-017"]
def vectorDestination (eutran : Bool) : NodeKind := if eutran then .mme else .sgsn

/-- With Re-Synchronization-Info the HSS checks AUTS before sending new vectors. -/
@[req "REQ-29272-5.2.3.1.3-021"]
def checksAutsFirst (a : Air) : Bool :=
  a.eutran.any (·.resync.isSome) != a.utranGeran.any (·.resync.isSome)

/-- More than one vector in an Authentication-Info AVP: each has an Item-Number. -/
@[req "REQ-29272-5.2.3.1.3-024"]
def itemNumbers (vectors : Nat) : List (Option Nat) :=
  if vectors ≤ 1 then List.replicate vectors none
  else (List.range vectors).map some

theorem itemNumbers_all (n : Nat) (h : 1 < n) : ∀ i ∈ itemNumbers n, i.isSome := by
  intro i hi
  have : ¬ n ≤ 1 := by omega
  simp only [itemNumbers, ite_eq_right this, List.mem_map] at hi
  obtain ⟨k, _, rfl⟩ := hi; rfl

/-- Without any Immediate-Response-Preferred the HSS may answer success without vectors, and may
still send some. -/
@[req "REQ-29272-5.2.3.1.3-025"]
def mayReturnNone (a : Air) : Bool :=
  !(a.eutran.any (·.immediateResponse)) && !(a.utranGeran.any (·.immediateResponse))

/-- Disaster roaming: the HSS asks the AuC for vectors or returns none to reject, by local
policy. -/
@[req "REQ-29272-5.2.3.1.3-028"]
def disasterVectors (flags : Nat) (policyAllows : Bool) : Bool :=
  !flags.testBit AirFlag.disasterRoaming.bit || policyAllows

end FiveGLean.TS29272
