/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: external parameter provisioning (clauses 4.15.6.2 and 4.15.6.3)
-/

namespace FiveGLean.TS23502.Provisioning

open FiveGLean.Spec

/-- How a confidence or accuracy level compares with a threshold. -/
inductive Comparison where
  | equal
  | less
  | greater
  | atMost
  | atLeast
  | range (loInclusive hiInclusive : Bool) (hi : Nat)
  deriving DecidableEq, Repr

/-- Threshold condition on a level: a specific value with a comparison, or a range
with inclusive or exclusive ends. -/
@[req "REQ-23502-4.15.6.2-002" "REQ-23502-4.15.6.2-003" "REQ-23502-4.15.6.2-004"]
def meets (c : Comparison) (bound level : Nat) : Bool :=
  match c with
  | .equal => level == bound
  | .less => level < bound
  | .greater => bound < level
  | .atMost => level ≤ bound
  | .atLeast => bound ≤ level
  | .range li hi top =>
    (if li then bound ≤ level else bound < level) && (if hi then level ≤ top else level < top)

/-- Levels below an exclusive lower bound never match. -/
theorem meets_range_excl (b t l : Nat) (h : l ≤ b) (i : Bool) :
    meets (.range false i t) b l = false := by
  have : ¬ b < l := by omega
  simp [meets, this]

/-- A provisioned parameter with its level and validity. -/
structure Parameter where
  id : Nat
  value : Nat
  confidence : Option Nat
  validUntil : Option Nat
  deriving DecidableEq, Repr

/-- A consumer subscribes to externally provisioned expected behaviour, and is
told the parameters meeting its threshold. -/
@[req "REQ-23502-4.15.6.2-001" "REQ-23502-4.15.6.2-006"]
def notify (threshold : Option (Comparison × Nat)) (ps : List Parameter) : List Parameter :=
  match threshold with
  | none => ps
  | some (c, b) => ps.filter fun p => p.confidence.any (meets c b)

/-- The AF may learn mobility and communication analytics through the NEF to
derive values. -/
@[req "REQ-23502-4.15.6.2-005"]
def analyticsSubscription (useAnalytics : Bool) (ue : Nat) : Option Nat :=
  if useAnalytics then some ue else none

/-- State of the 5G VN group provisioning. -/
structure VnGroup where
  external : Nat
  internal : Nat
  dnn : Nat
  snssai : Nat
  deriving DecidableEq, Repr

/-- The AF may delete a 5G VN configuration, and group parameters for a DNN and
S-NSSAI name the External Group ID, DNN and S-NSSAI. -/
@[req "REQ-23502-4.15.6.2-007" "REQ-23502-4.15.6.2-008"]
def deleteGroup (groups : List VnGroup) (external dnn snssai : Nat) : List VnGroup :=
  groups.filter fun g => !(g.external == external && g.dnn == dnn && g.snssai == snssai)

/-- The UDM authorises the change from subscription data, checks threshold
requirements when configured, and stores when they hold. -/
@[req "REQ-23502-4.15.6.2-009" "REQ-23502-4.15.6.2-010" "REQ-23502-4.15.6.2-011"]
def store (authorised : Bool) (requirement : Option (Comparison × Nat)) (p : Parameter)
    (stored : List Parameter) : List Parameter :=
  let ok := match requirement with
    | none => true
    | some (c, b) => p.confidence.any (meets c b)
  if authorised && ok then p :: stored.filter (·.id != p.id) else stored

/-- Nothing is stored without authorisation. -/
theorem store_unauthorised (r : Option (Comparison × Nat)) (p : Parameter)
    (s : List Parameter) : store false r p s = s := by simp [store]

/-- A new group gets a fresh Internal Group ID sent in the create request. -/
@[req "REQ-23502-4.15.6.2-012"]
def createGroup (groups : List VnGroup) (external dnn snssai : Nat) : VnGroup × List VnGroup :=
  let g : VnGroup := ⟨external, (groups.map (·.internal)).foldl max 0 + 1, dnn, snssai⟩
  (g, g :: groups)

/-- The AF identifier relates a parameter to a subscribed DNN and S-NSSAI. -/
@[req "REQ-23502-4.15.6.2-013"]
def relate (table : List (Nat × Nat × Nat)) (af : Nat) : Option (Nat × Nat) :=
  (table.find? (·.1 == af)).map (·.2)

/-- A parameter with a validity time is deleted once expired. -/
@[req "REQ-23502-4.15.6.2-014" "REQ-23502-4.15.6.3-002" "REQ-23502-4.15.6.3-003"
  "REQ-23502-4.15.6.3-004"]
def purge (now : Nat) (ps : List Parameter) : List Parameter :=
  ps.filter fun p => match p.validUntil with | some t => now < t | none => true

/-- Parameters without expiry survive every purge. -/
theorem purge_forever (now : Nat) (ps : List Parameter) (p : Parameter)
    (h : p ∈ ps) (hn : p.validUntil = none) : p ∈ purge now ps := by
  simp [purge, List.mem_filter, h, hn]

/-- ECS configuration for any UE uses shared data notified to all subscribed
SMFs. -/
@[req "REQ-23502-4.15.6.2-015"]
def sharedDataTargets (anyUe : Bool) (subscribedSmfs : List Nat) : List Nat :=
  if anyUe then subscribedSmfs else []

/-- AMF and SMF may use the confidence and accuracy levels when handling the
expected behaviour. -/
@[req "REQ-23502-4.15.6.2-016" "REQ-23502-4.15.6.2-019"]
def weigh (useLevel : Bool) (p : Parameter) (minimum : Nat) : Bool :=
  !useLevel || p.confidence.all (minimum ≤ ·)

/-- The AMF may derive a Registration Area from the stationary indication or the
moving trajectory. -/
@[req "REQ-23502-4.15.6.2-017"]
def registrationArea (stationary : Bool) (current : Nat) (trajectory : List Nat) : List Nat :=
  if stationary then [current] else current :: trajectory

/-- A change of the static IP address may make the SMF release the session asking
for re-establishment. -/
@[req "REQ-23502-4.15.6.2-018"]
def releaseForStaticIp (old new : Option Nat) (release : Bool) : Option String :=
  if old != new && release then some "re-establishment requested" else none

/-- The SMF applies the parameters to the UPF: buffering count, inactivity timer,
and deactivation on inactivity reports. -/
@[req "REQ-23502-4.15.6.2-020" "REQ-23502-4.15.6.2-021" "REQ-23502-4.15.6.2-022"
  "REQ-23502-4.15.6.2-023"]
def smfConfigure (suggestedPackets duration inactivity : Option Nat) : Nat × Nat :=
  (suggestedPackets.getD 0, (inactivity.orElse fun _ => duration).getD 0)

/-- On an inactivity report the SMF may deactivate one UE's connection or those of
a set of UEs. -/
@[req "REQ-23502-4.15.6.2-024" "REQ-23502-4.15.6.2-025"]
def deactivate (reported : List Nat) (collective : List Nat) (useGroup : Bool) : List Nat :=
  if reported.isEmpty then [] else if useGroup then collective else reported

/-- The SMF may derive CN assisted RAN information and give it to the AMF. -/
@[req "REQ-23502-4.15.6.2-026" "REQ-23502-4.15.6.2-027"]
def ranInformation (derive : Bool) (info : Nat) : Option Nat := if derive then some info else none

/-- Expected UE behaviour may be stored as subscriber data, with a validity time
and a level per parameter. -/
@[req "REQ-23502-4.15.6.3-001" "REQ-23502-4.15.6.3-005"]
def storeSubscriber (ps : List Parameter) (p : Parameter) : List Parameter :=
  p :: ps.filter (·.id != p.id)

/-- Kinds of expected behaviour parameters. -/
inductive Kind where
  | movingTrajectory
  | timeAndDayTrajectory
  | scheduledCommunication
  | trafficProfile
  | maximumResponseTime
  | other
  deriving DecidableEq, Repr

/-- The AMF uses the trajectory parameters; the others may be used by AMF and
SMF. -/
@[req "REQ-23502-4.15.6.3-006" "REQ-23502-4.15.6.3-007" "REQ-23502-4.15.6.3-008"]
def usableBySmf : Kind → Bool
  | .movingTrajectory | .timeAndDayTrajectory => false
  | _ => true

/-- Scheduled communication type and traffic profile do not override NAS release
assistance for releasing the UE. -/
@[req "REQ-23502-4.15.6.3-009"]
def releaseSource (rai : Option Bool) (expected : Bool) : Bool := rai.getD expected

/-- NB-IoT parameters may be forwarded to the RAN. -/
@[req "REQ-23502-4.15.6.3-010"]
def toRan (nbIot forward : Bool) (p : Parameter) : Option Parameter :=
  if nbIot && forward then some p else none

/-- The Maximum Response Time guides the MICO extended connected time. -/
@[req "REQ-23502-4.15.6.3-011" "REQ-23502-4.15.6.3-012"]
def extendedConnected (maxResponse : Option Nat) (dflt : Nat) : Nat := maxResponse.getD dflt

/-- Several network configurations are accepted inside the operator range; the
periodic timer uses the minimum latency and the Active Time the maximum response
time. -/
@[req "REQ-23502-4.15.6.3-013" "REQ-23502-4.15.6.3-014"]
def combine (latencies responses : List Nat) (lo hi : Nat) : Option (Option Nat × Option Nat) :=
  if (latencies ++ responses).all (fun v => lo ≤ v && v ≤ hi) then
    some (latencies.min?, responses.max?)
  else none

/-- The SMF may buffer the suggested number of packets while the UE is
unreachable, in SMF, UPF or NEF. -/
@[req "REQ-23502-4.15.6.3-015"]
def buffered (suggested : Option Nat) (packets : List Nat) (extended : Bool) : List Nat :=
  if extended then packets.take (suggested.getD 0) else []

/-- Network configuration parameters may carry a validity time, and a deletion
changing a subscribed value is notified. -/
@[req "REQ-23502-4.15.6.3-016" "REQ-23502-4.15.6.3-017"]
def onDeletion (old new : Option Nat) : Option (Option Nat) := if old != new then some new else none

end FiveGLean.TS23502.Provisioning
