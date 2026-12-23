/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33401.Offload
import FiveGLean.TS36300.Signalling

/-!
# TS 36.300 clause 22.6: LTE-WLAN aggregation and interworking (LWA, RCLWI, LWIP)

The clause number is shown as "Void" by the converted text, but it holds the LWA, RCLWI and
LWIP sentences.
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec

/-! ## WLAN mobility sets -/

inductive WlanId where
  | bssid (v : Nat)
  | hessid (v : Nat)
  | ssid (v : Nat)
  deriving DecidableEq, Repr

/-- The set of access points inside which the UE moves on its own. It may be a subset of all the
identifiers associated with the WLAN termination. -/
@[req "REQ-36300-22.6-004" "REQ-36300-22.6-027" "REQ-36300-22.6-034" "REQ-36300-22.6-006"]
def mobilitySet (wtIds : List WlanId) (chosen : List WlanId) : List WlanId :=
  chosen.filter fun w => wtIds.contains w

theorem mobility_set_subset (wt c : List WlanId) : ∀ w ∈ mobilitySet wt c, w ∈ wt := by
  intro w hw
  simp [mobilitySet] at hw
  exact hw.2

/-- Messages the UE sends to the eNB about WLAN. -/
inductive WlanReport where
  | mobilityNotNeeded
  | temporarySuspension
  | connectionResumption
  deriving DecidableEq, Repr

/-- Moving between access points of the set is not reported to the eNB. -/
@[req "REQ-36300-22.6-004" "REQ-36300-22.6-027" "REQ-36300-22.6-034"]
def reportOfMove (set : List WlanId) (target : WlanId) : Option WlanReport :=
  if target ∈ set then none else some .mobilityNotNeeded

theorem move_inside_set_silent (s : List WlanId) (w : WlanId) (h : w ∈ s) :
    reportOfMove s w = none := by
  simp [reportOfMove, h]

/-! ## LWA operation -/

inductive LwaState where | active | suspended | released
  deriving DecidableEq, Repr

/-- A UE that cannot support LWA for a while reports a temporary suspension, and reports the
resumption once it can again. -/
@[req "REQ-36300-22.6-013" "REQ-36300-22.6-014" "REQ-36300-22.6-017"]
def lwaStep (configured reporting : Bool) (s : LwaState) (able : Bool) :
    LwaState × Option WlanReport :=
  match s, able with
  | .active, false => (.suspended, if configured && reporting then some .temporarySuspension
      else none)
  | .suspended, true => (.active, some .connectionResumption)
  | s, _ => (s, none)

theorem suspension_then_resumption (r : Bool) :
    (lwaStep true r (lwaStep true r .active false).1 true) =
      (.active, some .connectionResumption) := rfl

/-- Status reports about PDCP may be configured when the WLAN termination gives no feedback;
802.11 access categories may be configured per LWA bearer for the uplink; the WLAN
termination MAC address may come from the E-UTRAN or another WLAN procedure. -/
structure LwaBearer where
  drb : Nat
  erabId : Nat
  accessCategory : Option (Fin 4) := none
  wtMac : Option Nat := none
  statusReport : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-36300-22.6-001" "REQ-36300-22.6-002" "REQ-36300-22.6-003"]
def configureBearer (b : LwaBearer) (feedbackFromWt : Bool) (ac : Option (Fin 4))
    (mac : Option Nat) : LwaBearer :=
  { b with statusReport := !feedbackFromWt, accessCategory := ac, wtMac := mac }

/-- The access categories of uplink bearers are passed on by the eNB when the WLAN termination
gave them. -/
@[req "REQ-36300-22.6-016" "REQ-36300-22.6-019" "REQ-36300-22.6-020"]
def forwardedCategories (fromWt : Option (List (Nat × Fin 4))) : List (Nat × Fin 4) :=
  fromWt.getD []

/-! ## WLAN measurements (LWA, RCLWI and LWIP) -/

structure WlanMeasurement where
  id : WlanId
  rssi : Int
  carrier : Option Nat := none
  band : Option Nat := none
  channelUtilization : Option Nat := none
  stationCount : Option Nat := none
  admissionCapacity : Option Nat := none
  backhaulRate : Option Nat := none
  connected : Option Bool := none
  deriving DecidableEq, Repr

/-- A UE that supports LWA, RCLWI or LWIP may be configured with WLAN measurements; a report
lists each WLAN with its signal strength and identifier and optional extras. -/
@[req "REQ-36300-22.6-007" "REQ-36300-22.6-008" "REQ-36300-22.6-028" "REQ-36300-22.6-029"]
def wlanReport (configured : Bool) (seen : List WlanMeasurement) : List WlanMeasurement :=
  if configured then seen else []

@[req "REQ-36300-22.6-033"]
def lwipMeasurementConfig (supportsLwip configured : Bool) : Bool := supportsLwip && configured

inductive LwaDecision where | activate | changeSet | deactivate
  deriving DecidableEq, Repr

/-- The measurements may support activation, mobility between mobility sets and deactivation. -/
@[req "REQ-36300-22.6-009" "REQ-36300-22.6-010" "REQ-36300-22.6-011" "REQ-36300-22.6-012"]
def lwaDecision (active : Bool) (floor : Int) (best : Option WlanMeasurement)
    (set : List WlanId) : Option LwaDecision :=
  match best with
  | none => if active then some .deactivate else none
  | some m =>
    if m.rssi < floor then (if active then some .deactivate else none)
    else if !active then some .activate
    else if m.id ∈ set then none else some .changeSet

theorem weak_wlan_never_activates (f : Int) (m : WlanMeasurement) (s : List WlanId)
    (h : m.rssi < f) : lwaDecision false f (some m) s = none := by
  simp [lwaDecision, h]

/-! ## WLAN termination procedures over Xw -/

inductive WtRequester where | enb | wt
  deriving DecidableEq, Repr

/-- The WLAN termination may reject an addition; modification and release may be started by
either side and keep the UE context inside the same termination. -/
@[req "REQ-36300-22.6-015" "REQ-36300-22.6-018" "REQ-36300-22.6-021"]
def wtModify (_by : WtRequester) (context : List Nat) (add release : List Nat) : List Nat :=
  context.filter (fun e => !release.contains e) ++ add

@[req "REQ-36300-22.6-015"]
def wtAdmit (accept : Bool) (bearers : List Nat) : Option (List Nat) :=
  if accept then some bearers else none

/-- The control and user plane of Xw may terminate at different points. -/
@[req "REQ-36300-22.6-005"]
def xwEndpoints (control user : Nat) : Nat × Nat := (control, user)

/-- Uplink data from the WLAN termination uses either one GTP-U tunnel per bearer or a single
tunnel, and then the one of the lowest E-RAB ID. -/
@[req "REQ-36300-22.6-037" "REQ-36300-22.6-038"]
def uplinkTunnel (single : Bool) (erabs : List Nat) (erab : Nat) : Option Nat :=
  if single then erabs.min? else (if erab ∈ erabs then some erab else none)

theorem single_tunnel_is_lowest (es : List Nat) (e t : Nat)
    (h : uplinkTunnel true es e = some t) : t ∈ es ∧ ∀ x ∈ es, t ≤ x := by
  simp only [uplinkTunnel, ite_true] at h
  exact List.min?_eq_some_iff.mp h

/-! ## WLAN security key -/

/-- How a UE that is not yet authenticated with a WLAN of the set authenticates. -/
inductive WlanAuth where
  /-- The key derived from a WT counter and KeNB, used as PMK or PSK. -/
  | swk (key : FiveGLean.TS33401.Octets)
  /-- The authentication of TS 33.402. -/
  | eap33402
  deriving DecidableEq

/-- With a WT counter the UE uses the derived key; without a new counter it keeps the key from an
earlier one, and if none was ever configured it uses TS 33.402 authentication. -/
@[req "REQ-36300-22.6-022" "REQ-36300-22.6-023" "REQ-36300-22.6-024"]
def wlanAuth (keNB : FiveGLean.TS33401.Octets) (counter previous : Option Nat) : WlanAuth :=
  match counter, previous with
  | some c, _ => .swk (FiveGLean.TS33401.wtKey keNB c)
  | none, some c => .swk (FiveGLean.TS33401.wtKey keNB c)
  | none, none => .eap33402

theorem previous_key_kept (k : FiveGLean.TS33401.Octets) (c : Nat) :
    wlanAuth k none (some c) = wlanAuth k (some c) none := rfl

/-! ## RAN-controlled LTE-WLAN interworking (RCLWI) and LWIP -/

inductive Steering where | toWlan | toEutran
  deriving DecidableEq, Repr

structure SteeringState where
  offloadedToWlan : Bool
  notifiedUpperLayers : List Steering := []
  deriving DecidableEq, Repr

/-- The E-UTRAN may send a steering command; the upper layers are told on reception. -/
@[req "REQ-36300-22.6-025" "REQ-36300-22.6-026"]
def SteeringState.apply (s : SteeringState) (c : Steering) : SteeringState :=
  { offloadedToWlan := c == .toWlan, notifiedUpperLayers := s.notifiedUpperLayers ++ [c] }

theorem steering_notifies (s : SteeringState) (c : Steering) :
    c ∈ (s.apply c).notifiedUpperLayers := by
  simp [SteeringState.apply]

inductive LwipDirection where | downlink | uplink | both
  deriving DecidableEq, Repr

/-- A data bearer using the IPsec tunnel keeps its LTE configuration; the tunnel carries it in
the configured direction. -/
structure LwipBearer where
  drb : Nat
  lteConfigured : Bool := true
  tunnel : Option LwipDirection := none
  deriving DecidableEq, Repr

/-- The eNB sets up the tunnel by RRC reconfiguration and may add or remove bearers at any time
afterwards; the UE uses the parameters to complete the tunnel with the security gateway. -/
@[req "REQ-36300-22.6-030" "REQ-36300-22.6-031" "REQ-36300-22.6-035" "REQ-36300-22.6-036"]
def LwipBearer.route (b : LwipBearer) (d : Option LwipDirection) : LwipBearer := { b with tunnel := d }

/-- On a handover command or on leaving to idle the UE releases the tunnel configuration on its
own. -/
@[req "REQ-36300-22.6-032"]
def releaseTunnel (bs : List LwipBearer) : List LwipBearer := bs.map fun b => b.route none

theorem release_keeps_lte (bs : List LwipBearer) (h : ∀ b ∈ bs, b.lteConfigured = true) :
    ∀ b ∈ releaseTunnel bs, b.lteConfigured = true ∧ b.tunnel = none := by
  intro b hb
  simp only [releaseTunnel, List.mem_map] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  exact ⟨h c hc, rfl⟩

end FiveGLean.TS36300
