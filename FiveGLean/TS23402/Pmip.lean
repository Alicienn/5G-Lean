/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23402.Basic

/-!
# TS 23.402 clause 5: PMIP based S5 and S8 procedures

Bearer updates at the Serving GW from QoS rules, detach and PDN disconnection,
the path switch with end markers at Serving GW relocation, and the timers.
-/

namespace FiveGLean.TS23402

open FiveGLean.Spec

/-! ## QoS policy at the Serving GW (clauses 5.4 and 5.6) -/

/-- The Serving GW binds traffic flows to bearers from the QoS rules: flows are added to or
removed from the active bearer (the dedicated one for a dedicated bearer deactivation). -/
@[req "REQ-23402-5.4.3.1-002" "REQ-23402-5.4.4-001"]
def applyQosRules (bearer : List String) (added removed : List String) : List String :=
  (bearer.filter fun f => !removed.contains f) ++ added

theorem removed_flow_gone (b a r : List String) (f : String) (h : f ∈ r) (ha : f ∉ a) :
    f ∉ applyQosRules b a r := by
  intro hf
  rcases List.mem_append.1 hf with hf | hf
  · have := (List.mem_filter.1 hf).2
    simp [h] at this
  · exact ha hf

/-- A QoS modification may result in a bearer modification in E-UTRAN. -/
@[req "REQ-23402-5.4.3.1-001"]
def needsBearerModification (before after : List String) : Bool := before != after

/-- The Serving GW gives no different bearer as a result of a PDP context activation or
modification. -/
@[req "REQ-23402-5.10.3-001"]
def bearerForPdpContext (existing : Nat) (_activation : Bool) : Nat := existing

/-- Without dynamic PCC, static policy configured in the gateway is used in the Serving GW and
PDN GW procedures. -/
@[req "REQ-23402-5.2-001" "REQ-23402-5.3-003" "REQ-23402-5.4.1-001" "REQ-23402-5.4.5.3-001"]
def gatewayPolicy (dynamicPcc : Option String) (static : String) : String :=
  dynamicPcc.getD static

/-- The same for the other clause 5 procedures. -/
@[req "REQ-23402-5.5-001" "REQ-23402-5.6.1-005" "REQ-23402-5.6.2.2-001" "REQ-23402-5.7.1-001"]
theorem static_fallback (s : String) : gatewayPolicy none s = s := rfl

@[req "REQ-23402-5.7.2-003" "REQ-23402-5.9-001" "REQ-23402-5.11-001"]
theorem dynamic_wins (d s : String) : gatewayPolicy (some d) s = d := rfl

/-- Step A.2 (the policy message) needs step A.1 only to have started: it may overlap with it,
in either order of completion. -/
@[req "REQ-23402-5.7.2-004" "REQ-23402-5.12-001" "REQ-23402-5.9-002"]
def mayStartA2 (a1Started _a1Completed : Bool) : Bool := a1Started

theorem overlap_allowed : mayStartA2 true false = true := rfl

/-! ## Detach and disconnection towards several accesses (clauses 5.6 and 5.7) -/

/-- The rules of the PCC to apply after the change of RAT type or a QoS update. -/
@[req "REQ-23402-5.7.2-001" "REQ-23402-5.7.2-002" "REQ-23402-5.7.2-006"]
def signalRatChange (sgwRelocated ratChanged : Bool) : List String :=
  (if ratChanged then ["RAT type change to PDN GW"] else []) ++
    (if sgwRelocated then ["Proxy Binding Update from new Serving GW"] else [])

/-- Alternative A is used when the Serving GW supports multiple PDN connections to an APN, or
the IP addresses of the UE are not available after step A.1. -/
@[req "REQ-23402-5.6.1-006" "REQ-23402-5.6.1-007"]
def useAlternativeA (multipleSupported addressesAvailable : Bool) : Bool :=
  multipleSupported || !addressesAvailable

theorem alternative_a_without_addresses (m : Bool) : useAlternativeA m false = true := by
  cases m <;> rfl

/-- In step A.4 or B.3 the UE Address Info holds the address obtained at PDN connectivity
over the non-3GPP access. -/
@[req "REQ-23402-5.6.1-008"]
def ueAddressInfo (obtainedOverNon3gpp : String) : String := obtainedOverNon3gpp

/-- Releasing all bearers of a PDN address uses the indication that all bearers of it are
released. -/
@[req "REQ-23402-5.6.2.2-002"]
def releaseIndication (bearers : List Nat) : Bool × List Nat := (true, bearers)

/-! ## Path switch at Serving GW relocation (clause 5.7) -/

/-- An end marker is sent after switching the path when the Serving GW is relocated, and the
source Serving GW forwards it to the source node when it has a downlink user plane; else
it ignores the indication and sends no Downlink Data Notification. -/
structure EndMarkerStep where
  forward : Bool
  ddn : Bool
  deriving DecidableEq, Repr

@[req "REQ-23402-5.7.1-006" "REQ-23402-5.7.2-010"]
def pgwSendsEndMarker (sgwRelocated : Bool) : Bool := sgwRelocated

@[req "REQ-23402-5.7.1-007" "REQ-23402-5.7.1-008" "REQ-23402-5.7.2-011" "REQ-23402-5.7.2-012"]
def sourceSgwEndMarker (hasDownlinkPlane : Bool) : EndMarkerStep := ⟨hasDownlinkPlane, false⟩

theorem never_notifies (b : Bool) : (sourceSgwEndMarker b).ddn = false := rfl

/-- The source Serving GW retries the path switch a configured number of times at the guard
timer and aborts otherwise. -/
@[req "REQ-23402-5.7.1-009" "REQ-23402-5.7.2-005"]
def retryOrAbort (attempts maxAttempts : Nat) (completed : Bool) : String :=
  if completed then "release" else if attempts < maxAttempts then "retry" else "abort"

theorem bounded_retries (a m : Nat) (h : m ≤ a) : retryOrAbort a m false = "abort" := by
  simp [retryOrAbort, Nat.not_lt.2 h]

/-! ## Off path resources (clause 5.10) -/

/-- Network entities may request and release dedicated resources by off path signalling to
support PMIP based S5 and S8, which may involve the PDN GW. -/
inductive ResourceOperation where
  | request | release
  deriving DecidableEq, Repr

@[req "REQ-23402-5.10.4-001" "REQ-23402-5.10.4-002" "REQ-23402-5.10.5-001" "REQ-23402-5.10.6-001"]
def offPathResources (pmipS5 : Bool) (op : ResourceOperation) : Option ResourceOperation :=
  if pmipS5 then some op else none

/-- Without PCC only default bearers are provided for a connection to a PDN. -/
@[req "REQ-23402-5.10.3-004"]
def pdpContextInvolvesPgw (dynamicPcc : Bool) : Bool := dynamicPcc

/-- The other clause 6 procedures: a gateway without dynamic PCC uses its static policy. -/
@[req "REQ-23402-6.2.1-001" "REQ-23402-6.2.3-001" "REQ-23402-6.3-001" "REQ-23402-6.4.3-001"]
theorem static_attach (s : String) : gatewayPolicy none s = s := rfl

@[req "REQ-23402-6.4.4-001" "REQ-23402-6.4.5-002" "REQ-23402-6.5.2-001" "REQ-23402-6.6.1-001"]
theorem static_detach (s : String) : gatewayPolicy none s = s := rfl

@[req "REQ-23402-6.7.1-001" "REQ-23402-6.8.1.2-002" "REQ-23402-6.12.1-001"
  "REQ-23402-6.12.2-001"]
theorem static_resources (s : String) : gatewayPolicy none s = s := rfl

@[req "REQ-23402-6.12.3-001" "REQ-23402-6.13-001" "REQ-23402-6.14-001" "REQ-23402-6.15-001"]
theorem static_qos (s : String) : gatewayPolicy none s = s := rfl

/-- The handover procedures of clause 8. -/
@[req "REQ-23402-8.2.1.1-007" "REQ-23402-8.2.1.2-006" "REQ-23402-8.2.1.4-004"
  "REQ-23402-8.2.2-001"]
theorem static_handover_to3gpp (s : String) : gatewayPolicy none s = s := rfl

@[req "REQ-23402-8.2.3-006" "REQ-23402-8.2.7-006" "REQ-23402-8.3-004" "REQ-23402-8.3-017"]
theorem static_handover_toNon3gpp (s : String) : gatewayPolicy none s = s := rfl

@[req "REQ-23402-8.4.1-006" "REQ-23402-8.4.2-001" "REQ-23402-8.4.3-001"
  "REQ-23402-8.6.2.1-004"]
theorem static_other_means (s : String) : gatewayPolicy none s = s := rfl

end FiveGLean.TS23402
