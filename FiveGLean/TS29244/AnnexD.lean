/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.244 annex D: N4 information exchanged between SMF and I-SMF (N16a)

An I-SMF relays the SMF's N4 rules for traffic offloaded through a UL CL or
branching point and a local PSA.
-/

namespace FiveGLean.TS29244.AnnexD

/-! ## Principles (D.1) -/

/-- The kind of a PFCP message. -/
inductive Kind where
  | sessionEstablishment
  | sessionModification
  | sessionDeletion
  | sessionReport
  | node
  | loadOverload
  | dataForwarding
  deriving DecidableEq, Repr

/-- Which message kinds go over N16a: session related ones only; no node related
message, load or overload control, or data forwarding procedure. -/
@[req "REQ-29244-D.1-010" "REQ-29244-D.1-011" "REQ-29244-D.1-012" "REQ-29244-D.1-013"]
def overN16a : Kind → Bool
  | .sessionEstablishment | .sessionModification | .sessionDeletion | .sessionReport => true
  | _ => false

/-- The target of an encapsulated message. -/
inductive Target where
  | ulcl
  | psa2
  deriving DecidableEq, Repr

/-- The message goes in a binary part of an HTTP multipart, and the JSON part says
which node it concerns. -/
@[req "REQ-29244-D.1-014" "REQ-29244-D.1-015"]
structure N16Message where
  binary : List UInt8
  target : Target
  deriving DecidableEq, Repr

/-- The SMF provides N4 information about detection, enforcement and monitoring;
the I-SMF forwards usage reports back. -/
@[req "REQ-29244-D.1-001" "REQ-29244-D.1-002" "REQ-29244-D.1-003"]
inductive Direction where
  | smfToIsmfRules
  | ismfToSmfReports
  deriving DecidableEq, Repr

/-- The SMF assumes separate UL CL and PSA2 whether or not one UPF does both. -/
@[req "REQ-29244-D.1-004" "REQ-29244-D.1-005"]
def smfModel (_sameUpf : Bool) : List Target := [.ulcl, .psa2]

theorem smfModel_transparent (a b : Bool) : smfModel a = smfModel b := rfl

/-- A rule with its id and precedence. -/
structure Rule where
  id : Nat
  precedence : Nat
  offload : Bool
  target : Target
  deriving DecidableEq, Repr

/-- N16a rules are those of the offloaded traffic; the I-SMF generates the others
towards the UL CL, and merges when both roles are on one UPF. -/
@[req "REQ-29244-D.1-006" "REQ-29244-D.1-007" "REQ-29244-D.1-008"]
def install (sameUpf : Bool) (smfRules ismfRules : List Rule) : List (List Rule) :=
  let fromSmf := smfRules.filter (·.offload)
  if sameUpf then [fromSmf ++ ismfRules]
  else [fromSmf.filter (·.target == .ulcl) ++ ismfRules, fromSmf.filter (·.target == .psa2)]

/-- The I-SMF uses ids up to 255 and precedences from 65536; the SMF uses ids from
256 and precedences up to 65535, so they cannot collide. -/
@[req "REQ-29244-D.1-009" "REQ-29244-D.2.1-002" "REQ-29244-D.2.1-003"]
def inRange (ismf : Bool) (r : Rule) : Bool :=
  if ismf then decide (r.id ≤ 255) && decide (65536 ≤ r.precedence)
  else decide (256 ≤ r.id) && decide (r.precedence ≤ 65535)

theorem ranges_disjoint (a b : Rule) (ha : inRange true a = true) (hb : inRange false b = true) :
    a.id ≠ b.id ∧ a.precedence ≠ b.precedence := by
  simp [inRange] at ha hb
  omega

/-! ## Insertion and removal of a UL CL (D.2.1 to D.2.5) -/

/-- The source or destination interface of a rule. -/
inductive Interface where
  | access
  | core
  deriving DecidableEq, Repr

/-- A PDR as sent over N16a or after I-SMF translation. -/
structure Pdr where
  uplink : Bool
  source : Interface
  trafficEndpoint : Nat
  filters : List Nat
  farId : Nat
  outerHeaderRemoval : Bool := false
  dnai : Option Nat := none
  precedence : Nat
  deriving DecidableEq, Repr

/-- A FAR. -/
structure Far where
  id : Nat
  destination : Interface
  forward : Bool
  outerHeaderCreation : Option (Nat × Nat) := none
  networkInstance : Option Nat := none
  deriving DecidableEq, Repr

/-- A traffic endpoint: over N16a it has only an id, no N9 information. -/
structure TrafficEndpoint where
  id : Nat
  networkInstance : Option Nat := none
  localFTeid : Option Nat := none
  deriving DecidableEq, Repr

/-- The I-SMF's default rules towards PSA1: UL from the AN to PSA1, DL from PSA1
to the AN; UL from the UL CL to the DN and DL back. -/
@[req "REQ-29244-D.2.1-004" "REQ-29244-D.2.1-005" "REQ-29244-D.2.1-006" "REQ-29244-D.2.1-007"]
def baseFars : List Far :=
  [⟨1, .core, true, none, none⟩, ⟨2, .access, true, none, none⟩]

/-- Two establishment requests, one for the UL CL and one for the local PSA. -/
@[req "REQ-29244-D.2.1-001" "REQ-29244-D.2.1-008"]
def establishmentRequests : List Target := [.ulcl, .psa2]

/-- The SMF's uplink traffic endpoint and PDR over N16a: the endpoint carries
only its id; the PDR comes from "Access", refers to it and has no Outer Header
Removal. -/
@[req "REQ-29244-D.2.1-009" "REQ-29244-D.2.1-010" "REQ-29244-D.2.1-011" "REQ-29244-D.2.1-012"]
def smfUlPdr (endpoint farId precedence : Nat) (filters : List Nat) : TrafficEndpoint × Pdr :=
  (⟨endpoint, none, none⟩,
   { uplink := true, source := .access, trafficEndpoint := endpoint, filters := filters
     farId := farId, precedence := precedence })

/-- The PDR carries the applicable ids, no Outer Header Removal; with several local
PSAs the UL FAR names the DNAI. -/
@[req "REQ-29244-D.2.1-013" "REQ-29244-D.2.1-014" "REQ-29244-D.2.1-015"
  "REQ-29244-D.2.1-019"]
def withDnai (severalPsas : Bool) (dnai : Nat) (p : Pdr) : Pdr :=
  { p with dnai := if severalPsas then some dnai else none }

theorem smfUlPdr_no_removal (e f p : Nat) (l : List Nat) :
    (smfUlPdr e f p l).2.outerHeaderRemoval = false ∧ (smfUlPdr e f p l).1.localFTeid = none :=
  ⟨rfl, rfl⟩

/-- The downlink endpoint and FAR: no N9 information and no Outer Header Creation,
destination "Access". -/
@[req "REQ-29244-D.2.1-016" "REQ-29244-D.2.1-017" "REQ-29244-D.2.1-018"
  "REQ-29244-D.2.1-020"]
def smfDlFar (id endpoint : Nat) (forward : Bool) : TrafficEndpoint × Far :=
  (⟨endpoint, none, none⟩, ⟨id, .access, forward, none, none⟩)

/-- The UL CL request holds no rules for PSA1 traffic. -/
@[req "REQ-29244-D.2.1-021"]
def onlyOffload (rules : List Rule) : List Rule := rules.filter (·.offload)

/-- Translation by the I-SMF: map the endpoints, add Outer Header Removal to the UL
PDR and Outer Header Creation (and the Network Instance) to the DL PDR or FAR,
add N9 information when UL CL and PSA2 are on different UPFs. -/
@[req "REQ-29244-D.2.1-022" "REQ-29244-D.2.1-023" "REQ-29244-D.2.1-024"
  "REQ-29244-D.2.1-025"]
def translateUl (mapping : Nat → Nat) (p : Pdr) : Pdr :=
  { p with trafficEndpoint := mapping p.trafficEndpoint, outerHeaderRemoval := true }

/-- Add the AN tunnel header to the DL FAR. -/
def translateDl (anTeid : Nat × Nat) (ni : Option Nat) (f : Far) : Far :=
  { f with outerHeaderCreation := some anTeid, networkInstance := ni }

/-- N9 information between separate UL CL and PSA2, and the apply action
overwritten by the connection state (buffering when deactivated). -/
@[req "REQ-29244-D.2.1-026" "REQ-29244-D.2.1-027" "REQ-29244-D.2.1-028"]
def translateApply (separate : Bool) (n9 : Nat × Nat) (deactivated : Bool) (f : Far) :
    Far × Bool :=
  ((if separate then { f with outerHeaderCreation := some n9 } else f), deactivated)

/-- Responses: one per node, optionally with the Node ID and UP F-SEID of the
nodes, never the created PDRs or endpoints. -/
@[req "REQ-29244-D.2.1-029" "REQ-29244-D.2.1-030" "REQ-29244-D.2.1-031"]
structure Response where
  target : Target
  nodeId : Option Nat
  upSeid : Option Nat
  deriving DecidableEq, Repr

/-- The I-SMF generates the PSA1 rules itself and sends them to the UL CL with
the others. -/
@[req "REQ-29244-D.2.1-032"]
def ulclRules (smf ismf : List Rule) : List Rule := onlyOffload smf ++ ismf

/-- Removal: two deletion requests and two responses with usage reports. -/
@[req "REQ-29244-D.2.2-001" "REQ-29244-D.2.2-002"]
def removal (reports : Target → List Nat) : List (Target × List Nat) :=
  [(.ulcl, reports .ulcl), (.psa2, reports .psa2)]

/-- A change of offload: establishment for the new DNAI, deletion for the old one
and modification of the UL CL, each answered. -/
@[req "REQ-29244-D.2.3-001" "REQ-29244-D.2.3-002"]
def changeOffload : List Kind :=
  [.sessionEstablishment, .sessionDeletion, .sessionModification]

theorem changeOffload_over_n16a : changeOffload.all overN16a = true := rfl

/-- Usage is requested by the SMF and reported by the I-SMF in the normal
messages. -/
@[req "REQ-29244-D.2.4-001" "REQ-29244-D.2.4-002"]
def usageCarriers : List Kind := [.sessionReport, .sessionModification, .sessionDeletion]

/-- Updated rules target the UL CL or PSA2 and are answered. -/
@[req "REQ-29244-D.2.5-001" "REQ-29244-D.2.5-002"]
def modification (t : Target) (rules : List Rule) : Target × List Rule := (t, rules)

/-! ## Releases (D.2.6) -/

/-- The PFCP sessions of an I-SMF towards the SMF's model. -/
structure Release where
  sessions : List Target := [.ulcl, .psa2]
  pendingReports : List Nat := []
  released : Bool := false
  deriving DecidableEq, Repr

/-- The I-SMF first deletes its sessions, then sends Release Request with report
messages, sending Update Requests first while more reports remain. The result is
the reports carried by the Update Requests and by the Release Request. -/
@[req "REQ-29244-D.2.6-001" "REQ-29244-D.2.6-002" "REQ-29244-D.2.6-003"
  "REQ-29244-D.2.6-004"]
def releaseSteps (perMessage : Nat) (r : Release) : List Nat × List Nat :=
  let early := r.pendingReports.length - perMessage
  (r.pendingReports.take early, r.pendingReports.drop early)

theorem releaseSteps_complete (n : Nat) (r : Release) :
    (releaseSteps n r).1 ++ (releaseSteps n r).2 = r.pendingReports :=
  List.take_append_drop _ _

/-- Release Request received: the sessions are deleted. -/
@[req "REQ-29244-D.2.6-005"]
def onReleaseRequest (r : Release) : Release := { r with sessions := [], released := true }

theorem release_deletes (r : Release) : (onReleaseRequest r).sessions = [] := rfl

/-- UE initiated release: reports in Update Requests, then deletion requests and
responses, until the last report when the SMF notifies the release. -/
@[req "REQ-29244-D.2.6-006" "REQ-29244-D.2.6-007" "REQ-29244-D.2.6-008"
  "REQ-29244-D.2.6-009"]
def ueRelease (r : Release) : Release × List (Target × Kind) :=
  (r, r.sessions.map (·, .sessionDeletion))

/-- More reports may follow a deletion response; the release is notified when
none remain. -/
@[req "REQ-29244-D.2.6-010" "REQ-29244-D.2.6-011"]
def onLastReport (r : Release) : Release :=
  if r.pendingReports.isEmpty then { r with released := true, sessions := [] } else r

/-! ## EAS session continuity (D.2.7, D.2.8) -/

/-- What the SMF adds so the old and new UL CL forward to each other. -/
structure Forwarding where
  n9TunnelRequired : Bool
  ruleIds : List Nat
  inactivityTime : Nat
  precedenceNew : Nat
  precedenceForward : Nat
  deriving DecidableEq, Repr

/-- The N9 forwarding UL PDR: from "Access" to the old UL CL with a higher
precedence than the new UL PDR, without Outer Header Removal; the FAR goes to
"Core" without Outer Header Creation. -/
@[req "REQ-29244-D.2.7-005" "REQ-29244-D.2.7-006" "REQ-29244-D.2.7-007"
  "REQ-29244-D.2.7-008"]
def forwardingPdr (endpoint farId precedence : Nat) (filters : List Nat) : Pdr :=
  { uplink := true, source := .access, trafficEndpoint := endpoint, filters := filters
    farId := farId, precedence := precedence }

/-- Precedence values count downwards: smaller is higher priority. -/
@[req "REQ-29244-D.2.7-009" "REQ-29244-D.2.7-010" "REQ-29244-D.2.7-011"]
def forwardingRules (endpoint precedenceNew : Nat) (filters : List Nat) : Pdr × Far :=
  (forwardingPdr endpoint 1 (precedenceNew - 1) filters, ⟨1, .core, true, none, none⟩)

theorem forwarding_precedence_higher (e p : Nat) (f : List Nat) (h : 0 < p) :
    (forwardingRules e p f).1.precedence < p := by
  simp [forwardingRules, forwardingPdr]; omega

/-- The information of the request: an N9 tunnel, the UL PDR ids and the timer,
sent with the usual establishment, deletions and responses. -/
@[req "REQ-29244-D.2.7-001" "REQ-29244-D.2.7-002" "REQ-29244-D.2.7-003"
  "REQ-29244-D.2.7-004"]
def forwardingInfo (ids : List Nat) (timer pNew : Nat) : Forwarding :=
  ⟨true, ids, timer, pNew, pNew - 1⟩

/-- Indication, rule ids and timer. -/
@[req "REQ-29244-D.2.7-012" "REQ-29244-D.2.7-013" "REQ-29244-D.2.7-014"
  "REQ-29244-D.2.7-015"]
theorem forwardingInfo_fields (ids : List Nat) (t p : Nat) :
    (forwardingInfo ids t p).n9TunnelRequired = true ∧ (forwardingInfo ids t p).ruleIds = ids ∧
      (forwardingInfo ids t p).inactivityTime = t := ⟨rfl, rfl, rfl⟩

/-- The new UL CL: remove the outer header, tunnel to the old UL CL (reusing the
old N3 F-TEID), receive its downlink traffic and forward it to the RAN, with a
new N9 downlink F-TEID. -/
@[req "REQ-29244-D.2.7-016" "REQ-29244-D.2.7-017" "REQ-29244-D.2.7-018"
  "REQ-29244-D.2.7-019"]
structure NewUlcl where
  removeHeader : Bool
  toOld : Nat × Nat
  n9DownlinkTeid : Nat
  dlToRan : Bool
  deriving DecidableEq, Repr

/-- The old UL CL: tunnel downlink traffic to the new F-TEID, receive forwarded
uplink (new N9 F-TEID if needed) and report inactivity on the forwarding
tunnel. -/
@[req "REQ-29244-D.2.7-020" "REQ-29244-D.2.7-021" "REQ-29244-D.2.7-022"
  "REQ-29244-D.2.7-023"]
structure OldUlcl where
  dlHeader : Nat × Nat
  ulTeid : Option Nat
  inactivityTime : Nat
  deriving DecidableEq, Repr

/-- The update of the old UL CL from the new tunnel and the timer. -/
def updateOld (newTeid : Nat × Nat) (needNewUl : Bool) (ul : Nat) (timer : Nat) : OldUlcl :=
  ⟨newTeid, if needNewUl then some ul else none, timer⟩

/-- A new uplink F-TEID of the old UL CL is pushed to the new one; finally the old
sessions are deleted and their UL PDRs removed. -/
@[req "REQ-29244-D.2.7-024" "REQ-29244-D.2.7-025" "REQ-29244-D.2.7-026"]
def removeRules (pdrs : List Rule) (ids : List Nat) : List Rule :=
  pdrs.filter fun r => !ids.contains r.id

theorem removeRules_removes (l : List Rule) (ids : List Nat) : ∀ r ∈ removeRules l ids, r.id ∉ ids := by
  intro r hr
  simp [removeRules] at hr
  exact hr.2

/-- Change of I-SMF: the SMF sends the two establishment requests and the extra
information to the target, which behaves as for insertion. -/
@[req "REQ-29244-D.2.8-001" "REQ-29244-D.2.8-002" "REQ-29244-D.2.8-003"
  "REQ-29244-D.2.8-004"]
def targetInsertion (timer : Nat) : List Target × Nat := (establishmentRequests, timer)

/-- The target I-SMF sends the source the N9 forwarding information, and the source
updates the old UL CL. -/
@[req "REQ-29244-D.2.8-005" "REQ-29244-D.2.8-006" "REQ-29244-D.2.8-007"
  "REQ-29244-D.2.8-008"]
def sourceUpdate (targetTeid : Nat × Nat) (needNewUl : Bool) (ul timer : Nat) : OldUlcl :=
  updateOld targetTeid needNewUl ul timer

/-- The source returns the old N3 or a new N9 uplink F-TEID, which the target puts
into the new UL CL's UL FAR. -/
@[req "REQ-29244-D.2.8-009" "REQ-29244-D.2.8-010" "REQ-29244-D.2.8-011"]
def returnedUlTeid (oldN3 newN9 : Option Nat) : Option Nat := newN9.orElse fun _ => oldN3

/-- Inactivity on the forwarding tunnel releases the forwarding PDRs; the old
sessions are deleted. -/
@[req "REQ-29244-D.2.8-012" "REQ-29244-D.2.8-013" "REQ-29244-D.2.8-014"]
def onInactivity (pdrs : List Rule) (forwardingIds : List Nat) : List Rule :=
  removeRules pdrs forwardingIds

end FiveGLean.TS29244.AnnexD
