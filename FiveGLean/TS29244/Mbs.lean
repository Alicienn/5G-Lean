/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.244 clause 5.34: multicast and broadcast services

MB-SMF control of the MB-UPF over N4mb (session, transport, activation,
charging) and SMF control of the UPF over N4 (association of PDU sessions).
-/

namespace FiveGLean.TS29244.Mbs

/-- One PFCP session per MBS session and area for location dependent services. -/
def n4mbSessionKey (mbsSession : Nat) (area : Option Nat) : Nat × Option Nat := (mbsSession, area)

/-- What identifies the MBS session: TMGI or SSM address, and the area session id. -/
structure MbsSession where
  tmgiOrSsm : Nat ⊕ Nat
  area : Option Nat
  deriving Repr

/-- Flags of the MBS Session N4mb Control Information. -/
structure ControlFlags where
  jmbssm : Bool := false
  pllssm : Bool := false
  deriving DecidableEq, Repr

/-- JMBSSM asks to join the source specific multicast tree (multicast N6mb),
PLLSSM asks for an LLSSM and C-TEID (multicast N3mb/N19mb); no PLLSSM during
MB-UPF restoration. -/
@[req "REQ-29244-5.34.2.2-004" "REQ-29244-5.34.2.2-005" "REQ-29244-5.34.2.2-006"
  "REQ-29244-5.34.2.1A-001"]
def controlFlags (multicastN6 multicastN3 restoration : Bool) : ControlFlags :=
  { jmbssm := multicastN6, pllssm := multicastN3 && !restoration }

theorem controlFlags_restoration (a b : Bool) : (controlFlags a b true).pllssm = false := by
  simp [controlFlags]

/-- The MB-UPF's allocation: an ingress tunnel (CHOOSE) for Nmb9 or unicast
N6mb, and a QER inserting the QFI of the MBS QoS flow. -/
structure Establishment where
  session : Nat
  chooseIngress : Bool
  qfi : Nat
  iqfisn : Bool
  deriving DecidableEq, Repr

/-- With `JMBSSM` set the MB-UPF joins the multicast tree towards the SSM address that the
AF/AS or the MBSTF provided for the MBS session. -/
def joinMulticast (f : ControlFlags) (ssmFromAfOrMbstf : Nat × Nat) : Option (Nat × Nat) :=
  if f.jmbssm then some ssmFromAfOrMbstf else none

/-- What the MB-UPF holds for an MBS session. -/
structure Upf where
  ingress : Option Nat := none
  llssm : Option (Nat × Nat) := none
  joinedSsm : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-- The MB-UPF acts on the flags: joins the tree, provides LLSSM and C-TEID,
returns the ingress tunnel. -/
def establish (f : ControlFlags) (chooseIngress : Bool) (ingress : Nat) (llssm : Nat × Nat)
    (ssmFromAfOrMbstf : Nat × Nat) : Upf :=
  { ingress := if chooseIngress then some ingress else none
    llssm := if f.pllssm then some llssm else none
    joinedSsm := joinMulticast f ssmFromAfOrMbstf }

/-- The response carries the LLSSM and C-TEID when asked. -/
theorem establish_llssm (f : ControlFlags) (c : Bool) (i : Nat) (l : Nat × Nat)
    (s : Nat × Nat) (h : f.pllssm = true) : (establish f c i l s).llssm = some l := by
  simp [establish, h]

/-- When `JMBSSM` asks for it, the MB-UPF has joined the multicast tree towards the SSM
address that the AF/AS or the MBSTF provided. -/
@[req "REQ-29244-8.2.208-004"]
theorem establish_joins (f : ControlFlags) (c : Bool) (i : Nat) (l s : Nat × Nat)
    (h : f.jmbssm = true) : (establish f c i l s).joinedSsm = some s := by
  simp [establish, joinMulticast, h]

/-- What the MB-UPF allocates to an MBS session for multicast transport: the low layer source
specific multicast address (destination multicast address and source address) and the C-TEID. -/
structure MbsAllocation where
  dstIp : Nat
  srcIp : Nat
  cteid : Nat
  deriving DecidableEq, Repr

/-- With `PLLSSM` set the MB-UPF provides the LLSSM address and the C-TEID to the MB-SMF. -/
@[req "REQ-29244-5.34.2.1A-006" "REQ-29244-5.34.2.1A-007"]
def n4mbAllocation (f : ControlFlags) (alloc : MbsAllocation) : Option MbsAllocation :=
  if f.pllssm then some alloc else none

/-- The Apply Action of the MB-UPF FAR. -/
structure Action where
  fssm : Bool := false
  mbsu : Bool := false
  buff : Bool := false
  nocp : Bool := false
  drop : Bool := false
  deriving DecidableEq, Repr

/-- Forwarding modes: FSSM for multicast over N3mb/N19mb, MBSU for unicast
replication, both for both. -/
@[req "REQ-29244-5.34.2.2-012"]
def forwardAction (multicast unicast : Bool) : Action := { fssm := multicast, mbsu := unicast }

/-- Which ingress and forwarding instructions the MB-SMF gives: the IP multicast address to
receive from over N6mb, the lower layer SSM address with "FSSM", and the known unicast tunnels
with "MBSU". -/
structure Provisioning where
  /-- IP Multicast Addressing Info: the address and source to receive from over N6mb. -/
  n6MulticastAddress : Option (Nat × Nat)
  /-- MBS Multicast Parameters: the lower layer SSM address and the C-TEID. -/
  llssmParameters : Option MbsAllocation
  /-- Add MBS Unicast Parameters: the DL tunnels to replicate towards. -/
  unicastTunnels : List (Nat × Nat)
  action : Action
  deriving DecidableEq, Repr

/-- The instructions of the MB-SMF: `n6Ssm` and `n3Multicast` are present with multicast
transport over N6mb and over N3mb or N19mb. -/
@[req "REQ-29244-5.34.2.2-013" "REQ-29244-5.34.2.2-014" "REQ-29244-5.34.2.2-015"]
def provisionMbs (n6Ssm : Option (Nat × Nat)) (n3Multicast : Option MbsAllocation)
    (unicast : Bool) (knownTunnels : List (Nat × Nat)) : Provisioning :=
  { n6MulticastAddress := n6Ssm
    llssmParameters := n3Multicast
    unicastTunnels := if unicast then knownTunnels else []
    action := forwardAction n3Multicast.isSome (unicast && !knownTunnels.isEmpty) }

/-- The N19mb multicast transport information is sent when the PDU session is being associated
with the MBS session, or when it already is and that information has changed. -/
@[req "REQ-29244-7.5.4.1-109" "REQ-29244-7.5.4.1-110"]
def n19mbInfoNeeded (beingAssociated associated changed : Bool) : Bool :=
  beingAssociated || (associated && changed)

/-- A copy of the MBS data: to the multicast group and to each unicast tunnel. -/
@[req "REQ-29244-5.34.2.1A-011" "REQ-29244-5.34.2.1A-013"]
def deliver (a : Action) (llssm : Option (Nat × Nat)) (tunnels : List (Nat × Nat)) :
    List (Nat × Nat) :=
  (if a.fssm then llssm.toList else []) ++ (if a.mbsu then tunnels else [])

/-- A packet of MBS session data sent with multicast transport. -/
structure MulticastPacket where
  dstIp : Nat
  srcIp : Nat
  teid : Nat
  payload : List UInt8
  deriving DecidableEq, Repr

/-- For a session using multicast transport over N3mb or N19mb with `FSSM` set, the MB-UPF
forwards the data with the LLSSM address and the C-TEID that it allocated to the session. -/
@[req "REQ-29244-5.34.2.2-011" "REQ-29244-5.34.2.1A-008"]
def forwardMulticast (multicastTransport : Bool) (a : Action) (allocated : MbsAllocation)
    (payload : List UInt8) : Option MulticastPacket :=
  if multicastTransport && a.fssm then
    some ⟨allocated.dstIp, allocated.srcIp, allocated.cteid, payload⟩
  else none

/-- With "FSSM" alone the data goes to the lower layer SSM address only. -/
@[req "REQ-29244-5.34.2.1A-015"]
theorem deliver_fssm_only (l : Option (Nat × Nat)) (t : List (Nat × Nat)) :
    deliver (forwardAction true false) l t = l.toList := by
  simp [deliver, forwardAction]

theorem deliver_drop (l : Option (Nat × Nat)) (t : List (Nat × Nat)) :
    deliver { drop := true } l t = [] := rfl

/-- The MB-SMF's unicast tunnels, given by NG-RAN nodes and PSA UPFs. -/
def addTunnel (tunnels : List (Nat × Nat)) (t : Nat × Nat) : List (Nat × Nat) :=
  if tunnels.contains t then tunnels else tunnels ++ [t]

/-! ## Activity and activation (5.34.2.3, 5.34.2.4) -/

/-- What the MB-UPF detects for activation and deactivation: inactivity through
the timer, activity through NOCP. -/
inductive Report where
  | inactivity
  | activity
  deriving DecidableEq, Repr

/-- How deactivation was triggered. -/
inductive Trigger where
  | byAf
  | byData
  deriving DecidableEq, Repr

/-- Deactivation: report subsequent data (BUFF and NOCP) when activation is by
data; DROP or BUFF when the AF requested the deactivation. -/
@[req "REQ-29244-5.34.2.4-002" "REQ-29244-5.34.2.4-003"]
def deactivate (activationByData : Bool) (trigger : Trigger) (drop : Bool) : Action :=
  if activationByData then { buff := true, nocp := true }
  else if trigger == .byAf && drop then { drop := true } else { buff := true }

theorem deactivate_stops_delivery (a d : Bool) (g : Trigger) (l : Option (Nat × Nat))
    (t : List (Nat × Nat)) : deliver (deactivate a g d) l t = [] := by
  cases a <;> cases g <;> cases d <;> rfl

/-- Optionally delete all unicast tunnels (DETEID). -/
def deteid (flag : Bool) (tunnels : List (Nat × Nat)) : List (Nat × Nat) :=
  if flag then [] else tunnels

/-- Reactivation: forward again, re-provision the stored tunnels and optionally
the inactivity timer. -/
@[req "REQ-29244-5.34.2.4-006"]
def reactivate (multicast unicast : Bool) (stored : List (Nat × Nat)) (timer : Option Nat) :
    Action × List (Nat × Nat) × Option Nat :=
  (forwardAction multicast unicast, if unicast then stored else [], timer)

/-! ## MBS charging (5.34.2.5, 5.34.3.4) -/

/-- A URR for MBS charging: volume only, no quota. -/
structure Urr where
  volume : Bool
  time : Bool
  event : Bool
  quota : Option Nat
  deriving DecidableEq, Repr

/-- The valid charging URR: volume based, no quotas. -/
def chargingUrrValid (u : Urr) : Bool := u.volume && !u.time && !u.event && u.quota.isNone

/-- The same rules for the multicast data of individual delivery on N4. -/
def individualChargingUrr : Urr := ⟨true, false, false, none⟩

theorem individualChargingUrr_valid : chargingUrrValid individualChargingUrr = true := rfl

/-- MB-SMF and MB-UPF: the MB-UPF flags MBSCH and the MB-SMF asks for the volume. -/
def chargingRequest (smfSupports upfSupports : Bool) : Option Urr :=
  if smfSupports && upfSupports then some individualChargingUrr else none

/-- The URR that the MB-SMF provisions for MBS charging over N4mb measures volume only, with no
quota. -/
@[req "REQ-29244-5.34.2.5-005" "REQ-29244-5.34.2.5-006"]
theorem chargingRequest_volume_only (smf upf : Bool) (u : Urr)
    (h : chargingRequest smf upf = some u) :
    u.volume = true ∧ u.time = false ∧ u.event = false ∧ u.quota = none := by
  unfold chargingRequest at h
  split at h
  · cases h
    exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

/-- A request to measure and report the volume of the multicast MBS data of an MBS session
sent to the UE over its PDU session with individual delivery. -/
structure IndividualChargingRequest where
  pduSession : Nat
  mbsSession : Nat
  urr : Urr
  deriving DecidableEq, Repr

/-- SMF and UPF: an SMF that supports MBS charging may request the volume (`decides`);
charging for individual delivery needs no capability of the UPF. -/
@[req "REQ-29244-5.34.3.4-001"]
def individualChargingRequest (smfSupports decides : Bool) (pduSession mbsSession : Nat) :
    Option IndividualChargingRequest :=
  if smfSupports && decides then some ⟨pduSession, mbsSession, individualChargingUrr⟩
  else none

/-- The URR that the SMF asks for over N4 for MBS charging measures volume only, with no
quota. -/
@[req "REQ-29244-5.34.3.4-003" "REQ-29244-5.34.3.4-004"]
theorem individualChargingRequest_volume_only (smfSupports decides : Bool)
    (pduSession mbsSession : Nat) (r : IndividualChargingRequest)
    (h : individualChargingRequest smfSupports decides pduSession mbsSession = some r) :
    r.urr.volume = true ∧ r.urr.time = false ∧ r.urr.event = false ∧ r.urr.quota = none := by
  unfold individualChargingRequest at h
  split at h
  · cases h
    exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

/-- Measuring and querying the volume. -/
def measure (volumes : List (Nat × Nat)) (query : Option (List Nat)) : List (Nat × Nat) :=
  match query with
  | none => volumes
  | some ids => volumes.filter fun v => ids.contains v.1

/-! ## N4 association of PDU sessions (5.34.3) -/

/-- Delivery from the MB-UPF to the UPF: multicast or unicast. -/
inductive Transport where
  | multicast (address source teid : Nat)
  | unicast
  deriving DecidableEq, Repr

/-- With MBSN4 a single N19mb tunnel or multicast join per MBS session and
area. -/
def ensureReception (mbsn4 : Bool) (receiving : List (Nat × Option Nat))
    (k : Nat × Option Nat) : List (Nat × Option Nat) × Bool :=
  if mbsn4 && !receiving.contains k then (k :: receiving, true) else (receiving, false)

theorem ensureReception_once (b : Bool) (r : List (Nat × Option Nat)) (k : Nat × Option Nat) :
    (ensureReception b (ensureReception b r k).1 k).2 = false := by
  cases b <;> by_cases h : k ∈ r <;> simp [ensureReception, h]

/-- The association request: session identifiers, transport information, and a
local F-TEID with CHOOSE or the known N19mb tunnel. -/
structure Association where
  mbsSession : Nat
  area : Option Nat
  transport : Transport
  localFTeid : Option Nat
  deriving DecidableEq, Repr

/-- With unicast transport over N19mb, the local F-TEID asks for allocation with CHOOSE when the
SMF has no N19mb tunnel for the MBS session, else it is the known one. -/
@[req "REQ-29244-5.34.3.2-006" "REQ-29244-5.34.3.2-007"]
def localFTeid (transport : Transport) (known : Option Nat) : Option (Bool × Option Nat) :=
  match transport with
  | .unicast => some (known.isNone, known)
  | .multicast .. => none

/-- The UPF's state for the MBS session: the PDU sessions it distributes to. -/
structure Reception where
  sessions : List Nat := []
  tunnel : Option Nat := none
  joined : Bool := false
  deriving DecidableEq, Repr

/-- Associate a PDU session: it joins the distribution list. -/
@[req "REQ-29244-5.34.3.2-005"]
def associate (r : Reception) (session : Nat) : Reception :=
  if r.sessions.contains session then r else { r with sessions := session :: r.sessions }

/-- Multiple DL PDRs with different QERs, the multicast QFI mapped to the
associated unicast one, forwarding or dropping. -/
def mapQfi (rules : List (Nat × Nat × Bool)) (mbsQfi : Nat) : Option (Nat × Bool) :=
  (rules.find? (·.1 == mbsQfi)).map (·.2)

/-- Flags of the MBSN4 response. -/
structure Response where
  tunnel : Option Nat := none
  nn19dt : Bool := false
  jmti : Bool := false
  n19dtr : Bool := false
  deriving DecidableEq, Repr

/-- The response: allocated tunnel id, NN19DT when newly allocated, JMTI when
joined. -/
@[req "REQ-29244-5.34.3.2-013"]
def respond (r : Reception) (allocatedNow : Bool) : Response :=
  { tunnel := r.tunnel, nn19dt := allocatedNow && r.tunnel.isSome, jmti := r.joined }

/-- For unicast, no NN19DT means the tunnel already existed: the SMF need not ask
the MB-SMF to add it. -/
def mustRegisterTunnel (resp : Response) : Bool := resp.nn19dt

/-- Leaving: remove the DL PDRs; when the last one goes the session is no longer
associated, and the last session leaving removes the tunnel (N19DTR). -/
@[req "REQ-29244-5.34.3.2-018"]
def leave (r : Reception) (session : Nat) : Reception × Response :=
  let rest := r.sessions.filter (· != session)
  ({ r with sessions := rest, tunnel := if rest.isEmpty then none else r.tunnel },
   { n19dtr := rest.isEmpty && r.tunnel.isSome })

/-- The PFCP Session Deletion Response of the UPF, as far as MBS is concerned. -/
structure DeletionResponse where
  n19dtr : Bool
  deriving DecidableEq, Repr

/-- Deleting a PFCP session removes it from the MBS session. -/
def deleteSession (r : Reception) (session : Nat) : Reception × DeletionResponse :=
  ((leave r session).1, ⟨(leave r session).2.n19dtr⟩)

/-- Deleting the last PFCP session of an N19mb tunnel reports N19DTR in the Deletion
Response. -/
@[req "REQ-29244-5.34.3.2-020"]
theorem deleteSession_last (r : Reception) (s t : Nat) (h : r.sessions = [s])
    (ht : r.tunnel = some t) : (deleteSession r s).2.n19dtr = true := by
  simp [deleteSession, leave, h, ht]

/-- Reactivation: re-create the DL PDRs if removed, else re-associate the kept
PDRs with the forwarding FAR. -/
def reactivatePdu (pdrsRemoved : Bool) : String :=
  if pdrsRemoved then "recreate" else "rebind-to-n3-far"

/-- IGMP messages of the UPF. -/
inductive Igmp where
  | join (group : Nat × Nat)
  | leave (group : Nat × Nat)
  deriving DecidableEq, Repr

/-- A new MB-UPF: send the IGMP join for the new multicast group, leave the old one, report
JMTI. -/
@[req "REQ-29244-5.34.3.2-025" "REQ-29244-5.34.3.2-026"]
def changeGroup (joinedGroups : List (Nat × Nat)) (old new : Nat × Nat) :
    List (Nat × Nat) × List Igmp × Response :=
  (new :: joinedGroups.filter (· != old), [.join new, .leave old], { jmti := true })

theorem changeGroup_leaves_old (g : List (Nat × Nat)) (o n : Nat × Nat) (h : n ≠ o) :
    o ∉ (changeGroup g o n).1 := by
  simp [changeGroup]; exact fun e => h e.symm

/-- Where MBS session data arrives: an N19mb DL tunnel (its TEID) or a lower layer multicast
transport address. -/
inductive Source where
  | tunnel (teid : Nat)
  | multicast (address source : Nat)
  deriving DecidableEq, Repr

/-- MBS session data is identified by the N19mb DL TEID or by the multicast transport address it
arrives from, and replicated to all the PFCP sessions of that MBS session (and area), with the MBS
QFI sequence number unmodified. -/
@[req "REQ-29244-5.34.3.2-027" "REQ-29244-5.34.3.2-028"]
def forwardMbs (contexts : List (Source × Reception)) (source : Source)
    (sequence : Option Nat) : List (Nat × Option Nat) :=
  (contexts.filter (·.1 == source)).flatMap fun c => c.2.sessions.map (·, sequence)

/-! ## Combined UPF/MB-UPF (5.34.3.3) -/

/-- A combined UPF/MB-UPF serving as the MB-UPF answers the association as a separate UPF would:
with the N19mb DL Tunnel ID that it allocated, or with the indication that it joined the multicast
group. Which of the two is an implementation choice. -/
@[req "REQ-29244-5.34.3.3-004"]
def combined (servesAsMbUpf : Bool) (allocated : Option Nat) : Response :=
  if servesAsMbUpf then
    match allocated with
    | some teid => { tunnel := some teid, nn19dt := true }
    | none => { jmti := true }
  else {}

/-- A new N19mb DL tunnel returned by the combined node: the SMF has the MB-SMF instruct the
MB-UPF to forward and replicate the MBS session data towards it. -/
@[req "REQ-29244-5.34.3.3-005"]
def instructMbUpf (r : Response) (tunnelAddress : Nat) : Option Provisioning :=
  if r.nn19dt then
    r.tunnel.map fun teid => provisionMbs none none true [(tunnelAddress, teid)]
  else none

end FiveGLean.TS29244.Mbs
