/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29244.SessionProc
import FiveGLean.TS29244.Ie.Part2

/-!
# TS 29.244 clauses 5.27 to 5.30 and 5.32

IPUPS, downlink data delivery status, Reliable Data Service, Notify Start Pause
of Charging, quota exhaustion buffering and buffering at EAS relocation.
-/

namespace FiveGLean.TS29244.Buffering

/-! ## IPUPS (5.27) -/

/-- IPUPS applies to user plane traffic received over N9 across PLMNs when the
operator's policy says so. -/
def ipupsActive (policy n9 interPlmn : Bool) : Bool := policy && n9 && interPlmn

/-- Rules: packets at the local F-TEID are forwarded to the remote F-TEID; the
rest are dropped. -/
@[req "REQ-29244-5.27-003"]
def ipupsForward (rules : List (Nat × Nat)) (teid : Nat) : Option Nat :=
  (rules.find? (·.1 == teid)).map (·.2)

theorem ipups_drops_unmatched (rules : List (Nat × Nat)) (t : Nat)
    (h : ∀ r ∈ rules, r.1 ≠ t) : ipupsForward rules t = none := by
  have : rules.find? (·.1 == t) = none := List.find?_eq_none.2 (by simpa using h)
  simp [ipupsForward, this]

/-- A UPF configured for IPUPS says so at association setup (UUPSI). -/
def uupsi (configured : Bool) : Bool := configured

/-! ## Downlink data delivery status (5.28) -/

/-- Flags of the Apply Action of the FAR. -/
structure ApplyAction where
  buff : Bool := false
  drop : Bool := false
  forw : Bool := false
  bdpn : Bool := false
  ddpn : Bool := false
  deriving DecidableEq, Repr

/-- The BAR parameters for UPF buffering. -/
structure Bar where
  duration : Option Nat
  suggestedCount : Option Nat
  deriving DecidableEq, Repr

/-- The CP function may set these only for a UP function with the DDDS feature. -/
@[req "REQ-29244-5.28.1-003" "REQ-29244-5.28.1-004"]
def ddsAction (ddds buffered discarded : Bool) : Option ApplyAction :=
  if ddds then some { buff := true, bdpn := buffered, ddpn := discarded } else none

/-- With the DDDS feature the CP function may ask to drop directly and notify. -/
@[req "REQ-29244-5.28.1-008"]
def dropAndNotify (ddds : Bool) : Option ApplyAction :=
  if ddds then some { drop := true, ddpn := true } else none

/-- Status of a downlink packet. -/
inductive Status where
  | buffered
  | discarded
  | dropped
  deriving DecidableEq, Repr

/-- The Downlink Data Report of one PDR, with the status. -/
structure Report where
  pdr : Nat
  status : Status
  deriving DecidableEq, Repr

/-- The report for a packet of a service data flow, if the first of its kind. -/
@[req "REQ-29244-5.28.1-007"]
def onPacket (a : ApplyAction) (exceeded : Bool) (reported : List (Nat × Status)) (pdr : Nat) :
    Option Report :=
  let st : Option Status :=
    if a.drop && a.ddpn then some .dropped
    else if a.buff && a.ddpn && exceeded then some .discarded
    else if a.buff && a.bdpn then some .buffered
    else none
  match st with
  | some s => if reported.contains (pdr, s) then none else some ⟨pdr, s⟩
  | none => none

theorem onPacket_once (a : ApplyAction) (e : Bool) (r : List (Nat × Status)) (p : Nat)
    (x : Report) (h : onPacket a e r p = some x) : (x.pdr, x.status) ∉ r := by
  simp only [onPacket] at h
  split at h
  · split at h
    · cases h
    · rename_i hc
      cases h
      simpa using hc
  · cases h

/-- The DL Buffering Duration or the DL Buffering Suggested Packet Count of the BAR is exceeded
by the time or the number of packets buffered so far. -/
def bufferingExceeded (bar : Bar) (elapsed count : Nat) : Bool :=
  bar.duration.any (fun d => decide (d < elapsed)) ||
    bar.suggestedCount.any (fun n => decide (n < count))

/-- With BUFF and DDPN set and a BAR limit exceeded, the first discarded packet of a service data
flow is reported. -/
@[req "REQ-29244-5.28.1-006"]
theorem discarded_report (a : ApplyAction) (bar : Bar) (elapsed count : Nat)
    (reported : List (Nat × Status)) (pdr : Nat) (hb : a.buff = true) (hd : a.ddpn = true)
    (hdr : a.drop = false) (he : bufferingExceeded bar elapsed count = true)
    (hn : (pdr, Status.discarded) ∉ reported) :
    onPacket a (bufferingExceeded bar elapsed count) reported pdr = some ⟨pdr, .discarded⟩ := by
  simp [onPacket, hb, hd, hdr, he, hn]

/-! ## Reliable Data Service (5.29) -/

/-- RDS is used between the UE and the UP function for unstructured or non IP
sessions; the UE and UP function must support it. -/
def rdsRequest (nonIp ueRds upRds : Bool) : Bool := nonIp && ueRds && upRds

/-- The response flag, and then the PCO indication to the UE when enabled in the
configuration. -/
def rdsIndication (upAccepts configured : Bool) : Bool × Bool :=
  (upAccepts, upAccepts && configured)

/-! ## Notify Start Pause of Charging (5.30) -/

/-- Measurement state of one URR for pause of charging. -/
structure Urr where
  aspoc : Bool
  sspoc : Bool := false
  measuring : Bool := true
  deriving DecidableEq, Repr

/-- Which side sets which flag (SSPOC, ASPOC) when both CP and UP support NSPOC. SSPOC
also needs the peers to support it and a provisioned Dropped DL Traffic Threshold, and it is the
CP function's choice (`wanted`). -/
@[req "REQ-29244-5.30-002"]
def pauseFlags (cpNspoc upNspoc peersNspoc thresholdProvisioned wanted charging
    servingSide : Bool) : Bool × Bool :=
  (cpNspoc && upNspoc && peersNspoc && thresholdProvisioned && servingSide && wanted,
    cpNspoc && upNspoc && charging && !servingSide)

/-- The normal pause of charging procedures still apply. -/
def normalProceduresApply (_nspoc : Bool) : Bool := true

/-- Session level request flags. -/
structure SessionFlags where
  sumpc : Bool := false
  rumuc : Bool := false
  deriving DecidableEq, Repr

/-- Stop or resume all URRs with ASPOC, whatever their Inactive Measurement
flag. -/
def applySessionFlags (f : SessionFlags) (u : Urr) : Urr :=
  if !u.aspoc then u
  else if f.sumpc then { u with measuring := false }
  else if f.rumuc then { u with measuring := true }
  else u

/-- A URR with ASPOC created by a Create URR IE starts measuring unless both CIAM and INAM are
set, or SUMPC is set in the same message. -/
@[req "REQ-29244-5.30-009"]
def startsMeasuring (u : Urr) (ciam inam sumpc : Bool) : Urr :=
  if u.aspoc then { u with measuring := !(ciam && inam) && !sumpc } else u

/-- An update stops or resumes with INAM only when CIAM is set. -/
@[req "REQ-29244-5.30-010" "REQ-29244-5.30-011"]
def updateMeasurement (ciam inam : Bool) (u : Urr) : Urr :=
  if u.aspoc && ciam then { u with measuring := !inam } else u

theorem updateMeasurement_no_ciam (i : Bool) (u : Urr) : updateMeasurement false i u = u := by
  simp [updateMeasurement]

/-! ## Quota exhaustion and EAS relocation buffering (5.32.2, 5.32.3) -/

/-- At zero or exhausted quota with the quota action FAR set to buffer, packets
are buffered. -/
def bufferAtQuota (quoac farBuffers : Bool) (quota : Nat) : Bool :=
  quoac && farBuffers && quota == 0

/-- With UDBC the number of buffered packets, both directions, is bounded by the Suggested
Buffering Packet Count of the BAR. New instructions from the CP function, such as a new quota,
end the buffering. -/
@[req "REQ-29244-5.32.2-002" "REQ-29244-7.5.2.6-007" "REQ-29244-7.5.4.11-007"
  "REQ-29244-7.5.9.2-011"]
def bufferBounded {α : Type} (udbc newInstructions : Bool) (bar : Bar) (buffer : List α)
    (p : α) : List α :=
  if newInstructions || (udbc && bar.suggestedCount.any fun n => decide (n ≤ buffer.length))
  then buffer else buffer ++ [p]

/-- Uplink buffering at EAS relocation: UPBER, BUFF set, then FORW when done. -/
@[req "REQ-29244-5.32.3-002" "REQ-29244-5.32.3-003"]
def relocationAction (upber relocated : Bool) : Option ApplyAction :=
  if upber then some (if relocated then { forw := true } else { buff := true }) else none

/-! ## Procedures of the UP function -/

/-- The UP function handles a user plane packet: the IPUPS rules apply to it when IPUPS is
activated for it, the other forwarding rules otherwise. -/
def onUserPlane (policy n9 interPlmn : Bool) (ipupsRules : List (Nat × Nat))
    (other : Nat → Option Nat) (teid : Nat) : Option Nat :=
  if ipupsActive policy n9 interPlmn then ipupsForward ipupsRules teid else other teid

/-- The IPUPS rules apply to traffic received over N9 across PLMNs when the operator's policy
says so, and to no other traffic. -/
@[req "REQ-29244-5.27-001"]
theorem onUserPlane_ipups (policy n9 interPlmn : Bool) (rules : List (Nat × Nat))
    (other : Nat → Option Nat) (teid : Nat) :
    (policy = true → n9 = true → interPlmn = true →
      onUserPlane policy n9 interPlmn rules other teid = ipupsForward rules teid) ∧
    (policy = false ∨ n9 = false ∨ interPlmn = false →
      onUserPlane policy n9 interPlmn rules other teid = other teid) := by
  cases policy <;> cases n9 <;> cases interPlmn <;> simp [onUserPlane, ipupsActive]

/-- A downlink packet of a service data flow: the first one of a status is reported to the CP
function in a PFCP Session Report Request with Report Type DLDR identifying the PDR, and
remembered. -/
def reportDownlinkData (s : SessionProcState) (upSeid : Seid) (a : ApplyAction) (exceeded : Bool)
    (reported : List (Nat × Status)) (pdr : Nat) :
    Option (SessionReportReqMsg × SessionProcState × List (Nat × Status)) :=
  (onPacket a exceeded reported pdr).bind fun r =>
    (buildUpSessionReportReq s upSeid
      { reportKind := 1
        details := Ie.encodeVals Ie.pdrId.layout [some (.num r.pdr)] }).map
      fun m => (m.1, m.2, (r.pdr, r.status) :: reported)

theorem reportDownlinkData_of_onPacket (s : SessionProcState) (upSeid : Seid) (a : ApplyAction)
    (exceeded : Bool) (reported : List (Nat × Status)) (pdr : Nat) (st : Status)
    (ctx : SessionContext) (cp : FSeid) (hs : assocLookup s.sessions upSeid = some ctx)
    (hc : ctx.remoteFseid = some cp)
    (hp : onPacket a exceeded reported pdr = some ⟨pdr, st⟩) :
    ∃ m s', reportDownlinkData s upSeid a exceeded reported pdr =
        some (m, s', (pdr, st) :: reported) ∧
      Ie.ReportType.dldr.isSet [some (.bytes [UInt8.ofNat m.report.reportKind])] = true ∧
      m.report.details = Ie.encodeVals Ie.pdrId.layout [some (.num pdr)] := by
  simp only [reportDownlinkData, hp, Option.bind_some, buildUpSessionReportReq, hs, hc,
    Option.map_some]
  exact ⟨_, _, rfl,
    (by decide : Ie.ReportType.dldr.isSet [some (.bytes [UInt8.ofNat 1])] = true), rfl⟩

/-- With BUFF and BDPN set, the first buffered packet of the PDR is reported in a Session Report
Request identifying the PDR, and the following ones are not. -/
@[req "REQ-29244-5.28.1-005"]
theorem reportDownlinkData_buffered (s : SessionProcState) (upSeid : Seid) (a : ApplyAction)
    (reported : List (Nat × Status)) (pdr : Nat) (ctx : SessionContext) (cp : FSeid)
    (hs : assocLookup s.sessions upSeid = some ctx) (hc : ctx.remoteFseid = some cp)
    (hb : a.buff = true) (hd : a.bdpn = true) (hdr : a.drop = false)
    (hn : (pdr, Status.buffered) ∉ reported) :
    (∃ m s', reportDownlinkData s upSeid a false reported pdr =
        some (m, s', (pdr, .buffered) :: reported) ∧
      Ie.ReportType.dldr.isSet [some (.bytes [UInt8.ofNat m.report.reportKind])] = true ∧
      m.report.details = Ie.encodeVals Ie.pdrId.layout [some (.num pdr)]) ∧
    ∀ s', reportDownlinkData s' upSeid a false ((pdr, .buffered) :: reported) pdr = none := by
  refine ⟨reportDownlinkData_of_onPacket s upSeid a false reported pdr .buffered ctx cp hs hc
    (by simp [onPacket, hb, hd, hdr, hn]), fun s' => ?_⟩
  simp [reportDownlinkData, onPacket, hb, hd, hdr]

/-- With DROP and DDPN set, the first dropped packet of the PDR is reported in a Session Report
Request identifying the PDR, and the following ones are not. -/
@[req "REQ-29244-5.28.1-009"]
theorem reportDownlinkData_dropped (s : SessionProcState) (upSeid : Seid) (a : ApplyAction)
    (exceeded : Bool) (reported : List (Nat × Status)) (pdr : Nat) (ctx : SessionContext)
    (cp : FSeid) (hs : assocLookup s.sessions upSeid = some ctx) (hc : ctx.remoteFseid = some cp)
    (hdr : a.drop = true) (hd : a.ddpn = true) (hn : (pdr, Status.dropped) ∉ reported) :
    (∃ m s', reportDownlinkData s upSeid a exceeded reported pdr =
        some (m, s', (pdr, .dropped) :: reported) ∧
      Ie.ReportType.dldr.isSet [some (.bytes [UInt8.ofNat m.report.reportKind])] = true ∧
      m.report.details = Ie.encodeVals Ie.pdrId.layout [some (.num pdr)]) ∧
    ∀ s', reportDownlinkData s' upSeid a exceeded ((pdr, .dropped) :: reported) pdr = none := by
  refine ⟨reportDownlinkData_of_onPacket s upSeid a exceeded reported pdr .dropped ctx cp hs hc
    (by simp [onPacket, hdr, hd, hn]), fun s' => ?_⟩
  simp [reportDownlinkData, onPacket, hdr, hd]

/-- The UP function receives the session level request flags: they apply to every URR of the
session. -/
def handleSessionFlags (f : SessionFlags) (urrs : List Urr) : List Urr :=
  urrs.map (applySessionFlags f)

/-- SUMPC stops, and otherwise RUMUC resumes, the measurement of all the URRs with ASPOC,
whatever their Inactive Measurement flag; the other URRs are not changed. -/
@[req "REQ-29244-5.30-008"]
theorem handleSessionFlags_all (f : SessionFlags) (urrs : List Urr) :
    (f.sumpc = true → ∀ u ∈ handleSessionFlags f urrs, u.aspoc = true → u.measuring = false) ∧
    (f.sumpc = false → f.rumuc = true →
      ∀ u ∈ handleSessionFlags f urrs, u.aspoc = true → u.measuring = true) ∧
    (∀ u ∈ urrs, u.aspoc = false → u ∈ handleSessionFlags f urrs) := by
  refine ⟨fun hs u hu ha => ?_, fun hs hr u hu ha => ?_, fun u hu ha => ?_⟩
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
    cases hv : v.aspoc
    · simp [applySessionFlags, hv] at ha
    · simp [applySessionFlags, hv, hs]
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
    cases hv : v.aspoc
    · simp [applySessionFlags, hv] at ha
    · simp [applySessionFlags, hv, hs, hr]
  · exact List.mem_map.mpr ⟨u, hu, by simp [applySessionFlags, ha]⟩

/-- An uplink packet under a quota: it is buffered when the quota action says so and the quota
is zero, discarded at zero quota otherwise, and forwarded while quota remains. The result is the
buffer and whether the packet is forwarded. -/
def onUplinkPacket {α : Type} (quoac farBuffers : Bool) (quota : Nat) (buffer : List α) (p : α) :
    List α × Bool :=
  if bufferAtQuota quoac farBuffers quota then (buffer ++ [p], false)
  else (buffer, quota != 0)

/-- With QUOAC and a FAR ID for Quota Action set to buffer, an uplink packet is buffered and not
forwarded when the quota provisioned or remaining is zero. -/
@[req "REQ-29244-5.32.2-001"]
theorem onUplinkPacket_buffers {α : Type} (buffer : List α) (p : α) :
    onUplinkPacket true true 0 buffer p = (buffer ++ [p], false) := rfl

end FiveGLean.TS29244.Buffering
