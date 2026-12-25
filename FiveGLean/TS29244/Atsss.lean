/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Ie.Part9
import FiveGLean.TS29244.Provisioning
import FiveGLean.TS29244.SessionProc
import FiveGLean.TS29244.Ie.Part2
import FiveGLean.TS29244.Ie.Part6

/-!
# TS 29.244 clause 5.20: access traffic steering, switching and splitting

The SMF side builds the MAR and control information provisioning; the UPF side
keeps MPTCP and MPQUIC session entries, access availability and performance
measurement state.
-/

namespace FiveGLean.TS29244.Atsss

/-- Access types of a multi-access PDU session. -/
inductive Access where
  | threeGpp
  | non3Gpp
  deriving DecidableEq, Repr

/-- Where an access is connected. -/
inductive Core where
  | fiveGC
  | epc
  | epdg
  deriving DecidableEq, Repr

/-- Kinds of non-3GPP access network connected to 5GC. -/
inductive Non3GppNetwork where
  | untrusted
  | trusted
  | wireline
  deriving DecidableEq, Repr

/-- Steering functionalities. -/
inductive Steering where
  | mptcp
  | atsssLl
  | mpquicUdp
  | mpquicIp
  | mpquicE
  deriving DecidableEq, Repr

/-- The functionalities that run above UDP and use a QUIC proxy. -/
@[req "REQ-29244-5.20.1-010" "REQ-29244-5.20.1-011" "REQ-29244-5.20.1-012"]
def Steering.isMpquic : Steering → Bool
  | .mpquicUdp | .mpquicIp | .mpquicE => true
  | _ => false

/-- Access combinations a MA PDU session supports: the UE has to support the
combinations involving EPC or ePDG. -/
@[req "REQ-29244-5.20.1-003" "REQ-29244-5.20.1-004"]
def combinationAllowed (threeGpp non3Gpp : Core) (ueSupports : Bool) : Bool :=
  match threeGpp, non3Gpp with
  | .fiveGC, .fiveGC => true
  | .epc, .fiveGC => ueSupports
  | .fiveGC, .epdg => ueSupports
  | _, _ => false

/-- PDU session types relevant to steering. -/
inductive PduType where
  | ip
  | ethernet
  deriving DecidableEq, Repr

/-- Features the UPF sets in the UP Function Features IE. -/
structure Features where
  supported : List Steering
  redundantSteering : Bool
  deriving DecidableEq, Repr

/-- Whether a functionality may be used for a session type. -/
def usableFor : PduType → Steering → Bool
  | .ip, .mpquicE => false
  | .ip, _ => true
  | .ethernet, .atsssLl => true
  | .ethernet, .mpquicE => true
  | .ethernet, _ => false

/-- Per flow exactly one functionality is used; different flows of an IP session
may use different ones. -/
def flowAssignmentValid (t : PduType) (flows : List (Nat × Steering)) : Bool :=
  decide (flows.map (·.1)).Nodup && flows.all (fun f => usableFor t f.2)

/-- UPF selection for a MA PDU session. -/
def selectUpf (wanted : List Steering) (needRedundant : Bool) (ups : List Features) :
    Option Features :=
  ups.find? fun f => wanted.all f.supported.contains && (!needRedundant || f.redundantSteering)

theorem selectUpf_supports (wanted : List Steering) (r : Bool) (ups : List Features)
    (f : Features) (h : selectUpf wanted r ups = some f) :
    wanted.all f.supported.contains = true := by
  have := List.find?_some h
  simp only [Bool.and_eq_true] at this
  exact this.1

/-- A downlink PDR of the session. -/
structure DlPdr where
  gbr : Bool
  deriving DecidableEq, Repr

/-- Which downlink PDRs need a MAR: every non-GBR one, and GBR ones only with the
redundant steering mode. -/
def needsMar (redundant : Bool) (p : DlPdr) : Bool := !p.gbr || redundant

theorem needsMar_nonGbr (r : Bool) : needsMar r ⟨false⟩ = true := rfl

/-- The MAR is handled as the non-GBR or the GBR MAR of the provisioning clause. -/
def marKind (p : DlPdr) : String := if p.gbr then "gbr" else "non-gbr"

/-- A tunnel of the session: the access it serves and the interface. -/
inductive Interface where
  | n3n9
  | s5s8
  | s2b
  deriving DecidableEq, Repr

/-- The interface used towards an access. -/
def interfaceFor : Core → Interface
  | .fiveGC => .n3n9
  | .epc => .s5s8
  | .epdg => .s2b

/-- Uplink PDRs for the two tunnels: one per access, several towards EPC for
dedicated bearers. -/
def ulPdrs (non3GppBearers threeGppBearers : Nat) : List (Access × Nat) :=
  (List.range (max 1 threeGppBearers)).map (Access.threeGpp, ·) ++
  (List.range (max 1 non3GppBearers)).map (Access.non3Gpp, ·)

theorem ulPdrs_two : (ulPdrs 1 1).length = 2 := by decide

/-- A MAR refers to one FAR towards each access. -/
structure Mar where
  threeGppFar : Option Nat
  non3GppFar : Option Nat
  deriving DecidableEq, Repr

/-- The MAR of each DL PDR refers to one FAR towards the 5GC access and one towards the EPS
bearer its QoS flow is mapped to. MARs may share the 5GC FAR, and share the EPC FAR when their
QoS flows are mapped to the same bearer. -/
@[req "REQ-29244-5.20.1-029" "REQ-29244-5.20.1-028"]
def marsFor (pdrs : List Nat) (far5gcOf bearerOf farOfBearer : Nat → Nat) :
    List (Nat × Mar) :=
  pdrs.map fun p => (p, ⟨some (far5gcOf p), some (farOfBearer (bearerOf p))⟩)

/-- Control information the SMF sends at establishment or modification. -/
structure Control where
  mptcp : Bool := false
  mpquic : List Steering := []
  atsssLl : Bool := false
  pmfi : Bool := false
  pqpm : Bool := false
  qfis : List Nat := []
  deriving DecidableEq, Repr

/-- The SMF activates each functionality that the session needs. -/
@[req "REQ-29244-5.20.2.1-001" "REQ-29244-5.20.2A.1-001"]
def activate (needed : List Steering) : Control :=
  { mptcp := needed.contains .mptcp
    mpquic := needed.filter Steering.isMpquic
    atsssLl := needed.contains .atsssLl }

/-- MPQUIC control information is sent only for supported functionalities. -/
def mpquicControl (f : Features) (needed : List Steering) : List Steering :=
  needed.filter fun s => s.isMpquic && f.supported.contains s

theorem mpquicControl_supported (f : Features) (n : List Steering) :
    ∀ s ∈ mpquicControl f n, s ∈ f.supported := by
  intro s hs
  simp [mpquicControl] at hs
  exact hs.2.2

/-- PMF Control Information is added on request; per QoS flow measurement needs
the PQPM flag with its QFIs. -/
@[req "REQ-29244-5.20.2.2-002" "REQ-29244-5.20.3.1-002" "REQ-29244-5.20.3.1-003"
  "REQ-29244-5.20.3.1-004"]
def addPmf (c : Control) (pmf : Bool) (perFlowQfis : List Nat) : Control :=
  { c with pmfi := pmf, pqpm := pmf && !perFlowQfis.isEmpty, qfis := if pmf then perFlowQfis else [] }

theorem addPmf_pqpm (c : Control) (p : Bool) (q : List Nat) :
    (addPmf c p q).pqpm = true → (addPmf c p q).pmfi = true := by
  simp [addPmf]
  intro h _
  exact h

/-- A modification replaces the control information with the new values. -/
def modifyControl (_old new : Control) : Control := new

/-- The multipath applicable indication of an UL PDR. -/
structure MultipathApplicable where
  mtai : Bool
  mqai : Bool
  deriving DecidableEq, Repr

/-- UL PDRs of multipath traffic carry the indication. -/
def ulIndication (s : Steering) : MultipathApplicable :=
  ⟨s == .mptcp, s.isMpquic⟩

/-- Resources the UPF allocates and returns in the response. -/
structure Parameters where
  mptcpProxy : Option (Nat × Nat)
  mptcpLinkAddresses : List (Access × Nat)
  pmfAddress : Option (Nat × Nat)
  quicProxy : List (Steering × Nat × Nat)
  quicLinkAddresses : List (Access × Nat)
  deriving DecidableEq, Repr

/-- The UPF allocates what the control information asked for. -/
def allocate (c : Control) (address port : Nat) : Parameters :=
  { mptcpProxy := if c.mptcp then some (address, port) else none
    mptcpLinkAddresses :=
      if c.mptcp then [(.threeGpp, address), (.non3Gpp, address + 1)] else []
    pmfAddress := if c.pmfi || c.atsssLl then some (address, port + 1) else none
    quicProxy := c.mpquic.map fun s => (s, address, port + 2)
    quicLinkAddresses :=
      if c.mpquic.isEmpty then [] else [(.threeGpp, address + 2), (.non3Gpp, address + 3)] }

/-- The response returns MPQUIC parameters for what was requested. -/
theorem allocate_quic (c : Control) (a p : Nat) :
    (allocate c a p).quicProxy.map (·.1) = c.mpquic := by
  simp [allocate, Function.comp_def]

/-- Per access ports or MAC addresses: a default pair, plus a pair per QFI when
per flow measurement is requested. -/
def performancePorts (c : Control) (base : Nat) : List (Option Nat × Nat × Nat) :=
  if !c.pmfi then []
  else (none, base, base + 1) ::
    (if c.pqpm then c.qfis.map (fun q => (some q, base + 2 * q + 2, base + 2 * q + 3)) else [])

/-- RTT measurement without PMF is preferred for the smallest delay mode when the
UE cannot measure and the UPF can without PMF. -/
def usePmfRtt (smallestDelay ueRtt upfWithoutPmf : Bool) : Bool :=
  !(smallestDelay && !ueRtt && upfWithoutPmf)

/-- The redundant mode is not set with ATSSS-LL. -/
def steeringModeValid (s : Steering) (redundant : Bool) : Bool := !(redundant && s == .atsssLl)

/-! ## MPTCP and MPQUIC sessions (5.20.2.3, 5.20.2A.3) -/

/-- An address and port. -/
abbrev Endpoint := Nat × Nat

/-- What the proxy stores for a multipath TCP connection. -/
structure MptcpEntry where
  linkAddresses : List (Access × Endpoint)
  ueAddress : Option Endpoint
  n6Address : Option Endpoint
  remote : Endpoint
  deriving DecidableEq, Repr

/-- The proxy creates the entry with the remote host and either the UE address or
an N6 routable one. -/
@[req "REQ-29244-5.20.2.3-003" "REQ-29244-5.20.2.3-004"
  "REQ-29244-5.20.2.3-005"]
def mptcpEntry (links : List (Access × Endpoint)) (ue : Endpoint) (n6 : Option Endpoint)
    (remote : Endpoint) : MptcpEntry :=
  { linkAddresses := links
    ueAddress := if n6.isNone then some ue else none
    n6Address := n6
    remote := remote }

theorem mptcpEntry_one_source (l : List (Access × Endpoint)) (ue : Endpoint)
    (n6 : Option Endpoint) (r : Endpoint) :
    (mptcpEntry l ue n6 r).ueAddress.isSome ≠ (mptcpEntry l ue n6 r).n6Address.isSome := by
  cases n6 <;> simp [mptcpEntry]

/-- An IP packet as far as translation is concerned. -/
structure Packet where
  src : Endpoint
  dst : Endpoint
  deriving DecidableEq, Repr

/-- The proxy rewrites the addresses of a detected uplink packet. -/
def translateUplink (e : MptcpEntry) (p : Packet) : Packet :=
  { src := e.n6Address.getD (e.ueAddress.getD p.src), dst := e.remote }

/-- The proxy translates a detected MPTCP packet, uplink or downlink, with the stored session
entry. A downlink packet goes from the proxy to the multipath address of the access that
steering chose; there is no translation when the entry has no address for that access. -/
@[req "REQ-29244-5.20.2.4-002" "REQ-29244-5.20.2.3-007"]
def translate (e : MptcpEntry) (proxy : Endpoint) (via : Access) (uplink : Bool) (p : Packet) :
    Option Packet :=
  if uplink then some (translateUplink e p)
  else (e.linkAddresses.lookup via).map fun l => { src := proxy, dst := l }

/-- Uplink detection from the PDR indication, or by address when the
implementation chooses. -/
def detectUplink (indication byAddress : Bool) : Bool := indication || byAddress

/-- Downlink detection from the MAR steering functionality or the destination. -/
def detectDownlink (marSteering : Option Steering) (s : Steering) (destinationKnown : Bool) : Bool :=
  marSteering == some s || destinationKnown

/-- What the proxy stores for a multipath QUIC connection. -/
structure MpquicEntry where
  linkAddresses : List (Access × Endpoint)
  proxy : Endpoint
  source : Endpoint
  remote : Option Endpoint
  qfi : Nat
  deriving DecidableEq, Repr

/-- The source endpoint is the UE's routable address, or a routable N6 address
paired with the non routable one; the remote endpoint comes from the HTTP Connect
request for MPQUIC-UDP. -/
@[req "REQ-29244-5.20.2A.3-006" "REQ-29244-5.20.2A.3-003" "REQ-29244-5.20.2A.3-004"]
def mpquicEntry (threeGpp non3Gpp proxy ue : Endpoint)
    (n6 : Option Endpoint) (connect : Option Endpoint) (s : Steering) (qfi : Nat) : MpquicEntry :=
  { linkAddresses := [(.threeGpp, threeGpp), (.non3Gpp, non3Gpp)], proxy := proxy,
    source := n6.getD ue
    remote := if s == .mpquicUdp then connect else none, qfi := qfi }

/-- The stored entry is used to forward in both directions. -/
def forwardDownlink (e : MpquicEntry) (a : Access) : Option Endpoint :=
  (e.linkAddresses.find? (·.1 == a)).map (·.2)

/-- IP version of the header the UPF adds: that of the connection's link specific
address. -/
def headerVersion (connectionIsV6 : Bool) : Nat := if connectionIsV6 then 6 else 4

/-- Downlink traffic of a QoS flow goes on the connection of that flow. -/
@[req "REQ-29244-5.20.2A.4-002"]
def connectionFor (entries : List MpquicEntry) (qfi : Nat) : Option MpquicEntry :=
  entries.find? (·.qfi == qfi)

theorem connectionFor_qfi (es : List MpquicEntry) (q : Nat) (e : MpquicEntry)
    (h : connectionFor es q = some e) : e.qfi = q := by
  have := List.find?_some h
  simpa using this

/-- Proxy types in the MPQUIC IP Address Information IE. -/
inductive ProxyType where
  | ip
  | udp
  | both
  deriving DecidableEq, Repr

/-- The proxy types of the MPQUIC IP Address Information IEs: when both MPQUIC-IP and MPQUIC-UDP
are used, one common IE or one per type, as the UP function chooses. -/
def proxyInfos (used : List Steering) (common : Bool) : List ProxyType :=
  match used.contains .mpquicIp, used.contains .mpquicUdp with
  | true, true => if common then [.both] else [.ip, .udp]
  | true, false => [.ip]
  | false, true => [.udp]
  | false, false => []

/-- The MPQUIC Address Information IEs that the UP function returns to the SMF: one for both
proxy types, or one for each, every IE indicating its type by the MPQUIC Proxy Type. `code` is
the value of that field, which TS 24.193 clause 6.1.4 gives. -/
@[req "REQ-29244-5.20.2A.2-005" "REQ-29244-5.20.2A.2-006" "REQ-29244-5.20.2A.2-007"]
def proxyAddressIes (used : List Steering) (common hasV4 hasV6 : Bool) (code port : ProxyType → Nat)
    (v4 v6 : ProxyType → List UInt8) : List Ie.Env :=
  (proxyInfos used common).map fun t =>
    Ie.upfMpquicAddressInfo hasV4 hasV6 (code t) (port t) (v4 t) (v6 t)

/-- The link specific addresses are shared by MPQUIC-IP and MPQUIC-UDP. -/
def linkAddressesFor (pair : Endpoint × Endpoint) (_t : ProxyType) : Endpoint × Endpoint := pair

/-- IP address families of an address set. -/
structure Families where
  v4 : Bool
  v6 : Bool
  deriving DecidableEq, Repr

/-- Both families for an IPv4v6 session (shall) and for Ethernet with MPQUIC-E
(should). -/
def proxyFamiliesIp (v4 v6 : Bool) : Families := ⟨v4, v6⟩

/-- MPQUIC-E allocates both families. -/
def proxyFamiliesEthernet (upfSupportsE : Bool) : Families := ⟨upfSupportsE, upfSupportsE⟩

/-! ## Access availability (5.20.4.2, 5.20.5) -/

/-- Access availability known to the UPF. -/
structure Availability where
  threeGpp : Bool := true
  non3Gpp : Bool := true
  deriving DecidableEq, Repr

/-- Update the availability of one access. -/
def Availability.set (a : Availability) : Access → Bool → Availability
  | .threeGpp, v => { a with threeGpp := v }
  | .non3Gpp, v => { a with non3Gpp := v }

/-- Availability of one access. -/
def Availability.get (a : Availability) : Access → Bool
  | .threeGpp => a.threeGpp
  | .non3Gpp => a.non3Gpp

/-- A change of availability is reported when the SMF asked for it. -/
def accessReport (instructed : Bool) (a : Availability) (x : Access) (v : Bool) :
    Option (Access × Bool) :=
  if instructed && a.get x != v then some (x, v) else none

/-- Permanent loss removes the forwarding information of the access; gaining an
access adds it. -/
def updateMar (m : Mar) : Access → Option Nat → Mar
  | .threeGpp, f => { m with threeGppFar := f }
  | .non3Gpp, f => { m with non3GppFar := f }

/-- The FAR the UPF uses towards an access: none once removed or unavailable. -/
def dlFar (m : Mar) (a : Availability) (x : Access) : Option Nat :=
  if a.get x then (match x with | .threeGpp => m.threeGppFar | .non3Gpp => m.non3GppFar) else none

theorem dlFar_removed (m : Mar) (a : Availability) :
    dlFar (updateMar m .threeGpp none) a .threeGpp = none := by
  simp [dlFar, updateMar]

theorem dlFar_unavailable (m : Mar) (a : Availability) (x : Access) :
    dlFar m (a.set x false) x = none := by
  cases x <;> simp [dlFar, Availability.set, Availability.get]

/-- The SMF tells the UPF about transient loss and recovery. -/
def availabilityInfo (a : Availability) (x : Access) (v : Bool) : Availability := a.set x v

/-- A PMF access available or unavailable report from the UE updates the same availability. -/
def pmfAccessReport (a : Availability) (x : Access) (v : Bool) : Availability := a.set x v

/-- After a transient loss the UPF sends no downlink traffic on the access, until the SMF or a
PMF report of the UE says that it is available again. -/
@[req "REQ-29244-5.20.5-007"]
theorem dlFar_until_available (m : Mar) (a : Availability) (x : Access) :
    dlFar m (availabilityInfo a x false) x = none ∧
      dlFar m (availabilityInfo (availabilityInfo a x false) x true) x = dlFar m (a.set x true) x ∧
      dlFar m (pmfAccessReport (availabilityInfo a x false) x true) x =
        dlFar m (a.set x true) x := by
  cases x <;> simp [dlFar, availabilityInfo, pmfAccessReport, Availability.set, Availability.get]

/-! ## Performance measurement (5.20.6) -/

/-- Measurements per QoS flow. -/
inductive Measurement where
  | rtt
  | packetLoss
  deriving DecidableEq, Repr

/-- What the UPF learned about PMFP from the UE. -/
structure Pmf where
  qfi : Option Nat := none
  ueAddress : Option Endpoint := none
  provisioned : Nat × Nat := (50, 50)
  assisted : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-- An uplink PMFP message teaches the QoS flow and the UE's address. -/
def learn (s : Pmf) (qfi : Nat) (from_ : Endpoint) : Pmf :=
  { s with qfi := some qfi, ueAddress := some from_ }

/-- With the Load-Balancing steering mode and the UE Assistance Indicator of the MAR, the UPF
may apply the split of the UE assistance data. The provisioned split is kept. -/
@[req "REQ-29244-5.20.6-006"]
def assist (m : Provisioning.Mar) (apply : Bool) (s : Pmf) (data : Nat × Nat) : Pmf :=
  if m.mode == .loadBalancing && m.ueAssistance && apply then { s with assisted := some data }
  else s

/-- The UE terminates the assistance mode (PMF-UAT). -/
def endAssistance (s : Pmf) : Pmf := { s with assisted := none }

/-- The split the UPF applies. -/
def Pmf.split (s : Pmf) : Nat × Nat := s.assisted.getD s.provisioned

/-- The split provisioned by the SMF is stored while the assistance data is applied, and applies
again when the UE terminates the assistance mode. -/
@[req "REQ-29244-5.20.6-007"]
theorem assist_terminate (m : Provisioning.Mar) (apply : Bool) (s : Pmf) (data : Nat × Nat) :
    (assist m apply s data).provisioned = s.provisioned ∧
      (endAssistance (assist m apply s data)).split = s.provisioned := by
  unfold assist endAssistance Pmf.split
  split <;> exact ⟨rfl, rfl⟩

/-- Traffic duplication suspension and resumption requests. -/
def duplicationRequest (redundant congested : Bool) : Option Bool :=
  if redundant then some congested else none

/-- MPTCP, ATSSS-LL and MPQUIC control information are present exactly when the session needs
the functionality. -/
theorem activate_presence (needed : List Steering) :
    ((activate needed).mptcp = true ↔ Steering.mptcp ∈ needed) ∧
      ((activate needed).atsssLl = true ↔ Steering.atsssLl ∈ needed) ∧
      ((activate needed).mpquic ≠ [] ↔ ∃ s ∈ needed, s.isMpquic = true) := by
  simp [activate, List.filter_eq_nil_iff]

/-- PMF control information is present when the session needs the PMF functionality. -/
theorem addPmf_presence (c : Control) (qfis : List Nat) : (addPmf c true qfis).pmfi = true := rfl

/-- The response carries MPTCP, PMF and MPQUIC address information when the request asked for
the functionality and the UPF allocated it. -/
@[req "REQ-29244-7.5.3.7-002" "REQ-29244-7.5.3.7-004" "REQ-29244-7.5.3.7-006"]
theorem allocate_presence (c : Control) (address port : Nat) :
    (allocate c address port).mptcpProxy.isSome = c.mptcp ∧
      (c.pmfi = true → (allocate c address port).pmfAddress.isSome = true) ∧
      (c.mpquic ≠ [] → (allocate c address port).quicProxy ≠ []) := by
  cases h : c.mptcp <;> simp +contextual [allocate, h]

/-- The ATSSS control information sent for a session: present only for an MA PDU session that
requires a steering functionality or the PMF. MPQUIC functionalities are activated only when the
UP function indicates support of them. -/
def provideAtsss (f : Features) (maPdu : Bool) (needed : List Steering) (pmf : Bool)
    (perFlowQfis : List Nat) : Option Control :=
  if maPdu && (!needed.isEmpty || pmf) then
    some { addPmf (activate needed) pmf perFlowQfis with mpquic := mpquicControl f needed }
  else none

/-- For an MA PDU session, the MPTCP, ATSSS-LL and MPQUIC control information is present
when the functionality is required, for MPQUIC if the UP function supports it. -/
@[req "REQ-29244-7.5.2.10-002" "REQ-29244-7.5.2.10-003" "REQ-29244-7.5.2.10-005"]
theorem provideAtsss_presence (f : Features) (needed : List Steering) (pmf : Bool)
    (qfis : List Nat) :
    (Steering.mptcp ∈ needed →
      ∃ c, provideAtsss f true needed pmf qfis = some c ∧ c.mptcp = true) ∧
    (Steering.atsssLl ∈ needed →
      ∃ c, provideAtsss f true needed pmf qfis = some c ∧ c.atsssLl = true) ∧
    (∀ s ∈ needed, s.isMpquic = true → s ∈ f.supported →
      ∃ c, provideAtsss f true needed pmf qfis = some c ∧ s ∈ c.mpquic) := by
  have h : ∀ s ∈ needed, provideAtsss f true needed pmf qfis =
      some { addPmf (activate needed) pmf qfis with mpquic := mpquicControl f needed } := by
    intro s hs
    have : needed.isEmpty = false := by
      cases needed
      · simp at hs
      · rfl
    simp [provideAtsss, this]
  refine ⟨fun hs => ⟨_, h _ hs, ?_⟩, fun hs => ⟨_, h _ hs, ?_⟩,
    fun s hs hq hf => ⟨_, h _ hs, ?_⟩⟩
  · simp [addPmf, activate, hs]
  · simp [addPmf, activate, hs]
  · simp [mpquicControl, hs, hq, hf]

/-- One session may activate MPTCP and the supported MPQUIC functionalities together, with or
without the PMF. -/
@[req "REQ-29244-5.20.2.2-004" "REQ-29244-5.20.2A.2-002" "REQ-29244-5.20.2A.2-004"]
theorem provideAtsss_together (f : Features) (needed : List Steering) (pmf : Bool)
    (qfis : List Nat) (s : Steering) (hm : Steering.mptcp ∈ needed) (hs : s ∈ needed)
    (hq : s.isMpquic = true) (hf : s ∈ f.supported) :
    ∃ c, provideAtsss f true needed pmf qfis = some c ∧ c.mptcp = true ∧ s ∈ c.mpquic ∧
      c.pmfi = pmf := by
  have : needed.isEmpty = false := by
    cases needed
    · simp at hm
    · rfl
  refine ⟨{ addPmf (activate needed) pmf qfis with mpquic := mpquicControl f needed }, ?_, ?_, ?_,
    rfl⟩
  · simp [provideAtsss, this]
  · simp [addPmf, activate, hm]
  · simp [mpquicControl, hs, hq, hf]

/-- For an MA PDU session, the PMF control information is present when the PMF is required. -/
@[req "REQ-29244-7.5.2.10-004"]
theorem provideAtsss_pmf_presence (f : Features) (needed : List Steering) (qfis : List Nat) :
    ∃ c, provideAtsss f true needed true qfis = some c ∧ c.pmfi = true := by
  simp [provideAtsss, addPmf]

/-! ## Setting up a MA PDU session (5.20.1) -/

/-- A packet flow of the session, the steering functionality the SMF chose for it and the
kind of traffic of its downlink PDR. -/
structure MaFlow where
  flow : Nat
  steering : Steering
  gbr : Bool
  /-- The Steering Mode is "Redundant". -/
  redundant : Bool
  deriving DecidableEq, Repr

/-- What the SMF knows about the MA PDU session it establishes. -/
structure MaSession where
  pduType : PduType
  threeGppCore : Core
  non3GppCore : Core
  ueSupports : Bool
  flows : List MaFlow
  non3GppBearers : Nat := 1
  threeGppBearers : Nat := 1
  deriving Repr

/-- What the downlink PDR of a flow is associated with. -/
inductive DlRule where
  /-- A MAR holding the FARs towards the accesses. -/
  | mar
  /-- A DL FAR, without a MAR. -/
  | far
  deriving DecidableEq, Repr

/-- The rules of the PFCP Session Establishment Request to the PSA UPF. -/
structure MaRequest where
  upf : Features
  ulPdrs : List (Access × Nat)
  dlRules : List (MaFlow × DlRule)
  tunnels : List (Access × Interface)
  deriving Repr

/-- Whether the SMF may establish the session: the access combination is supported, each
packet flow has one usable functionality and no Steering Mode is excluded. -/
def MaSession.allowed (s : MaSession) : Bool :=
  combinationAllowed s.threeGppCore s.non3GppCore s.ueSupports && !s.flows.isEmpty &&
    flowAssignmentValid s.pduType (s.flows.map fun f => (f.flow, f.steering)) &&
    s.flows.all fun f => steeringModeValid f.steering f.redundant

/-- The rule of the downlink PDR of a flow. -/
def dlRuleOf (f : MaFlow) : MaFlow × DlRule :=
  (f, if needsMar f.redundant ⟨f.gbr⟩ then .mar else .far)

/-- The SMF establishes the PFCP session of a MA PDU session on one of the candidate PSA
UPFs. -/
def establishMa (s : MaSession) (ups : List Features) : Option MaRequest :=
  if s.allowed then
    (selectUpf (s.flows.map (·.steering)) (s.flows.any (·.redundant)) ups).map fun u =>
      { upf := u
        ulPdrs := Atsss.ulPdrs s.non3GppBearers s.threeGppBearers
        dlRules := s.flows.map dlRuleOf
        tunnels := [(.threeGpp, interfaceFor s.threeGppCore),
          (.non3Gpp, interfaceFor s.non3GppCore)] }
  else none

/-- What an accepted request is made of. -/
theorem establishMa_some (s : MaSession) (ups : List Features) (r : MaRequest)
    (h : establishMa s ups = some r) :
    s.allowed = true ∧
      selectUpf (s.flows.map (·.steering)) (s.flows.any (·.redundant)) ups = some r.upf ∧
      r.ulPdrs = Atsss.ulPdrs s.non3GppBearers s.threeGppBearers ∧
      r.dlRules = s.flows.map dlRuleOf ∧
      r.tunnels = [(.threeGpp, interfaceFor s.threeGppCore),
        (.non3Gpp, interfaceFor s.non3GppCore)] := by
  unfold establishMa at h
  split at h
  · rename_i ha
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨ha, hu, rfl, rfl, rfl⟩
  · simp at h

theorem MaSession.allowed_parts (s : MaSession) (h : s.allowed = true) :
    combinationAllowed s.threeGppCore s.non3GppCore s.ueSupports = true ∧ s.flows ≠ [] ∧
      (s.flows.map (·.flow)).Nodup ∧ (∀ f ∈ s.flows, usableFor s.pduType f.steering = true) ∧
      ∀ f ∈ s.flows, steeringModeValid f.steering f.redundant = true := by
  simp only [MaSession.allowed, flowAssignmentValid, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, List.all_eq_true, List.map_map, List.forall_mem_map] at h
  obtain ⟨⟨⟨hc, he⟩, hn, hu⟩, hs⟩ := h
  refine ⟨hc, ?_, ?_, hu, hs⟩
  · intro hnil
    simp [hnil] at he
  · simpa [Function.comp_def] using hn

/-- 3GPP access on 5GC with non-3GPP access on ePDG/EPC is served only when the UE supports
it; then the non-3GPP access uses the S2b-U tunnel, and such a session is established. -/
@[req "REQ-29244-5.20.1-005"]
theorem establishMa_epdg (s : MaSession) (ups : List Features)
    (h3 : s.threeGppCore = .fiveGC) (hn : s.non3GppCore = .epdg) :
    (s.ueSupports = false → establishMa s ups = none) ∧
      (∀ r, establishMa s ups = some r →
        s.ueSupports = true ∧ r.tunnels = [(.threeGpp, .n3n9), (.non3Gpp, .s2b)]) ∧
      (establishMa ⟨.ip, .fiveGC, .epdg, true, [⟨0, .mptcp, false, false⟩], 1, 1⟩
        [⟨[.mptcp], false⟩]).isSome = true := by
  have key : ∀ r, establishMa s ups = some r → s.ueSupports = true := by
    intro r h
    have hc := (s.allowed_parts (establishMa_some s ups r h).1).1
    simpa [h3, hn, combinationAllowed] using hc
  refine ⟨fun hf => ?_, fun r h => ⟨key r h, ?_⟩, by decide⟩
  · cases h : establishMa s ups with
    | none => rfl
    | some r => simp [key r h] at hf
  · rw [(establishMa_some s ups r h).2.2.2.2, h3, hn]
    rfl

/-- The tunnels run over N3/N9 towards 5GC, over S5-U/S8-U towards EPC and over S2b-U
towards the ePDG. -/
@[req "REQ-29244-5.20.1-026"]
theorem establishMa_tunnels (s : MaSession) (ups : List Features) (r : MaRequest)
    (h : establishMa s ups = some r) :
    (s.threeGppCore = .epc → r.tunnels = [(.threeGpp, .s5s8), (.non3Gpp, .n3n9)]) ∧
      (s.non3GppCore = .epdg → r.tunnels = [(.threeGpp, .n3n9), (.non3Gpp, .s2b)]) := by
  obtain ⟨ha, _, _, _, ht⟩ := establishMa_some s ups r h
  have hc := (s.allowed_parts ha).1
  constructor <;> intro hx <;> rw [ht] <;>
    cases h3 : s.threeGppCore <;> cases hn : s.non3GppCore <;>
    simp_all [combinationAllowed, interfaceFor]

/-- The UP function allocates one uplink CN tunnel per uplink PDR, from the identifier
`base` on. -/
def allocateUlTunnels (base : Nat) (pdrs : List (Access × Nat)) :
    List ((Access × Nat) × Nat) :=
  pdrs.zip (List.range' base pdrs.length)

/-- The request has uplink PDRs for both accesses, exactly one each without dedicated
bearers, and the UP function allocates a distinct tunnel to each of them. -/
@[req "REQ-29244-5.20.1-023"]
theorem establishMa_ulPdrs (s : MaSession) (ups : List Features) (r : MaRequest)
    (h : establishMa s ups = some r) (base : Nat) :
    (∀ a : Access, ∃ b, (a, b) ∈ r.ulPdrs) ∧
      (s.threeGppBearers = 1 → s.non3GppBearers = 1 →
        r.ulPdrs = [(.threeGpp, 0), (.non3Gpp, 0)]) ∧
      (allocateUlTunnels base r.ulPdrs).map (·.1) = r.ulPdrs ∧
      ((allocateUlTunnels base r.ulPdrs).map (·.2)).Nodup := by
  rw [(establishMa_some s ups r h).2.2.1]
  refine ⟨fun a => ⟨0, ?_⟩, fun h3 hn => ?_, ?_, ?_⟩
  · have h0 : ∀ n : Nat, 0 ∈ List.range (max 1 n) := fun n => List.mem_range.mpr (by omega)
    cases a
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨0, h0 _, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨0, h0 _, rfl⟩)
  · rw [h3, hn]
    rfl
  · exact List.map_fst_zip (by simp)
  · unfold allocateUlTunnels
    rw [List.map_snd_zip (by simp)]
    exact List.nodup_range'

/-- Every downlink PDR with non-GBR traffic gets a MAR, one per PDR. -/
@[req "REQ-29244-5.20.1-018"]
theorem establishMa_nonGbr (s : MaSession) (ups : List Features) (r : MaRequest)
    (h : establishMa s ups = some r) :
    r.dlRules.map (·.1) = s.flows ∧ ∀ f ∈ s.flows, f.gbr = false → (f, .mar) ∈ r.dlRules := by
  rw [(establishMa_some s ups r h).2.2.2.1]
  refine ⟨by simp [dlRuleOf, Function.comp_def], fun f hf hg => ?_⟩
  exact List.mem_map.mpr ⟨f, hf, by simp [dlRuleOf, needsMar, hg]⟩

/-- A downlink PDR with GBR traffic using the Redundant steering mode is associated with a
MAR. -/
@[req "REQ-29244-5.20.1-020" "REQ-29244-5.20.4.1-001"]
theorem establishMa_gbr_redundant (s : MaSession) (ups : List Features) (r : MaRequest)
    (h : establishMa s ups = some r) (f : MaFlow) (hf : f ∈ s.flows) (_hg : f.gbr = true)
    (hr : f.redundant = true) : (f, .mar) ∈ r.dlRules := by
  rw [(establishMa_some s ups r h).2.2.2.1]
  exact List.mem_map.mpr ⟨f, hf, by simp [dlRuleOf, needsMar, hr]⟩

/-- A downlink PDR with GBR traffic not using the Redundant steering mode is associated with a
DL FAR and no MAR. -/
@[req "REQ-29244-5.20.4.1-002"]
theorem establishMa_gbr_far (s : MaSession) (ups : List Features) (r : MaRequest)
    (h : establishMa s ups = some r) (f : MaFlow) (hf : f ∈ s.flows) (hg : f.gbr = true)
    (hr : f.redundant = false) : (f, .far) ∈ r.dlRules ∧ (f, .mar) ∉ r.dlRules := by
  rw [(establishMa_some s ups r h).2.2.2.1]
  refine ⟨List.mem_map.mpr ⟨f, hf, by simp [dlRuleOf, needsMar, hg, hr]⟩, fun hm => ?_⟩
  obtain ⟨g, _, he⟩ := List.mem_map.mp hm
  obtain ⟨hgf, hrule⟩ := Prod.ext_iff.mp he
  simp only [dlRuleOf] at hgf hrule
  subst hgf
  simp [needsMar, hg, hr] at hrule

/-- Elements of a list with distinct keys are equal when their keys are. -/
theorem eq_of_nodup_keys {α β : Type} (g : α → β) :
    ∀ l : List α, (l.map g).Nodup → ∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b
  | [], _, _, ha, _, _, _ => by simp at ha
  | _ :: l, h, a, ha, b, hb, he => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
    · rw [ha', hb']
    · exact absurd (List.mem_map.mpr ⟨b, hb', by rw [← he, ha']⟩) h.1
    · exact absurd (List.mem_map.mpr ⟨a, ha', by rw [he, hb']⟩) h.1
    · exact eq_of_nodup_keys g l h.2 a ha' b hb' he

/-- Different packet flows of an IP session may use different functionalities at the same
time, but a flow has only one. -/
@[req "REQ-29244-5.20.1-014"]
theorem establishMa_one_per_flow (s : MaSession) (ups : List Features) (r : MaRequest)
    (h : establishMa s ups = some r) :
    (∀ f ∈ s.flows, ∀ g ∈ s.flows, f.flow = g.flow → f.steering = g.steering) ∧
      (establishMa ⟨.ip, .fiveGC, .fiveGC, true,
        [⟨0, .mptcp, false, false⟩, ⟨1, .atsssLl, false, false⟩], 1, 1⟩
        [⟨[.mptcp, .atsssLl], false⟩]).isSome = true := by
  have hn := (s.allowed_parts (establishMa_some s ups r h).1).2.2.1
  refine ⟨fun f hf g hg he => ?_, by decide⟩
  rw [eq_of_nodup_keys _ _ hn f hf g hg he]

/-- An Ethernet MA PDU session uses ATSSS-LL or MPQUIC-E only. -/
@[req "REQ-29244-5.20.1-015"]
theorem establishMa_ethernet (s : MaSession) (ups : List Features) (r : MaRequest)
    (h : establishMa s ups = some r) (he : s.pduType = .ethernet) :
    ∀ f ∈ s.flows, f.steering = .atsssLl ∨ f.steering = .mpquicE := by
  intro f hf
  have hu := (s.allowed_parts (establishMa_some s ups r h).1).2.2.2.1 f hf
  rw [he] at hu
  cases hs : f.steering <;> simp_all [usableFor]

/-- MPQUIC-UDP and MPQUIC-IP are applied only to IP MA PDU sessions. -/
@[req "REQ-29244-5.20.2A.1-002"]
theorem establishMa_mpquicIp (s : MaSession) (ups : List Features) (r : MaRequest)
    (h : establishMa s ups = some r) (f : MaFlow) (hf : f ∈ s.flows)
    (hq : f.steering = .mpquicUdp ∨ f.steering = .mpquicIp) : s.pduType = .ip := by
  have hu := (s.allowed_parts (establishMa_some s ups r h).1).2.2.2.1 f hf
  cases ht : s.pduType
  · rfl
  · rcases hq with hq | hq <;> simp [ht, hq, usableFor] at hu

/-- MPQUIC-E is applied only to Ethernet MA PDU sessions. -/
@[req "REQ-29244-5.20.2A.1-003"]
theorem establishMa_mpquicE (s : MaSession) (ups : List Features) (r : MaRequest)
    (h : establishMa s ups = some r) (f : MaFlow) (hf : f ∈ s.flows)
    (hq : f.steering = .mpquicE) : s.pduType = .ethernet := by
  have hu := (s.allowed_parts (establishMa_some s ups r h).1).2.2.2.1 f hf
  cases ht : s.pduType
  · simp [ht, hq, usableFor] at hu
  · rfl

/-- The SMF does not set the Steering Mode "Redundant" for a flow steered by ATSSS-LL. -/
@[req "REQ-29244-5.20.3.1-009"]
theorem establishMa_atsssLl (s : MaSession) (ups : List Features) (r : MaRequest)
    (h : establishMa s ups = some r) :
    ∀ p ∈ r.dlRules, p.1.steering = .atsssLl → p.1.redundant = false := by
  obtain ⟨ha, _, _, hd, _⟩ := establishMa_some s ups r h
  rw [hd]
  intro p hp hs
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
  have hv := (s.allowed_parts ha).2.2.2.2 f hf
  simp only [dlRuleOf] at hs ⊢
  simpa [steeringModeValid, hs] using hv

/-- The SMF selects a PSA UPF supporting the ATSSS functionalities of the session and, if a
flow needs it, the Redundant steering mode; it establishes the session when such a UPF is
among the candidates. -/
@[req "REQ-29244-5.20.1-017"]
theorem establishMa_upf (s : MaSession) (ups : List Features) :
    (∀ r, establishMa s ups = some r →
      r.upf ∈ ups ∧ r.upf.supported ≠ [] ∧ (∀ f ∈ s.flows, f.steering ∈ r.upf.supported) ∧
        ((∃ f ∈ s.flows, f.redundant = true) → r.upf.redundantSteering = true)) ∧
      (s.allowed = true → ∀ u ∈ ups, (∀ f ∈ s.flows, f.steering ∈ u.supported) →
        u.redundantSteering = true → (establishMa s ups).isSome = true) := by
  constructor
  · intro r h
    obtain ⟨ha, hsel, _⟩ := establishMa_some s ups r h
    have hm := List.mem_of_find?_eq_some hsel
    have hp := List.find?_some hsel
    simp only [Bool.and_eq_true, List.all_eq_true, List.forall_mem_map, List.contains_iff_mem,
      Bool.or_eq_true, Bool.not_eq_true'] at hp
    refine ⟨hm, ?_, hp.1, fun ⟨f, hf, hr⟩ => ?_⟩
    · obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ (s.allowed_parts ha).2.1
      exact List.ne_nil_of_mem (hp.1 f hf)
    · have : s.flows.any (·.redundant) = true := List.any_eq_true.mpr ⟨f, hf, hr⟩
      rcases hp.2 with h2 | h2
      · simp [this] at h2
      · exact h2
  · intro ha u hu hsup hred
    have : (selectUpf (s.flows.map (·.steering)) (s.flows.any (·.redundant)) ups).isSome :=
      List.find?_isSome.mpr ⟨u, hu, by
        simp only [hred, Bool.or_true, Bool.and_true, List.all_eq_true, List.forall_mem_map,
          List.contains_iff_mem]
        exact hsup⟩
    simp [establishMa, ha, this]

/-! ## Procedures of the UP function and of the proxy -/

/-- The MPTCP proxy stores the session entry when a multipath connection is set up. -/
def setUpMptcp (table : List MptcpEntry) (links : List (Access × Endpoint)) (ue : Endpoint)
    (n6 : Option Endpoint) (remote : Endpoint) : List MptcpEntry :=
  mptcpEntry links ue n6 remote :: table

/-- The stored entry holds the address and port of the remote host, towards which the proxy
sends the uplink packets of the connection. -/
@[req "REQ-29244-5.20.2.3-006"]
theorem setUpMptcp_remote (table : List MptcpEntry) (links : List (Access × Endpoint))
    (ue : Endpoint) (n6 : Option Endpoint) (remote : Endpoint) (p : Packet) :
    ∃ e ∈ setUpMptcp table links ue n6 remote,
      e.remote = remote ∧ (translateUplink e p).dst = remote :=
  ⟨_, List.mem_cons_self, rfl, rfl⟩

/-- The UP function detects a change of availability of an access and, when instructed,
reports it in a PFCP Session Report Request: Report Type SESR and the Access Availability
Information. -/
def reportAccessChange (s : SessionProcState) (upSeid : Seid) (instructed : Bool)
    (a : Availability) (x : Access) (v : Bool) :
    Option (SessionReportReqMsg × SessionProcState) :=
  (accessReport instructed a x v).bind fun c =>
    buildUpSessionReportReq s upSeid
      { reportKind := 32
        details := Ie.encodeVals Ie.accessAvailabilityInformation.layout
          (Ie.accessAvailabilityValue (c.1 == .non3Gpp) c.2) }

/-- An instructed UP function sends the report with the access type and the new availability;
without the instruction it sends nothing. -/
@[req "REQ-29244-5.20.4.2-002"]
theorem reportAccessChange_sends (s : SessionProcState) (upSeid : Seid) (a : Availability)
    (x : Access) (v : Bool) (ctx : SessionContext) (cp : FSeid)
    (hs : assocLookup s.sessions upSeid = some ctx) (hc : ctx.remoteFseid = some cp)
    (hv : (a.get x != v) = true) :
    (∃ m s', reportAccessChange s upSeid true a x v = some (m, s') ∧
      Ie.ReportType.sesr.isSet [some (.bytes [UInt8.ofNat m.report.reportKind])] = true ∧
      m.report.details = Ie.encodeVals Ie.accessAvailabilityInformation.layout
        (Ie.accessAvailabilityValue (x == .non3Gpp) v)) ∧
      reportAccessChange s upSeid false a x v = none := by
  refine ⟨?_, by simp [reportAccessChange, accessReport]⟩
  simp only [reportAccessChange, accessReport, Bool.true_and, hv, ite_true, Option.bind_some,
    buildUpSessionReportReq, hs, hc]
  exact ⟨_, _, rfl,
    (by decide : Ie.ReportType.sesr.isSet [some (.bytes [UInt8.ofNat 32])] = true), rfl⟩

/-- The accesses, with their FAR, towards which the UP function may send downlink traffic. -/
def dlDestinations (m : Mar) (a : Availability) : List (Access × Nat) :=
  [Access.threeGpp, Access.non3Gpp].filterMap fun x => (dlFar m a x).map (x, ·)

/-- After the Update MAR removing the forwarding information of an access, nothing more is
sent on that access. -/
@[req "REQ-29244-5.20.5-003"]
theorem dlDestinations_removed (m : Mar) (a : Availability) (x : Access) :
    ∀ d ∈ dlDestinations (updateMar m x none) a, d.1 ≠ x := by
  intro d hd
  obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp hd
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hy
  intro h
  simp only at h
  subst h
  cases y <;> simp [dlFar, updateMar] at hf

end FiveGLean.TS29244.Atsss
