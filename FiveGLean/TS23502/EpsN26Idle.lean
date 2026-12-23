/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: idle mode mobility and EPS procedures with N26 (clauses 4.11.1.3 to 4.11.1.5)
-/

namespace FiveGLean.TS23502.EpsN26Idle

open FiveGLean.Spec

/-- EPS bearer context mapped from QoS flows of a PDU session. -/
structure Bearer where
  ebi : Nat
  isDefault : Bool
  upIntegrityRequired : Bool
  deriving DecidableEq, Repr

/-- In idle mode mobility to EPS no context is returned when the default bearer
is not to be transferred, else the listed bearers are dropped. -/
@[req "REQ-23502-4.11.1.3.2-001"]
def contextForEps (notToTransfer : List Nat) (bearers : List Bearer) : Option (List Bearer) :=
  if bearers.any (fun b => b.isDefault && notToTransfer.contains b.ebi) then none
  else some (bearers.filter fun b => !notToTransfer.contains b.ebi)

/-- With UP integrity Required the context needs MME and UE support. -/
@[req "REQ-23502-4.11.1.3.2-002"]
def integrityFilter (mme ue : Bool) (bearers : List Bearer) : List Bearer :=
  bearers.filter fun b => !b.upIntegrityRequired || (mme && ue)

/-- UE context held by the AMF after moving to EPS. -/
structure AmfContext where
  held : Bool
  guardExpired : Bool
  keepSecurity : Bool
  deriving DecidableEq, Repr

/-- The AMF may run a guard timer and remove the context when it expires, or keep
it for the native security context. -/
@[req "REQ-23502-4.11.1.3.2-003" "REQ-23502-4.11.1.3.2-005" "REQ-23502-4.11.1.3.2-006"]
def onTimer (c : AmfContext) : AmfContext :=
  if c.guardExpired && !c.keepSecurity then { c with held := false } else c

/-- Subscribed events are reported with a policy modification; bearers whose flows
were marked deleted get their packet filters removed. -/
@[req "REQ-23502-4.11.1.3.2-004" "REQ-23502-4.11.1.3.2-009"]
def afterMove (eventSubscribed : Bool) (deletedFlows filters : List (Nat × Nat)) :
    Bool × List (Nat × Nat) :=
  (eventSubscribed, filters.filter fun f => !(deletedFlows.any (·.1 == f.1)))

/-- The MME may give a PLMN list in the Handover Restriction List using the last
used 5GS PLMN and Return Preferred, and may keep the signalling connection when
the UE moves from 5GC. -/
@[req "REQ-23502-4.11.1.3.2-007" "REQ-23502-4.11.1.3.2-008"]
def mmeOptions (returnPreferred : Bool) (last5gs : Option Nat) (keep fromFiveGc : Bool) :
    List Nat × Bool :=
  (if returnPreferred then last5gs.toList else [], fromFiveGc && keep)

/-- Registration Request content of a UE moving from EPS. -/
structure Registration where
  epsBearerStatus : Option (List Nat)
  requestedNssaiMapping : List Nat
  deriving DecidableEq, Repr

/-- A UE that locally deleted a bearer with 5GS parameters reports the EPS bearer
status; without Configured or Allowed NSSAI it gives the HPLMN S-NSSAIs. -/
@[req "REQ-23502-4.11.1.3.3-001" "REQ-23502-4.11.1.3.3-002"]
def registrationRequest (deletedUnsynced : Bool) (status : List Nat)
    (hasNssai : Bool) (hplmnSlices : List Nat) : Registration :=
  ⟨if deletedUnsynced then some status else none, if hasNssai then [] else hplmnSlices⟩

/-- In idle mobility the AMF derives the serving S-NSSAIs from the HPLMN ones,
possibly asking the NSSF. -/
@[req "REQ-23502-4.11.1.3.3-003"]
def servingSlices (hplmn : List Nat) (nssf : Nat → Nat) : List Nat := hplmn.map nssf

/-- EPS UE context received by the AMF. -/
structure EpsContext where
  imsi : Nat
  imei : Nat
  security : Nat
  capability : Nat
  bearers : List Nat
  lteM : Bool
  returnPreferred : Bool
  deriving DecidableEq, Repr

/-- The context holds identity, security context, capability and bearers, with
optional LTE-M indication and Return Preferred, which makes the AMF store the
last used EPS PLMN. -/
@[req "REQ-23502-4.11.1.3.3-004" "REQ-23502-4.11.1.3.3-005" "REQ-23502-4.11.1.3.3-006"]
def storedPlmn (c : EpsContext) (lastEps : Nat) (store : Bool) : Option Nat :=
  if c.returnPreferred && store then some lastEps else none

/-- How the new AMF obtains the old AMF's context. -/
inductive ContextSource where
  | ueContextTransfer
  | udsfQuery
  | sharedImplementation
  deriving DecidableEq, Repr

/-- The AMF asks the old AMF of the additional GUTI, or reads the UDSF, or shares
the context inside an AMF Set. -/
@[req "REQ-23502-4.11.1.3.3-007" "REQ-23502-4.11.1.3.3-008" "REQ-23502-4.11.1.3.3-009"]
def contextSource (sameSet udsf : Bool) : ContextSource :=
  if sameSet then (if udsf then .udsfQuery else .sharedImplementation) else .ueContextTransfer

/-- Security handling after context retrieval. -/
inductive Security where
  | native
  | mapped
  | authenticate
  | skip
  deriving DecidableEq, Repr

/-- A native 5G context may be reused; otherwise a mapped context is derived or
the UE is authenticated; with only an emergency session authentication may be
skipped. -/
@[req "REQ-23502-4.11.1.3.3-010" "REQ-23502-4.11.1.3.3-011" "REQ-23502-4.11.1.3.3-012"]
def securityChoice (native emergencyOnly preferMapped : Bool) : Security :=
  if emergencyOnly then .skip
  else if native then .native
  else if preferMapped then .mapped
  else .authenticate

/-- A new I-SMF reuses the N3 tunnel information of the old SMF. -/
@[req "REQ-23502-4.11.1.3.3-013"]
def reuseTunnel (oldTunnel : Nat) : Nat := oldTunnel

/-- The V-SMF may apply VPLMN policies in home routed roaming. -/
@[req "REQ-23502-4.11.1.3.3-014"]
def vplmnPolicy (homeRouted apply : Bool) : Bool := homeRouted && apply

/-- PDU session type. -/
inductive PduType where
  | ip
  | ethernet
  | unstructured
  deriving DecidableEq, Repr

/-- UE and SMF restore the PDU session type of a non-IP PDN connection from local
context. -/
@[req "REQ-23502-4.11.1.3.3-015" "REQ-23502-4.11.1.3.3-016"]
def restoreType (nonIp : Bool) (local_ : Option PduType) : PduType :=
  if nonIp then local_.getD .unstructured else .ip

/-- The AMF forwards the EPS Bearer Status to the SMFs, which release locally
the bearers the UE deleted, with their QoS rules. -/
@[req "REQ-23502-4.11.1.3.3-017" "REQ-23502-4.11.1.3.3-018" "REQ-23502-4.11.1.3.3-019"]
def syncBearers (status : Option (List Nat)) (bearers : List Nat) : List Nat × List Nat :=
  match status with
  | some s => (bearers.filter s.contains, bearers.filter fun b => !s.contains b)
  | none => (bearers, [])

/-- Every bearer is either kept or released. -/
theorem syncBearers_complete (s : Option (List Nat)) (bs : List Nat) (b : Nat) (h : b ∈ bs) :
    b ∈ (syncBearers s bs).1 ∨ b ∈ (syncBearers s bs).2 := by
  unfold syncBearers
  cases s with
  | none => exact .inl h
  | some st =>
    by_cases hc : st.contains b = true
    · exact .inl (List.mem_filter.mpr ⟨h, hc⟩)
    · exact .inr (List.mem_filter.mpr ⟨h, by simp at hc ⊢; exact hc⟩)

/-- Without the UDM's continuity value the SMF uses local policy. -/
@[req "REQ-23502-4.11.1.3.3-020"]
def continuityPolicy (fromUdm : Option Bool) (localPolicy : Bool) : Bool :=
  fromUdm.getD localPolicy

/-- Content of the Registration Accept after EPS mobility. -/
structure Accept where
  guti : Nat
  allowedNssai : List (Nat × Nat)
  epsBearerStatus : List Nat
  restrictionPlmns : List Nat
  deriving DecidableEq, Repr

/-- The accept carries the new 5G-GUTI, the S-NSSAIs of the active PDN
connections with their HPLMN mapping and the EPS bearer status; with an active
flag the AMF may build a restriction list. -/
@[req "REQ-23502-4.11.1.3.3-021" "REQ-23502-4.11.1.3.3-022" "REQ-23502-4.11.1.3.3-023"
  "REQ-23502-4.11.1.3.3-024"]
def accept (guti : Nat) (active : List (Nat × Nat)) (status : List Nat)
    (activeFlag : Bool) (lastEps : Option Nat) : Accept :=
  ⟨guti, active, status, if activeFlag then lastEps.toList else []⟩

/-- The UE locally deletes the QoS rules of flows without a bearer in the received
status. -/
@[req "REQ-23502-4.11.1.3.3-025" "REQ-23502-4.11.1.3.3-026"]
def ueKeeps (status : List Nat) (rules : List (Nat × Nat)) : List (Nat × Nat) :=
  rules.filter fun r => status.contains r.2

/-- With Control Plane CIoT the old MME discards buffered data whose expiration
time has not passed. -/
@[req "REQ-23502-4.11.1.3.3A-001"]
def discardBuffered (cpCiot : Bool) (now expiry : Nat) : Bool := cpCiot && now < expiry

/-- When the AMF indicates waiting downlink data the SMF and UPF set up user
plane and return N2 SM information; the SMF may pick another UPF to forward and
does not apply charging or QoS enforcement to forwarded packets. -/
@[req "REQ-23502-4.11.1.3.3A-002" "REQ-23502-4.11.1.3.3A-003"
  "REQ-23502-4.11.1.3.3A-004"]
def forwardingSetup (waiting : Bool) (serving : Nat) (other : Option Nat) :
    Option (Nat × Bool) :=
  if waiting then some (other.getD serving, false) else none

/-- The initial AMF may select another AMF from the requested S-NSSAIs; the MME
then behaves as if no Context Request had arrived. -/
@[req "REQ-23502-4.11.1.3.4-001" "REQ-23502-4.11.1.3.4-002"]
def reallocate (initial : Nat) (selected : Option Nat) : Nat × Bool :=
  (selected.getD initial, selected.isSome)

/-- Session properties used for EBI allocation. -/
structure EbiSession where
  viaNon3gpp : Bool
  sscMode : Nat
  n26 : Bool
  eps : Bool
  deriving DecidableEq, Repr

/-- EBIs are allocated to 3GPP sessions in SSC mode 1 with N26 interworking, not
without N26, not via non-3GPP and not in SSC mode 2 or 3, and the SMF+PGW-C does
not trigger allocation for non-3GPP establishment. -/
@[req "REQ-23502-4.11.1.4.1-001" "REQ-23502-4.11.1.4.1-002" "REQ-23502-4.11.1.4.1-003"
  "REQ-23502-4.11.1.4.1-005"]
def allocates (s : EbiSession) : Bool := s.eps && s.n26 && !s.viaNon3gpp && s.sscMode == 1

/-- Non-3GPP and SSC mode 2 or 3 sessions never get an EBI. -/
theorem allocates_false (s : EbiSession) (h : s.viaNon3gpp = true ∨ s.sscMode ≠ 1) :
    allocates s = false := by
  unfold allocates
  rcases h with h | h
  · simp [h]
  · simp [h]

/-- With several sessions of a DNN and different slices, EBIs are asked only for
sessions on a common PSA UPF. -/
@[req "REQ-23502-4.11.1.4.1-004"]
def commonUpfSessions (upf : Nat) (sessions : List (Nat × Nat)) : List Nat :=
  (sessions.filter (·.2 == upf)).map (·.1)

/-- A candidate EBI holder for revocation. -/
structure Holder where
  ebi : Nat
  arpPriority : Nat
  isDefault : Bool
  session : Nat
  deriving DecidableEq, Repr

/-- Without free EBIs the AMF may revoke one by ARP and slice. A higher ARP
priority value is less important. -/
@[req "REQ-23502-4.11.1.4.1-006"]
def revoke (free : List Nat) (holders : List Holder) : Option Holder :=
  if free.isEmpty then
    holders.foldl (fun best h =>
      match best with
      | none => some h
      | some b => if b.arpPriority < h.arpPriority then some h else some b) none
  else none

/-- When the revoked EBI is the default flow's, the SMF releases all other EBIs
of the session and tells the AMF. -/
@[req "REQ-23502-4.11.1.4.1-007" "REQ-23502-4.11.1.4.1-008"]
def releasedWith (revoked : Holder) (holders : List Holder) : List Nat :=
  if revoked.isDefault then
    (holders.filter fun h => h.session == revoked.session).map (·.ebi)
  else [revoked.ebi]

/-- The SMF then informs RAN and UE to remove the mapped EPS parameters. -/
@[req "REQ-23502-4.11.1.4.1-009"]
def informRevocation (session : Nat) (ebis : List Nat) : Nat × List Nat := (session, ebis)

/-- A slice subject to NSSAA gets an EBI assignment failure. A successful
assignment prepares the CN tunnel per bearer in home routed roaming, and may do
so in non roaming or LBO. -/
@[req "REQ-23502-4.11.1.4.1-010" "REQ-23502-4.11.1.4.1-011"]
def assignment (nssaa homeRouted prepare : Bool) (ebi : Nat) : Option (Nat × Bool) :=
  if nssaa then none else some (ebi, homeRouted || prepare)

/-- When all sessions with EBIs are released the AMF may revoke the SMF+PGW-C
registration in the UDM. -/
@[req "REQ-23502-4.11.1.4.3-001"]
def revokeUdmEntry (remainingWithEbi : Nat) (revokeIt : Bool) : Bool :=
  remainingWithEbi == 0 && revokeIt

/-- The AMF may revoke EBIs of another session through a PDU Session
Modification with the list of EBIs. -/
@[req "REQ-23502-4.11.1.4.3-002"]
def revocationViaModification (need : Bool) (victim : Option (Nat × List Nat)) :
    Option (Nat × List Nat) :=
  if need then victim else none

/-- GUMMEI mapped from a 5G-GUTI with its indications. -/
structure Gummei where
  value : Nat
  native : Bool
  mappedFrom5gGuti : Bool
  deriving DecidableEq, Repr

/-- A UE previously registered in 5GS presents a mapped GUMMEI marked native and
mapped from 5G-GUTI, both at attach and TAU. -/
@[req "REQ-23502-4.11.1.5.2-001" "REQ-23502-4.11.1.5.3-001"]
def mappedGummei (v : Nat) (mark : Bool) : Gummei := ⟨v, true, mark⟩

/-- A UE with 5GC NAS indicates it; with a PDN connectivity request of type
initial it allocates a unique PDU Session ID and puts it in the PCO. -/
@[req "REQ-23502-4.11.1.5.2-002" "REQ-23502-4.11.1.5.2-003" "REQ-23502-4.11.1.5.2-004"]
def attachSessionId (initialRequest : Bool) (used : List Nat) : Option Nat :=
  if initialRequest then some ((used.foldl max 0) + 1) else none

/-- The MME may steer the UE away from EPC by rejecting attach, TAU, service
request, bearer or control plane service requests, after considering the network
behaviour. -/
@[req "REQ-23502-4.11.1.5.2-005" "REQ-23502-4.11.1.5.2-007"
  "REQ-23502-4.11.1.5.3-004" "REQ-23502-4.11.1.5.3-005"]
def steer (fiveGcAvailable behaviourSupported choose : Bool) : Bool :=
  fiveGcAvailable && behaviourSupported && choose

/-- The same steering for service requests and control plane service requests. -/
@[req "REQ-23502-4.11.1.5.6-001" "REQ-23502-4.11.1.5.6-002"
  "REQ-23502-4.11.1.5.7-001" "REQ-23502-4.11.1.5.7-002"]
def steerService (fiveGcAvailable behaviourSupported choose : Bool) : Bool :=
  steer fiveGcAvailable behaviourSupported choose

/-- A UE supporting a CIoT optimisation of the 5GC preferred behaviour includes
its 5GC preferred behaviour whenever it includes the EPC one. -/
@[req "REQ-23502-4.11.1.5.2-006" "REQ-23502-4.11.1.5.3-003"]
def includeFiveGcBehaviour (supportsCiot includesEpc : Bool) : Bool :=
  supportsCiot && includesEpc

/-- The TAU carries a mapped EPS GUTI, and the Context Response may carry Return
Preferred, which the MME may use. -/
@[req "REQ-23502-4.11.1.5.3-002" "REQ-23502-4.11.1.5.3-006" "REQ-23502-4.11.1.5.3-007"]
def mappedEpsGuti (guti5g : Nat) (map : Nat → Nat) : Nat := map guti5g

/-- The MME may restrict the PLMN list of the eNB using the last used 5GS PLMN and
Return Preferred. -/
@[req "REQ-23502-4.11.1.5.3-008" "REQ-23502-4.11.1.5.3-009" "REQ-23502-4.11.1.5.3-010"]
def mmePlmnList (returnPreferred : Bool) (last5gs : Option Nat) (plmns : List Nat) :
    List Nat :=
  if returnPreferred then last5gs.toList ++ plmns else plmns

/-- A 5G NAS capable UE allocates a unique PDU Session ID on an initial PDN
connectivity request. -/
@[req "REQ-23502-4.11.1.5.4.1-001" "REQ-23502-4.11.1.5.4.1-002"]
def pdnSessionId (capable initialRequest : Bool) (used : List Nat) : Option Nat :=
  if capable && initialRequest then some ((used.foldl max 0) + 1) else none

/-- 5G parameters returned in the PCO by an interworking SMF+PGW-C. -/
structure Pco where
  qos : Option (List Nat)
  snssai : Option (Nat × Nat)
  smallDataRate : Option Nat
  deriving DecidableEq, Repr

/-- On accepting interworking the SMF+PGW-C sends 5G QoS parameters and the
S-NSSAI with its PLMN. -/
@[req "REQ-23502-4.11.1.5.4.1-003" "REQ-23502-4.11.1.5.4.1-004"]
def interworkingPco (accepts : Bool) (qos : List Nat) (snssai plmn : Nat) : Pco :=
  if accepts then ⟨some qos, some (snssai, plmn), none⟩ else ⟨none, none, none⟩

/-- What the UE keeps and whether 5G session continuity is offered. -/
@[req "REQ-23502-4.11.1.5.4.1-005" "REQ-23502-4.11.1.5.4.1-006"
  "REQ-23502-4.11.1.5.4.1-007" "REQ-23502-4.11.1.5.4.1-008"]
def ueStores (p : Pco) : Pco × Bool := (p, p.qos.isSome)

/-- The Forward Relocation Request may carry Return Preferred; the MME may store
the last 5GS PLMN and restrict E-UTRAN accordingly. -/
@[req "REQ-23502-4.11.1.5.5-001" "REQ-23502-4.11.1.5.5-002" "REQ-23502-4.11.1.5.5-003"]
def relocationPlmn (returnPreferred store : Bool) (last5gs : Nat) : Option Nat :=
  if returnPreferred && store then some last5gs else none

/-- The MME does not re-evaluate the RFSP index before its validity time
expires. -/
@[req "REQ-23502-4.11.1.5.8-001"]
def reevaluateRfsp (now validUntil : Nat) : Bool := validUntil ≤ now

end FiveGLean.TS23502.EpsN26Idle
