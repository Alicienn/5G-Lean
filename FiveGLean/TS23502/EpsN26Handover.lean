/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS23502.Handover

/-!
# TS 23.502: handover between 5GS and EPS over N26 (clauses 4.11.1.1 and 4.11.1.2)

The radio capability handling reuses the inter NG-RAN handover model of
`Handover.lean`.
-/

namespace FiveGLean.TS23502.EpsN26Handover

open FiveGLean.Spec
open FiveGLean.TS23502.Handover (RadioCapability usedCapability cacheAfter)

/-- QoS flow of a PDU session relevant to EPS bearer allocation. -/
structure Flow where
  qfi : Nat
  precedence : Nat
  needsEbi : Bool
  isDefault : Bool
  deriving DecidableEq, Repr

/-- The SMF determines which flows need an EBI from the QoS profile and operator
policy. -/
@[req "REQ-23502-4.11.1.1-002"]
def flowsNeedingEbi (policy : Flow → Bool) (flows : List Flow) : List Nat :=
  (flows.filter policy).map (·.qfi)

/-- A downlink only bearer always gets, besides its downlink filters, a TFT filter
that disallows useful uplink. -/
@[req "REQ-23502-4.11.1.1-001"]
def tftForBearer (downlinkOnly : Bool) (filters : List Nat) (dropAll : Nat) : List Nat :=
  if downlinkOnly then filters ++ [dropAll] else filters

/-- With PCC, the Precedence for TFT packet filter allocation orders the PCC
rules; 5G QoS parameters may come from the PCF. -/
@[req "REQ-23502-4.11.1.1-003" "REQ-23502-4.11.1.1-005"]
def allocationOrder (rules : List Flow) : List Flow :=
  rules.mergeSort fun a b => decide (a.precedence ≤ b.precedence)

/-- With UP integrity Required, the SMF may run the EBI allocation procedure only if
the UE and the AMF support user plane integrity protection with EPS. -/
@[req "REQ-23502-4.11.1.1-004"]
def ebiAllocationForIntegrity (required ueAndAmfSupport run : Bool) : Bool :=
  run && (!required || ueAndAmfSupport)

/-- In roaming with a VPLMN supporting N26 the UE uses single registration. -/
@[req "REQ-23502-4.11.1.1-006"]
def singleRegistration (roaming n26 : Bool) : Bool := roaming && n26

/-- Downlink data forwarding during 5GS to EPS handover. -/
inductive Forwarding where
  | direct
  | indirect
  | none
  deriving DecidableEq, Repr

/-- Forwarding is direct when a direct path exists, else indirect if possible. -/
@[req "REQ-23502-4.11.1.1-007" "REQ-23502-4.11.1.1-008" "REQ-23502-4.11.1.2.2.2-004"
  "REQ-23502-4.11.1.2.2.2-005"]
def forwarding (directPath indirectPossible : Bool) : Forwarding :=
  if directPath then .direct else if indirectPossible then .indirect else .none

/-- The N2 SM information says that data forwarding is not possible or that a
direct path is available. -/
def smIndication : Forwarding → Option String
  | .none => some "Data forwarding not possible"
  | .direct => some "Direct Forwarding Path Availability"
  | .indirect => Option.none

/-- Interworking discovery: the AMF queries NRF with the S5/S8 FQDN of the SMF
received from the MME. -/
@[req "REQ-23502-4.11.1.1-009"]
def discoveryKey (s5Fqdn : String) : String × String := ("s5s8Fqdn", s5Fqdn)

/-- Small Data Rate Control status returned in the context response, taken from
the UPF or SCEF+NEF, stored by the AMF. -/
@[req "REQ-23502-4.11.1.1-010"]
def smallDataStatus (used : Bool) (fromUpf fromNef : Option Nat) : Option Nat :=
  if used then fromUpf.orElse fun _ => fromNef else Option.none

/-- The source node indicates the selected PLMN in the TAI of HO Required. -/
@[req "REQ-23502-4.11.1.2.1-001"]
def handoverTai (selectedPlmn tac : Nat) : Nat × Nat := (selectedPlmn, tac)

/-- From a shared NG-RAN the AMF may indicate 5GS PLMN preference to the MME. -/
@[req "REQ-23502-4.11.1.2.1-002"]
def preferredPlmnHint (shared provide : Bool) (plmn : Nat) : Option Nat :=
  if shared && provide then some plmn else Option.none

/-- During the handover the AMF rejects SMF+PGW-C N2 requests as temporarily
rejected. -/
@[req "REQ-23502-4.11.1.2.1-003"]
def amfRejectsDuringHandover (inProgress : Bool) : Option String :=
  if inProgress then some "temporarily rejected due to handover" else Option.none

/-- Handover to EPC may be triggered by radio conditions, load or a voice flow,
and the NG-RAN decides it. -/
@[req "REQ-23502-4.11.1.2.1-004" "REQ-23502-4.11.1.2.1-007"]
def toEpc (radio load voice : Bool) : Bool := radio || load || voice

/-- PDU session types that have no EPS PDN type. -/
inductive PduType where
  | ip
  | ethernet
  | unstructured
  deriving DecidableEq, Repr

/-- EPS PDN type of a mapped bearer context. -/
inductive PdnType where
  | ip
  | nonIp
  deriving DecidableEq, Repr

/-- Ethernet and Unstructured sessions become non-IP PDN connections, locally
remembered as Ethernet or Unstructured in UE and SMF. -/
@[req "REQ-23502-4.11.1.2.1-005" "REQ-23502-4.11.1.2.1-006"]
def toPdnType : PduType → PdnType × Option PduType
  | .ip => (.ip, Option.none)
  | t => (.nonIp, some t)

/-- Back to 5GS, a non-IP connection associated to Ethernet or Unstructured keeps
that PDU session type. -/
@[req "REQ-23502-4.11.1.2.2.1-002" "REQ-23502-4.11.1.2.2.2-006"
  "REQ-23502-4.11.1.2.2.2-007"]
def fromPdnType (t : PdnType) (local_ : Option PduType) : PduType :=
  match t, local_ with
  | .nonIp, some l => l
  | .nonIp, Option.none => .unstructured
  | .ip, _ => .ip

/-- The PDU session type survives a round trip through EPS. -/
theorem pduType_roundtrip (t : PduType) :
    fromPdnType (toPdnType t).1 (toPdnType t).2 = t := by cases t <;> rfl

/-- The source node may send capabilities it had to retrieve, within the limit. -/
@[req "REQ-23502-4.11.1.2.1-008"]
def capabilityToTarget (retrieved : Bool) (limit : Nat) (cap : List UInt8) :
    Option (List UInt8) :=
  Handover.sendCapability retrieved limit cap

/-- The emergency indication of an emergency fallback goes in the transparent
container and the target allocates bearers accordingly. -/
@[req "REQ-23502-4.11.1.2.1-009"]
def emergencyContainer (emergencyFallback include_ : Bool) : Option Bool :=
  if emergencyFallback && include_ then some true else Option.none

/-- EPS bearer contexts returned to the AMF. -/
structure BearerContext where
  ebi : Nat
  flows : List Nat
  isDefault : Bool
  upIntegrityRequired : Bool
  deriving DecidableEq, Repr

/-- No PDN connection context at all if the default bearer's EBI is not to be
transferred; otherwise the listed bearers are dropped. -/
@[req "REQ-23502-4.11.1.2.1-010"]
def contextForEps (notToTransfer : List Nat) (bearers : List BearerContext) :
    Option (List BearerContext) :=
  if bearers.any (fun b => b.isDefault && notToTransfer.contains b.ebi) then Option.none
  else some (bearers.filter fun b => !notToTransfer.contains b.ebi)

/-- A returned context never contains a bearer that must not be transferred. -/
theorem contextForEps_excludes (n : List Nat) (bs r : List BearerContext)
    (h : contextForEps n bs = some r) : ∀ b ∈ r, n.contains b.ebi = false := by
  unfold contextForEps at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    intro b hb
    simpa using (List.mem_filter.mp hb).2

/-- With UP integrity Required a bearer context is given only if both MME and UE
support user plane integrity protection in EPS. -/
@[req "REQ-23502-4.11.1.2.1-011"]
def integrityFilter (mme ue : Bool) (bearers : List BearerContext) : List BearerContext :=
  bearers.filter fun b => !b.upIntegrityRequired || (mme && ue)

/-- "Return preferred" may be included and may be used by the MME. -/
@[req "REQ-23502-4.11.1.2.1-012" "REQ-23502-4.11.1.2.1-013"]
def returnPreferred (include_ : Bool) : Option Bool :=
  if include_ then some true else Option.none

/-- When secondary RAT restrictions match in EPS and 5GS the AMF may set the EPS
restriction from the subscription. -/
@[req "REQ-23502-4.11.1.2.1-014"]
def epsRatRestriction (policySame : Bool) (subscribed : Option Bool) : Option Bool :=
  if policySame then subscribed else Option.none

/-- Handover Request may carry a Handover Restriction List with PLMN IDs. -/
@[req "REQ-23502-4.11.1.2.1-015"]
def restrictionList (include_ : Bool) (plmns : List Nat) : List Nat :=
  if include_ then plmns else []

/-- The target eNB sets up the bearers listed by the MME even if absent from the
source container. -/
@[req "REQ-23502-4.11.1.2.1-016"]
def erabsToSetup (fromMme fromContainer : List Nat) : List Nat :=
  fromMme ++ fromContainer.filter fun e => !fromMme.contains e

/-- Every bearer listed by the MME is established. -/
theorem erabsToSetup_mme (a b : List Nat) : ∀ e ∈ a, e ∈ erabsToSetup a b := by
  intro e h; exact List.mem_append_left _ h

/-- With indirect forwarding the SMF+PGW-C may select an intermediate
PGW-U+UPF. -/
@[req "REQ-23502-4.11.1.2.1-017"]
def forwardingUpf (indirect : Bool) (chosen : Option Nat) : Option Nat :=
  if indirect then chosen else Option.none

/-- A timer at the AMF supervises release of NG-RAN resources. -/
@[req "REQ-23502-4.11.1.2.1-018"]
def releaseRan (elapsed timer : Nat) : Bool := timer ≤ elapsed

/-- Subscribed events are reported with an SMF initiated policy modification, and
the PCF may give back removed rules, which triggers bearer activation. -/
@[req "REQ-23502-4.11.1.2.1-019" "REQ-23502-4.11.1.2.1-020"]
def afterHandoverPolicy (eventSubscribed restoredRules : Bool) : List String :=
  (if eventSubscribed then ["SM policy modification"] else []) ++
    (if restoredRules then ["dedicated bearer activation"] else [])

/-- A supporting MME may tell the AMF that the source EPS PLMN is preferred, and
the AMF may then store it. -/
@[req "REQ-23502-4.11.1.2.2.1-001" "REQ-23502-4.11.1.2.2.2-001"]
def storedEpsPlmn (returnPreferred store : Bool) (plmn : Nat) : Option Nat :=
  if returnPreferred && store then some plmn else Option.none

/-- A node knowing that stored E-UTRA capabilities may differ triggers their
retrieval from the UE, in both directions of handover. -/
@[req "REQ-23502-4.11.1.2.2.1-003" "REQ-23502-4.11.1.2.2.1-004"]
def refetchEutraCapability (mayDiffer : Bool) : Bool := mayDiffer

/-- MME UE context transferred in preparation. -/
structure MmeContext where
  imsi : Nat
  imei : Nat
  securityContext : Nat
  networkCapability : Nat
  bearers : List Nat
  lteM : Bool
  deriving DecidableEq, Repr

/-- The context holds IMSI, ME identity, security context, UE network capability
and bearers, and may include the LTE-M indication. -/
@[req "REQ-23502-4.11.1.2.2.2-002"]
def mmeContext (imsi imei sec cap : Nat) (bearers : List Nat) (lteM : Bool) : MmeContext :=
  ⟨imsi, imei, sec, cap, bearers, lteM⟩

/-- With dynamic PCC the SMF+PGW-C may start a policy modification, and in home
routed roaming the V-SMF may apply VPLMN policies. -/
@[req "REQ-23502-4.11.1.2.2.2-003" "REQ-23502-4.11.1.2.2.2-008"]
def preparationPolicies (dynamicPcc homeRouted : Bool) : List String :=
  (if dynamicPcc then ["SMF initiated SM policy modification"] else []) ++
    (if homeRouted then ["VPLMN policies"] else [])

/-- The initial AMF may reselect a target AMF from the S-NSSAI and then relocate
the UE context to it. -/
@[req "REQ-23502-4.11.1.2.2.2-009"]
def reselectTarget (snssai : Nat) (serves : Nat → Bool) (initial other : Nat) : Nat :=
  if serves snssai then initial else other

/-- The target AMF gives NG-RAN a PLMN list with at least the serving PLMN, and
the last used EPS PLMN when preferred. -/
@[req "REQ-23502-4.11.1.2.2.2-010"]
def plmnList (serving : Nat) (lastEps : Option Nat) : List Nat := serving :: lastEps.toList

/-- The serving PLMN is always in the list. -/
theorem plmnList_serving (s : Nat) (l : Option Nat) : s ∈ plmnList s l := by
  simp [plmnList]

/-- The NG-RAN asks for unknown capabilities of an ID without containing them. -/
@[req "REQ-23502-4.11.1.2.2.2-011"]
def fetchCapability (c : RadioCapability) : Option Nat :=
  if c.received.isNone && c.stored.isNone then c.id else Option.none

/-- The target node selects capabilities like in the NG-RAN handover and does not
reuse the source ones for other UEs. -/
@[req "REQ-23502-4.11.1.2.2.2-012" "REQ-23502-4.11.1.2.2.2-013"
  "REQ-23502-4.11.1.2.2.2-014" "REQ-23502-4.11.1.2.2.2-015"]
def targetCapability (c : RadioCapability) (fromCore : Option (List UInt8)) :
    Option (List UInt8) :=
  usedCapability c fromCore

/-- Source capabilities are never cached. -/
@[req "REQ-23502-4.11.1.2.2.2-016"]
def capabilityCache (c : RadioCapability) (fromCore : Option (List UInt8)) :
    Option (List UInt8) :=
  cacheAfter c fromCore

/-- After the handover the SMF removes the flows the target did not accept, and
may configure PDU Set handling. -/
@[req "REQ-23502-4.11.1.2.2.2-017" "REQ-23502-4.11.1.2.2.2-018"]
def afterCompletion (rejected : List Nat) (pduSet activate : Bool) : List Nat × Bool :=
  (rejected, pduSet && activate)

/-- The UE resumes uplink only for flows and sessions with radio resources. -/
@[req "REQ-23502-4.11.1.2.2.3-001"]
def uplinkResumable (resourced : List (Nat × Nat)) (session qfi : Nat) : Bool :=
  resourced.contains (session, qfi)

/-- With indirect forwarding a timer in the SMF supervises release of the
forwarding resources in the UPF. -/
@[req "REQ-23502-4.11.1.2.2.3-002"]
def releaseForwarding (indirect : Bool) (elapsed timer : Nat) : Bool :=
  indirect && timer ≤ elapsed

/-- A native 5G-GUTI known to the UE, with the PLMN that assigned it. -/
structure Guti where
  value : Nat
  plmn : Nat
  deriving DecidableEq, Repr

/-- Choice of the additional GUTI in decreasing preference: assigned by the
registering PLMN, by an equivalent PLMN, then by any other PLMN. -/
@[req "REQ-23502-4.11.1.2.2.3-003" "REQ-23502-4.11.1.2.2.3-004"
  "REQ-23502-4.11.1.2.2.3-005" "REQ-23502-4.11.1.2.2.3-006"]
def additionalGuti (target : Nat) (equivalent : List Nat) (gutis : List Guti) : Option Guti :=
  (gutis.find? (·.plmn == target)).orElse fun _ =>
    (gutis.find? fun g => equivalent.contains g.plmn).orElse fun _ => gutis.head?

/-- A GUTI is selected whenever the UE holds one. -/
theorem additionalGuti_some (t : Nat) (e : List Nat) (g : Guti) (gs : List Guti) :
    (additionalGuti t e (g :: gs)).isSome = true := by
  unfold additionalGuti
  cases (g :: gs).find? (·.plmn == t) with
  | some _ => rfl
  | none =>
    cases (g :: gs).find? (fun g => e.contains g.plmn) <;> rfl

/-- State of a handover for cancellation purposes. -/
structure Progress where
  commandSent : Bool
  failedAtUe : Bool
  deriving DecidableEq, Repr

/-- The source node may cancel until the command is sent, for a timer or another
internal event, and must send a cancel when the UE returns or contact is lost
after the command. -/
@[req "REQ-23502-4.11.1.2.3-001" "REQ-23502-4.11.1.2.3-002" "REQ-23502-4.11.1.2.3-003"]
def cancelMessage (p : Progress) (wantsToCancel : Bool) : Bool :=
  (!p.commandSent && wantsToCancel) || (p.commandSent && p.failedAtUe)

/-- On a relocation cancel the SMF deletes the resources prepared for handover
and stops monitoring timers. -/
@[req "REQ-23502-4.11.1.2.3-004"]
def smfCancel (_prepared : List Nat) (_timers : List Nat) : List Nat × List Nat := ([], [])

end FiveGLean.TS23502.EpsN26Handover
