/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.CreateContext

/-!
# TS 29.512 clauses 4.2.2.2, 4.2.7 and 4.2.8: SM Policy Association establishment

The PCF is a state machine over its "Individual SM Policy" resources. Operator
policy, subscriber data and the BSF are parameters of the machine.
-/

namespace FiveGLean.TS29512

/-- Application errors returned by the PCF. -/
inductive PolicyError where
  | userUnknown | errorInitialParameters | policyContextDenied | lateOverlappingRequest
  deriving DecidableEq, Repr

/-- HTTP status code that carries each application error. -/
def PolicyError.status : PolicyError → Nat
  | .userUnknown | .errorInitialParameters => 400
  | .policyContextDenied | .lateOverlappingRequest => 403

/-- The "cause" value of the ProblemDetails structure. -/
def PolicyError.cause : PolicyError → String
  | .userUnknown => "USER_UNKNOWN"
  | .errorInitialParameters => "ERROR_INITIAL_PARAMETERS"
  | .policyContextDenied => "POLICY_CONTEXT_DENIED"
  | .lateOverlappingRequest => "LATE_OVERLAPPING_REQUEST"

/-- Outcome of the policy authorization made by the PCF. -/
inductive AuthOutcome where
  | authorized (decision : SmPolicyDecision)
  | incompleteInformation
  | deniedByPolicy
  deriving DecidableEq, Repr

/-- Local configuration, operator policies and external data of the PCF. -/
structure PcfConfig where
  apiRoot : String
  /-- Whether the SUPI is known to the PCF. -/
  knownUser : String → Bool
  /-- Policy authorization from the request and the information of the other
  network functions, together with operator policies. -/
  authorize : SmPolicyContextData → AuthOutcome
  /-- Whether the deployment selects the same PCF for this UE, S-NSSAI and DNN. -/
  samePcfRequired : SmPolicyContextData → Bool := fun _ => false
  /-- API root of another PCF that the BSF holds a binding for. -/
  bsfBinding : SmPolicyContextData → Option String := fun _ => none
  /-- The configurable list of Emergency DNs (clause 4.2.2.9). -/
  emergencyDns : List String := []

/-- An "Individual SM Policy" resource. -/
structure PolicyResource where
  smPolicyId : Nat
  context : SmPolicyContextData
  decision : SmPolicyDecision
  /-- Value of the 3gpp-Sbi-Origination-Timestamp header, when provided. -/
  originTs : Option Nat := none
  deriving DecidableEq, Repr

/-- State of the PCF. -/
structure PcfState where
  resources : List PolicyResource := []
  nextId : Nat := 0
  deriving DecidableEq, Repr

/-- Answer to the Create request. -/
inductive CreateResponse where
  /-- HTTP 201 Created, with the Location header and the policy decision. -/
  | created (location : String) (decision : SmPolicyDecision)
  /-- HTTP error with ProblemDetails. -/
  | error (e : PolicyError)
  /-- HTTP 308 Permanent Redirect with the Location header. -/
  | redirect (location : String)
  deriving DecidableEq, Repr

/-- HTTP status code of a Create response. -/
def CreateResponse.status : CreateResponse → Nat
  | .created _ _ => 201
  | .error e => e.status
  | .redirect _ => 308

/-- URI of an "Individual SM Policy" resource (clause 5.3.3.2). -/
def smPolicyUri (apiRoot : String) (id : Nat) : String :=
  apiRoot ++ "/npcf-smpolicycontrol/v1/sm-policies/" ++ toString id

/-- Whether two requests concern the same UE and the same PDU session. -/
def sameSession (a b : SmPolicyContextData) : Bool :=
  a.supi.isSome && a.supi == b.supi && a.pduSessionId.isSome &&
  a.pduSessionId == b.pduSessionId

/-- A request colliding with an existing association is more recent when one of
the two has no origination time stamp, or its time stamp is strictly later. -/
@[req "REQ-29512-4.2.7-002" "REQ-29512-4.2.7-003"]
def moreRecent (incoming existing : Option Nat) : Bool :=
  match incoming, existing with
  | some a, some b => decide (b < a)
  | _, _ => true

/-- Whether an incoming request is stale with respect to some association. -/
@[req "REQ-29512-4.2.7-001"]
def isLateOverlapping (s : PcfState) (ts : Option Nat) (c : SmPolicyContextData) : Bool :=
  s.resources.any fun r => sameSession c r.context && !moreRecent ts r.originTs

/-- Whether the PCF has to ask the BSF for the PCF already serving the UE ID,
S-NSSAI and DNN combination. -/
@[req "REQ-29512-4.2.2.2-037"]
def shouldQueryBsf (cfg : PcfConfig) (f : Features) (s : PcfState)
    (c : SmPolicyContextData) : Bool :=
  f.has "SamePcf" && cfg.samePcfRequired c &&
  !s.resources.any fun r =>
    r.context.supi == c.supi && r.context.sliceInfo == c.sliceInfo && r.context.dnn == c.dnn

/-- The redirection to the PCF that already holds the binding. -/
@[req "REQ-29512-4.2.2.2-038"]
def samePcfRedirect (cfg : PcfConfig) (f : Features) (s : PcfState)
    (c : SmPolicyContextData) : Option String :=
  if shouldQueryBsf cfg f s c then
    (cfg.bsfBinding c).map (· ++ "/npcf-smpolicycontrol/v1/sm-policies")
  else none

/-- Store a new resource, replacing any association of the same PDU session. -/
def PcfState.insert (s : PcfState) (ts : Option Nat) (c : SmPolicyContextData)
    (d : SmPolicyDecision) : PcfState :=
  { resources :=
      { smPolicyId := s.nextId, context := c, decision := d, originTs := ts } ::
        s.resources.filter fun r => !sameSession c r.context
    nextId := s.nextId + 1 }

/-- The user is unknown when a SUPI is received that the PCF does not know.
Requests flagged "invalidSupi", for an emergency DN (clause 4.2.2.9) or for
onboarding (clause 4.2.2.21, no subscription check) are not checked. -/
@[req "REQ-29512-4.2.2.2-032"]
def unknownUser (cfg : PcfConfig) (c : SmPolicyContextData) : Bool :=
  !c.invalidSupi && !c.onboardInd && !c.dnn.any cfg.emergencyDns.contains &&
  c.supi.any fun u => !cfg.knownUser u

/-- Processing of the HTTP POST request of the Create operation. -/
@[req "REQ-29512-4.2.2.2-021" "REQ-29512-4.2.2.2-031"]
def pcfCreate (cfg : PcfConfig) (f : Features) (s : PcfState) (ts : Option Nat)
    (c : SmPolicyContextData) : PcfState × CreateResponse :=
  if unknownUser cfg c then (s, .error .userUnknown)
  else if isLateOverlapping s ts c then (s, .error .lateOverlappingRequest)
  else match samePcfRedirect cfg f s c with
  | some uri => (s, .redirect uri)
  | none =>
    match cfg.authorize c with
    | .incompleteInformation => (s, .error .errorInitialParameters)
    | .deniedByPolicy => (s, .error .policyContextDenied)
    | .authorized d =>
      (s.insert ts c d, .created (smPolicyUri cfg.apiRoot s.nextId) d)

variable {cfg : PcfConfig} {f : Features} {s : PcfState} {ts : Option Nat}
  {c : SmPolicyContextData}

@[req "REQ-29512-4.2.2.2-032"]
theorem pcfCreate_unknownUser (h : unknownUser cfg c = true) :
    pcfCreate cfg f s ts c = (s, .error .userUnknown) := by
  simp [pcfCreate, h]

@[req "REQ-29512-4.2.7-004"]
theorem pcfCreate_late (hu : unknownUser cfg c = false)
    (h : isLateOverlapping s ts c = true) :
    pcfCreate cfg f s ts c = (s, .error .lateOverlappingRequest) ∧
    PolicyError.lateOverlappingRequest.status = 403 := by
  simp [pcfCreate, hu, h, PolicyError.status]

@[req "REQ-29512-4.2.2.2-033" "REQ-29512-4.2.2.2-035"]
theorem pcfCreate_refused (hu : unknownUser cfg c = false)
    (hl : isLateOverlapping s ts c = false) (hr : samePcfRedirect cfg f s c = none) :
    (cfg.authorize c = .incompleteInformation →
      pcfCreate cfg f s ts c = (s, .error .errorInitialParameters)) ∧
    (cfg.authorize c = .deniedByPolicy →
      pcfCreate cfg f s ts c = (s, .error .policyContextDenied)) := by
  constructor <;> intro h <;> simp [pcfCreate, hu, hl, hr, h]

/-- A successful authorization creates exactly the announced resource and answers
201 with its URI and the policy decision. -/
@[req "REQ-29512-4.2.2.2-022" "REQ-29512-4.2.2.2-023" "REQ-29512-4.2.2.2-024"
  "REQ-29512-4.2.2.2-025"]
theorem pcfCreate_success {d : SmPolicyDecision} (hu : unknownUser cfg c = false)
    (hl : isLateOverlapping s ts c = false) (hr : samePcfRedirect cfg f s c = none)
    (ha : cfg.authorize c = .authorized d) :
    (pcfCreate cfg f s ts c).2 = .created (smPolicyUri cfg.apiRoot s.nextId) d ∧
    (pcfCreate cfg f s ts c).2.status = 201 ∧
    { smPolicyId := s.nextId, context := c, decision := d, originTs := ts } ∈
      (pcfCreate cfg f s ts c).1.resources := by
  simp [pcfCreate, hu, hl, hr, ha, CreateResponse.status, PcfState.insert]

/-- Resource identifiers are below the next identifier and pairwise distinct. -/
def PcfState.wellFormed (s : PcfState) : Prop :=
  (∀ r ∈ s.resources, r.smPolicyId < s.nextId) ∧
  (s.resources.map (·.smPolicyId)).Nodup

theorem PcfState.wellFormed_insert (h : s.wellFormed) (d : SmPolicyDecision) :
    (s.insert ts c d).wellFormed := by
  obtain ⟨hlt, hnd⟩ := h
  refine ⟨?_, ?_⟩
  · intro r hr
    simp only [PcfState.insert, List.mem_cons, List.mem_filter] at hr ⊢
    rcases hr with rfl | ⟨hr, _⟩
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hlt r hr)
  · simp only [PcfState.insert, List.map_cons, List.nodup_cons]
    refine ⟨?_, hnd.sublist (List.Sublist.map _ List.filter_sublist)⟩
    intro hmem
    obtain ⟨r, hr, hid⟩ := List.mem_map.1 hmem
    exact absurd (hlt r (List.mem_filter.1 hr).1) (by omega)

/-- Creation preserves distinct resource identifiers. -/
theorem pcfCreate_wellFormed (h : s.wellFormed) : (pcfCreate cfg f s ts c).1.wellFormed := by
  unfold pcfCreate
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · exact h
  · exact h
  · exact PcfState.wellFormed_insert h _

/-- After a successful creation no other association exists for the same UE and
PDU session. -/
theorem PcfState.insert_unique (d : SmPolicyDecision) :
    ∀ r ∈ (s.insert ts c d).resources, sameSession c r.context = true →
      r.smPolicyId = s.nextId := by
  intro r hr hs
  simp only [PcfState.insert, List.mem_cons, List.mem_filter] at hr
  rcases hr with rfl | ⟨_, hn⟩
  · rfl
  · simp [hs] at hn

/-! ## UE IP addresses (clause 4.2.8) -/

/-- A UE IP address or prefix received by the PCF. -/
inductive UeIpAddress where
  | ipv4 (address : String)
  | ipv6Prefix (prefix_ : String) (length : Nat)
  deriving DecidableEq, Repr

/-- Kinds of UE IP address that may be assigned: an IPv4 address, a /64 IPv6
prefix, or a shorter prefix when IPv6 Prefix Delegation applies. -/
@[req "REQ-29512-4.2.8-001" "REQ-29512-4.2.8-002" "REQ-29512-4.2.8-003"
  "REQ-29512-4.2.8-004"]
def UeIpAddress.admissible (prefixDelegation : Bool) : UeIpAddress → Bool
  | .ipv4 _ => true
  | .ipv6Prefix _ n => n == 64 || (prefixDelegation && decide (n < 64))

/-- A PDU session may have several admissible UE IP addresses. -/
@[req "REQ-29512-4.2.8-005"]
def ueAddressesAdmissible (prefixDelegation : Bool) (l : List UeIpAddress) : Bool :=
  l.all (UeIpAddress.admissible prefixDelegation)

end FiveGLean.TS29512
