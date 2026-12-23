/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29273.Base

/-!
# TS 29.273: behaviour of the 3GPP AAA Server shared by SWa, STa and SWm

Priority (MPS and High-Priority-Access) treatment, emergency admission, the Mobile Equipment
identity check, the authorization checks and the mobility mode selection.
-/

namespace FiveGLean.TS29273

open FiveGLean.Spec

/-! ## Priority treatment -/

/-- What makes a UE a priority user: its HPA indication on the access side, or the MPS
subscription that the HSS put in the last profile. -/
structure PriorityInputs where
  /-- The last request from the access carried High-Priority-Access-Info, HPA_Configured. -/
  accessHpa : Bool
  /-- The last Non-3GPP-User-Data carried MPS-Priority with MPS-EPS-Priority set. -/
  hssMps : Bool
  deriving DecidableEq, Repr

/-- The AAA Server (and the access node) keeps priority treatment while either source holds. -/
def prioritised (i : PriorityInputs) : Bool := i.accessHpa || i.hssMps

/-- Priority treatment is discontinued exactly when neither source holds. -/
theorem discontinue_iff (i : PriorityInputs) :
    prioritised i = false ↔ i.accessHpa = false ∧ i.hssMps = false := by
  simp [prioritised]

/-- A sequence of profile updates and access requests. -/
inductive PriorityEvent where
  | accessRequest (hpa : Bool)
  | profile (mps : Bool)
  deriving DecidableEq, Repr

def stepPriority (i : PriorityInputs) : PriorityEvent → PriorityInputs
  | .accessRequest h => { i with accessHpa := h }
  | .profile m => { i with hssMps := m }

def runPriority (i : PriorityInputs) (l : List PriorityEvent) : PriorityInputs :=
  l.foldl stepPriority i

/-- After a request without HPA and a profile without MPS, in either order, priority
treatment stops. -/
theorem priority_stops (i : PriorityInputs) :
    prioritised (runPriority i [.accessRequest false, .profile false]) = false ∧
      prioritised (runPriority i [.profile false, .accessRequest false]) = false :=
  ⟨rfl, rfl⟩

/-- While the HSS keeps the MPS subscription, a request without HPA does not end priority. -/
theorem priority_kept_by_mps (i : PriorityInputs) (h : i.hssMps = true) :
    prioritised (runPriority i [.accessRequest false]) = true := by
  simp [runPriority, stepPriority, prioritised, h]

/-- The MPS-Priority AVP of an answer: sent, with MPS-EPS-Priority set, when the HSS indicated
an MPS subscription and policy says so. -/
def mpsAvp (subscribed operatorPolicy : Bool) : Option Nat :=
  if subscribed && operatorPolicy then some 1 else none

theorem mpsAvp_iff (s p : Bool) : mpsAvp s p = some 1 ↔ s = true ∧ p = true := by
  simp [mpsAvp]

/-! ## Mobility mode selection -/

/-- The mobility capability flags of the MIP6-Feature-Vector. -/
structure Mip6Flags where
  integrated : Bool := false
  pmip6 : Bool := false
  assignLocalIp : Bool := false
  mip4 : Bool := false
  optimizedIdle : Bool := false
  gtpv2 : Bool := false
  deriving DecidableEq, Repr

/-- The mobility solution an AAA Server decides. -/
inductive MobilityDecision where
  /-- Network based mobility: PMIPv6 or GTPv2. -/
  | nbm
  /-- Host based mobility with a local IP address. -/
  | localIp
  /-- MIPv4 FA-CoA mode. -/
  | mip4
  /-- Non-seamless WLAN offload only: no flag at all. -/
  | nswoOnly
  deriving DecidableEq, Repr

/-- The flags of an answer. -/
def answerFlags : MobilityDecision → Option Mip6Flags
  | .nbm => some { pmip6 := true, gtpv2 := true }
  | .localIp => some { assignLocalIp := true }
  | .mip4 => some { mip4 := true }
  | .nswoOnly => none

/-- The server never sets the network based flags together with ASSIGN_LOCAL_IP. -/
theorem not_both (d : MobilityDecision) (f : Mip6Flags) (h : answerFlags d = some f) :
    ¬ ((f.pmip6 = true ∨ f.gtpv2 = true) ∧ f.assignLocalIp = true) := by
  cases d <;> simp only [answerFlags, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp

/-- Network based mobility is authorised by either flag. -/
def nbmAllowed (f : Mip6Flags) : Bool := f.pmip6 || f.gtpv2

theorem nbmAllowed_one : nbmAllowed { pmip6 := true } = true ∧
    nbmAllowed { gtpv2 := true } = true := ⟨rfl, rfl⟩

/-! ## Mobile Equipment identity check -/

/-- The result of the EIR. -/
inductive EquipmentStatus where
  | whitelisted | blacklisted | greylisted
  deriving DecidableEq, Repr

/-- Whether the procedure goes on: the EIR answer is evaluated by the server or proxy. -/
def imeiCheck (status : Option EquipmentStatus) (continueOnUnknown : Bool) :
    Result :=
  match status with
  | some .blacklisted => .illegalEquipment
  | some _ => .success
  | none => if continueOnUnknown then .success else .illegalEquipment

theorem imeiCheck_black (c : Bool) : imeiCheck (some .blacklisted) c = .illegalEquipment := rfl

/-! ## Emergency admission -/

/-- What the local policy allows for emergency sessions. -/
inductive EmergencyPolicy where
  | allUes | unauthenticatedImsi | authenticatedOnly | none
  deriving DecidableEq, Repr

/-- The UE asking for emergency services. -/
structure EmergencyUe where
  hasImsi : Bool
  authenticated : Bool
  authorized : Bool
  imeiProvided : Bool
  deriving DecidableEq, Repr

/-- The outcome. -/
inductive EmergencyOutcome where
  | admit
  | askImei
  | reject (r : Result)
  deriving DecidableEq, Repr

/-- The emergency ladder of clauses 5.1.2.1.2 and 7.1.2.1.2. -/
def emergencyAdmission (p : EmergencyPolicy) (u : EmergencyUe) : EmergencyOutcome :=
  match p with
  | .allUes => .admit
  | .unauthenticatedImsi =>
    if u.hasImsi then (if u.imeiProvided then .admit else .askImei)
    else .reject .userUnknown
  | .authenticatedOnly =>
    if u.authenticated then .admit else .reject .userUnknown
  | .none => if u.authorized then .admit else .reject .authorizationRejected

/-- When all UEs may, the server skips SWx and the checks. -/
theorem emergency_all (u : EmergencyUe) : emergencyAdmission .allUes u = .admit := rfl

theorem emergency_unauthenticated_needs_imei (u : EmergencyUe) (h : u.hasImsi = true)
    (hi : u.imeiProvided = false) : emergencyAdmission .unauthenticatedImsi u = .askImei := by
  simp [emergencyAdmission, h, hi]

/-- The emergency permanent identity: the IMEI as Emergency NAI for a UICC-less or
unauthenticated UE, the IMSI based NAI otherwise. -/
inductive PermanentIdentity where
  | imsiNai (imsi : String) | emergencyImeiNai (imei : String)
  deriving DecidableEq, Repr

def permanentIdentity (emergency authenticated : Bool) (imsi : Option String) (imei : String) :
    PermanentIdentity :=
  match imsi with
  | some i => if emergency && !authenticated then .emergencyImeiNai imei else .imsiNai i
  | none => .emergencyImeiNai imei

theorem permanentIdentity_uiccless (e a : Bool) (imei : String) :
    permanentIdentity e a none imei = .emergencyImeiNai imei := rfl

theorem permanentIdentity_authenticated (e : Bool) (i imei : String) :
    permanentIdentity e true (some i) imei = .imsiNai i := by
  cases e <;> rfl

/-! ## The authorization checks -/

/-- What the AAA Server knows of the user when it authorizes. -/
structure Profile where
  exists_ : Bool
  non3gpp : Bool
  roamingOk : Bool
  otherServer : Option String
  ratOk : Bool
  barred : Bool
  apnSubscribed : Bool
  deriving DecidableEq, Repr

/-- The checks in order; the first failure ends the processing. -/
def authorize (p : Profile) : Result :=
  if !p.exists_ then .userUnknown
  else if !p.non3gpp then .noNon3gppSubscription
  else if !p.roamingOk then .roamingNotAllowed
  else if p.otherServer.isSome then .redirect
  else if !p.ratOk then .ratTypeNotAllowed
  else if p.barred then .authorizationRejected
  else if !p.apnSubscribed then .noApnSubscription
  else .success

/-- Success means every check passed. -/
theorem authorize_success_iff (p : Profile) : authorize p = .success ↔
    p.exists_ = true ∧ p.non3gpp = true ∧ p.roamingOk = true ∧ p.otherServer = none ∧
      p.ratOk = true ∧ p.barred = false ∧ p.apnSubscribed = true := by
  unfold authorize
  obtain ⟨e, n, r, o, t, b, a⟩ := p
  cases e <;> cases n <;> cases r <;> cases o <;> cases t <;> cases b <;> cases a <;> simp

/-! ## Errors -/

/-- A case the procedure does not provide for is answered with DIAMETER_UNABLE_TO_COMPLY. -/
def otherCase : Result := .unableToComply

end FiveGLean.TS29273
