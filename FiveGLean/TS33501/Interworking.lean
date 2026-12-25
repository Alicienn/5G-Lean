/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.CiotLtm
import FiveGLean.TS33501.N2Mobility
import FiveGLean.TS38323.Security
import FiveGLean.Crypto.KdfEps

/-!
# TS 33.501 clause 8: security of interworking with EPS

Security context mapping between 5GS and EPS: the idle mode and handover
procedures with N26, and the behaviour without it. Keys come from the KDFs of
Annex A; algorithm selection and MACs are parameters.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf

/-- Which system a context belongs to. -/
inductive SystemKind where
  | eps
  | fiveGs
  deriving DecidableEq, Repr

/-- In dual registration both contexts are kept side by side; the target system
decides which one is used. -/
structure DualContexts (α : Type) where
  eps : Option α
  fiveGs : Option α
  deriving DecidableEq, Repr

@[req "REQ-33501-8.1-002" "REQ-33501-8.1-003"]
def DualContexts.use {α : Type} (c : DualContexts α) : SystemKind → Option α
  | .eps => c.eps
  | .fiveGs => c.fiveGs

/-- The UE takes a new security context for one of the two systems into its store. -/
def DualContexts.store {α : Type} (c : DualContexts α) (system : SystemKind) (context : α) :
    DualContexts α :=
  match system with
  | .eps => { c with eps := some context }
  | .fiveGs => { c with fiveGs := some context }

/-- The UE maintains the EPS and the 5G security context independently of each other: a new
context for one system is the one used with that system, and leaves the context used with the
other system as it was. -/
@[req "REQ-33501-8.1-001"]
theorem dual_contexts_independent {α : Type} (c : DualContexts α) (system used : SystemKind)
    (context : α) :
    (c.store system context).use used =
      if used = system then some context else c.use used := by
  cases system <;> cases used <;> rfl

/-- Upon a registration during mobility from EPS to 5GS, the SUPI for which the UDM triggers
the procedure of clause 6.1.5: that of the UE when the local authentication policy of the
operator says so, else none. The outer `none` is another registration, which this rule does not
cover. -/
@[req "REQ-33501-8.1-004"]
def udmOnRegistration (policy : UdmAuthPolicy) (mobilityFromEps : Bool) (supi : Octets) :
    Option (Option Octets) :=
  if mobilityFromEps then
    some (if udmTriggersAuthentication policy .ueProcedure then some supi else none)
  else none

/-- Without N26, the UE uses the context of the target system when it has one. -/
def noN26Context {α : Type} (c : DualContexts α) (target : SystemKind) : Option α := c.use target

/-- Without N26, a UE that moves to EPC starts to use its current EPS security context, and a
UE that moves to 5GC its current 5G NAS security context, when it has one. -/
@[req "REQ-33501-8.7-001" "REQ-33501-8.7-002"]
theorem no_n26_uses_context_of_target_system {α : Type} (c : DualContexts α) :
    noN26Context c (target := .eps) = c.eps ∧ noN26Context c (target := .fiveGs) = c.fiveGs :=
  ⟨rfl, rfl⟩

/-! ## Context mapping (clause 8.6) -/

/-- The NAS COUNTs of a context. -/
structure Counts where
  uplink : Nat
  downlink : Nat
  deriving DecidableEq, Repr

/-- A key set identifier with its type. -/
structure TypedKsi where
  value : Nat
  mapped : Bool
  deriving DecidableEq, Repr

structure MappedContext where
  key : Octets
  ksi : TypedKsi
  counts : Counts
  algs : Nat × Nat
  deriving DecidableEq, Repr

/-- Which 5G COUNT goes into K'_ASME: uplink in idle mode, downlink in handover. -/
inductive Move where
  | idle
  | handover
  deriving DecidableEq, Repr

/-- 5G to EPS: K'_ASME from K_AMF, the eKSI takes the ngKSI value with the mapped
type, the COUNTs carry over and the EPS algorithms are those signalled earlier. -/
@[req "REQ-33501-8.6.1-001" "REQ-33501-8.6.1-003" "REQ-33501-8.6.1-004"]
def mapToEps (move : Move) (kamf : Octets) (ksi : Nat) (c : Counts) (signalled : Nat × Nat) :
    MappedContext :=
  { key := match move with
      | .idle => kasmeIdle kamf (natBE 4 c.uplink)
      | .handover => kasmeHo kamf (natBE 4 c.downlink)
    ksi := ⟨ksi, true⟩
    counts := c
    algs := signalled }

/-- What the EPS to 5G derivation takes besides K_ASME: the EPS uplink NAS COUNT of the
TAU or Attach request in idle mode, the NH of the EPS context at handover (clause 8.6.2). -/
inductive FromEps where
  | idle (epsUplinkCount : Nat)
  | handover (nh : Octets)
  deriving DecidableEq, Repr

/-- K'_AMF from K_ASME (Annex A.15.1 in idle mode, A.15.2 at handover). -/
def kamfFromEps (kasme : Octets) : FromEps → Octets
  | .idle c => kamfFromKasmeIdle kasme (natBE 4 c)
  | .handover nh => kamfFromKasmeHo kasme nh

/-- EPS to 5G: K'_AMF from K_ASME (A.15), the ngKSI takes the eKSI value with the
mapped type and the 5G COUNTs start at 0. -/
@[req "REQ-33501-8.6.2-003"]
def mapTo5gs (kasme : Octets) (eksi : Nat) (input : FromEps) (algs : Nat × Nat) :
    MappedContext :=
  { key := kamfFromEps kasme input, ksi := ⟨eksi, true⟩, counts := ⟨0, 0⟩, algs := algs }

/-- The eKSI of the mapped K'_ASME takes its value from the ngKSI, with the type "mapped". -/
@[req "REQ-33501-8.6.1-002"]
theorem mapped_eksi_from_ngksi (move : Move) (kamf : Octets) (ngKsi : Nat) (c : Counts)
    (signalled : Nat × Nat) :
    (mapToEps move kamf ngKsi c signalled).ksi = { value := ngKsi, mapped := true } :=
  rfl

/-- The ngKSI of the mapped K'_AMF takes its value from the eKSI, with the type "mapped". -/
@[req "REQ-33501-8.6.2-002"]
theorem mapped_ngksi_from_eksi (kasme : Octets) (eksi : Nat) (input : FromEps)
    (algs : Nat × Nat) :
    (mapTo5gs kasme eksi input algs).ksi = { value := eksi, mapped := true } :=
  rfl

/-- The mapped K'_AMF is derived from K_ASME (A.15) with the EPS uplink NAS COUNT of the
enclosed TAU message in idle mode, and with the NH at handover. -/
@[req "REQ-33501-8.6.2-001"]
theorem mapped_kamf_from_tau_count_or_nh (kasme : Octets) (eksi tauUplinkCount : Nat)
    (nh : Octets) (algs : Nat × Nat) :
    (mapTo5gs kasme eksi (.idle tauUplinkCount) algs).key =
        kamfFromKasmeIdle kasme (natBE 4 tauUplinkCount) ∧
      (mapTo5gs kasme eksi (.handover nh) algs).key = kamfFromKasmeHo kasme nh :=
  ⟨rfl, rfl⟩

theorem mapped_types (m : Move) (k : Octets) (i : Nat) (c : Counts) (a : Nat × Nat)
    (f : FromEps) :
    (mapToEps m k i c a).ksi.mapped = true ∧ (mapTo5gs k i f a).ksi.mapped = true := ⟨rfl, rfl⟩

/-! ## The 5G contexts of a UE that moves between systems -/

/-- A 5G NAS security context of the UE, native or mapped. -/
structure Ctx5 (α : Type) where
  data : α
  mapped : Bool
  deriving DecidableEq, Repr

/-- The 5G contexts a UE holds: the current one, and a full native non-current one that a
mapped current context may have displaced. -/
structure UeContexts (α : Type) where
  current : Option (Ctx5 α)
  nonCurrent : Option α
  deriving DecidableEq, Repr

/-- Back in 5GS (clauses 8.2 and 8.5.2): any mapped 5G context is deleted, then a
full native non-current one becomes the current one. A native current context that no
non-current one replaces stays. -/
@[req "REQ-33501-8.2-002" "REQ-33501-8.2-003"]
def UeContexts.backIn5gs {α : Type} (u : UeContexts α) : UeContexts α :=
  { current := match u.nonCurrent with
      | some n => some ⟨n, false⟩
      | none => u.current.filter (!·.mapped),
    nonCurrent := none }

/-- No mapped 5G context survives the return to 5GS. -/
theorem UeContexts.backIn5gs_no_mapped {α : Type} (u : UeContexts α) :
    ∀ c ∈ u.backIn5gs.current, c.mapped = false := by
  intro c hc
  unfold UeContexts.backIn5gs at hc
  cases hn : u.nonCurrent with
  | some n => simp [hn] at hc; subst hc; rfl
  | none => simp [hn, Option.mem_def, Option.filter_eq_some_iff] at hc; simpa using hc.2

/-- A native current context stays current when there is no non-current one. -/
theorem UeContexts.backIn5gs_keeps_native {α : Type} (n : α) :
    (UeContexts.backIn5gs ⟨some ⟨n, false⟩, none⟩).current = some ⟨n, false⟩ := rfl

/-- The non-current native context becomes the current one. -/
theorem UeContexts.backIn5gs_promotes {α : Type} (c : Option (Ctx5 α)) (n : α) :
    (UeContexts.backIn5gs ⟨c, some n⟩).current = some ⟨n, false⟩ := rfl

/-- When the tracking area update in EPS has succeeded, the UE deletes any mapped 5G security
context and then makes a full native non-current one the current one. -/
@[req "REQ-33501-8.5.2-013" "REQ-33501-8.5.2-014"]
def ueContextsAfterEpsTau {α : Type} (tauSucceeded : Bool) (u : UeContexts α) : UeContexts α :=
  if tauSucceeded then
    { current := match u.nonCurrent with
        | some n => some ⟨n, false⟩
        | none => u.current.filter (!·.mapped),
      nonCurrent := none }
  else u

theorem after_tau_no_mapped {α : Type} (u : UeContexts α) :
    ∀ c ∈ (ueContextsAfterEpsTau true u).current, c.mapped = false :=
  u.backIn5gs_no_mapped

/-- The Registration Request: security capability, mapped 5G-GUTI, the enclosed
EPS protected TAU or Attach, and integrity only with a current 5G context. `epsCount` is the
uplink EPS NAS COUNT that protects the enclosed message. -/
structure EpsRegistration where
  capability : Octets
  mappedGuti : Nat
  nativeGuti : Option (Nat × Nat)
  enclosed : Octets
  epsCount : Nat
  mac : Option Octets
  deriving DecidableEq, Repr

/-- The UE builds the request; its stored EPS uplink COUNT is then incremented by one
(clause 8.2), while the K'_AMF derivation uses the COUNT of the enclosed message. -/
@[req "REQ-33501-8.2-004" "REQ-33501-8.2-006" "REQ-33501-8.2-007"]
def ueEpsRegistration (capability : Octets) (mappedGuti : Nat) (tau : Octets)
    (epsProtect : Nat → Octets → Octets) (encode : EpsRegistration → Octets)
    (epsUplink : Nat) (current : Option (Nat × Nat × (Octets → Octets))) :
    EpsRegistration × Nat :=
  let request : EpsRegistration :=
    { capability, mappedGuti, enclosed := epsProtect epsUplink tau, epsCount := epsUplink
      nativeGuti := current.map fun c => (c.1, c.2.1), mac := none }
  ({ request with mac := current.map fun c => c.2.2 (encode request) }, epsUplink + 1)

/-- With a current 5G security context the request carries the 5G-GUTI and the ngKSI that
identify it, and is integrity protected with that context. -/
@[req "REQ-33501-8.2-005"]
theorem request_with_current_context_is_identified_and_protected (capability : Octets)
    (mappedGuti : Nat) (tau : Octets) (epsProtect : Nat → Octets → Octets)
    (encode : EpsRegistration → Octets) (epsUplink guti ngKsi : Nat)
    (protectWithCurrentContext : Octets → Octets) :
    let request := (ueEpsRegistration capability mappedGuti tau epsProtect encode epsUplink
      (current := some (guti, ngKsi, protectWithCurrentContext))).1
    request.nativeGuti = some (guti, ngKsi) ∧
      request.mac = some (protectWithCurrentContext (encode { request with mac := none })) :=
  ⟨rfl, rfl⟩

theorem unprotected_without_context (c : Octets) (g : Nat) (e : Octets)
    (p : Nat → Octets → Octets) (enc : EpsRegistration → Octets) (n : Nat) :
    (ueEpsRegistration c g e p enc n none).1.mac = none := rfl

/-- The stored COUNT moves on by one, the message keeps the old one. -/
theorem eps_count_increment (c : Octets) (g : Nat) (e : Octets)
    (p : Nat → Octets → Octets) (enc : EpsRegistration → Octets) (n : Nat)
    (cur : Option (Nat × Nat × (Octets → Octets))) :
    (ueEpsRegistration c g e p enc n cur).1.epsCount = n ∧
      (ueEpsRegistration c g e p enc n cur).2 = n + 1 :=
  ⟨rfl, rfl⟩

/-- The Context Request the AMF sends to the MME named by the mapped 5G-GUTI, with the
enclosed TAU or Attach request. -/
structure ContextRequest where
  mme : Nat
  enclosed : Octets
  deriving DecidableEq, Repr

@[req "REQ-33501-8.2-008" "REQ-33501-8.2-009"]
def amfContextRequest (mmeOfGuti : Nat → Nat) (reg : EpsRegistration) : ContextRequest :=
  { mme := mmeOfGuti reg.mappedGuti, enclosed := reg.enclosed }

/-- The MME sends the UE context only when the enclosed message verifies with the context
it stores. -/
def mmeOnContextRequest {α : Type} (verify : α → Octets → Bool) (stored : α)
    (request : ContextRequest) : Option α :=
  if verify stored request.enclosed then some stored else none

@[req "REQ-33501-8.2-010"]
theorem mme_sends_context_iff_verified {α : Type} (verify : α → Octets → Bool) (stored : α)
    (request : ContextRequest) :
    mmeOnContextRequest verify stored request = some stored ↔
      verify stored request.enclosed = true := by
  unfold mmeOnContextRequest
  split <;> simp [*]

/-- What the AMF does with the request and the MME's answer. -/
inductive EpsOutcome where
  /-- the 5G context verified the request; EPS parameters are dropped -/
  | useNative
  /-- treated as unprotected: derive a mapped context -/
  | mapped
  /-- treated as unprotected: run primary authentication -/
  | authenticate
  /-- the MME rejected the enclosed message -/
  | noContext
  deriving DecidableEq, Repr

/-- The AMF fetches the context from the MME, which verifies the enclosed TAU or
Attach; then the AMF verifies the 5G integrity when it holds the context. -/
def amfOnEpsRegistration (mmeVerifies : Bool) (nativeCheck : Option Bool) (preferMapped : Bool) :
    EpsOutcome :=
  if nativeCheck = some true then .useNative
  else if !mmeVerifies then .noContext
  else if preferMapped then .mapped else .authenticate

/-- The AMF verifies the integrity of the Registration Request when it holds the 5G
security context that the 5G-GUTI of the request identifies. `none`: no 5G-GUTI, no such
context or no code to verify. -/
@[req "REQ-33501-8.2-011"]
def amfVerifyRegistrationByGuti (contextOfGuti : Nat → Option (Octets → Octets))
    (encode : EpsRegistration → Octets) (reg : EpsRegistration) : Option Bool :=
  match reg.nativeGuti with
  | some (guti, _) =>
    (contextOfGuti guti).bind fun integrity =>
      reg.mac.map fun mac => integrity (encode { reg with mac := none }) == mac
  | none => none

/-- What the AMF does with a Registration Request from EPS: its own verification of the request
with the 5G context of the 5G-GUTI, and the decision that follows from it. -/
def amfHandleEpsRegistration (contextOfGuti : Nat → Option (Octets → Octets))
    (encode : EpsRegistration → Octets) (mmeVerifies preferMapped : Bool)
    (reg : EpsRegistration) : EpsOutcome :=
  amfOnEpsRegistration mmeVerifies (amfVerifyRegistrationByGuti contextOfGuti encode reg)
    preferMapped

/-- When the verification of the Registration Request fails, or the 5G context is not
available, the AMF treats it as it treats the same request without protection. -/
@[req "REQ-33501-8.2-013"]
theorem unverified_registration_treated_as_unprotected
    (contextOfGuti : Nat → Option (Octets → Octets)) (encode : EpsRegistration → Octets)
    (mmeVerifies preferMapped : Bool) (reg : EpsRegistration)
    (h : amfVerifyRegistrationByGuti contextOfGuti encode reg ≠ some true) :
    amfHandleEpsRegistration contextOfGuti encode mmeVerifies preferMapped reg =
      amfHandleEpsRegistration contextOfGuti encode mmeVerifies preferMapped
        { reg with nativeGuti := none, mac := none } := by
  have unprotected : amfVerifyRegistrationByGuti contextOfGuti encode
      { reg with nativeGuti := none, mac := none } = none := rfl
  simp [amfHandleEpsRegistration, amfOnEpsRegistration, unprotected, h]

/-- In that case, with the context of the source MME at hand, the AMF either derives a mapped
5G context from it or initiates a primary authentication, as it chooses. -/
@[req "REQ-33501-8.2-014"]
theorem unverified_registration_mapped_or_authenticated
    (contextOfGuti : Nat → Option (Octets → Octets)) (encode : EpsRegistration → Octets)
    (preferMapped : Bool) (reg : EpsRegistration)
    (h : amfVerifyRegistrationByGuti contextOfGuti encode reg ≠ some true) :
    amfHandleEpsRegistration contextOfGuti encode (mmeVerifies := true) preferMapped reg =
      if preferMapped then .mapped else .authenticate := by
  simp [amfHandleEpsRegistration, amfOnEpsRegistration, h]

theorem native_wins (m p : Bool) : amfOnEpsRegistration m (some true) p = .useNative := by
  simp [amfOnEpsRegistration]

/-- The EPS security parameters of the Context Response that the AMF still holds after it has
decided what to do with the Registration Request. -/
def amfEpsParametersKept {α : Type} (mmeVerifies : Bool) (nativeCheck : Option Bool)
    (preferMapped : Bool) (received : Option α) : Option α :=
  if amfOnEpsRegistration mmeVerifies nativeCheck preferMapped = .useNative then none
  else received

/-- When the 5G context verifies the request the AMF disposes of the EPS parameters. -/
@[req "REQ-33501-8.2-012"]
theorem eps_parameters_disposed_on_success {α : Type}
    (contextOfGuti : Nat → Option (Octets → Octets)) (encode : EpsRegistration → Octets)
    (mmeVerifies preferMapped : Bool) (reg : EpsRegistration) (received : Option α)
    (h : amfVerifyRegistrationByGuti contextOfGuti encode reg = some true) :
    amfEpsParametersKept mmeVerifies (amfVerifyRegistrationByGuti contextOfGuti encode reg)
      preferMapped received = none := by
  simp [amfEpsParametersKept, amfOnEpsRegistration, h]

/-- A mapped context uses the COUNT of the enclosed message, identifies the EPS
context by ngKSI, stores the EPS algorithms and is activated by NAS SMC. -/
structure MappedSmc where
  context : MappedContext
  epsAlgs : Nat × Nat
  deriving DecidableEq, Repr

/-- Both sides derive the mapped 5G context from K_ASME and the COUNT of the enclosed TAU
or Attach (idle mode mobility, clause 8.6.2); the AMF puts the ngKSI and the stored EPS
algorithms in the NAS SMC. -/
def amfMappedSmc (kasme : Octets) (eksi : Nat) (enclosedCount : Nat) (epsAlgs nas : Nat × Nat) :
    MappedSmc :=
  ⟨mapTo5gs kasme eksi (.idle enclosedCount) nas, epsAlgs⟩

/-- The ngKSI of the NAS SMC for a mapped context carries the eKSI of the EPS context it
was derived from, with the type "mapped", so that the UE can find that context. -/
@[req "REQ-33501-8.2-016"]
theorem mapped_smc_includes_ngksi_of_eps_context (kasme : Octets) (eksi enclosedCount : Nat)
    (epsAlgs nas : Nat × Nat) :
    (amfMappedSmc kasme eksi enclosedCount epsAlgs nas).context.ksi =
      { value := eksi, mapped := true } :=
  rfl

/-- The mapped 5G context as the AMF stores it, with the selected EPS NAS algorithms. -/
structure StoredMappedContext where
  context : MappedContext
  selectedEpsAlgs : Nat × Nat
  deriving DecidableEq, Repr

/-- On a Registration Request that encloses a TAU or Attach request, the AMF derives K'_AMF
from K_ASME with the EPS uplink COUNT of that enclosed message, stores the selected EPS
algorithms in the mapped context and includes them in the NAS SMC. -/
@[req "REQ-33501-8.2-015" "REQ-33501-8.2-018"]
def amfCreateMappedContext (kasme : Octets) (eksi : Nat) (reg : EpsRegistration)
    (selectedEpsAlgs nas : Nat × Nat) : StoredMappedContext × MappedSmc :=
  let smc := amfMappedSmc kasme eksi reg.epsCount selectedEpsAlgs nas
  (⟨smc.context, selectedEpsAlgs⟩, smc)

/-- The UE takes the EPS security context that the value field of the ngKSI names, when the
type says mapped, and derives the mapped 5G context from it with the COUNT of the request
it sent. -/
@[req "REQ-33501-8.2-020"]
def ueMappedFromSmc (epsContexts : List (Nat × Octets)) (smc : MappedSmc)
    (reg : EpsRegistration) : Option MappedContext :=
  if smc.context.ksi.mapped then
    (epsContexts.lookup smc.context.ksi.value).map fun kasme =>
      mapTo5gs kasme smc.context.ksi.value (.idle reg.epsCount) smc.context.algs
  else none

/-- UE and AMF derive the same mapped K'_AMF, ngKSI and COUNTs. -/
theorem idle_mapping_agree (epsContexts : List (Nat × Octets)) (kasme : Octets) (eksi : Nat)
    (reg : EpsRegistration) (epsAlgs nas : Nat × Nat)
    (h : epsContexts.lookup eksi = some kasme) :
    ueMappedFromSmc epsContexts (amfMappedSmc kasme eksi reg.epsCount epsAlgs nas) reg =
      some (amfMappedSmc kasme eksi reg.epsCount epsAlgs nas).context := by
  simp [ueMappedFromSmc, amfMappedSmc, mapTo5gs, h]

/-- The UE verifies the NAS SMC with the NAS integrity key of the mapped context it
activated. -/
@[req "REQ-33501-8.2-021"]
def ueVerifiesMappedSmc (nia : Octets → MappedSmc → Octets) (context : MappedContext)
    (smc : MappedSmc) (mac : Octets) : Bool :=
  mac == nia (algKey context.key .nasInt (UInt8.ofNat smc.context.algs.1) 128) smc

theorem mapped_smc_verified (nia : Octets → MappedSmc → Octets) (context : MappedContext)
    (smc : MappedSmc) :
    ueVerifiesMappedSmc nia context smc
      (nia (algKey context.key .nasInt (UInt8.ofNat smc.context.algs.1) 128) smc) = true := by
  simp [ueVerifiesMappedSmc]

/-- The message the AMF sends once the 5G security context of the registration is settled. -/
inductive AfterContextSettled where
  | nasSecurityModeCommand
  | registrationAccept
  deriving DecidableEq, Repr

/-- When a mapped context was created, or the native context was changed, the AMF activates the
resulting context with a NAS SMC before any Registration Accept. -/
@[req "REQ-33501-8.2-017"]
def amfMessageAfterContextSettled (mappedContextCreated nativeContextChanged : Bool) :
    AfterContextSettled :=
  if mappedContextCreated || nativeContextChanged then .nasSecurityModeCommand
  else .registrationAccept

/-- The context that protects the Registration Accept: the one a NAS SMC activated, else
the current native one. -/
def acceptContext {α : Type} (activatedBySmc : Option α) (currentNative : α) : α :=
  activatedBySmc.getD currentNative

/-- Without a NAS SMC the Registration Accept is protected with the native context that
protected the Registration Request. -/
@[req "REQ-33501-8.2-023"]
theorem accept_uses_native_context_without_smc {α : Type} (native : α) :
    acceptContext (activatedBySmc := none) native = native :=
  rfl

@[req "REQ-33501-8.2-022"]
theorem accept_after_smc {α : Type} (activated native : α) :
    acceptContext (some activated) native = activated :=
  rfl

/-- When no NAS SMC is needed the AMF may skip it (`skips`) and protect the Registration
Accept with the native context that the 5G-GUTI and ngKSI of the Registration Request
identify. -/
@[req "REQ-33501-8.2-019"]
def amfAcceptContextWithoutSmc {α : Type} (needed skips : Bool)
    (contexts : List ((Nat × Nat) × α)) (reg : EpsRegistration) : Option α :=
  if !needed && skips then reg.nativeGuti.bind (List.lookup · contexts) else none

/-- The UE activates the mapped context to verify the SMC, and derives K_gNB from
the new K_AMF on a later AS SMC. -/
def ueKgnbFrom (kamf : Octets) (count : UInt32) : Octets := kgnb kamf count .threeGpp

/-- When the UE receives an AS SMC, it derives the initial K_gNB from the new K_AMF as the AMF
does, with the uplink NAS COUNT of the NAS Security Mode Complete. -/
@[req "REQ-33501-8.2-024"]
def ueKgnbOnAsSmc (asSmcReceived : Bool) (newKamf : Octets) (smcCompleteUplinkCount : UInt32) :
    Option Octets :=
  if asSmcReceived then some (ueKgnbFrom newKamf smcCompleteUplinkCount) else none

/-! ## Handover from 5GS to EPS (clause 8.3) -/

/-- The EPS context the source AMF sends to the MME. -/
structure ForwardedEps where
  kasme : Octets
  eksi : TypedKsi
  counts : Counts
  epsAlgs : Nat × Nat
  initialUplinkCount : Nat
  /-- the initial K_eNB, from K'_ASME and the uplink COUNT 2^32 - 1 -/
  keNb : Octets
  /-- the NH after two derivations, with NCC 2 -/
  nh : Octets
  ncc : Nat
  nrCapabilities : Option Octets := none
  epsCapabilities : Option Octets := none
  deriving DecidableEq, Repr

/-- The NH of the mapped EPS context: derived twice, the first time from the initial
K_eNB (TS 33.401 Annex A.4), so that it is paired with NCC 2. -/
def epsNhTwice (kasme keNb : Octets) : Octets :=
  Crypto.KdfEps.nextHopEps kasme (Crypto.KdfEps.nextHopEps kasme keNb)

/-- K'_ASME uses the current downlink COUNT; K_eNB uses the uplink value
2^32 - 1; the NH is derived twice; no 5G key leaves the 5G system. -/
def amfForwardEps (kamf : Octets) (ksi : Nat) (c : Counts) (stored : Nat × Nat) : ForwardedEps :=
  let m := mapToEps .handover kamf ksi c stored
  let keNb := Crypto.KdfEps.keNB m.key 0xFFFFFFFF
  { kasme := m.key, eksi := m.ksi, counts := m.counts, epsAlgs := m.algs,
    initialUplinkCount := 2 ^ 32 - 1, keNb, nh := epsNhTwice m.key keNb, ncc := 2 }

/-- The Forward Relocation content with the UE's NR security capabilities added. -/
def withNrCapabilities (f : ForwardedEps) (caps : Option Octets) : ForwardedEps :=
  { f with nrCapabilities := caps }

@[req "REQ-33501-8.3.2-005"]
theorem forwarded_key (kamf : Octets) (k : Nat) (c : Counts) (a : Nat × Nat) :
    (amfForwardEps kamf k c a).kasme = kasmeHo kamf (natBE 4 c.downlink) ∧
      (amfForwardEps kamf k c a).keNb =
        Crypto.KdfEps.keNB (amfForwardEps kamf k c a).kasme 0xFFFFFFFF ∧
      (amfForwardEps kamf k c a).ncc = 2 := ⟨rfl, rfl, rfl⟩

/-- The source AMF prepares the Forward Relocation Request only for a UE whose access rights
and security capabilities allow the move: the mapped EPS context with K'_ASME from the current
downlink COUNT, the eKSI, the COUNTs, the UE's EPS security capabilities and the stored EPS
algorithms. It then increments its downlink COUNT. -/
@[req "REQ-33501-8.3.2-002" "REQ-33501-8.3.2-004"]
def amfPrepareHandoverToEps (accessAllowed capabilitiesOk : Bool) (kamf : Octets) (ksi : Nat)
    (c : Counts) (stored : Nat × Nat) (epsCapabilities : Octets) :
    Option (ForwardedEps × Counts) :=
  if accessAllowed && capabilitiesOk then
    some ({ amfForwardEps kamf ksi c stored with epsCapabilities := some epsCapabilities },
      { c with downlink := c.downlink + 1 })
  else none

/-- The Forward Relocation Request carries K'_ASME derived from K_AMF with the current downlink
NAS COUNT, the eKSI, the COUNTs, the UE's EPS security capabilities and the selected EPS NAS
algorithms; the source AMF then increments its downlink NAS COUNT by one. -/
@[req "REQ-33501-8.3.2-003" "REQ-33501-8.3.2-006"]
theorem forwarded_request_contents (accessAllowed capabilitiesOk : Bool) (kamf : Octets)
    (ksi : Nat) (c c' : Counts) (stored : Nat × Nat) (caps : Octets) (f : ForwardedEps)
    (h : amfPrepareHandoverToEps accessAllowed capabilitiesOk kamf ksi c stored caps =
      some (f, c')) :
    f.kasme = kasmeHo kamf (natBE 4 c.downlink) ∧ f.eksi = ⟨ksi, true⟩ ∧ f.counts = c ∧
      f.epsCapabilities = some caps ∧ f.epsAlgs = stored ∧ c'.downlink = c.downlink + 1 := by
  unfold amfPrepareHandoverToEps at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp at h

/-- The Forward Relocation Request as the source AMF sends it: the prepared context, with the
UE's NR security capabilities when the source AMF chooses to send them. -/
@[req "REQ-33501-8.3.2-007"]
def amfForwardRelocationRequestToEps (accessAllowed capabilitiesOk : Bool) (kamf : Octets)
    (ksi : Nat) (c : Counts) (stored : Nat × Nat) (epsCapabilities : Octets)
    (nrCapabilities : Option Octets) : Option (ForwardedEps × Counts) :=
  (amfPrepareHandoverToEps accessAllowed capabilitiesOk kamf ksi c stored epsCapabilities).map
    fun r => (withNrCapabilities r.1 nrCapabilities, r.2)

/-- The EPS NAS keys (K_NASenc, K_NASint) from K_ASME and the EPS algorithms (TS 33.401
Annex A.7). -/
def epsNasKeys (kasme : Octets) (algs : Nat × Nat) : Octets × Octets :=
  (Crypto.KdfEps.epsAlgKey kasme .nasEnc (UInt8.ofNat algs.1) 128,
    Crypto.KdfEps.epsAlgKey kasme .nasInt (UInt8.ofNat algs.2) 128)

/-- The target MME derives the EPS NAS keys from the received K'_ASME and algorithms. -/
@[req "REQ-33501-8.3.2-008"]
def mmeNasKeys (f : ForwardedEps) : Octets × Octets := epsNasKeys f.kasme f.epsAlgs

/-- The handover signalling back to the UE. -/
structure HoCommandToEps where
  targetContainer : Octets
  countLsb : Nat
  deriving DecidableEq, Repr

/-- The Forward Relocation Response of the target MME to the source AMF. -/
structure ForwardRelocationResponse where
  targetContainer : Octets
  deriving DecidableEq, Repr

/-- The source AMF puts the target-to-source container of the response, with the 8 LSB of the
downlink COUNT of the context it prepared (the one K'_ASME was derived with), into the Handover
Command to the source node. -/
@[req "REQ-33501-8.3.2-010"]
def amfHandoverCommandToEps (response : ForwardRelocationResponse) (prepared : ForwardedEps) :
    HoCommandToEps :=
  { targetContainer := response.targetContainer, countLsb := prepared.counts.downlink % 256 }

/-- The target MME puts the target to source transparent container received from the target
eNB into the Forward Relocation Response. -/
@[req "REQ-33501-8.3.2-009"]
def mmeForwardRelocationResponse (containerFromTargetEnb : Octets) : ForwardRelocationResponse :=
  ⟨containerFromTargetEnb⟩

/-- The Handover Command that the source gNB/ng-eNB sends to the UE. -/
structure HoCommandToUe where
  targetContainer : Octets
  countLsb : Nat
  deriving DecidableEq, Repr

/-- The source gNB/ng-eNB puts the container and the 8 LSB of the downlink COUNT received from
the AMF into the Handover Command to the UE. -/
@[req "REQ-33501-8.3.2-011"]
def gnbHandoverCommandToUe (fromAmf : HoCommandToEps) : HoCommandToUe :=
  ⟨fromAmf.targetContainer, fromAmf.countLsb⟩

/-- The source gNB/ng-eNB passes the container and the 8 LSB of the COUNT of the K'_ASME
derivation on to the UE. -/
theorem ue_receives_container_and_count (accessAllowed capabilitiesOk : Bool) (kamf : Octets)
    (ksi : Nat) (c c' : Counts) (stored : Nat × Nat) (caps : Octets) (f : ForwardedEps)
    (h : amfPrepareHandoverToEps accessAllowed capabilitiesOk kamf ksi c stored caps =
      some (f, c')) (container : Octets) :
    let command := gnbHandoverCommandToUe (amfHandoverCommandToEps ⟨container⟩ f)
    command.targetContainer = container ∧ command.countLsb = c.downlink % 256 := by
  have counts := (forwarded_request_contents accessAllowed capabilitiesOk kamf ksi c c' stored
    caps f h).2.2.1
  simp [gnbHandoverCommandToUe, amfHandoverCommandToEps, counts]

/-- The handover command carries the 8 low bits of the downlink COUNT used. -/
def handoverCount (downlink : Nat) : Nat := downlink % 256

/-- The first value not below the stored COUNT whose 8 low bits are `lsb`. -/
def firstWithLsb (stored lsb : Nat) : Nat :=
  if stored ≤ stored - stored % 256 + lsb then stored - stored % 256 + lsb
  else stored - stored % 256 + lsb + 256

/-- The UE estimates the COUNT from the 8 bits: the first value not below its
stored one with those low bits. It accepts only a strictly greater one. -/
@[req "REQ-33501-8.3.2-012" "REQ-33501-8.3.2-013"]
def ueEstimateCount (stored lsb : Nat) : Option Nat :=
  if stored < firstWithLsb stored lsb then some (firstWithLsb stored lsb) else none

theorem estimate_fresh (s l e : Nat) (h : ueEstimateCount s l = some e) : s < e := by
  unfold ueEstimateCount at h
  split at h
  · simp only [Option.some.injEq] at h; omega
  · simp at h

/-- The first value with the 8 bits of `d` is `d` itself when `d` is ahead of the stored
value by 1 to 255. -/
theorem firstWithLsb_window (s d : Nat) (h1 : s < d) (h2 : d < s + 256) :
    firstWithLsb s (handoverCount d) = d := by
  unfold firstWithLsb handoverCount
  split <;> omega

/-- The estimate is the downlink COUNT the AMF used whenever that COUNT is ahead of the
UE's stored one by 1 to 255: the 8 bits are enough inside that window. -/
theorem estimate_correct (s d : Nat) (h1 : s < d) (h2 : d < s + 256) :
    ueEstimateCount s (handoverCount d) = some d := by
  unfold ueEstimateCount
  rw [firstWithLsb_window s d h1 h2]
  simp [h1]

/-- A downlink COUNT 256 or more ahead of the stored one is not estimated correctly: the
UE then derives a key the AMF did not use, so the AMF must not let the gap grow that far. -/
theorem estimate_wrong_outside_window (s : Nat) :
    ueEstimateCount s (handoverCount (s + 256)) ≠ some (s + 256) := by
  have e : firstWithLsb s (handoverCount (s + 256)) = s := by
    unfold firstWithLsb handoverCount
    split <;> omega
  unfold ueEstimateCount
  rw [e]
  simp

/-- The UE derives the same mapped context from the estimate, keeps the received
COUNT, and derives the initial K_eNB and the NH (NCC 2) like the MME. -/
@[req "REQ-33501-8.3.2-015"]
def ueHandoverToEps (kamf : Octets) (ksi : Nat) (c : Counts) (stored lsb : Nat)
    (algs : Nat × Nat) : Option (ForwardedEps × Counts) :=
  (ueEstimateCount stored lsb).map fun e =>
    (amfForwardEps kamf ksi ⟨c.uplink, e⟩ algs, ⟨c.uplink, e⟩)

/-- With the estimated downlink NAS COUNT the UE derives K'_ASME from K_AMF, and from K'_ASME
the initial K_eNB with the uplink NAS COUNT value 2^32 - 1. -/
@[req "REQ-33501-8.3.2-014" "REQ-33501-8.3.2-017"]
theorem ue_derives_mapped_keys_at_handover (kamf : Octets) (ksi : Nat) (c : Counts)
    (stored lsb : Nat) (algs : Nat × Nat) (e : Nat) (h : ueEstimateCount stored lsb = some e) :
    (ueHandoverToEps kamf ksi c stored lsb algs).map (fun r => (r.1.kasme, r.1.keNb)) =
      some (kasmeHo kamf (natBE 4 e),
        Crypto.KdfEps.keNB (kasmeHo kamf (natBE 4 e)) 0xFFFFFFFF) := by
  simp [ueHandoverToEps, h, amfForwardEps, mapToEps]

/-- The UE derives the EPS NAS keys as the MME did, with the EPS algorithms stored in the
ME. -/
theorem ue_nas_keys_as_mme (kamf : Octets) (k : Nat) (c : Counts) (s l : Nat) (a : Nat × Nat)
    (x : ForwardedEps × Counts) (h : ueHandoverToEps kamf k c s l a = some x) :
    epsNasKeys x.1.kasme a = mmeNasKeys x.1 := by
  obtain ⟨e, _, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

/-- When the estimate equals the value the AMF used, both sides hold the same K'_ASME,
K_eNB and NH. -/
theorem handover_keys_agree (kamf : Octets) (k : Nat) (c : Counts) (s l : Nat) (a : Nat × Nat)
    (x : ForwardedEps × Counts) (h : ueHandoverToEps kamf k c s l a = some x)
    (e : ueEstimateCount s l = some c.downlink) :
    x.1.kasme = (amfForwardEps kamf k c a).kasme ∧ x.1.keNb = (amfForwardEps kamf k c a).keNb ∧
      x.1.nh = (amfForwardEps kamf k c a).nh := by
  simp [ueHandoverToEps, e] at h
  subst h
  exact ⟨rfl, rfl, rfl⟩

/-- Whenever the AMF's COUNT is inside the window, the UE accepts the handover and ends with
the AMF's keys, with no further assumption on the estimate. -/
theorem handover_keys_agree_in_window (kamf : Octets) (k : Nat) (c : Counts) (s : Nat)
    (a : Nat × Nat) (h1 : s < c.downlink) (h2 : c.downlink < s + 256) :
    ∃ x, ueHandoverToEps kamf k c s (handoverCount c.downlink) a = some x ∧
      x.1 = amfForwardEps kamf k c a := by
  refine ⟨(amfForwardEps kamf k c a, c), ?_, rfl⟩
  simp [ueHandoverToEps, estimate_correct s c.downlink h1 h2]

/-- The AS keys of the UE after the handover: K_eNB* from {NH, NCC = 2} for the target cell
(TS 33.401 Annex A.5), then the RRC and UP keys with the algorithms of the target eNB
(Annex A.7). -/
structure EpsAsKeys where
  keNbStar : Octets
  kRrcEnc : Octets
  kRrcInt : Octets
  kUpEnc : Octets
  deriving DecidableEq, Repr

@[req "REQ-33501-8.3.2-019"]
def ueEpsAsKeys (f : ForwardedEps) (pci earfcn : Nat) (asAlgs : Nat × Nat) : EpsAsKeys :=
  let k := Crypto.KdfEps.keNBStar f.nh pci earfcn
  { keNbStar := k
    kRrcEnc := Crypto.KdfEps.epsAlgKey k .rrcEnc (UInt8.ofNat asAlgs.1) 128
    kRrcInt := Crypto.KdfEps.epsAlgKey k .rrcInt (UInt8.ofNat asAlgs.2) 128
    kUpEnc := Crypto.KdfEps.epsAlgKey k .upEnc (UInt8.ofNat asAlgs.1) 128 }

/-- The {NH, NCC} pair the UE derives at the handover and the K_eNB* it takes from it. -/
structure UeEpsNextHop where
  nh : Octets
  ncc : Nat
  keNbStar : Octets
  deriving DecidableEq, Repr

/-- The UE derives NH twice from K'_ASME (TS 33.401 Annex A.4), the first time from the
initial K_eNB, which gives the pair {NH, NCC = 2}, and from that NH the K_eNB* of the target
cell (Annex A.5). -/
@[req "REQ-33501-8.3.2-018"]
def ueDeriveNextHopAndKeNb (kasme initialKeNb : Octets) (pci earfcn : Nat) : UeEpsNextHop :=
  let nhOfNccOne := Crypto.KdfEps.nextHopEps kasme initialKeNb
  let nhOfNccTwo := Crypto.KdfEps.nextHopEps kasme nhOfNccOne
  { nh := nhOfNccTwo, ncc := 2, keNbStar := Crypto.KdfEps.keNBStar nhOfNccTwo pci earfcn }

/-- The UE derives the EPS NAS keys from K'_ASME as the MME does, with the EPS NAS algorithms
stored in the ME that the AMF provisioned in an earlier NAS SMC. -/
@[req "REQ-33501-8.3.2-016"]
def ueEpsNasKeys (f : ForwardedEps) (storedEpsAlgs : Nat × Nat) : Octets × Octets :=
  epsNasKeys f.kasme storedEpsAlgs

/-- What the UE keeps of the EPS algorithms a NAS Security Mode Command carried. -/
structure UeEpsAlgStore where
  epsAlgs : Option ChosenAlgs := none
  deriving DecidableEq, Repr

/-- The UE stores the EPS algorithms of a command; a command without them changes nothing. -/
def ueStoreEpsAlgs (s : UeEpsAlgStore) (c : NasSmcCommand) : UeEpsAlgStore :=
  { epsAlgs := storeEpsAlgs s.epsAlgs c }

/-- The UE's EPS NAS keys after mobility to EPS over N26, from the stored algorithms. -/
def ueEpsNasKeysFromStore (f : ForwardedEps) (s : UeEpsAlgStore) : Option (Octets × Octets) :=
  s.epsAlgs.map fun a => ueEpsNasKeys f (a.ciphering.val, a.integrity.val)

/-- The UE stores the EPS algorithms and uses them after mobility to EPS, whatever commands
without them come in between. -/
@[req "REQ-33501-6.7.2-007"]
theorem ue_uses_stored_eps_algs (f : ForwardedEps) (s : UeEpsAlgStore) (c : NasSmcCommand)
    (a : ChosenAlgs) (h : c.epsAlgs = some a) (later : List NasSmcCommand)
    (hl : ∀ d ∈ later, d.epsAlgs = none) :
    ueEpsNasKeysFromStore f (later.foldl ueStoreEpsAlgs (ueStoreEpsAlgs s c)) =
      some (ueEpsNasKeys f (a.ciphering.val, a.integrity.val)) := by
  have k : ∀ t : UeEpsAlgStore, later.foldl ueStoreEpsAlgs t = t := by
    induction later with
    | nil => intro t; rfl
    | cons d l ih =>
      intro t
      have hd : ueStoreEpsAlgs t d = t := by
        simp [ueStoreEpsAlgs, storeEpsAlgs, hl d List.mem_cons_self]
      rw [List.foldl_cons, hd]
      exact ih (fun e he => hl e (List.mem_cons_of_mem _ he)) t
  rw [k]
  simp [ueEpsNasKeysFromStore, ueStoreEpsAlgs, storeEpsAlgs, h]

/-- The keys the UE uses from the reception of the Handover Command on. -/
structure UeEpsKeysInUse where
  nas : Octets × Octets
  accessStratum : EpsAsKeys
  deriving DecidableEq, Repr

/-- The UE immediately takes the mapped EPS context into use, for NAS and for AS
communication. -/
@[req "REQ-33501-8.3.2-020"]
def ueTakeMappedEpsIntoUse (f : ForwardedEps) (storedEpsAlgs : Nat × Nat) (pci earfcn : Nat)
    (asAlgs : Nat × Nat) : UeEpsKeysInUse :=
  ⟨ueEpsNasKeys f storedEpsAlgs, ueEpsAsKeys f pci earfcn asAlgs⟩

/-- The Handover Complete message as the UE sends it: the message and its MAC ciphered, with
the RRC keys of the mapped EPS context that the UE derived from the Handover Command. -/
@[req "REQ-33501-8.3.2-021"]
def ueHandoverCompleteToEps (cipher mac : Octets → Octets → Octets) (kamf : Octets) (ksi : Nat)
    (c : Counts) (stored lsb : Nat) (algs : Nat × Nat) (pci earfcn : Nat) (asAlgs : Nat × Nat)
    (complete : Octets) : Option Octets :=
  (ueHandoverToEps kamf ksi c stored lsb algs).map fun r =>
    let keys := ueEpsAsKeys r.1 pci earfcn asAlgs
    cipher keys.kRrcEnc (complete ++ mac keys.kRrcInt complete)

/-- Once the handover to EPS has succeeded, the UE deletes any mapped 5G context and then
makes a full native non-current one the current one. -/
def afterHandoverComplete {α : Type} (handoverSucceeded : Bool) (u : UeContexts α) :
    UeContexts α :=
  if handoverSucceeded then u.backIn5gs else u

/-- After a successful handover to EPS no mapped 5G context is left as the current one. -/
@[req "REQ-33501-8.3.2-022"]
theorem handover_to_eps_deletes_mapped_context {α : Type} (u : UeContexts α) :
    ∀ c ∈ (afterHandoverComplete true u).current, c.mapped = false :=
  u.backIn5gs_no_mapped

/-- Once the mapped context is deleted, a full native non-current context becomes the current,
native one. -/
@[req "REQ-33501-8.3.2-023"]
theorem handover_to_eps_promotes_native_context {α : Type} (current : Option (Ctx5 α))
    (native : α) :
    (afterHandoverComplete true { current := current, nonCurrent := some native }).current =
      some { data := native, mapped := false } := rfl

/-! ## Handover from EPS to 5GS (clause 8.4) -/

/-- The first algorithm of the node's priority list that the UE supports. -/
def selectByPriority (configured supported : List Nat) : Option Nat :=
  configured.find? (supported.contains ·)

/-- The 5G ciphering and integrity algorithms a UE supports, or an AMF prefers in order. -/
structure Algs5g where
  ciphering : List Nat
  integrity : List Nat
  deriving DecidableEq, Repr

/-- The set assumed when the source MME sends no 5G security capabilities: NEA0, 128-NEA1 and
128-NEA2 for ciphering, 128-NIA1 and 128-NIA2 for integrity. -/
def defaultAlgs5g : Algs5g := ⟨[0, 1, 2], [1, 2]⟩

/-- The target AMF takes the received UE 5G security capabilities, else the default set, which
it then stores as the UE 5G security capabilities of the mapped context, and selects the
ciphering and the integrity algorithm of highest priority in its configured lists. -/
@[req "REQ-33501-8.4.2-004" "REQ-33501-8.4.2-005"]
def amfSelectNas (configured : Algs5g) (received : Option Algs5g) :
    Option Nat × Option Nat × Algs5g :=
  let capabilities := received.getD defaultAlgs5g
  (selectByPriority configured.ciphering capabilities.ciphering,
    selectByPriority configured.integrity capabilities.integrity, capabilities)

#guard amfSelectNas ⟨[2, 1, 0], [2, 1]⟩ none == (some 2, some 2, defaultAlgs5g)
#guard (amfSelectNas ⟨[3], [1]⟩ (some ⟨[0], [2]⟩)).1 == none

/-- The {NH, NCC} pair of the EPS context the MME sends. -/
structure EpsNhPair where
  nh : Octets
  ncc : Nat
  deriving DecidableEq, Repr

/-- The NAS container of the handover command: the NCC is the one paired with the NH
used for K'_AMF, not the NCC 0 that goes to the target gNB. -/
structure NasContainer where
  algs : Nat × Nat
  ksi : TypedKsi
  ncc : Nat
  mac : Octets
  deriving DecidableEq, Repr

structure TargetAmfState where
  kamf : Octets
  kgnbTemp : Octets
  downlink : Nat
  ncc : Nat
  nh : Octets
  epsAlgs : Nat × Nat
  kNasEnc : Octets
  kNasInt : Octets
  deriving DecidableEq, Repr

/-- The NAS MAC over the container (clause 6.9.2.3.3): taken with K_NASint, derived from K'_AMF
for the integrity algorithm the container names, with COUNT 2^32 - 1. -/
def containerMac (mac : Octets → Nat → NasContainer → Octets) (kamf : Octets)
    (bare : NasContainer) : Octets :=
  mac (algKey kamf .nasInt (UInt8.ofNat bare.algs.2) 128) (2 ^ 32 - 1) { bare with mac := [] }

/-- The target AMF maps the context from K_ASME and the NH, derives the temporary K_gNB with
uplink COUNT 2^32 - 1, builds the container (NCC of the MME's pair, MAC with COUNT 2^32 - 1),
then moves to NCC 1 with a fresh NH and increments the downlink COUNT. -/
@[req "REQ-33501-8.4.2-002" "REQ-33501-8.4.2-003" "REQ-33501-8.4.2-006"
  "REQ-33501-8.4.2-007"]
def targetAmfFromEps (kasme : Octets) (eksi : Nat) (mme : EpsNhPair)
    (epsAlgs nas : Nat × Nat) (mac : Octets → Nat → NasContainer → Octets) :
    NasContainer × TargetAmfState :=
  let k := (mapTo5gs kasme eksi (.handover mme.nh) nas).key
  let temp := kgnb k 0xFFFFFFFF .threeGpp
  let bare : NasContainer := ⟨nas, ⟨eksi, true⟩, mme.ncc, []⟩
  ({ bare with mac := containerMac mac k bare },
    { kamf := k, kgnbTemp := temp, downlink := 1, ncc := 1, nh := nextHop k temp, epsAlgs
      kNasEnc := algKey k .nasEnc (UInt8.ofNat nas.1) 128
      kNasInt := algKey k .nasInt (UInt8.ofNat nas.2) 128 })

/-- The pair the target AMF hands to the target gNB: the temporary K_gNB as NH, with NCC 0. -/
def gnbPairFromEps (st : TargetAmfState) : Octets × Nat := (st.kgnbTemp, 0)

/-- The target AMF keeps NCC 0 for the target gNB and derives the temporary K_gNB with the
mapped K_AMF and the uplink NAS COUNT 2^32 - 1. -/
@[req "REQ-33501-8.4.2-008"]
theorem target_amf_temp_key (k : Octets) (i : Nat) (mme : EpsNhPair) (e n : Nat × Nat)
    (m : Octets → Nat → NasContainer → Octets) :
    let st := (targetAmfFromEps k i mme e n m).2
    (gnbPairFromEps st).2 = 0 ∧ (gnbPairFromEps st).1 = kgnb st.kamf 0xFFFFFFFF .threeGpp :=
  ⟨rfl, rfl⟩

/-- The container carries the selected algorithms, the ngKSI of the mapped K_AMF, the NCC of
the NH it was derived from and a NAS MAC computed with K_NASint and COUNT 2^32 - 1. -/
@[req "REQ-33501-8.4.2-009" "REQ-33501-8.4.2-010" "REQ-33501-8.4.2-011"]
theorem target_amf_container (k : Octets) (i : Nat) (mme : EpsNhPair) (e n : Nat × Nat)
    (m : Octets → Nat → NasContainer → Octets) :
    let out := targetAmfFromEps k i mme e n m
    out.1.algs = n ∧ out.1.ksi = ⟨i, true⟩ ∧ out.1.ncc = mme.ncc ∧
      out.1.mac = m out.2.kNasInt (2 ^ 32 - 1) { out.1 with mac := [] } :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- After the NAS Container the AMF's downlink NAS COUNT is one more than the downlink COUNT
of the mapped context it built. -/
@[req "REQ-33501-8.4.2-012"]
theorem target_amf_increments_downlink_count (kasme : Octets) (eksi : Nat) (mme : EpsNhPair)
    (epsAlgs nas : Nat × Nat) (mac : Octets → Nat → NasContainer → Octets) :
    (targetAmfFromEps kasme eksi mme epsAlgs nas mac).2.downlink =
      (mapTo5gs kasme eksi (.handover mme.nh) nas).counts.downlink + 1 :=
  rfl

/-- The AMF moves to NCC 1, derives the next NH and stores the pair. -/
@[req "REQ-33501-8.4.2-013" "REQ-33501-8.4.2-014"]
theorem target_amf_nh (k : Octets) (i : Nat) (mme : EpsNhPair) (e n : Nat × Nat)
    (m : Octets → Nat → NasContainer → Octets) :
    let st := (targetAmfFromEps k i mme e n m).2
    st.ncc = 1 ∧ st.nh = nextHop st.kamf st.kgnbTemp :=
  ⟨rfl, rfl⟩

/-- What the target gNB/ng-eNB sets up: the AS algorithms it selects, K_gNB for its cell
with the received NCC, the AS keys below it and the keySetChangeIndicator. -/
structure GnbFromEps where
  algs : Option Nat × Option Nat
  kgnb : Octets
  ncc : Nat
  kRrcInt : Octets
  kRrcEnc : Octets
  kUpInt : Octets
  kUpEnc : Octets
  keySetChange : Bool
  deriving DecidableEq, Repr

/-- The target node selects the AS algorithms from the UE security capabilities by its own
priority, derives K_gNB from {NCC, NH} with A.11, keeps the NCC with it, derives the AS keys
and sets keySetChangeIndicator exactly when it received the NSCI. -/
@[req "REQ-33501-8.4.2-015" "REQ-33501-8.4.2-016" "REQ-33501-8.4.2-017"
  "REQ-33501-8.4.2-018"]
def targetGnbFromEps (cipherPriority integrityPriority cipherCaps integrityCaps : List Nat)
    (nh pci arfcn : Octets) (ncc : Nat) (nsci : Bool) : GnbFromEps :=
  let enc := selectByPriority cipherPriority cipherCaps
  let int := selectByPriority integrityPriority integrityCaps
  let k := kngranStarNr nh pci arfcn
  let e := UInt8.ofNat (enc.getD 0)
  let i := UInt8.ofNat (int.getD 0)
  { algs := (enc, int), kgnb := k, ncc, kRrcInt := algKey k .rrcInt i 128
    kRrcEnc := algKey k .rrcEnc e 128, kUpInt := algKey k .upInt i 128
    kUpEnc := algKey k .upEnc e 128, keySetChange := nsci }

/-- What the UE holds after the handover: the mapped K'_AMF, its K_gNB for the target
cell with NCC 0, the EPS algorithms of the MME. -/
structure UeFromEps where
  kamf : Octets
  kgnb : Octets
  ncc : Nat
  epsAlgs : Nat × Nat
  kNasEnc : Octets
  kNasInt : Octets
  deriving DecidableEq, Repr

/-- The UE derives the mapped K'_AMF from K_ASME and the NH named by the container's NCC,
the temporary K_gNB with COUNT 2^32 - 1, and from it K_gNB for the target cell: the same
steps as the AMF and the target gNB. -/
@[req "REQ-33501-8.4.2-019" "REQ-33501-8.4.2-020"]
def ueKeysFromEps (kasme : Octets) (nh pci arfcn : Octets) (mmeAlgs nas : Nat × Nat) :
    UeFromEps :=
  let k := kamfFromKasmeHo kasme nh
  let temp := kgnb k 0xFFFFFFFF .threeGpp
  { kamf := k, kgnb := kngranStarNr temp pci arfcn, ncc := 0, epsAlgs := mmeAlgs
    kNasEnc := algKey k .nasEnc (UInt8.ofNat nas.1) 128
    kNasInt := algKey k .nasInt (UInt8.ofNat nas.2) 128 }

/-- The Handover Complete message of the UE is an RRC message that PDCP ciphers and integrity
protects with the AS keys and algorithms of the current 5G security context; it is not sent
without them. -/
@[req "REQ-33501-8.4.2-025"]
def ueHandoverCompleteFromEps (cfg : FiveGLean.TS38323.PdcpConfig)
    (currentAs : FiveGLean.TS38323.SecurityConfig) (count : Nat) (message : List UInt8) :
    Option FiveGLean.TS38323.Protected :=
  if currentAs.active && cfg.kind.cipheringApplicable && cfg.macIPresent && cfg.integrityOn then
    some (FiveGLean.TS38323.protect cfg currentAs .uplink count 0 0 message)
  else none

theorem eps_to_5gs_kgnb_agree (kasme : Octets) (eksi : Nat) (mme : EpsNhPair)
    (epsAlgs nas : Nat × Nat) (m : Octets → Nat → NasContainer → Octets)
    (cp ip cc ic : List Nat) (pci arfcn : Octets) :
    let st := (targetAmfFromEps kasme eksi mme epsAlgs nas m).2
    let gnb := targetGnbFromEps cp ip cc ic (gnbPairFromEps st).1 pci arfcn
      (gnbPairFromEps st).2 false
    let ue := ueKeysFromEps kasme mme.nh pci arfcn epsAlgs nas
    gnb.kgnb = ue.kgnb ∧ gnb.ncc = ue.ncc ∧ st.kNasInt = ue.kNasInt ∧
      st.kNasEnc = ue.kNasEnc := ⟨rfl, rfl, rfl, rfl⟩

/-- The stored {NCC 1, NH} pair is what the UE computes for the next vertical derivation. -/
theorem eps_to_5gs_nh_agree (kasme : Octets) (eksi : Nat) (mme : EpsNhPair)
    (epsAlgs nas : Nat × Nat) (m : Octets → Nat → NasContainer → Octets) (pci arfcn : Octets) :
    (targetAmfFromEps kasme eksi mme epsAlgs nas m).2.nh =
      nextHop (ueKeysFromEps kasme mme.nh pci arfcn epsAlgs nas).kamf
        (kgnb (ueKeysFromEps kasme mme.nh pci arfcn epsAlgs nas).kamf 0xFFFFFFFF .threeGpp) := rfl

/-- The UE accepts the container only when its MAC verifies with the K_NASint of the K'_AMF it
derived. -/
def ueVerifiesContainer (mac : Octets → Nat → NasContainer → Octets) (kamf : Octets)
    (c : NasContainer) : Bool := c.mac == containerMac mac kamf c

/-- The container the target AMF builds verifies at the UE that holds the same K'_AMF. -/
theorem container_verifies (kasme : Octets) (eksi : Nat) (mme : EpsNhPair)
    (epsAlgs nas : Nat × Nat) (m : Octets → Nat → NasContainer → Octets) :
    ueVerifiesContainer m (kamfFromKasmeHo kasme mme.nh)
      (targetAmfFromEps kasme eksi mme epsAlgs nas m).1 = true := by
  simp [ueVerifiesContainer, containerMac, targetAmfFromEps, mapTo5gs, kamfFromEps]

/-- The UE verifies the NAS MAC; on failure it aborts and keeps the old
contexts. On success the mapped context becomes current and a native current context
becomes the non-current one. -/
@[req "REQ-33501-8.4.2-024"]
def ueHandoverFromEps {α : Type} (u : UeContexts α) (macOk : Bool) (mapped : α) : UeContexts α :=
  if macOk then
    { current := some ⟨mapped, true⟩,
      nonCurrent := match u.current with
        | some c => if c.mapped then u.nonCurrent else some c.data
        | none => u.nonCurrent }
  else u

/-- The UE computes the NAS MAC over the content of the NAS Container with K_NASint and compares
it with the received one. Only when they are equal does the handover go on with the mapped
context; otherwise it is aborted (`none`). -/
@[req "REQ-33501-8.4.2-021" "REQ-33501-8.4.2-022"]
def ueCheckContainerFromEps {α : Type} (nia : NascMacInput → BitVec 32) (kNasInt content : Octets)
    (receivedMac : BitVec 32) (u : UeContexts α) (mapped : α) : Option (UeContexts α) :=
  if nascMac nia kNasInt content = receivedMac then some (ueHandoverFromEps u true mapped)
  else none

/-- The security contexts of the UE after it checked the NAS Container: those of the handover
when the check succeeds, the ones it had when it aborts. -/
def ueContextsAfterContainer {α : Type} (nia : NascMacInput → BitVec 32)
    (kNasInt content : Octets) (receivedMac : BitVec 32) (u : UeContexts α) (mapped : α) :
    UeContexts α :=
  (ueCheckContainerFromEps nia kNasInt content receivedMac u mapped).getD u

/-- When the NAS MAC of the container does not verify, the UE keeps exactly the security contexts
it had: the newly derived one is not among them. -/
@[req "REQ-33501-8.4.2-023"]
theorem ue_keeps_contexts_on_container_failure {α : Type} (nia : NascMacInput → BitVec 32)
    (kNasInt content : Octets) (receivedMac : BitVec 32) (u : UeContexts α) (mapped : α)
    (h : nascMac nia kNasInt content ≠ receivedMac) :
    ueContextsAfterContainer nia kNasInt content receivedMac u mapped = u := by
  simp [ueContextsAfterContainer, ueCheckContainerFromEps, h]

theorem failed_mac_keeps {α : Type} (u : UeContexts α) (m : α) :
    ueHandoverFromEps u false m = u := rfl

/-- The native context of an earlier visit is not lost when the mapped one takes over. -/
theorem native_kept_after_handover {α : Type} (u : UeContexts α) (n m : α)
    (h : u.current = some ⟨n, false⟩) : (ueHandoverFromEps u true m).nonCurrent = some n := by
  simp [ueHandoverFromEps, h]

/-- The following registration: additional native 5G-GUTI when there is one,
protected with the mapped context. -/
structure PostHandoverRegistration where
  additionalGuti : Option Nat
  protectedByMapped : Bool
  deriving DecidableEq, Repr

def uePostHandoverRegistration (nativeGuti : Option Nat) : PostHandoverRegistration :=
  { additionalGuti := nativeGuti, protectedByMapped := true }

/-- A UE that holds a native context of an earlier visit provides the 5G-GUTI associated with it
as additional GUTI in the Registration Request that follows the handover. -/
@[req "REQ-33501-8.4.2-026"]
theorem native_guti_is_additional_guti (nativeGuti : Nat) :
    (uePostHandoverRegistration (some nativeGuti)).additionalGuti = some nativeGuti := rfl

/-- The UE protects the Registration Request that follows the handover with its current,
mapped, 5G security context. -/
@[req "REQ-33501-8.4.2-027"]
def ueProtectAfterHandover {α : Type} (u : UeContexts α) (protect : α → Octets → Octets)
    (message : Octets) : Option Octets :=
  (u.current.filter (·.mapped)).map fun c => protect c.data message

/-- A validated request lets the old AMF skip its check and hand over the native
context; activating it deletes the new mapped one. Without a native context a
primary authentication should run. -/
inductive PostHandover (α : Type) where
  | activateNative (ctx : α)
  | keepMapped
  | authenticate
  deriving DecidableEq, Repr

/-- The context request of the target AMF to the old AMF. -/
structure PostHandoverContextRequest where
  additionalGuti : Nat
  ueValidated : Bool
  deriving DecidableEq, Repr

/-- The target AMF validates the integrity of the Registration Request with the NAS integrity
key of the mapped security context. -/
@[req "REQ-33501-8.4.2-028"]
def targetAmfValidatesRegistration (mapped : TargetAmfState) (nia : Octets → Octets → Octets)
    (message mac : Octets) : Bool :=
  nia mapped.kNasInt message == mac

/-- The target AMF asks the old AMF only after it verified the Registration Request with the
mapped context, naming the additional GUTI and saying that the UE is validated. -/
@[req "REQ-33501-8.4.2-029"]
def targetContextRequest (mapped : TargetAmfState) (nia : Octets → Octets → Octets)
    (message mac : Octets) (reg : PostHandoverRegistration) : Option PostHandoverContextRequest :=
  if targetAmfValidatesRegistration mapped nia message mac then
    reg.additionalGuti.map fun g => { additionalGuti := g, ueValidated := true }
  else none

theorem context_request_after_validation (mapped : TargetAmfState)
    (nia : Octets → Octets → Octets) (message mac : Octets) (reg : PostHandoverRegistration)
    (r : PostHandoverContextRequest)
    (h : targetContextRequest mapped nia message mac reg = some r) :
    targetAmfValidatesRegistration mapped nia message mac = true ∧ r.ueValidated = true ∧
      reg.additionalGuti = some r.additionalGuti := by
  unfold targetContextRequest at h
  split at h
  · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨by assumption, rfl, hg⟩
  · cases h

/-- With the validated indication the old AMF skips the integrity check and returns the
native context it holds under that 5G-GUTI. -/
def oldAmfOnContextRequest {α : Type} (contexts : List (Nat × α)) (integrityCheck : Bool)
    (r : PostHandoverContextRequest) : Option α :=
  if r.ueValidated || integrityCheck then contexts.lookup r.additionalGuti else none

/-- When the request says the UE is validated, the old AMF returns the native context it
retrieves with the 5G-GUTI, whatever an integrity check would give. -/
@[req "REQ-33501-8.4.2-030"]
theorem validated_ue_context_transferred_without_check {α : Type} (contexts : List (Nat × α))
    (guti : Nat) (integrityCheck : Bool) :
    oldAmfOnContextRequest contexts integrityCheck
        { additionalGuti := guti, ueValidated := true } =
      contexts.lookup guti :=
  rfl

/-- What the AMF does with the native context after the handover: without one, it runs a
primary authentication when the local operator policy asks for it. -/
@[req "REQ-33501-8.4.2-033"]
def amfPostHandover {α : Type} (validated : Bool) (native : Option α) (activate policyAuth : Bool) :
    PostHandover α :=
  match validated, native with
  | true, some c => if activate then .activateNative c else .keepMapped
  | true, none => if policyAuth then .authenticate else .keepMapped
  | false, _ => .keepMapped

/-- What the AMF does next and whether it keeps the mapped context. -/
def postHandoverSteps {α : Type} : PostHandover α → Bool × Bool
  | .activateNative _ => (true, false)
  | .keepMapped => (false, true)
  | .authenticate => (false, true)

/-- Activating the native context takes a NAS SMC, and the new mapped context is deleted. -/
theorem activating_native_runs_smc_and_drops_mapped {α : Type} (c : α) (p : Bool) :
    amfPostHandover true (some c) true p = .activateNative c ∧
      postHandoverSteps (amfPostHandover true (some c) true p) = (true, false) :=
  ⟨rfl, rfl⟩

theorem no_native_authenticates {α : Type} (a : Bool) :
    amfPostHandover (α := α) true none a true = .authenticate := rfl

/-- The NAS procedure the AMF starts after the handover. -/
inductive AmfNasProcedure (α : Type) where
  | securityModeCommand (context : α)

/-- When the AMF decides to activate the native security context, it does so with a NAS
security mode command. -/
@[req "REQ-33501-8.4.2-031"]
def amfActivateNative {α : Type} (decidesToActivate : Bool) (native : α) :
    Option (AmfNasProcedure α) :=
  if decidesToActivate then some (.securityModeCommand native) else none

/-- The new mapped 5G context the AMF keeps after the handover: deleted when the handover is
not completed successfully. -/
@[req "REQ-33501-8.4.2-032"]
def amfMappedAfterHandover {α : Type} (completedSuccessfully : Bool) (newMapped : α) : Option α :=
  if completedSuccessfully then some newMapped else none

/-! ## Idle mode move to EPS (clause 8.5) -/

/-- The TAU request: the 5G uplink COUNT that protects it, its content and the MAC. -/
structure TauRequest where
  count : Nat
  body : Octets
  mac : Octets
  deriving DecidableEq, Repr

/-- The NAS MAC of the TAU Request is computed as for a 5G NAS message over 3GPP access: the
integrity algorithm and K_NASint of the current 5G context, the 5G uplink NAS COUNT, BEARER 1
(the NAS connection identifier of 3GPP access) and the uplink direction. -/
@[req "REQ-33501-8.5.2-001"]
def ueTauNasMac (A : FiveGLean.TS24501.Security.Algorithms)
    (current5gAlgs : FiveGLean.TS24501.Security.Algs) (kamf : Octets)
    (uplinkCount5g : FiveGLean.TS24501.Security.NasCount) (tau : Octets) : BitVec 32 :=
  FiveGLean.TS24501.Security.computeMac A current5gAlgs kamf uplinkCount5g (bearer := 1)
    (dir := .uplink) uplinkCount5g.sqn tau

/-- The AMF takes the 5G context that the eKSI value names and checks the MAC of the TAU
Request as that of a 5G NAS message over 3GPP access: BEARER 1, uplink. -/
@[req "REQ-33501-8.5.2-003"]
def amfVerifyTauNasMac (A : FiveGLean.TS24501.Security.Algorithms)
    (contextOfEksi : List (Nat × (FiveGLean.TS24501.Security.Algs × Octets))) (eksi : Nat)
    (uplinkCount5g : FiveGLean.TS24501.Security.NasCount) (tau : Octets)
    (received : BitVec 32) : Bool :=
  match contextOfEksi.lookup eksi with
  | some (algs, kamf) =>
    FiveGLean.TS24501.Security.computeMac A algs kamf uplinkCount5g (bearer := 1)
      (dir := .uplink) uplinkCount5g.sqn tau == received
  | none => false

/-- The TAU request is protected as a 5G NAS message with the 5G uplink COUNT. -/
@[req "REQ-33501-8.5.2-002"]
def ueTauRequest (mac : Nat → Octets → Octets) (uplink5g : Nat) (tau : Octets) : TauRequest :=
  ⟨uplink5g, tau, mac uplink5g tau⟩

/-- The AMF finds the 5G context by the eKSI value of the TAU Request, verifies the message
with it as a 5G NAS message with the COUNT it estimates, and returns in the Context Response a
mapped EPS context derived with that COUNT only; no 5G parameter leaves the 5G system. -/
@[req "REQ-33501-8.5.2-004" "REQ-33501-8.5.2-005"
  "REQ-33501-8.5.2-006"]
def amfOnContextRequest (mac : Octets → Nat → Octets → Octets) (contexts : List (Nat × Octets))
    (ksi estimated downlink : Nat) (indicated : Nat × Nat) (r : TauRequest) :
    Option MappedContext :=
  (contexts.lookup ksi).bind fun kamf =>
    if mac kamf estimated r.body == r.mac then
      some (mapToEps .idle kamf ksi ⟨estimated, downlink⟩ indicated)
    else none

/-- The only key in the Context Response is K'_ASME, never K_AMF or another 5G key. -/
@[req "REQ-33501-8.5.2-007"]
theorem context_response_has_only_eps_key (mac : Octets → Nat → Octets → Octets)
    (contexts : List (Nat × Octets)) (ksi e dl : Nat) (a : Nat × Nat) (r : TauRequest)
    (x : MappedContext) (h : amfOnContextRequest mac contexts ksi e dl a r = some x) :
    ∃ kamf, contexts.lookup ksi = some kamf ∧ x.key = kasmeIdle kamf (natBE 4 e) := by
  obtain ⟨kamf, hk, hx⟩ := Option.bind_eq_some_iff.mp h
  split at hx
  · cases hx
    exact ⟨kamf, hk, rfl⟩
  · cases hx

/-- The UE derives and at once activates the same mapped context from the COUNT of the TAU. -/
@[req "REQ-33501-8.5.2-008" "REQ-33501-8.5.2-009"]
def ueMappedEps (kamf : Octets) (ksi : Nat) (c : Counts) (fromSmc : Nat × Nat) : MappedContext :=
  mapToEps .idle kamf ksi c fromSmc

/-- The UE's contexts after sending the TAU Request: the mapped EPS context is current at
once, ready for the TAU Accept. -/
@[req "REQ-33501-8.5.2-010"]
def ueActivateMappedEps (u : DualContexts MappedContext) (kamf : Octets) (ksi : Nat)
    (c : Counts) (fromSmc : Nat × Nat) : DualContexts MappedContext :=
  { u with eps := some (ueMappedEps kamf ksi c fromSmc) }

/-- The Initial Attach from 5GS protects its request as the TAU procedure does. -/
def ueAttachRequest (mac : Nat → Octets → Octets) (uplink5g : Nat) (attach : Octets) :
    TauRequest :=
  ueTauRequest mac uplink5g attach

/-- The Initial Attach Request is built exactly as a TAU Request is, with the same
protection. -/
@[req "REQ-33501-8.5.2-015"]
theorem initial_attach_uses_tau_security (mac : Nat → Octets → Octets) (uplink5g : Nat)
    (attach : Octets) : ueAttachRequest mac uplink5g attach = ueTauRequest mac uplink5g attach :=
  rfl

/-- When the AMF accepts a TAU request that the UE built, they hold the same mapped K'_ASME
and eKSI, provided the MAC on this request does not collide between the COUNT the UE used and
the COUNT the AMF estimates. -/
theorem tau_contexts_agree (mac : Octets → Nat → Octets → Octets)
    (k : Octets) (i u e dl dl' : Nat) (a : Nat × Nat) (tau : Octets)
    (hbind : mac k e tau = mac k u tau → e = u)
    (x : MappedContext)
    (h : amfOnContextRequest mac [(i, k)] i e dl a (ueTauRequest (mac k) u tau) = some x) :
    x.key = (ueMappedEps k i ⟨u, dl'⟩ a).key ∧ x.ksi = (ueMappedEps k i ⟨u, dl'⟩ a).ksi := by
  simp only [amfOnContextRequest, List.lookup, beq_self_eq_true, Option.bind_some,
    ueTauRequest, beq_iff_eq] at h
  split at h
  · rename_i hm
    have := hbind hm
    subst this
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩
  · simp at h

/-- A request whose MAC does not verify yields no context. -/
theorem tau_bad_mac_rejected (mac : Octets → Nat → Octets → Octets) (k : Octets) (i e dl : Nat)
    (a : Nat × Nat) (r : TauRequest) (h : (mac k e r.body == r.mac) = false) :
    amfOnContextRequest mac [(i, k)] i e dl a r = none := by
  have h' : ¬ mac k e r.body = r.mac := by simpa using h
  simp [amfOnContextRequest, List.lookup, h']

/-- After the TAU the MME runs a NAS SMC only when the algorithm it selects, the first of its
list that the UE's EPS capabilities contain, differs from the one in use. -/
def mmeAlgorithmChange (configured ueCapabilities : List Nat) (current : Nat) : Option Nat :=
  match selectByPriority configured ueCapabilities with
  | some a => if a = current then none else some a
  | none => none

theorem mme_smc_selects_by_priority (configured caps : List Nat) (current a : Nat)
    (h : mmeAlgorithmChange configured caps current = some a) :
    selectByPriority configured caps = some a ∧ a ≠ current := by
  unfold mmeAlgorithmChange at h
  split at h
  · split at h
    · cases h
    · cases h
      exact ⟨by assumption, by assumption⟩
  · cases h

/-- The NAS security mode command with which the MME moves the UE to another algorithm. -/
structure EpsNasSmc where
  algorithm : Nat
  deriving DecidableEq, Repr

/-- When the algorithm in use is not the one of highest priority of the MME's list that the UE
supports, the MME selects that one and initiates a NAS SMC with it. -/
def mmeNasSmcAfterTau (configured ueCapabilities : List Nat) (current : Nat) :
    Option EpsNasSmc :=
  (mmeAlgorithmChange configured ueCapabilities current).map EpsNasSmc.mk

/-- When the first algorithm of the MME's priority list that is also in the UE EPS security
capabilities is not the one in use, the MME initiates a NAS SMC with it. -/
@[req "REQ-33501-8.5.2-011"]
theorem mme_smc_highest_priority_supported (configured ueCapabilities : List Nat)
    (current selected : Nat)
    (highestSupported : configured.find? (ueCapabilities.contains ·) = some selected)
    (changeRequired : selected ≠ current) :
    mmeNasSmcAfterTau configured ueCapabilities current = some { algorithm := selected } := by
  unfold mmeNasSmcAfterTau mmeAlgorithmChange selectByPriority
  rw [highestSupported]
  simp [changeRequired]

@[req "REQ-33501-8.5.2-012"]
theorem no_smc_without_change (configured caps : List Nat) (current : Nat)
    (h : selectByPriority configured caps = some current) :
    mmeAlgorithmChange configured caps current = none := by
  simp [mmeAlgorithmChange, h]

end FiveGLean.TS33501
