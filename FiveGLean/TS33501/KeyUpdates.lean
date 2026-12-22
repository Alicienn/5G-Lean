/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.N2Mobility

/-!
# TS 33.501 clauses 6.9.3 to 6.9.6: registration with AMF change, key re-keying
and refresh, context synchronization and NAS reroute
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf FiveGLean.TS24501.Security

/-! ## Mobility registration update (clause 6.9.3) -/

/-- What the source AMF holds. -/
structure HeldContext where
  supi : Octets
  current : Option SecCtx
  nonCurrent : Option SecCtx
  deriving DecidableEq, Repr

/-- The source AMF's answer to the context request. -/
inductive ContextResponse where
  | notRetrievable
  | current (supi : Octets) (ctx : Option SecCtx) (nonCurrent : Option SecCtx)
  | derived (supi : Octets) (kamf : Octets) (ksi : Ksi) (caps : UeSecurityCapabilities)
  deriving DecidableEq, Repr

/-- Invoked by the target AMF for a 5G-GUTI registration: a found UE whose request
passes the integrity check gets its SUPI and either the current context or,
under the horizontal policy, only the new K_AMF, the new ngKSI and the
capabilities, never the old K_AMF or a non-current context. -/
@[req "REQ-33501-6.9.3-002" "REQ-33501-6.9.3-003" "REQ-33501-6.9.3-004" "REQ-33501-6.9.3-012"]
def sourceContextRequest (found : Option HeldContext) (integrityOk horizontal : Bool)
    (ulCount : UInt32) (newKsi : Ksi) (caps : UeSecurityCapabilities) : ContextResponse :=
  match found with
  | none => .notRetrievable
  | some h =>
    if !integrityOk then .notRetrievable
    else if horizontal then
      match h.current with
      | some c => .derived h.supi (kamfPrime c.kamf (.idle ulCount)) newKsi caps
      | none => .current h.supi none h.nonCurrent
    else .current h.supi h.current h.nonCurrent

@[req "REQ-33501-6.9.3-008" "REQ-33501-6.9.3-005" "REQ-33501-6.9.3-006" "REQ-33501-6.9.3-007"]
theorem unidentified_or_tampered (h : Option HeldContext) (hz : Bool) (u : UInt32) (k : Ksi)
    (c : UeSecurityCapabilities) : sourceContextRequest h false hz u k c = .notRetrievable := by
  cases h <;> rfl

/-- With a horizontal derivation nothing of the old context travels. -/
@[req "REQ-33501-6.9.3-013" "REQ-33501-6.9.3-014" "REQ-33501-6.9.3-015" "REQ-33501-6.9.3-011"]
theorem horizontal_sends_only_new (h : HeldContext) (x : SecCtx) (u : UInt32) (k : Ksi)
    (c : UeSecurityCapabilities) (hc : h.current = some x) :
    sourceContextRequest (some h) true true u k c =
      .derived h.supi (kamfPrime x.kamf (.idle u)) k c := by
  simp [sourceContextRequest, hc]

/-- What the target AMF does with the answer. -/
inductive TargetStep where
  | identifyUser
  | storeContext
  /-- Use the derived K_AMF without authenticating: send a Security Mode Command
  with the change flag, new counts and new NAS keys. -/
  | smcWithKamfChange
  | authenticate
  deriving DecidableEq, Repr

@[req "REQ-33501-6.9.3-009" "REQ-33501-6.9.3-010" "REQ-33501-6.9.3-016" "REQ-33501-6.9.3-017"]
def targetOnContext (useDerived : Bool) : ContextResponse → TargetStep
  | .notRetrievable => .identifyUser
  | .current _ _ _ => .storeContext
  | .derived _ _ _ _ => if useDerived then .smcWithKamfChange else .authenticate

/-- The target resets the NAS COUNTs, derives new NAS keys and integrity
protects the command with the new K_NASint. -/
structure NewNasKeys where
  kNasInt : Octets
  kNasEnc : Octets
  counts : NasCountPairs
  deriving DecidableEq, Repr

@[req "REQ-33501-6.9.3-018" "REQ-33501-6.9.3-019"]
def targetNewNasKeys (kamf : Octets) (a : ChosenAlgs) : NewNasKeys :=
  let k := amfNasKeys kamf (UInt8.ofNat a.integrity.val) (UInt8.ofNat a.ciphering.val)
  { kNasInt := k.1, kNasEnc := k.2, counts := {} }

/-- The UE on the change flag: derives K_AMF' with the uplink COUNT of its
Registration Request, the NAS keys, and a new initial K_gNB with NCC 0. -/
structure UeRekeyed where
  kamf : Octets
  ksi : Ksi
  nas : NewNasKeys
  as : Chain
  deriving DecidableEq, Repr

@[req "REQ-33501-6.9.3-020" "REQ-33501-6.9.3-021" "REQ-33501-6.9.3-022" "REQ-33501-6.9.3-023"]
def ueOnSmcWithChange (kamf : Octets) (ksi : Ksi) (regCount : UInt32) (a : ChosenAlgs) : UeRekeyed :=
  let k := kamfPrime kamf (.idle regCount)
  { kamf := k, ksi, nas := targetNewNasKeys k a,
    as := initialChain (kgnb k regCount .threeGpp) }

/-- UE and source AMF obtain the same new K_AMF. -/
@[req "REQ-33501-6.9.3-024"]
theorem ue_rekey_matches (h : HeldContext) (x : SecCtx) (u : UInt32) (k k' : Ksi)
    (c : UeSecurityCapabilities) (a : ChosenAlgs) (hc : h.current = some x) :
    sourceContextRequest (some h) true true u k c =
      .derived h.supi (ueOnSmcWithChange x.kamf k' u a).kamf k c := by
  simp [sourceContextRequest, hc, ueOnSmcWithChange]

/-- After a successful registration the ME replaces K_AMF and ngKSI on USIM and
ME. -/
@[req "REQ-33501-6.9.3-025"]
def meReplaceStored (success : Bool) (new : Octets × Ksi) (old : Octets × Ksi) : Octets × Ksi :=
  if success then new else old

/-! ## Re-keying and refresh (clause 6.9.4) -/

/-- Reasons for changing AS keys on the fly. -/
inductive AsKeyChange where
  | pdcpCountWrap
  | newAka
  | handoverSync
  | nativeContextAfterEutran
  | newKgnbFromKamf
  deriving DecidableEq, Repr

/-- Who initiates it: the gNB refreshes when a PDCP COUNT would be reused, the AMF
re-keys when a different AS context is activated. -/
inductive Initiator where
  | gnb
  | amf
  deriving DecidableEq, Repr

@[req "REQ-33501-6.9.4.1-001" "REQ-33501-6.9.4.1-002" "REQ-33501-6.9.4.1-003" "REQ-33501-6.9.4.1-004"]
def initiatorOf : AsKeyChange → Initiator
  | .pdcpCountWrap => .gnb
  | _ => .amf

/-- A radio bearer identity with the same K_gNB must not reuse a PDCP COUNT. -/
def refreshNeeded (count limit : Nat) : Bool := limit ≤ count

/-- The order of a re-keying of the whole hierarchy. -/
inductive RekeyStep where
  | kamf
  | nasKeys
  | kgnbAndBelow
  deriving DecidableEq, Repr

@[req "REQ-33501-6.9.4.1-005" "REQ-33501-6.9.4.1-006" "REQ-33501-6.9.4.1-007"]
def fullRekeying : List RekeyStep := [.kamf, .nasKeys, .kgnbAndBelow]

/-- NAS keys must change before the COUNT wraps; the AMF can authenticate, take a
native context with low counts, or derive horizontally. -/
inductive NasRekeyAction where
  | authenticate
  | horizontalKamf
  | useNativeContext
  deriving DecidableEq, Repr

@[req "REQ-33501-6.9.4.2-001" "REQ-33501-6.9.4.2-002" "REQ-33501-6.9.4.3-001"]
def amfNasRekey (aboutToWrap policyRefresh : Bool) (nativeLowCount horizontal : Bool) :
    Option NasRekeyAction :=
  if !(aboutToWrap || policyRefresh) then none
  else if horizontal then some .horizontalKamf
  else if nativeLowCount then some .useNativeContext
  else some .authenticate

theorem rekey_before_wrap (p n h : Bool) : (amfNasRekey true p n h).isSome = true := by
  cases p <;> cases n <;> cases h <;> rfl

/-- After a horizontal refresh both sides reset the NAS counters, and with AS
security in place derive a new initial K_gNB with NCC 0. -/
@[req "REQ-33501-6.9.4.3-002" "REQ-33501-6.9.4.3-003" "REQ-33501-6.9.4.3-004"]
def refreshKamf (kamf : Octets) (ulCount : UInt32) (asActive : Bool) :
    Octets × NasCountPairs × Option Chain :=
  let k := kamfPrime kamf (.idle ulCount)
  (k, {}, if asActive then some (initialChain (kgnb k ulCount .threeGpp)) else none)

/-- On a key change on the fly the UE derives a temporary K_gNB from K_AMF and the
uplink COUNT of the last Security Mode Complete, then K_NG-RAN* from it; the gNB
uses the same K_gNB received from the AMF. A K_gNB derived from the current
K_AMF needs a NAS SMC first. -/
@[req "REQ-33501-6.9.4.4-010" "REQ-33501-6.9.4.4-011" "REQ-33501-6.9.4.4-012" "REQ-33501-6.9.4.4-006"]
def onTheFlyKey (kamf : Octets) (smcCount : UInt32) (t : TargetCell) : Octets :=
  kngStar (kgnb kamf smcCount .threeGpp) t

/-- The gNB signals the change and runs it as an intra-cell handover. -/
structure IntraCellHandover where
  keyChange : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-6.9.4.4-007" "REQ-33501-6.9.4.4-008" "REQ-33501-6.9.4.4-009" "REQ-33501-6.9.4.5-001"]
def onTheFlyHandover : IntraCellHandover := { keyChange := true }

/-- Conditions for an AS re-keying, and a failed one requiring another NAS SMC
first. -/
structure RekeyState where
  needsNasSmc : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-33501-6.9.4.4-001" "REQ-33501-6.9.4.4-002" "REQ-33501-6.9.4.4-003" "REQ-33501-6.9.4.4-004"]
def mayRekeyAs : AsKeyChange → Bool
  | .pdcpCountWrap => false
  | _ => true

@[req "REQ-33501-6.9.4.4-013" "REQ-33501-6.9.4.4-005"]
def afterAsRekey (succeeded : Bool) : RekeyState := { needsNasSmc := !succeeded }

/-- NH bookkeeping: old NH values are deleted after a context modification. -/
@[req "REQ-33501-6.9.4.4-015" "REQ-33501-6.9.4.4-016" "REQ-33501-6.9.4.4-017"]
def afterContextModification (kamfCurrent : Octets) (newKgnb : Octets) : Chain × Option Octets :=
  (initialChain newKgnb, some kamfCurrent)

/-! ## Synchronization of security procedures (clause 6.9.5) -/

/-- The procedures running between AMF and UE. -/
structure Ongoing where
  nasSmc : Bool := false
  /-- An N2 procedure carrying a new key (or a UE context modification). -/
  n2NewKey : Bool := false
  /-- A handover to another AMF or to an MME has been started. -/
  interAmfHandover : Bool := false
  authentication : Bool := false
  deriving DecidableEq, Repr

/-- The actions an AMF may want to start. -/
inductive AmfAction where
  | nasSecurityModeCommand
  | n2NewKeyProcedure
  | interAmfHandover
  | downlinkNas
  | contextTransfer
  | primaryAuthentication
  deriving DecidableEq, Repr

/-- The collision rules, for one NAS connection. -/
@[req "REQ-33501-6.9.5.1-003" "REQ-33501-6.9.5.1-004" "REQ-33501-6.9.5.1-005" "REQ-33501-6.9.5.1-006"]
def mayStart (o : Ongoing) : AmfAction → Bool
  | .n2NewKeyProcedure => !o.nasSmc
  | .nasSecurityModeCommand => !o.n2NewKey && !o.authentication && !o.nasSmc
  | .interAmfHandover => !o.nasSmc && !o.n2NewKey
  | .downlinkNas => !o.interAmfHandover
  | .contextTransfer => !o.nasSmc
  | .primaryAuthentication => !o.nasSmc && !o.authentication

@[req "REQ-33501-6.9.5.1-007" "REQ-33501-6.9.5.2-004"]
theorem no_downlink_during_handover (o : Ongoing) (h : o.interAmfHandover = true) :
    mayStart o .downlinkNas = false := by
  simp [mayStart, h]

/-- Never a NAS SMC and a new-key N2 procedure at once. -/
theorem smc_and_n2_exclusive (o : Ongoing) :
    (o.n2NewKey = true → mayStart o .nasSecurityModeCommand = false) ∧
      (o.nasSmc = true → mayStart o .n2NewKeyProcedure = false) := by
  constructor <;> intro h <;> simp [mayStart, h]

/-- With two NAS connections, authentication or SMC runs on one at a time, and a
second registration waits for the first authentication. -/
@[req "REQ-33501-6.9.5.2-002" "REQ-33501-6.9.5.2-003" "REQ-33501-6.9.5.2-005"]
def mayStartOnSecondConnection (first : Ongoing) : Bool := !first.authentication && !first.nasSmc

/-! ## AMF re-allocation by NAS reroute (clause 6.9.6) -/

/-- What the initial AMF hands to the target AMF. -/
structure Reroute where
  registrationRequest : Octets
  context : ContextResponse
  deriving DecidableEq, Repr

@[req "REQ-33501-6.9.6-001" "REQ-33501-6.9.6-002" "REQ-33501-6.9.6-003"]
def initialAmfReroute (clearRequest : Octets) (h : HeldContext) (horizontal : Bool)
    (ulCount : UInt32) (ksi : Ksi) (caps : UeSecurityCapabilities) : Reroute :=
  { registrationRequest := clearRequest,
    context := sourceContextRequest (some h) true horizontal ulCount ksi caps }

/-- With a horizontal derivation the target runs a NAS SMC; otherwise it uses the
received context for protected messages, authentication included. -/
@[req "REQ-33501-6.9.6-004" "REQ-33501-6.9.6-005"]
def targetAfterReroute : ContextResponse → TargetStep
  | .derived _ _ _ _ => .smcWithKamfChange
  | .current _ _ _ => .storeContext
  | .notRetrievable => .identifyUser

/-! ## Context modification and handover completion (clause 6.9.2) -/

/-- A fresh K_gNB from K_AMF is sent to the serving gNB/ng-eNB, which, as the UE,
derives K_NG-RAN* from it and uses that as K_gNB. -/
@[req "REQ-33501-6.9.2.2-001" "REQ-33501-6.9.2.2-002" "REQ-33501-6.9.2.2-003"]
def contextModificationKey (kamf : Octets) (count : UInt32) (t : TargetCell) : Octets :=
  onTheFlyKey kamf count t

/-- The gNB tells the UE the NCC used in the Handover Command. -/
@[req "REQ-33501-6.9.2.3.1-005"]
def handoverCommandNcc (derived : Chain) : Fin 8 := derived.ncc

/-- When the handover signalling with the UE is complete the target sends the
Path Switch Request; with a new K_AMF not yet used it should run an intra-cell
handover at once. -/
@[req "REQ-33501-6.9.2.3.2-007" "REQ-33501-6.9.2.3.2-017"]
def targetAfterHandover (handoverComplete nsci : Bool) : Bool × Bool :=
  (handoverComplete, handoverComplete && nsci)

/-- A conditional handover uses the parameters of the cell the UE selects; a NASC
in the Handover Command updates the NAS context. -/
@[req "REQ-33501-6.9.2.3.4-002" "REQ-33501-6.9.2.3.4-003"]
def conditionalHandoverKey (key : Octets) (selected : TargetCell) (nasc : Option Nasc) :
    Octets × Bool :=
  (kngStar key selected, nasc.isSome)

end FiveGLean.TS33501
