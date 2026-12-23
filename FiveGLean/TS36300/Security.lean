/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33401.DualConnectivity
import FiveGLean.TS33401.KeyHierarchy
import FiveGLean.TS36300.DualConnectivity

/-!
# TS 36.300 clause 14: security

The detailed key hierarchy is that of TS 33.401, reused here: a key is bound to one algorithm and
one kind of traffic (`TS33401.BoundKey`), and the SCG Counter discipline is
`TS33401.ScgState`. This module states what the stage 2 text adds.
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec FiveGLean.TS33401 FiveGLean.TS33501

/-! ## Keys (14.1) -/

/-- A NAS or AS key is derived for one algorithm and protects only traffic of its kind with that
algorithm. -/
@[req "REQ-36300-14.1-001" "REQ-36300-14.1-006" "REQ-36300-14.1-007"]
theorem key_bound_to_algorithm (root : List UInt8) (r : KeyRole) (a b : UInt8)
    (h : a &&& 0x0F ≠ b &&& 0x0F) : (TS33401.bind root r a).mayProtect r b = false := by
  simp [TS33401.bind, BoundKey.mayProtect, h]

/-- An RRC key never protects traffic of another kind: K_UPint, K_UPenc, K_RRCint and K_RRCenc
each serve one purpose. -/
@[req "REQ-36300-14.1-011" "REQ-36300-14.1-012" "REQ-36300-14.1-013" "REQ-36300-14.1-014"]
theorem key_one_purpose (root : List UInt8) (r r' : KeyRole) (a b : UInt8) (h : r ≠ r') :
    (TS33401.bind root r a).mayProtect r' b = false :=
  bind_not_other_role root r r' a b h

/-- K_eNB is the root of the RRC and UP keys and of the next K_eNB at handover; the target eNB
may derive it from an NH. -/
inductive KeyFromKenb where | rrcInt | rrcEnc | upEnc | nextKenb
  deriving DecidableEq, Repr

@[req "REQ-36300-14.1-009"]
def derivedFromKenb : List KeyFromKenb := [.rrcInt, .rrcEnc, .upEnc, .nextKenb]

/-- The basis of a new K_eNB at a handover. -/
inductive KenbBasis where | currentKenb | nextHop
  deriving DecidableEq, Repr

@[req "REQ-36300-14.1-008" "REQ-36300-14.1-010"]
def targetKenbBasis (nhAvailable : Bool) : KenbBasis := if nhAvailable then .nextHop else .currentKenb

/-- An EN-DC capable UE that supports user plane integrity protection does so for all DRBs, of the
MN and of the SN, up to its highest data rate. -/
structure EnDcIntegrity where
  supportsUpIntegrity : Bool
  maxRate : Nat
  deriving Repr

@[req "REQ-36300-14.1-002"]
def EnDcIntegrity.protects (u : EnDcIntegrity) (_bearerTerminatedAtMn : Bool) (rate : Nat) : Bool :=
  u.supportsUpIntegrity && decide (rate ≤ u.maxRate)

theorem all_bearers_up_to_max (u : EnDcIntegrity) (h : u.supportsUpIntegrity = true) (b : Bool)
    (r : Nat) (hr : r ≤ u.maxRate) : u.protects b r = true := by
  simp [EnDcIntegrity.protects, h, hr]

/-- Keys kept in an eNB do not leave its secure environment, where user data are also
(de)ciphered. -/
inductive Zone where | secureEnvironment | outside
  deriving DecidableEq, Repr

@[req "REQ-36300-14.1-003"]
def exportAllowed (specified : Bool) (to : Zone) : Bool := to == .secureEnvironment || specified

theorem stored_key_stays (specified : Bool) (h : specified = false) :
    exportAllowed specified .outside = false := by
  simp [exportAllowed, h]

/-- An idle UE without USIM does not reselect to E-UTRAN unless it originates an IMS emergency
call. -/
@[req "REQ-36300-14.1-004"]
def mayReselectEutran (hasUsim imsEmergency : Bool) : Bool := hasUsim || imsEmergency

/-- The RNC may try to stop a SIM based UE, recognised from the keys of the core network, from
being handed over to E-UTRAN. -/
@[req "REQ-36300-14.1-005"]
def handoverToEutranAllowed (keysFromUsim : Bool) : Bool := keysFromUsim

/-! ## S-K_eNB (14.1) -/

/-- A K_eNB refresh resets the SCG Counter and a new S-K_eNB comes from the new K_eNB. -/
@[req "REQ-36300-14.1-015"]
theorem refresh_resets_counter (s : ScgState) : s.refresh.next = 0 ∧ s.refresh.epoch = s.epoch + 1 :=
  ⟨rfl, rfl⟩

/-- SCG and MCG bearers share the DRB identities. When no identity is free for an SCG bearer
without reusing a COUNT, or the SeNB says the PDCP COUNTs are about to wrap, the MeNB derives a
new S-K_eNB. -/
@[req "REQ-36300-14.1-016" "REQ-36300-14.1-017"]
def needNewSKenb (freeIdentities : Nat) (countAboutToWrap : Bool) : Bool :=
  freeIdentities == 0 || countAboutToWrap

/-! ## State transitions and mobility (14.3 to 14.4) -/

inductive KeyLevel where | rrc | userPlane | nas | higher
  deriving DecidableEq, Repr

/-- Going to RRC_CONNECTED the RRC and UP keys are generated; NAS and higher layer keys are
already in the MME. -/
@[req "REQ-36300-14.3.1-001"]
def generatedAtConnect : List KeyLevel := [.rrc, .userPlane]

theorem nas_keys_not_generated : KeyLevel.nas ∉ generatedAtConnect := by decide

/-- The higher layer keys come from an AKA run or from another MME. -/
inductive HigherKeyOrigin where | akaRun | transferFromMme
  deriving DecidableEq, Repr

@[req "REQ-36300-14.3.1-002"]
def higherKeyOrigins : List HigherKeyOrigin := [.akaRun, .transferFromMme]

/-- On release to RRC_IDLE the eNB deletes its keys, except for a UE enabled for the User Plane
CIoT optimisation, where eNB, UE and MME keep them. -/
@[req "REQ-36300-14.3.2-001" "REQ-36300-14.3.2-002"]
def enbKeysAfterRelease (userPlaneCiot : Bool) (keys : List UInt8) : Option (List UInt8) :=
  if userPlaneCiot then some keys else none

theorem keys_deleted (k : List UInt8) : enbKeysAfterRelease false k = none := rfl

/-- At a handover without WT change the eNB may skip the S-KWT update; the UE does not
reauthenticate with WLAN at once but uses the new WT counter at its next association, and the
transmitter marks the last PDCP PDU of the old key with an end marker. -/
structure LwaKeys where
  current : Nat
  pending : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-36300-14.3.3-001" "REQ-36300-14.3.3-002"]
def LwaKeys.handover (k : LwaKeys) (updated : Option Nat) : LwaKeys := { k with pending := updated }

def LwaKeys.reassociate (k : LwaKeys) : LwaKeys := ⟨k.pending.getD k.current, none⟩

theorem old_key_until_reassociation (k : LwaKeys) (u : Option Nat) :
    (k.handover u).current = k.current := rfl

@[req "REQ-36300-14.3.3-003"]
def endMarkerNeeded (keyChanged pdusOnWlan : Bool) : Bool := keyChanged && pdusOnWlan

/-- At SeNB removal the SeNB deletes the keys of the SCG bearers. -/
@[req "REQ-36300-14.3.4-001"]
def senbKeysAfterRemoval (_stored : List (List UInt8)) : List (List UInt8) := []

/-- An AS key change in RRC_CONNECTED uses an intra-cell handover; for a change of K_UPenc of SCG
bearers it uses an SCG change. -/
inductive KeyChangeProcedure where | intraCellHandover | scgChange
  deriving DecidableEq, Repr

@[req "REQ-36300-14.4-001" "REQ-36300-14.4-002"]
def keyChangeProcedure (scgBearerUpKey : Bool) : KeyChangeProcedure :=
  if scgBearerUpKey then .scgChange else .intraCellHandover

/-! ## Security at inter-system mobility (14.5) -/

/-- Security may be activated in the target with null ciphering, but integrity protection is
always active on a handover into E-UTRAN from UTRAN or GERAN. -/
structure HandoverSecurity where
  nullCiphering : Bool
  integrity : Bool
  deriving Repr

@[req "REQ-36300-14.5-001" "REQ-36300-14.5-002"]
def handoverIntoEutran (nullCiphering : Bool) : HandoverSecurity := ⟨nullCiphering, true⟩

theorem integrity_always (n : Bool) : (handoverIntoEutran n).integrity = true := rfl

/-- Towards UTRAN and GERAN the MME derives CK and IK from K_ASME for the SGSN; in the other
direction the SGSN gives CK and IK to the MME. -/
inductive KeyProvider where | mme | sgsn
  deriving DecidableEq, Repr

@[req "REQ-36300-14.5-003" "REQ-36300-14.5-004"]
def interRatKeyProvider (fromEutran : Bool) : KeyProvider := if fromEutran then .mme else .sgsn

end FiveGLean.TS36300
