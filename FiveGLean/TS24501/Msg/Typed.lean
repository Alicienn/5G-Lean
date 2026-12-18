/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.Msg.Tables
import FiveGLean.TS24501.IE.Basic

/-!
# Typed views of messages

Typed records for the messages that carry the registration and security
mode procedures, with conversions to and from the generic `Body` of
`Msg/Spec.lean` and round-trip theorems:

* AUTHENTICATION REQUEST (8.2.1)
* SECURITY MODE COMMAND (8.2.25)
* REGISTRATION REQUEST (8.2.6): mandatory IEs typed, optional IEs kept as `RawIE`.

The other messages are available through their `MsgSpec` and `Body`; typed views
are added IE family by IE family.
-/

namespace FiveGLean.TS24501.Msg

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS24007 FiveGLean.TS24501.IE

/-! ## Lookup of an IE by IEI in the non-imperative part -/

def getT1 (iei : Fin 16) (ies : List RawIE) : Option (Fin 16) :=
  ies.findSome? fun | .t1 i v => if i = iei then some v else none | _ => none

def getT3 (iei : UInt8) (ies : List RawIE) : Option Bytes :=
  ies.findSome? fun | .t3 i v => if i = iei then some v else none | _ => none

def getT4 (iei : UInt8) (ies : List RawIE) : Option Bytes :=
  ies.findSome? fun | .t4 i v => if i = iei then some v else none | _ => none

def getT6 (iei : UInt8) (ies : List RawIE) : Option Bytes :=
  ies.findSome? fun | .t6 i v => if i = iei then some v else none | _ => none

/-! ## AUTHENTICATION REQUEST (clause 8.2.1) -/

structure AuthenticationRequest where
  ngksi : NgKSI
  abba : Bytes
  rand : Option Bytes
  autn : Option Bytes
  eap : Option Bytes
  deriving Repr, DecidableEq

namespace AuthenticationRequest

def toBody (m : AuthenticationRequest) : Body :=
  { imp := [.half m.ngksi.toNibble, .half 0, .octets m.abba]
    ies := (m.rand.toList.map (.t3 0x21 ·)) ++ (m.autn.toList.map (.t4 0x20 ·)) ++
      (m.eap.toList.map (.t6 0x78 ·)) }

def ofBody (b : Body) : Option AuthenticationRequest :=
  match b.imp with
  | [.half k, .half _, .octets abba] =>
    some ⟨NgKSI.ofNibble k, abba, getT3 0x21 b.ies, getT4 0x20 b.ies, getT6 0x78 b.ies⟩
  | _ => none

/-- RAND has 16 octets, AUTN 16 octets (table 8.2.1.1.1); lengths fit their length indicators. -/
def WellFormed (m : AuthenticationRequest) : Prop :=
  m.abba.length ≤ 255 ∧ (∀ r, m.rand = some r → r.length = 16) ∧
  (∀ a, m.autn = some a → a.length = 16) ∧ (∀ e, m.eap = some e → e.length ≤ 65535)

theorem ofBody_toBody (m : AuthenticationRequest) : ofBody m.toBody = some m := by
  obtain ⟨k, abba, r, a, e⟩ := m
  cases r <;> cases a <;> cases e <;>
    simp [toBody, ofBody, getT3, getT4, getT6, List.findSome?_append, NgKSI.ofNibble_toNibble]

theorem toBody_wellFormed (m : AuthenticationRequest) (h : m.WellFormed) :
    m.toBody.WellFormed authenticationRequest := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_⟩
  · exact .v1 _ (.v1 _ (.lv h1 .nil))
  · intro ie hie
    simp only [toBody, List.mem_append, List.mem_map, Option.mem_toList] at hie
    rcases hie with (⟨r, hr, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨e, he, rfl⟩
    · have hl := h2 r (by simpa using hr)
      refine ⟨?_, by omega⟩
      rw [hl]; decide +kernel
    · have hl := h3 a (by simpa using ha)
      exact ⟨by decide +kernel, by omega⟩
    · exact ⟨by decide +kernel, h4 e (by simpa using he)⟩

end AuthenticationRequest

/-! ## SECURITY MODE COMMAND (clause 8.2.25) -/

structure SecurityModeCommand where
  algorithms : NasSecurityAlgorithms
  ngksi : NgKSI
  replayedUeSecurityCapabilities : Bytes
  imeisvRequest : Option (Fin 16)
  selectedEpsAlgorithms : Option UInt8
  additionalSecurityInformation : Option Bytes
  eap : Option Bytes
  abba : Option Bytes
  replayedS1UeSecurityCapabilities : Option Bytes
  aun3DeviceSecurityKey : Option Bytes
  deriving Repr, DecidableEq

namespace SecurityModeCommand

def toBody (m : SecurityModeCommand) : Body :=
  { imp := [.octets [m.algorithms.encode], .half m.ngksi.toNibble, .half 0,
            .octets m.replayedUeSecurityCapabilities]
    ies := (m.imeisvRequest.toList.map (.t1 0xE ·)) ++
      (m.selectedEpsAlgorithms.toList.map (fun b => .t3 0x57 [b])) ++
      (m.additionalSecurityInformation.toList.map (.t4 0x36 ·)) ++
      (m.eap.toList.map (.t6 0x78 ·)) ++ (m.abba.toList.map (.t4 0x38 ·)) ++
      (m.replayedS1UeSecurityCapabilities.toList.map (.t4 0x19 ·)) ++
      (m.aun3DeviceSecurityKey.toList.map (.t4 0x55 ·)) }

def ofBody (b : Body) : Option SecurityModeCommand :=
  match b.imp with
  | [.octets [alg], .half k, .half _, .octets cap] =>
    some ⟨NasSecurityAlgorithms.decode alg, NgKSI.ofNibble k, cap, getT1 0xE b.ies,
      (getT3 0x57 b.ies).bind fun v => match v with | [x] => some x | _ => none,
      getT4 0x36 b.ies, getT6 0x78 b.ies, getT4 0x38 b.ies, getT4 0x19 b.ies, getT4 0x55 b.ies⟩
  | _ => none

def WellFormed (m : SecurityModeCommand) : Prop :=
  m.replayedUeSecurityCapabilities.length ≤ 255 ∧
  (∀ x, m.additionalSecurityInformation = some x → x.length ≤ 255) ∧
  (∀ x, m.eap = some x → x.length ≤ 65535) ∧ (∀ x, m.abba = some x → x.length ≤ 255) ∧
  (∀ x, m.replayedS1UeSecurityCapabilities = some x → x.length ≤ 255) ∧
  (∀ x, m.aun3DeviceSecurityKey = some x → x.length ≤ 255)

theorem ofBody_toBody (m : SecurityModeCommand) : ofBody m.toBody = some m := by
  obtain ⟨alg, k, cap, i, s, ai, e, ab, r1, au⟩ := m
  cases i <;> cases s <;> cases ai <;> cases e <;> cases ab <;> cases r1 <;> cases au <;>
    simp [toBody, ofBody, getT1, getT3, getT4, getT6, List.findSome?_append,
      NgKSI.ofNibble_toNibble, NasSecurityAlgorithms.decode_encode]

theorem cls_smc_t1 (v : Fin 16) : securityModeCommand.cls (ofNibbles 0xE v) = .type1 := by
  revert v; decide +kernel

theorem toBody_wellFormed (m : SecurityModeCommand) (h : m.WellFormed) :
    m.toBody.WellFormed securityModeCommand := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_⟩
  · exact .v3 rfl (by decide) (.v1 _ (.v1 _ (.lv h1 .nil)))
  · intro ie hie
    simp only [toBody, List.mem_append, List.mem_map, Option.mem_toList] at hie
    rcases hie with ((((((⟨v, hv, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) |
      ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
    · exact cls_smc_t1 v
    · exact ⟨by simpa using (by decide +kernel : securityModeCommand.cls 0x57 = .type3 1), by simp⟩
    · exact ⟨by decide +kernel, h2 x (by simpa using hx)⟩
    · exact ⟨by decide +kernel, h3 x (by simpa using hx)⟩
    · exact ⟨by decide +kernel, h4 x (by simpa using hx)⟩
    · exact ⟨by decide +kernel, h5 x (by simpa using hx)⟩
    · exact ⟨by decide +kernel, h6 x (by simpa using hx)⟩

end SecurityModeCommand

/-! ## REGISTRATION REQUEST (clause 8.2.6), mandatory IEs typed -/

structure RegistrationRequest where
  registrationType : RegistrationType
  ngksi : NgKSI
  /-- 5GS mobile identity IE value (clause 9.11.3.4, typed in a later family). -/
  mobileIdentity : Bytes
  /-- The optional IEs in received order. -/
  optional : List RawIE
  deriving Repr, DecidableEq

namespace RegistrationRequest

def toBody (m : RegistrationRequest) : Body :=
  { imp := [.half m.registrationType.toNibble, .half m.ngksi.toNibble, .octets m.mobileIdentity]
    ies := m.optional }

def ofBody (b : Body) : Option RegistrationRequest :=
  match b.imp with
  | [.half t, .half k, .octets id] =>
    some ⟨RegistrationType.ofNibble t, NgKSI.ofNibble k, id, b.ies⟩
  | _ => none

theorem ofBody_toBody (m : RegistrationRequest) : ofBody m.toBody = some m := by
  obtain ⟨t, k, id, o⟩ := m
  simp [toBody, ofBody, NgKSI.ofNibble_toNibble, RegistrationType.ofNibble_toNibble]

/-- Optional IEs are consistent with the classification of the message and the
mandatory mobile identity fits its two-octet length indicator. -/
def WellFormed (m : RegistrationRequest) : Prop :=
  m.mobileIdentity.length ≤ 65535 ∧ ∀ ie ∈ m.optional, ie.Consistent registrationRequest.cls

theorem toBody_wellFormed (m : RegistrationRequest) (h : m.WellFormed) :
    m.toBody.WellFormed registrationRequest :=
  ⟨.v1 _ (.v1 _ (.lve h.1 .nil)), h.2⟩

end RegistrationRequest

end FiveGLean.TS24501.Msg
