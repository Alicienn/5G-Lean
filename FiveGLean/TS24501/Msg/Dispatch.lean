/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.Msg.Tables

/-!
# 5GS NAS PDU: dispatch on EPD, security header type and message type

`NasPdu` is a 5GS NAS message as it appears on the wire: a plain 5GMM or 5GSM
message of clause 8 whose message type is known, a plain message with an
unknown message type (kept as bytes), or a security protected 5GS NAS message
(clause 8.2.28) with its MAC, sequence number and the (possibly ciphered)
inner message as bytes. Cryptographic checks and deciphering belong to the
security procedures of TS 24.501 clause 4.4.
-/

namespace FiveGLean.TS24501.Msg

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS24007

/-- Security header types of a security protected message (table 9.3.1);
all other values are reserved. -/
def isSecuredSht (sht : Fin 16) : Bool := 1 ≤ sht.val && sht.val ≤ 4

/-- The description of the message with this protocol and message type. -/
def findSpec (p : L3Protocol) (mt : UInt8) : Option MsgSpec :=
  allMessages.find? fun s => s.proto == p && s.messageType == mt

/-- Clause 8 defines 56 messages (security protected 5GS NAS message excluded: it is the
envelope `NasPdu.secured`). -/
theorem allMessages_length : allMessages.length = 56 := by decide +kernel

/-- A message type identifies a message uniquely within its protocol. -/
theorem findSpec_allMessages : allMessages.all (fun s =>
    (findSpec s.proto s.messageType).any (fun t => t.name == s.name && t.clause == s.clause)) =
    true := by
  decide +kernel

inductive NasPdu where
  /-- A plain message of clause 8. `psi` and `pti` are used by 5GSM only. -/
  | plain (spec : MsgSpec) (psi pti : UInt8) (body : Body)
  /-- A plain message whose message type is not defined for the protocol. -/
  | unknown (hdr : Header5GS) (rest : Bytes)
  /-- Security protected 5GS NAS message (clause 8.2.28). -/
  | secured (sht : Fin 16) (mac : Bytes) (sqn : UInt8) (inner : Bytes)

@[req "REQ-24501-9.1.1-001" "REQ-24501-9.3-002"]
def NasPdu.header : NasPdu → Header5GS
  | .plain s psi pti _ =>
    match s.proto with
    | .fiveGSM => .plain5GSM psi pti s.messageType
    | _ => .plain5GMM 0 s.messageType
  | .unknown h _ => h
  | .secured sht mac sqn _ => .secured sht mac sqn

def NasPdu.encode : NasPdu → Bytes
  | .plain s psi pti b => (NasPdu.plain s psi pti b).header.encode ++ b.encode s
  | .unknown h r => h.encode ++ r
  | .secured sht mac sqn inner => (Header5GS.secured sht mac sqn).encode ++ inner

@[req "REQ-24501-9.3-001"]
def NasPdu.decode (bs : Bytes) : Except DecodeError NasPdu :=
  match Header5GS.decode (fun s => isSecuredSht s) bs with
  | .error e => .error e
  | .ok (.secured sht mac sqn, rest) => .ok (.secured sht mac sqn rest)
  | .ok (h, rest) =>
    let (p, mt, psi, pti) :=
      match h with
      | .plain5GSM psi pti mt => (L3Protocol.fiveGSM, mt, psi, pti)
      | .plain5GMM _ mt => (L3Protocol.fiveGMM, mt, 0, 0)
      | .secured .. => (L3Protocol.fiveGMM, 0, 0, 0)
    match findSpec p mt with
    | none => .ok (.unknown h rest)
    | some s =>
      match Body.decode s rest with
      | .ok b => .ok (.plain s psi pti b)
      | .error e => .error e

/-- Well-formed PDUs. `psi` and `pti` are zero for 5GMM, which has neither. -/
@[req "REQ-24501-9.8-001"]
def NasPdu.WellFormed : NasPdu → Prop
  | .plain s psi pti b =>
    ((s.proto = .fiveGMM ∧ psi = 0 ∧ pti = 0) ∨ s.proto = .fiveGSM) ∧
      findSpec s.proto s.messageType = some s ∧ b.WellFormed s
  | .unknown h _ =>
    match h with
    | .plain5GMM sht mt => isSecuredSht sht = false ∧ findSpec .fiveGMM mt = none
    | .plain5GSM _ _ mt => findSpec .fiveGSM mt = none
    | .secured .. => False
  | .secured sht mac _ _ => isSecuredSht sht = true ∧ mac.length = 4

theorem NasPdu.decode_encode (m : NasPdu) (h : m.WellFormed) : NasPdu.decode m.encode = .ok m := by
  cases m with
  | plain s psi pti b =>
    obtain ⟨hp, hf, hb⟩ := h
    rcases hp with ⟨hp, rfl, rfl⟩ | hp
    · have hh : Header5GS.decode (fun s => isSecuredSht s)
          ((Header5GS.plain5GMM 0 s.messageType).encode ++ b.encode s) =
          .ok (.plain5GMM 0 s.messageType, b.encode s) :=
        Header5GS.decode_encode _ _ (by simp [Header5GS.WellFormed, isSecuredSht]) _
      simp only [NasPdu.encode, NasPdu.header, hp]
      simp only [NasPdu.decode, hh]
      rw [hp] at hf
      simp only [hf, Body.decode_encode s b hb]
    · have hh : Header5GS.decode (fun s => isSecuredSht s)
          ((Header5GS.plain5GSM psi pti s.messageType).encode ++ b.encode s) =
          .ok (.plain5GSM psi pti s.messageType, b.encode s) :=
        Header5GS.decode_encode _ _ (by simp [Header5GS.WellFormed]) _
      simp only [NasPdu.encode, NasPdu.header, hp]
      simp only [NasPdu.decode, hh]
      rw [hp] at hf
      simp only [hf, Body.decode_encode s b hb]
  | unknown hd r =>
    cases hd with
    | plain5GMM sht mt =>
      obtain ⟨h1, h2⟩ := h
      have hh := Header5GS.decode_encode (fun s => isSecuredSht s) (.plain5GMM sht mt) h1 r
      simp only [NasPdu.encode, NasPdu.header]
      simp only [NasPdu.decode, hh, h2]
    | plain5GSM psi pti mt =>
      have hh := Header5GS.decode_encode (fun s => isSecuredSht s) (.plain5GSM psi pti mt)
        trivial r
      simp only [NasPdu.encode, NasPdu.header]
      have h' : findSpec .fiveGSM mt = none := h
      simp only [NasPdu.decode, hh, h']
    | secured _ _ _ => exact h.elim
  | secured sht mac sqn inner =>
    have hh := Header5GS.decode_encode (fun s => isSecuredSht s) (.secured sht mac sqn) h inner
    simp only [NasPdu.encode, NasPdu.header]
    simp only [NasPdu.decode, hh]

end FiveGLean.TS24501.Msg
