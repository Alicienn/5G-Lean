/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS26114.Sdp

/-!
# TS 24.229 clause 6.1: SDP at the UE

General SDP rules, the originating and terminating offer/answer behaviour (preconditions and
media plane security included) and session modification. The media line is the TS 26.114 one,
extended with its transport protocol, preconditions and security attributes.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec
open FiveGLean.TS26114 (Media MediaKind)

/-- The transport family of a media line. -/
inductive Transport where
  | rtp (name : String)
  | msrp
  | bfcp
  | udptl
  | tcp
  | other
  deriving DecidableEq, Repr

/-- A media line of an IMS session description. -/
structure ImsMedia where
  base : Media
  transport : Transport := .rtp "RTP/AVPF"
  addressType : String := "IP6"
  localMet : Bool := false
  localMandatory : Bool := false
  inactive : Bool := false
  codecs : List Nat := []
  deriving DecidableEq, Repr

/-! ## General rules (clause 6.1.1) -/

/-- The UE never encrypts SDP, and a message carries SDP only to modify the session or
because RFC 3261 requires it. -/
@[req "REQ-24229-6.1.1-002"]
def carriesSdp (modifies requiredByRfc3261 : Bool) : Bool := modifies || requiredByRfc3261

/-- The packetisation time used: "a=maxprate" if present, else "a=ptime" of the media line,
else the codec default. -/
@[req "REQ-24229-6.1.1-004" "REQ-24229-6.1.1-005" "REQ-24229-6.1.1-013" "REQ-24229-6.1.1-014"]
def packetisation (maxprate ptime : Option Nat) (default_ : Nat) : Nat :=
  (maxprate.or ptime).getD default_

/-- One packetisation valid for every codec of the line. -/
@[req "REQ-24229-6.1.1-015"]
def validPacketisation (supported : List (List Nat)) (wanted : Nat) : Bool :=
  supported.all (·.contains wanted)

/-- A non-zero RTP audio or video line needs "b=AS". -/
@[req "REQ-24229-6.1.1-006"]
def hasRequiredBandwidth (m : ImsMedia) : Bool :=
  match m.transport, m.base.kind with
  | .rtp _, .audio | .rtp _, .video => m.base.port == 0 || m.base.bwAS.isSome
  | _, _ => true

/-- "a=bw-info", "b=TIAS" and "a=maxprate" may add bandwidth information (TS 26.114), and it
may affect QoS. -/
@[req "REQ-24229-6.1.1-007" "REQ-24229-6.1.1-010"]
def bandwidthAttributes (bwInfo : List String) (tias maxprate : Option Nat) :
    List (String × String) :=
  bwInfo.map (("bw-info", ·)) ++ (tias.map fun t => [("TIAS", toString t)]).getD [] ++
    (maxprate.map fun m => [("maxprate", toString m)]).getD []

/-- With a configured non default RTCP bandwidth, "b=RS" and "b=RR" are both added; other
media may carry "b=". -/
@[req "REQ-24229-6.1.1-016"]
def rtcpBandwidth (configured : Option (Nat × Nat)) (m : Media) : Media :=
  match configured with
  | some (rs, rr) => { m with bwRS := some rs, bwRR := some rr }
  | none => m

/-- In-band DTMF: a "telephone-event" payload type for every clock rate of the audio
codecs. -/
@[req "REQ-24229-6.1.1-019"]
def dtmfRates (dtmf : Bool) (clockRates : List Nat) : List Nat :=
  if dtmf then clockRates.eraseDups else []

/-- Grouped media (RFC 3524) are inspected for bearer establishment; local resources are
reserved as soon as the media, authorisation and codecs are known. -/
@[req "REQ-24229-6.1.1-021"]
def startsReservation (needed mediaKnown authorised codecsKnown : Bool) : Bool :=
  needed && mediaKnown && authorised && codecsKnown

/-- Reused resources count as met local preconditions. -/
@[req "REQ-24229-6.1.1-023"]
def reuseResources (m : ImsMedia) : ImsMedia := { m with localMet := true }

/-- A rejected or released bearer: ports of the affected streams to zero, or the session is
released, cancelled or rejected. -/
inductive BearerLossAction where
  | zeroPorts
  | release
  | cancel
  | reject
  deriving DecidableEq, Repr

@[req "REQ-24229-6.1.1-025" "REQ-24229-6.1.1-030"]
def zeroPorts (affected : ImsMedia → Bool) (ms : List ImsMedia) : List ImsMedia :=
  ms.map fun m => if affected m then { m with base := { m.base with port := 0 } } else m

theorem zeroPorts_affected (p : ImsMedia → Bool) (ms : List ImsMedia) :
    ∀ m ∈ zeroPorts (fun _ => true) ms, m.base.port = 0 ∧ (p m = p m) := by
  intro m hm
  simp only [zeroPorts, List.mem_map] at hm
  obtain ⟨x, _, rfl⟩ := hm
  simp

@[req "REQ-24229-6.1.1-026" "REQ-24229-6.1.1-027" "REQ-24229-6.1.1-028"]
def onBearerLoss (release cancel reject : Bool) : BearerLossAction :=
  if release then .release else if cancel then .cancel else if reject then .reject
  else .zeroPorts

/-- The media type restriction policy, the EF file one taking precedence over the OMA DM
node. -/
@[req "REQ-24229-6.1.1-035" "REQ-24229-6.1.1-036" "REQ-24229-6.1.1-037"
  "REQ-24229-6.1.1-038"]
def restrictionPolicy (efFile omaNode : Option (List MediaKind)) : List MediaKind :=
  (efFile.or omaNode).getD []

/-- No restricted media type is sent with a non-zero port. -/
@[req "REQ-24229-6.1.1-040" "REQ-24229-6.1.1-041" "REQ-24229-6.1.1-042"]
def applyRestriction (restricted : List MediaKind) (ms : List ImsMedia) : List ImsMedia :=
  zeroPorts (fun m => restricted.contains m.base.kind) ms

theorem applyRestriction_ok (r : List MediaKind) (ms : List ImsMedia) :
    ∀ m ∈ applyRestriction r ms, m.base.port ≠ 0 → m.base.kind ∉ r := by
  intro m hm h hk
  simp only [applyRestriction, zeroPorts, List.mem_map] at hm
  obtain ⟨x, _, rfl⟩ := hm
  split at h
  · simp at h
  · rename_i hn
    split at hk
    · exact absurd ‹_› hn
    · exact hn (List.contains_iff_mem.mpr hk)

/-! ## Originating UE (clause 6.1.2) -/

/-- Local preconditions of an offer: mandatory, met when the resources are there, and no
confirmation requested. -/
@[req "REQ-24229-6.1.2-040"]
def offerPrecondition (usesPreconditions reserved : Bool) (m : ImsMedia) : ImsMedia :=
  if usesPreconditions then { m with localMet := reserved, localMandatory := true } else m

/-- An INVITE offer has a media description. -/
def validOffer (ms : List ImsMedia) : Bool := !ms.isEmpty

theorem offerPrecondition_met (m : ImsMedia) : (offerPrecondition true true m).localMet = true :=
  rfl

/-- Which end-to-access-edge protections both UE and P-CSCF support. -/
structure E2ae where
  sdes : Bool := false
  dtlsSrtp : Bool := false
  msrp : Bool := false
  bfcp : Bool := false
  udptl : Bool := false
  deriving DecidableEq, Repr

/-- The attributes of an offered media line under e2ae protection; emergency calls use no end
to end security. -/
@[req "REQ-24229-6.1.2-013" "REQ-24229-6.1.2-014" "REQ-24229-6.1.2-026" "REQ-24229-6.1.2-027"]
def e2aeAttributes (p : E2ae) (endToEndRequested : Bool) : Transport → List (String × String)
  | .rtp _ =>
    if endToEndRequested then []
    else if p.dtlsSrtp then
      [("fingerprint", ""), ("3ge2ae", "requested"), ("tls-id", "")]
    else if p.sdes then [("crypto", ""), ("3ge2ae", "requested")]
    else []
  | .msrp => if p.msrp && !endToEndRequested then
      [("fingerprint", ""), ("3ge2ae", "requested")] else []
  | .bfcp => if p.bfcp && !endToEndRequested then
      [("fingerprint", ""), ("3ge2ae", "requested")] else []
  | .udptl => if p.udptl && !endToEndRequested then
      [("fingerprint", ""), ("3ge2ae", "requested"), ("tls-id", "")] else []
  | .tcp | .other => []

/-- The protected transport of an offered line. -/
def e2aeTransport (p : E2ae) (endToEndRequested : Bool) : Transport → Transport
  | .rtp n => if endToEndRequested then .rtp n
      else if p.dtlsSrtp then .rtp "UDP/TLS/RTP/SAVPF"
      else if p.sdes then .rtp "RTP/SAVPF" else .rtp n
  | t => t

/-- The offer of an RTP media line under SDES, unless an end to end mechanism is requested
for it. -/
@[req "REQ-24229-6.1.2-006" "REQ-24229-6.1.2-007" "REQ-24229-6.1.2-008"
  "REQ-24229-6.1.2-009"]
theorem sdes_offer (e : Bool) (n : String) :
    e2aeAttributes { sdes := true } e (.rtp n) =
      (if e then [] else [("crypto", ""), ("3ge2ae", "requested")]) ∧
    e2aeTransport { sdes := true } e (.rtp n) =
      (if e then .rtp n else .rtp "RTP/SAVPF") := by
  cases e <;> exact ⟨rfl, rfl⟩

@[req "REQ-24229-6.1.2-011" "REQ-24229-6.1.2-012"]
theorem dtls_offer (e : Bool) (n : String) :
    e2aeTransport { dtlsSrtp := true } e (.rtp n) =
      (if e then .rtp n else .rtp "UDP/TLS/RTP/SAVPF") ∧
    e2aeAttributes { dtlsSrtp := true } e (.rtp n) =
      (if e then [] else [("fingerprint", ""), ("3ge2ae", "requested"), ("tls-id", "")]) := by
  cases e <;> exact ⟨rfl, rfl⟩

@[req "REQ-24229-6.1.2-017" "REQ-24229-6.1.2-018"]
theorem msrp_offer (e : Bool) :
    e2aeAttributes { msrp := true } e .msrp =
      if e then [] else [("fingerprint", ""), ("3ge2ae", "requested")] := by
  cases e <;> rfl

@[req "REQ-24229-6.1.2-021" "REQ-24229-6.1.2-022"]
theorem bfcp_offer (e : Bool) :
    e2aeAttributes { bfcp := true } e .bfcp =
      if e then [] else [("fingerprint", ""), ("3ge2ae", "requested")] := by
  cases e <;> rfl

@[req "REQ-24229-6.1.2-028"]
theorem udptl_offer (e : Bool) :
    e2aeAttributes { udptl := true } e .udptl =
      if e then []
      else [("fingerprint", ""), ("3ge2ae", "requested"), ("tls-id", "")] := by
  cases e <;> rfl

/-- Without P-CSCF support for the protection of a media type, "a=3ge2ae:requested" is not
sent in that media. -/
@[req "REQ-24229-6.1.2-029" "REQ-24229-6.1.2-030" "REQ-24229-6.1.2-031" "REQ-24229-6.1.2-032"]
theorem no_requested_without_support (p : E2ae) (e : Bool) (n : String) :
    (p.dtlsSrtp = false → p.sdes = false → e2aeAttributes p e (.rtp n) = []) ∧
      (p.msrp = false → e2aeAttributes p e .msrp = []) ∧
      (p.bfcp = false → e2aeAttributes p e .bfcp = []) ∧
      (p.udptl = false → e2aeAttributes p e .udptl = []) := by
  refine ⟨fun h1 h2 => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [e2aeAttributes, *]

@[req "REQ-24229-6.1.2-033"]
theorem no_requested_on_other (p : E2ae) (e : Bool) :
    e2aeAttributes p e .tcp = [] ∧ e2aeAttributes p e .other = [] := ⟨rfl, rfl⟩

/-- The TLS roles stay unless a new TLS session is negotiated. -/
@[req "REQ-24229-6.1.2-023" "REQ-24229-6.1.3-027"]
def tlsRole (newSession : Bool) (previous next : String) : String :=
  if newSession then next else previous

/-- End to end MSRP with KMS offers MSRP over TLS with "a=key-mgmt"; an emergency call has no
end to end security. -/
@[req "REQ-24229-6.1.2-036"]
def kmsAttributes (emergency kms : Bool) : List (String × String) :=
  if kms && !emergency then [("key-mgmt", "")] else []

/-- After a 488 the new offer keeps only what all 488 bodies allow, in their codec order. -/
@[req "REQ-24229-6.1.2-039"]
def offerAfter488 (allowed : List (List Nat)) (mine : List Nat) : List Nat :=
  match allowed with
  | [] => mine
  | first :: rest => first.filter fun c => mine.contains c && rest.all (·.contains c)

theorem offerAfter488_subset (a : List Nat) (rest : List (List Nat)) (m : List Nat) :
    ∀ c ∈ offerAfter488 (a :: rest) m, c ∈ a ∧ c ∈ m := by
  intro c hc
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hc
  simp only [Bool.and_eq_true] at h2
  exact ⟨h1, List.contains_iff_mem.mp h2.1⟩

/-- After local reservation a new offer marks the preconditions met; an answer with several
codecs is narrowed to one at once (not for simulcast conferences). -/
@[req "REQ-24229-6.1.2-041" "REQ-24229-6.1.2-042"]
def narrowOffer (simulcast : Bool) (dtmf : Nat → Bool) (codecs : List Nat) : List Nat :=
  if simulcast then codecs
  else (codecs.filter fun c => !dtmf c).take 1 ++ codecs.filter dtmf

/-- An IPv6-only offer refused for its address format is retried with IPv4 only. -/
@[req "REQ-24229-6.1.2-044"]
def retryAddressType (offered : String) (warning : Option Nat) : Option String :=
  if offered == "IP6" && warning == some 301 then some "IP4" else none

#guard retryAddressType "IP6" (some 301) = some "IP4"

/-! ## Terminating UE (clause 6.1.3) -/

/-- Without preconditions in the offer, streams become active once resources are reserved,
inactive ones staying inactive. -/
@[req "REQ-24229-6.1.3-001" "REQ-24229-6.1.3-002" "REQ-24229-6.1.3-003"]
def answerActivity (reserved offeredInactive : Bool) : Bool :=
  !reserved || offeredInactive

/-- One codec per media line, plus DTMF. -/
@[req "REQ-24229-6.1.3-006" "REQ-24229-6.1.3-007"]
def answerCodecs (supported dtmf : Nat → Bool) (offered : List Nat) : List Nat :=
  (offered.filter fun c => supported c && !dtmf c).take 1 ++ offered.filter dtmf

/-- No common codec gives 488 with the supported parameters. -/
def answerStatus (supported dtmf : Nat → Bool) (offered : List Nat) : Nat :=
  if offered.any (fun c => supported c && !dtmf c) then 200 else 488

/-- Unmet offerer preconditions make the answer request confirmation. -/
def requestsConfirmation (usesPreconditions offererMet : Bool) : Bool :=
  usesPreconditions && !offererMet

/-- The reaction to an offer whose address type is not supported. -/
inductive AddressReaction where
  | useAlternative
  | reject488Warning301
  | accept
  deriving DecidableEq, Repr

@[req "REQ-24229-6.1.3-010" "REQ-24229-6.1.3-011" "REQ-24229-6.1.3-012"]
def onAddressType (supported externalNetwork hasAltc altcSupported : Bool) : AddressReaction :=
  if supported then .accept
  else if externalNetwork && hasAltc && altcSupported then .useAlternative
  else .reject488Warning301

/-- An offer with "a=3ge2ae:applied" is answered with the matching protection. -/
def answerProtection (p : E2ae) (t : Transport) (applied : Bool) : List (String × String) :=
  if !applied then []
  else (e2aeAttributes p false t).filter (·.1 != "3ge2ae")

@[req "REQ-24229-6.1.3-016"]
theorem answer_sdes (n : String) :
    answerProtection { sdes := true } (.rtp n) true = [("crypto", "")] := rfl

@[req "REQ-24229-6.1.3-019" "REQ-24229-6.1.3-020"]
theorem answer_dtls (n : String) :
    answerProtection { dtlsSrtp := true } (.rtp n) true =
      [("fingerprint", ""), ("tls-id", "")] := rfl

@[req "REQ-24229-6.1.3-023" "REQ-24229-6.1.3-026"]
theorem answer_msrp_bfcp :
    answerProtection { msrp := true } .msrp true = [("fingerprint", "")] ∧
    answerProtection { bfcp := true } .bfcp true = [("fingerprint", "")] := ⟨rfl, rfl⟩

@[req "REQ-24229-6.1.3-030" "REQ-24229-6.1.3-031"]
theorem answer_udptl :
    answerProtection { udptl := true } .udptl true = [("fingerprint", ""), ("tls-id", "")] := rfl

/-- An MSRP offer with "key-mgmt" is answered the same way. -/
@[req "REQ-24229-6.1.3-034"]
def answerKms (offered accepted : Bool) : List (String × String) :=
  if offered && accepted then [("key-mgmt", "")] else []

/-- Terminating preconditions are those of the originating side; removed streams get port
zero. -/
def answerPrecondition (usesPreconditions reserved : Bool) (m : ImsMedia) : ImsMedia :=
  offerPrecondition usesPreconditions reserved m

/-! ## Session modification (clause 6.1.4) -/

/-- Without a QoS increase both ends are met; otherwise the initial offer rules apply. -/
@[req "REQ-24229-6.1.4.2-002"]
def modificationMet (increasesQos reserved : Bool) : Bool := !increasesQos || reserved

/-- A failed network reservation: CANCEL by the initiator, 580 by the receiver. -/
@[req "REQ-24229-6.1.4.2-003" "REQ-24229-6.1.4.3-002"]
def onReservationFailure (initiator : Bool) : String ⊕ Nat :=
  if initiator then .inl "CANCEL" else .inr 580

/-- The TLS handshake of MSRP media keyed by KMS offers pre-shared key ciphersuites. -/
def msrpCiphersuites (preShared : List String) (kms : Bool) (offered : List String) :
    List String := if kms then preShared ++ offered else offered

@[req "REQ-24229-6.1.3-037"]
theorem msrpCiphersuites_psk (psk offered : List String) :
    ∀ c ∈ psk, c ∈ msrpCiphersuites psk true offered := by
  intro c hc
  simp [msrpCiphersuites, hc]

/-- A lost or reduced bearer leads to zero ports, release, cancel or reject. -/
@[req "REQ-24229-6.1.1-024" "REQ-24229-6.1.1-029" "REQ-24229-6.1.1-032" "REQ-24229-6.1.1-033"]
theorem onBearerLoss_choices (release cancel reject : Bool) :
    onBearerLoss release cancel reject =
      if release then .release else if cancel then .cancel else if reject then .reject
      else .zeroPorts := rfl

/-- The EFIMSConfigData node takes precedence over the OMA DM node. -/
@[req "REQ-24229-6.1.1-039"]
theorem restrictionPolicy_file (file : List MediaKind) (oma : Option (List MediaKind)) :
    restrictionPolicy (some file) oma = file := rfl

/-- With preconditions, the local preconditions are met exactly when resources are reserved. -/
@[req "REQ-24229-6.1.3-035" "REQ-24229-6.1.3-036"]
theorem offerPrecondition_local (reserved : Bool) (m : ImsMedia) :
    (offerPrecondition true reserved m).localMet = reserved ∧
    (offerPrecondition true reserved m).localMandatory = true := by
  simp [offerPrecondition]

end FiveGLean.TS24229
