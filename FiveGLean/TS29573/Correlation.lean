/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29573.Negotiation

/-!
# TS 29.573 clause 5.3.3: N32-f with TLS security

A receiving SEPP has to relate each N32-f TLS connection to the N32-c context that
negotiated it: by the peer FQDN when there is one context, else by the N32 handshake
identifier, else by the N32 purpose.

Clause 5.3.3.2.1 says to match the identifier of the incoming message with the *received*
identifier. `literal_reading_fails` shows that this cannot work with the sending rule of
clause 5.2.2: the peer puts in its messages the identifier that *I* sent. The model matches
the identifier this SEPP sent (see AMB-2957303).
-/

namespace FiveGLean.TS29573

open FiveGLean.TS29571
open FiveGLean.TS29500 (N32Purpose)

/-- What a SEPP keeps of a negotiated N32-c context with TLS security. -/
structure TlsContext where
  /-- FQDNs of the peer: `sender` and `senderN32fFqdn`. -/
  peerFqdns : List Fqdn
  /-- Identifier this SEPP sent in its `n32HandshakeId`. -/
  sentId : Option String := none
  /-- Identifier received from the peer. -/
  receivedId : Option String := none
  purposes : List N32Purpose
  deriving DecidableEq, Repr

/-- What identifies the sender of a message on an N32-f TLS connection. -/
structure TlsArrival where
  certificateFqdns : List Fqdn
  /-- Peer FQDN of the `Via` header, used with a certificate naming several SEPPs. -/
  viaFqdn : Option Fqdn := none
  handshakeId : Option String := none
  purposeHeader : Option N32Purpose := none
  deriving DecidableEq, Repr

/-- The peer FQDNs of the message: the certificate, narrowed by `Via` when the certificate
names several SEPPs. -/
def arrivalFqdns (a : TlsArrival) : List Fqdn :=
  match a.viaFqdn with
  | some v => if 1 < a.certificateFqdns.length then [v] else a.certificateFqdns
  | none => a.certificateFqdns

def fqdnMatches (a : TlsArrival) (c : TlsContext) : Bool :=
  (arrivalFqdns a).any c.peerFqdns.contains

/-- The purpose of a message: its header, or roaming. -/
def arrivalPurpose (a : TlsArrival) : N32Purpose := a.purposeHeader.getD .roaming

/-- The identifiers were exchanged when both SEPPs sent theirs. -/
def idsExchanged (c : TlsContext) : Bool := c.sentId.isSome && c.receivedId.isSome

/-- Correlation of an arrival with a context of the same peer. -/
@[req "REQ-29573-5.3.3.2.1-001" "REQ-29573-5.3.3.2.1-002" "REQ-29573-5.3.3.2.1-003" "REQ-29573-5.3.3.2.1-004"]
def correlate (contexts : List TlsContext) (a : TlsArrival) : Option TlsContext :=
  let peers := contexts.filter (fqdnMatches a)
  match peers with
  | [] => none
  | [c] => some c
  | _ =>
    if peers.all idsExchanged then peers.find? (fun c => c.sentId == a.handshakeId)
    else peers.find? (fun c => c.purposes.contains (arrivalPurpose a))

theorem correlate_mem (cs : List TlsContext) (a : TlsArrival) (c : TlsContext)
    (h : correlate cs a = some c) : c ∈ cs ∧ fqdnMatches a c = true := by
  have key : c ∈ cs.filter (fqdnMatches a) := by
    unfold correlate at h
    simp only at h
    split at h
    · simp at h
    · rename_i x hx
      injection h with h
      subst h
      rw [hx]
      simp
    · split at h
      · exact List.mem_of_find?_eq_some h
      · exact List.mem_of_find?_eq_some h
  exact List.mem_filter.mp key

/-- With one context for the peer, the FQDN alone decides. -/
theorem correlate_single (cs : List TlsContext) (a : TlsArrival) (c : TlsContext)
    (h : cs.filter (fqdnMatches a) = [c]) : correlate cs a = some c := by
  simp [correlate, h]

/-- With several contexts and distinct identifiers, a message carrying the identifier this
SEPP sent for `c` is attributed to `c`. -/
theorem correlate_by_id (cs : List TlsContext) (a : TlsArrival) (c : TlsContext) (i : String)
    (hm : c ∈ cs.filter (fqdnMatches a)) (hx : (cs.filter (fqdnMatches a)).all idsExchanged)
    (hi : c.sentId = some i) (ha : a.handshakeId = some i)
    (hu : ∀ d ∈ cs.filter (fqdnMatches a), d.sentId = some i → d = c) :
    correlate cs a = some c := by
  unfold correlate
  simp only
  split
  · rename_i h
    rw [h] at hm
    simp at hm
  · rename_i x h
    rw [h] at hm
    simp at hm
    rw [hm]
  · rw [ite_eq_left hx]
    cases hf : (cs.filter (fqdnMatches a)).find? (fun d => d.sentId == a.handshakeId) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simp [hi, ha]) (hf c hm)
    | some d =>
      have h1 := List.mem_of_find?_eq_some hf
      have h2 := List.find?_some hf
      simp only [ha, beq_iff_eq] at h2
      rw [hu d h1 h2]

/-- The literal reading of clause 5.3.3.2.1: match the identifier received from the peer. -/
def correlateLiteral (contexts : List TlsContext) (a : TlsArrival) : Option TlsContext :=
  contexts.find? (fun c => c.receivedId == a.handshakeId)

/-- A message built by the peer as clause 5.2.2 requires carries the identifier this SEPP
sent. With the literal reading it is not attributed to its context as soon as the two
identifiers differ, which clause 6.1.5.2.3 allows. -/
theorem literal_reading_fails (cs : List TlsContext) (a : TlsArrival) (c : TlsContext)
    (i j : String) (_hi : c.sentId = some i) (hj : c.receivedId = some j) (hij : i ≠ j)
    (ha : a.handshakeId = some i) : correlateLiteral cs a ≠ some c := by
  intro h
  have := List.find?_some h
  simp [hj, ha] at this
  exact hij this.symm

/-- The same pair of contexts where the correct reading succeeds. -/
theorem correct_reading_succeeds :
    let c1 : TlsContext := ⟨["b"], some "1", some "2", [.roaming]⟩
    let c2 : TlsContext := ⟨["b"], some "3", some "4", [.smsInterconnect]⟩
    let a : TlsArrival := { certificateFqdns := ["b"], handshakeId := some "3" }
    correlate [c1, c2] a = some c2 ∧ correlateLiteral [c1, c2] a = none := by decide

/-! ## A request that has no context (clause 5.3.3.4) -/

/-- A request received over N32-f with TLS is served only with a related N32-c context. -/
@[req "REQ-29573-5.3.3.4-001"]
def admitTlsRequest (contexts : List TlsContext) (a : TlsArrival) :
    Except (Nat × String) TlsContext :=
  match correlate contexts a with
  | some c => .ok c
  | none => .error (403, "CONTEXT_NOT_FOUND")

/-- An admitted request belongs to a negotiated context of the peer that sent it. -/
theorem admitTlsRequest_ok (cs : List TlsContext) (a : TlsArrival) (c : TlsContext)
    (h : admitTlsRequest cs a = .ok c) : c ∈ cs ∧ fqdnMatches a c = true := by
  unfold admitTlsRequest at h
  split at h
  · rename_i d hd
    injection h with h
    subst h
    exact correlate_mem cs a d hd
  · simp at h

/-! ## Correlation with HTTP OPTIONS (clause 5.3.3.2.2) -/

/-- Is an OPTIONS request needed right after the N32-f TLS connection is up? -/
@[req "REQ-29573-5.3.3.2.2-001" "REQ-29573-6.1.7-011"]
def needsOptions (contexts : Nat) (mine peer : List Feature) (pendingRequest : Bool) : Bool :=
  1 < contexts && mine.contains .tlscor && peer.contains .tlscor && !pendingRequest

/-- The OPTIONS request carries the handshake identifier and the purpose, like every N32-f
message. -/
@[req "REQ-29573-5.3.3.2.2-002"]
def optionsHeaders (idToSend : String) (purpose : N32Purpose) : List (String × String) :=
  [("3gpp-sbi-n32-handshake-id", idToSend), ("3gpp-sbi-interplmn-purpose", purpose.toString)]

/-! ## Keepalive (clause 5.3.3.5, numbered 5.3.3.4 by the requirement extractor) -/

/-- Send an HTTP/2 PING after `idle` seconds without traffic, before the peer's timer ends. -/
@[req "REQ-29573-5.3.3.4-002" "REQ-29573-5.3.3.4-003"]
def pingDue (peerTimer : Option Nat) (ownDefault idle : Nat) : Bool :=
  (peerTimer.getD ownDefault) ≤ idle + 1

theorem pingDue_before_expiry (t d idle : Nat) (h : pingDue (some t) d idle = false) :
    idle + 1 < t := by
  simp [pingDue] at h
  exact h

end FiveGLean.TS29573
