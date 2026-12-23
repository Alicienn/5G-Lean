/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.SdpAlg

/-!
# TS 24.229 clause 6.7.2.2: media plane security at the P-CSCF acting as IMS-ALG

The P-CSCF terminates end-to-access-edge security: it strips the protection towards the core
and adds it towards the UE, for RTP with SDES or DTLS-SRTP, MSRP over TLS, BFCP over TLS and
UDPTL over DTLS.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-- The end-to-access-edge security mechanisms. -/
inductive E2aeFamily where
  | sdes
  | dtlsSrtp
  | msrp
  | bfcp
  | udptl
  deriving DecidableEq, Repr

/-- The security attributes of each mechanism. -/
def E2aeFamily.attrs : E2aeFamily → List String
  | .sdes => ["crypto"]
  | .dtlsSrtp => ["fingerprint", "tls-id"]
  | .msrp => ["fingerprint"]
  | .bfcp => ["fingerprint"]
  | .udptl => ["fingerprint", "tls-id"]

/-- The protected transport protocol; `feedback` selects the AVPF profile variants. -/
def E2aeFamily.secured (feedback : Bool) : E2aeFamily → String
  | .sdes => if feedback then "RTP/SAVPF" else "RTP/SAVP"
  | .dtlsSrtp => if feedback then "UDP/TLS/RTP/SAVPF" else "UDP/TLS/RTP/SAVP"
  | .msrp => "TCP/TLS/MSRP"
  | .bfcp => "TCP/TLS/BFCP"
  | .udptl => "UDP/TLS/UDPTL"

/-- The transport protocol used towards the core. -/
def E2aeFamily.plain (feedback : Bool) : E2aeFamily → String
  | .sdes | .dtlsSrtp => if feedback then "RTP/AVPF" else "RTP/AVP"
  | .msrp => "TCP/MSRP"
  | .bfcp => "TCP/BFCP"
  | .udptl => "udptl"

/-- The P-CSCF protects the access leg only if both it and the served UE indicated support
during registration. -/
def accessEdge (ueIndicated pcscfIndicated : Bool) : Bool := ueIndicated && pcscfIndicated

/-- An offer of the served UE with "a=3ge2ae:requested" and the security attributes is
stripped towards the remote party. -/
@[req "REQ-24229-6.7.2.2-004" "REQ-24229-6.7.2.2-011" "REQ-24229-6.7.2.2-024"]
def e2aeFromUe (f : E2aeFamily) (feedback : Bool) (m : AlgMedia) : AlgMedia :=
  { (m.strip ("3ge2ae" :: f.attrs)) with transport := f.plain feedback }

@[req "REQ-24229-6.7.2.2-034" "REQ-24229-6.7.2.2-044"]
theorem e2aeFromUe_stripped (f : E2aeFamily) (fb : Bool) (m : AlgMedia) :
    ∀ n ∈ "3ge2ae" :: f.attrs, (e2aeFromUe f fb m).has n = false := fun n hn => by
  have := AlgMedia.strip_has m _ n hn
  simpa [e2aeFromUe, AlgMedia.has, AlgMedia.strip] using this

/-- Add the local security attributes of a mechanism. -/
def addKeys (f : E2aeFamily) (key : String → String) (m : AlgMedia) : AlgMedia :=
  f.attrs.foldl (fun acc n => acc.add n (key n)) m

/-- The answer towards the served UE has the protected transport and the P-CSCF keys, for
each accepted media. -/
@[req "REQ-24229-6.7.2.2-005" "REQ-24229-6.7.2.2-006" "REQ-24229-6.7.2.2-007"
  "REQ-24229-6.7.2.2-012"]
def e2aeAnswerToUe (f : E2aeFamily) (feedback : Bool) (key : String → String)
    (m : AlgMedia) : AlgMedia :=
  if m.port == 0 then m else { (addKeys f key m) with transport := f.secured feedback }

@[req "REQ-24229-6.7.2.2-013" "REQ-24229-6.7.2.2-026" "REQ-24229-6.7.2.2-036"
  "REQ-24229-6.7.2.2-046"]
theorem e2aeAnswerToUe_secured (f : E2aeFamily) (fb : Bool) (k : String → String)
    (m : AlgMedia) (h : m.port ≠ 0) : (e2aeAnswerToUe f fb k m).transport = f.secured fb := by
  simp [e2aeAnswerToUe, h]

@[req "REQ-24229-6.7.2.2-014"]
theorem e2aeAnswerToUe_dtls (fb : Bool) (k : String → String) (t : String) :
    (e2aeAnswerToUe .dtlsSrtp fb k { transport := t }).has "fingerprint" = true := by
  simp [e2aeAnswerToUe, addKeys, E2aeFamily.attrs, AlgMedia.add, AlgMedia.has]

theorem e2aeAnswerToUe_udptl (fb : Bool) (k : String → String) (t : String) :
    (e2aeAnswerToUe .udptl fb k { transport := t }).has "tls-id" = true := by
  simp [e2aeAnswerToUe, addKeys, E2aeFamily.attrs, AlgMedia.add, AlgMedia.has]

theorem e2aeAnswerToUe_rejected (f : E2aeFamily) (fb : Bool) (k : String → String)
    (m : AlgMedia) (h : m.port = 0) : e2aeAnswerToUe f fb k m = m := by
  simp [e2aeAnswerToUe, h]

/-- Drop the potential "a=acap:x crypto" attributes of RFC 5939. -/
def stripAcapCrypto (m : AlgMedia) : AlgMedia :=
  { m with attrs := m.attrs.filter fun a =>
      !(a.1 == "acap" && ((a.2.splitOn " ")[1]?.getD "").startsWith "crypto") }

/-- An offer of the remote party is protected towards the UE unless the exchange ends in
end-to-end security: the received keys are removed and "a=3ge2ae:applied" is added. -/
@[req "REQ-24229-6.7.2.2-017" "REQ-24229-6.7.2.2-018" "REQ-24229-6.7.2.2-022"
  "REQ-24229-6.7.2.2-029"]
def e2aeFromRemote (f : E2aeFamily) (endToEnd feedback : Bool) (key : String → String)
    (m : AlgMedia) : AlgMedia :=
  if endToEnd then m
  else
    let received := if f = .sdes then stripAcapCrypto m else m
    let m' := addKeys f key (received.strip ("3ge2ae" :: f.attrs))
    { (m'.add "3ge2ae" "applied") with transport := f.secured feedback }

@[req "REQ-24229-6.7.2.2-019" "REQ-24229-6.7.2.2-021"]
theorem e2aeFromRemote_applied (f : E2aeFamily) (fb : Bool) (k : String → String)
    (m : AlgMedia) : (e2aeFromRemote f false fb k m).has "3ge2ae" = true ∧
    (e2aeFromRemote f false fb k m).transport = f.secured fb := by
  simp [e2aeFromRemote, AlgMedia.add, AlgMedia.has]

theorem e2aeFromRemote_endToEnd (f : E2aeFamily) (fb : Bool) (k : String → String)
    (m : AlgMedia) : e2aeFromRemote f true fb k m = m := by
  simp [e2aeFromRemote]

@[req "REQ-24229-6.7.2.2-030"]
theorem e2aeFromRemote_msrp (k : String → String) (m : AlgMedia) :
    (e2aeFromRemote .msrp false false k m).transport = "TCP/TLS/MSRP" := by
  simp [e2aeFromRemote, E2aeFamily.secured]

@[req "REQ-24229-6.7.2.2-031" "REQ-24229-6.7.2.2-053" "REQ-24229-6.7.2.2-020"
  "REQ-24229-6.7.2.2-041"]
theorem e2aeFromRemote_fingerprint (f : E2aeFamily) (h : f ≠ .sdes) (fb : Bool)
    (k : String → String) (t : String) :
    (e2aeFromRemote f false fb k { transport := t }).has "fingerprint" = true := by
  cases f <;> simp_all [e2aeFromRemote, addKeys, E2aeFamily.attrs, AlgMedia.add, AlgMedia.has,
    AlgMedia.strip]

@[req "REQ-24229-6.7.2.2-040"]
theorem e2aeFromRemote_bfcp (k : String → String) (m : AlgMedia) :
    (e2aeFromRemote .bfcp false false k m).transport = "TCP/TLS/BFCP" := by
  simp [e2aeFromRemote, E2aeFamily.secured]

@[req "REQ-24229-6.7.2.2-052"]
theorem e2aeFromRemote_udptl (k : String → String) (m : AlgMedia) :
    (e2aeFromRemote .udptl false false k m).transport = "UDP/TLS/UDPTL" := by
  simp [e2aeFromRemote, E2aeFamily.secured]

@[req "REQ-24229-6.7.2.2-054"]
theorem e2aeFromRemote_udptl_applied (k : String → String) (m : AlgMedia) :
    ("3ge2ae", "applied") ∈ (e2aeFromRemote .udptl false false k m).attrs := by
  simp [e2aeFromRemote, AlgMedia.add]

/-- The UE answer to a protected offer loses the security attributes towards the remote
party. -/
@[req "REQ-24229-6.7.2.2-010" "REQ-24229-6.7.2.2-023" "REQ-24229-6.7.2.2-033"
  "REQ-24229-6.7.2.2-043"]
def e2aeAnswerFromUe (f : E2aeFamily) (feedback : Bool) (m : AlgMedia) : AlgMedia :=
  { (m.strip f.attrs) with transport := f.plain feedback }

@[req "REQ-24229-6.7.2.2-056"]
theorem e2aeAnswerFromUe_stripped (f : E2aeFamily) (fb : Bool) (m : AlgMedia) :
    ∀ n ∈ f.attrs, (e2aeAnswerFromUe f fb m).has n = false := fun n hn => by
  have := AlgMedia.strip_has m _ n hn
  simpa [e2aeAnswerFromUe, AlgMedia.has, AlgMedia.strip] using this

/-- The protocol capability attributes ("a=tcap") are rewritten: secured profiles become
plain towards the core and the reverse towards the UE. -/
@[req "REQ-24229-6.7.2.2-002" "REQ-24229-6.7.2.2-003"]
def rewriteTcap (towardsUe : Bool) (transport : String) : String :=
  let table := [("RTP/SAVPF", "RTP/AVPF"), ("RTP/SAVP", "RTP/AVP")]
  if towardsUe then ((table.find? (·.2 == transport)).map (·.1)).getD transport
  else ((table.find? (·.1 == transport)).map (·.2)).getD transport

/-- A potential configuration with delete-attribute parameters, or with a secured transport,
is removed from the offer sent to the UE. -/
structure PotentialConfig where
  number : Nat
  transport : String := "RTP/AVP"
  deletesAttributes : Bool := false
  deriving DecidableEq, Repr

def configsTowardsUe (cs : List PotentialConfig) : List PotentialConfig :=
  cs.filter fun c => !c.deletesAttributes && c.transport != "RTP/SAVPF" &&
    c.transport != "RTP/SAVP"

theorem configsTowardsUe_noDelete (cs : List PotentialConfig) :
    ∀ c ∈ configsTowardsUe cs, c.deletesAttributes = false := by
  intro c hc
  have := (List.mem_filter.mp hc).2
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
  exact this.1.1

/-- The offer of a UE, protected again after the round trip, carries no leftover of the UE
keys towards the core. -/
theorem e2ae_roundTrip (f : E2aeFamily) (fb : Bool) (m : AlgMedia) :
    (e2aeFromUe f fb m).transport = f.plain fb ∧
    (e2aeFromUe f fb m).port = m.port := by
  simp [e2aeFromUe, AlgMedia.strip]

#guard rewriteTcap false "RTP/SAVPF" == "RTP/AVPF"
#guard rewriteTcap true "RTP/AVP" == "RTP/SAVP"
#guard (e2aeFromUe .sdes false { transport := "RTP/SAVP" }).transport == "RTP/AVP"

/-! ## SDES offered towards the served UE -/

/-- Capability attributes offering plain RTP profiles are turned into the secured ones. -/
@[req "REQ-24229-6.7.2.2-057" "REQ-24229-6.7.2.2-058"]
theorem rewriteTcap_secures :
    rewriteTcap true "RTP/AVPF" = "RTP/SAVPF" ∧ rewriteTcap true "RTP/AVP" = "RTP/SAVP" := by
  decide

/-- The offer towards the UE has the SRTP profile, a crypto attribute and
"a=3ge2ae:applied". -/
@[req "REQ-24229-6.7.2.2-059" "REQ-24229-6.7.2.2-060" "REQ-24229-6.7.2.2-061"]
theorem e2aeFromRemote_sdes (fb : Bool) (k : String → String) (m : AlgMedia) :
    let r := e2aeFromRemote .sdes false fb k m
    r.transport = (if fb then "RTP/SAVPF" else "RTP/SAVP") ∧ r.has "crypto" = true ∧
      r.has "3ge2ae" = true := by
  simp [e2aeFromRemote, addKeys, E2aeFamily.attrs, E2aeFamily.secured, AlgMedia.add,
    AlgMedia.has, AlgMedia.strip]

/-- The answer towards the served UE has each attribute of the mechanism. -/
@[req "REQ-24229-6.7.2.2-015" "REQ-24229-6.7.2.2-027" "REQ-24229-6.7.2.2-037"
  "REQ-24229-6.7.2.2-048"]
theorem e2aeAnswerToUe_keys (f : E2aeFamily) (fb : Bool) (k : String → String)
    (m : AlgMedia) (h : m.port ≠ 0) :
    ∀ n ∈ f.attrs, (n, k n) ∈ (e2aeAnswerToUe f fb k m).attrs := by
  cases f <;> simp [e2aeAnswerToUe, h, addKeys, E2aeFamily.attrs, AlgMedia.add]

/-- An accepted MSRP, BFCP or UDPTL media is answered with the protected transport and the keys. -/
@[req "REQ-24229-6.7.2.2-025" "REQ-24229-6.7.2.2-035" "REQ-24229-6.7.2.2-045"
  "REQ-24229-6.7.2.2-055"]
theorem e2aeAnswerToUe_protects (f : E2aeFamily) (fb : Bool) (k : String → String)
    (m : AlgMedia) (h : m.port ≠ 0) :
    (e2aeAnswerToUe f fb k m).transport = f.secured fb ∧
    ∀ n ∈ f.attrs, (n, k n) ∈ (e2aeAnswerToUe f fb k m).attrs :=
  ⟨e2aeAnswerToUe_secured f fb k m h, e2aeAnswerToUe_keys f fb k m h⟩

/-- Received fingerprint and tls-id attributes are replaced by those of the P-CSCF. -/
@[req "REQ-24229-6.7.2.2-039" "REQ-24229-6.7.2.2-050" "REQ-24229-6.7.2.2-051"]
theorem e2aeFromRemote_replaces_keys (f : E2aeFamily) (fb : Bool) (k : String → String)
    (m : AlgMedia) :
    ∀ n v, n ∈ f.attrs → (n, v) ∈ (e2aeFromRemote f false fb k m).attrs → v = k n := by
  intro n v hn hv
  cases f <;> simp [E2aeFamily.attrs] at hn <;>
    simp [e2aeFromRemote, addKeys, E2aeFamily.attrs, AlgMedia.add, AlgMedia.strip] at hv <;>
    grind

/-- Towards the served UE the "3ge2ae" attribute has the value "applied". -/
@[req "REQ-24229-6.7.2.2-032" "REQ-24229-6.7.2.2-042"]
theorem e2aeFromRemote_applied_value (f : E2aeFamily) (fb : Bool) (k : String → String)
    (m : AlgMedia) : ("3ge2ae", "applied") ∈ (e2aeFromRemote f false fb k m).attrs := by
  simp [e2aeFromRemote, AlgMedia.add]

/-- The answer towards the served UE has a fingerprint for UDPTL media too. -/
@[req "REQ-24229-6.7.2.2-047"]
theorem e2aeAnswerToUe_udptl_fingerprint (fb : Bool) (k : String → String) (t : String) :
    (e2aeAnswerToUe .udptl fb k { transport := t }).has "fingerprint" = true := by
  simp [e2aeAnswerToUe, addKeys, E2aeFamily.attrs, AlgMedia.add, AlgMedia.has]

end FiveGLean.TS24229
