/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.554 clauses 6.1 and 6.2.1: PC3a transport and reaching the 5G DDNMF
-/

namespace FiveGLean.TS24554.Discovery

@[req "REQ-24554-6.1.1-001" "REQ-24554-6.1.1-002"]
def pc3aTransport : String × List String := ("HTTP/1.1", ["request body", "response body"])

/-! ## Reaching the DDNMF (6.1.2, 6.1.3.1) -/

inductive SessionStep where
  | establishSession | sendOverSession
  deriving Repr, DecidableEq

/-- A PDU session towards the DDNMF is established only if none exists; the request is sent
over it either way. -/
@[req "REQ-24554-6.1.2.1-001" "REQ-24554-6.1.2.1-002" "REQ-24554-6.1.2.1-003"]
def reachDdnmf (sessionExists : Bool) : List SessionStep :=
  (if sessionExists then [] else [.establishSession]) ++ [.sendOverSession]

theorem reachDdnmf_sends (e : Bool) : .sendOverSession ∈ reachDdnmf e := by cases e <;> decide

structure AddressSources where
  preconfigured : Option (List UInt8) := none
  provisionedByPcf : Option (List UInt8) := none
  /-- The FQDN constructed from the PLMN identity of the home network. -/
  selfConstructed : List UInt8 := []
  deriving Repr, DecidableEq

/-- A pre-configured or provisioned address is used; otherwise the FQDN is constructed. -/
@[req "REQ-24554-6.1.2.2-001" "REQ-24554-6.1.2.2-002" "REQ-24554-6.1.2.2-003"
  "REQ-24554-6.1.2.2-004"]
def ddnmfAddress (s : AddressSources) : List UInt8 :=
  (s.preconfigured.or s.provisionedByPcf).getD s.selfConstructed

@[req "REQ-24554-6.1.3.1-001" "REQ-24554-6.1.3.1-002" "REQ-24554-6.1.3.1-003"
  "REQ-24554-6.1.3.1-004"]
theorem ddnmfAddress_fallback (s : AddressSources) (a : s.preconfigured = none)
    (b : s.provisionedByPcf = none) : ddnmfAddress s = s.selfConstructed := by
  simp [ddnmfAddress, a, b]

/-! ## Network-initiated transactions (6.1.3) -/

inductive Push where
  | longPolling | omaPush
  deriving Repr, DecidableEq

/-- Long polling is used only if the UE offers it and the DDNMF accepts. -/
@[req "REQ-24554-6.1.3.1-005" "REQ-24554-6.1.3.1-006" "REQ-24554-6.1.3.1-007"
  "REQ-24554-6.1.3.1-008"]
def negotiatePush (ueSupports ddnmfSupports : Bool) : Push :=
  if ueSupports && ddnmfSupports then .longPolling else .omaPush

/-- After a response the UE polls again after an empty answer or while it expects more. -/
@[req "REQ-24554-6.1.3.2-001" "REQ-24554-6.1.3.2-002" "REQ-24554-6.1.3.2-003"]
def keepsPolling (emptyResponse expectsMore : Bool) : Bool := emptyResponse || expectsMore

/-- A request triggered while a poll is pending uses another connection. -/
@[req "REQ-24554-6.1.3.2-004" "REQ-24554-6.1.3.2-005"]
def connectionFor (pollPending dedicatedPolling : Bool) : Nat :=
  if pollPending || dedicatedPolling then 2 else 1

@[req "REQ-24554-6.1.3.3-001"]
def omaPushPayload (url : List UInt8) : List UInt8 := url

/-! ## Protection of PC3a (6.2.1) -/

structure Protection where
  integrity : Bool
  confidentiality : Bool
  ueIdentityByDdnmf : Bool
  deriving Repr, DecidableEq

/-- PC3a runs protected in a TLS tunnel through which the DDNMF learns the UE identity. -/
@[req "REQ-24554-6.2.1-001" "REQ-24554-6.2.1-002"]
def pc3aProtection : Protection := ⟨true, true, true⟩

end FiveGLean.TS24554.Discovery
