/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37355.Procedures

/-!
# An LPP positioning exchange between a location server and a target

The stage 2 location procedure of TS 23.273 clause 6.11.1 (a capability query when the server
does not know the capabilities, then a location request) as LPP transactions. Each request of the
server opens its own transaction and the answer of the target closes it.

`every_request_closed` is the point: whatever the target supports and has available, each
transaction the server opens is ended by an answer carrying the same identifier.
-/

namespace FiveGLean.TS37355.Session

open FiveGLean.TS37355.Procedures

/-- A request of the location server. -/
inductive Request where
  | capabilities (r : CapabilityRequest)
  | location (transaction : TransactionId) (wanted : List Method)
  deriving Repr

/-- The transaction a request opens. -/
def Request.transaction : Request → TransactionId
  | .capabilities r => r.transaction
  | .location t _ => t

/-- The requests of the server: the capability query only when the capabilities are not known,
then the location request, in a different transaction. -/
def plan (known : Option (List Method)) (wanted : List Method) : List Request :=
  let location := Request.location ⟨.locationServer, 1⟩ wanted
  match known with
  | some _ => [location]
  | none => [.capabilities ⟨⟨.locationServer, 0⟩, some wanted⟩, location]

/-- The messages of the target for a request. -/
def answer (supported available : List Method) : Request → List (PMsg Method)
  | .capabilities r => onRequestCapabilities supported r
  | .location t wanted => onRequestLocationInformation t wanted available

/-- Each answer carries the identifier of its request and ends the transaction. -/
theorem answer_closes (supported available : List Method) (r : Request) :
    ∃ m, answer supported available r = [m] ∧ m.transaction = r.transaction ∧
      m.endTransaction = true := by
  cases r with
  | capabilities c => exact ⟨_, rfl, rfl, rfl⟩
  | location t w => exact ⟨_, rfl, rfl, rfl⟩

theorem every_request_closed (supported available : List Method) (known : Option (List Method))
    (wanted : List Method) :
    ∀ r ∈ plan known wanted, ∃ m ∈ (plan known wanted).flatMap (answer supported available),
      m.transaction = r.transaction ∧ m.endTransaction = true := by
  intro r hr
  obtain ⟨m, hm, ht, he⟩ := answer_closes supported available r
  exact ⟨m, List.mem_flatMap.2 ⟨r, hr, by simp [hm]⟩, ht, he⟩

/-- The requests of a plan use different transactions. -/
theorem plan_distinct (known : Option (List Method)) (wanted : List Method) :
    ((plan known wanted).map (·.transaction)).Nodup := by
  cases known <;> simp [plan, Request.transaction]

/-- No capability query is sent for capabilities already known. -/
theorem plan_known (c wanted : List Method) :
    plan (some c) wanted = [.location ⟨.locationServer, 1⟩ wanted] := rfl

-- A target with GNSS and NR E-CID, asked for GNSS, OTDOA and NR E-CID, with only GNSS available.
#guard ((plan none [.aGnss, .otdoa, .nrEcid]).flatMap
    (answer [.aGnss, .nrEcid] [.aGnss])).map (·.items) == [[.aGnss, .nrEcid], [.aGnss]]

end FiveGLean.TS37355.Session
