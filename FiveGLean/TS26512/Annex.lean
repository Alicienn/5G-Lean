/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS26512.Cmmf

/-!
# TS 26.512 remaining normative statements of clauses 9.3, 10.3A and annexes C and E

The controlled vocabularies of annex E with their term identifiers, the constraint of the Dynamic
Policy Invocation event record of annex C, the deprecated data types, and two references to other
specifications. The OpenAPI file names and publication statements of annex C are listed in
`Waivers.md`.
-/

namespace FiveGLean.TS26512

/-! ## Term identifiers (annex E) -/

/-- A fully-qualified term identifier: the name space identifier, a `#` and the term. -/
@[req "REQ-26512-E.1-001"]
def fullTerm (nameSpace term : String) : String := nameSpace ++ "#" ++ term

#guard fullTerm "urn:3gpp:5gms:event-exposure:consumption-reporting" "locations" ==
  "urn:3gpp:5gms:event-exposure:consumption-reporting#locations"

/-- The path of a term in the DASH and VR vocabularies: the key names joined by `/`, without the
`Entry` object of a metrics list. -/
@[req "REQ-26512-E.2.1-001" "REQ-26512-E.2.1-002" "REQ-26512-E.2.2-001" "REQ-26512-E.2.2-002"]
def termPath (keys : List String) : String :=
  "/".intercalate (keys.filter (· != "Entry"))

#guard fullTerm "urn:3GPP:ns:PSS:DASH:QM10" (termPath ["AvgThroughput", "Entry", "numbytes"]) ==
  "urn:3GPP:ns:PSS:DASH:QM10#AvgThroughput/numbytes"

theorem entry_omitted (a b : List String) : termPath (a ++ "Entry" :: b) = termPath (a ++ b) := by
  simp [termPath, List.filter_append]

/-- QoE reporting of 5GMS delivery over eMBMS uses the DASH and VR vocabularies. -/
@[req "REQ-26512-E.2.3-001"]
def embmsVocabulary : Scheme → Bool
  | .qm10 | .vr => true
  | _ => false

/-- A CMCD term has the class as its first element and a key of that class as its second. -/
@[req "REQ-26512-E.2.5-001" "REQ-26512-E.2.5-002"]
def cmcdTerm (c : CmcdClass) (key : String) : Option String :=
  if c.keys.contains key then some (c.term ++ "/" ++ key) else none

theorem cmcdTerm_in_vocabulary (v : Vocabularies) (c : CmcdClass) (k t : String)
    (h : cmcdTerm c k = some t) : v.term (.cmcd c) t = true := by
  unfold cmcdTerm at h
  split at h
  · rename_i hk
    obtain rfl := Option.some.inj h
    simp only [Vocabularies.term, List.any_eq_true]
    exact ⟨k, by simpa using hk, by simp⟩
  · simp at h

/-! ## Event records and deprecated types (annex C) -/

/-- A service data flow of a Dynamic Policy Invocation event record. -/
structure FlowDescription where
  domainName : Option String := none
  packetFilter : Option String := none
  deriving Repr

/-- Each flow gives at least a domain name or a packet filter. -/
@[req "REQ-26512-C.6-002"]
def FlowDescription.valid (f : FlowDescription) : Bool :=
  f.domainName.isSome || f.packetFilter.isSome

theorem empty_flow_invalid : ({} : FlowDescription).valid = false := rfl

/-- The data types kept only for compatibility with Release 17 of TS 29.517. -/
def deprecatedTypes : List String := ["DynamicPolicy", "NetworkAssistanceSession"]

/-- A deprecated data type shall not be used in this release. -/
@[req "REQ-26512-C.4.4-001" "REQ-26512-C.4.5-001"]
def usableType (name : String) : Bool := !deprecatedTypes.contains name

theorem deprecated_not_usable : deprecatedTypes.all (fun n => !usableType n) = true := by
  decide

/-! ## References to other specifications -/

/-- Content Preparation Template resources have the representation of TS 26.510. -/
@[req "REQ-26512-9.3.3-001"]
def templateRepresentation : String × String := ("TS 26.510", "8.5.3")

/-- Concurrent use of several service locations adds capabilities to those of switching. -/
@[req "REQ-26512-10.3A.3-002"]
def concurrentClient : LocationCapabilities := { switching := true, concurrent := true }

theorem concurrent_adds : concurrentClient.switching = true ∧
    supportsSeveral concurrentClient = true := ⟨rfl, rfl⟩

end FiveGLean.TS26512
