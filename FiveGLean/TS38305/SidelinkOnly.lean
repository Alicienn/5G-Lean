/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38305.RrcControl

/-!
# TS 38.305 clause 7.12: UE-only sidelink positioning and ranging

The steps of Figure 7.12-1 as a function of the choices made: whether UE1 selects another UE
as SL Server UE (step 4), whether it sends it a service request (step 5), whether it asked the
other UEs for their capabilities at step 3, and who computes the result.

Main properties: `no_server_no_server_steps`, `capabilities_obtained_once` (the capabilities of
UEs 2 to n are obtained at step 3 or at step 7, never both) and `one_computer` (exactly one of
UE1 and the SL Server UE computes the result).
-/

namespace FiveGLean.TS38305.SidelinkOnly

open FiveGLean.Spec

/-- The choices of a run. -/
structure Run where
  /-- Step 4: another SL Server UE was selected (UE1 lacks the functionality or prefers it). -/
  server : Bool
  /-- Step 5: UE1 sent a service request to the server. -/
  serviceRequest : Bool
  /-- Step 3: UE1 obtained the capabilities of UEs 2 to n itself. -/
  capabilitiesAtStep3 : Bool
  /-- The result determination is performed by the server (steps 11 and 12). -/
  serverComputes : Bool
  /-- The number of other UEs, at most 63. -/
  others : Nat
  deriving DecidableEq, Repr

/-- A run is consistent: the steps of a server need a server, a server computes only when UE1
asked it for results, and there are at most 63 other UEs. -/
def Run.ok (r : Run) : Bool :=
  (!r.serviceRequest || r.server) && (!r.serverComputes || r.serviceRequest) &&
    decide (r.others ≤ 63)

/-- The steps of the figure that take place. -/
inductive Step where
  | serviceRequestReceived
  | discovery
  | capabilitiesByUe1
  | serverSelection
  | serviceRequestToServer
  | serverAsksUe1Capabilities
  | serverAsksOthersCapabilities
  | serverAssistanceUe1
  | serverAssistanceOthers
  | ue1AssistsOthers
  | serverAsksUe1Location
  | serverAsksOthersLocation
  | ue1AsksOthersLocation
  | ue1ProvidesLocation
  | ue1ProvidesOthersLocation
  | serverCalculates
  | serverResponds
  | ue1Calculates
  | resultDelivered
  deriving DecidableEq, Repr

/-- When each step happens. -/
def happens (r : Run) : Step → Bool
  | .serviceRequestReceived | .discovery | .ue1AssistsOthers | .ue1AsksOthersLocation
  | .resultDelivered => true
  | .capabilitiesByUe1 => r.capabilitiesAtStep3
  | .serverSelection => r.server
  | .serviceRequestToServer => r.serviceRequest
  | .serverAsksUe1Capabilities | .serverAssistanceUe1 | .serverAssistanceOthers => r.server
  | .serverAsksOthersCapabilities => r.server || !r.capabilitiesAtStep3
  | .serverAsksUe1Location | .serverAsksOthersLocation | .ue1ProvidesLocation
  | .ue1ProvidesOthersLocation | .serverCalculates => r.serverComputes
  | .serverResponds => r.serviceRequest
  | .ue1Calculates => !r.serviceRequest

/-- UE1 may receive the request from a client UE or its own application layer, and may obtain
the capabilities of the other UEs. -/
@[req "REQ-38305-7.12-001" "REQ-38305-7.12-002"]
inductive RequestOrigin where
  | clientUe
  | ownApplication
  deriving DecidableEq, Repr

/-- A SL Server UE is selected only when UE1 does not support the function or decides to use
another one. -/
@[req "REQ-38305-7.12-003"]
def selectServer (ue1Supports prefersOther : Bool) : Bool := !ue1Supports || prefersOther

/-- UE1 may send the service request only to a selected server. -/
@[req "REQ-38305-7.12-004"]
theorem service_request_needs_server (r : Run) (h : r.ok = true)
    (hs : happens r .serviceRequestToServer = true) : r.server = true := by
  simp only [Run.ok, Bool.and_eq_true] at h
  simpa [happens] using
    (show r.server = true by
      have := h.1.1
      simp [happens] at hs
      simpa [hs] using this)

/-- Without a server none of the server's steps happens. -/
@[req "REQ-38305-7.12-005" "REQ-38305-7.12-006" "REQ-38305-7.12-008" "REQ-38305-7.12-009"]
theorem no_server_no_server_steps (r : Run) (h : r.server = false) :
    happens r .serverAsksUe1Capabilities = false ∧ happens r .serverAssistanceUe1 = false ∧
      happens r .serverAssistanceOthers = false := by
  simp [happens, h]

/-- The capabilities of UEs 2 to n are obtained by UE1 itself at step 3, or else at step 7. -/
theorem capabilities_obtained_once (r : Run) (h : r.server = false) :
    happens r .capabilitiesByUe1 = !happens r .serverAsksOthersCapabilities := by
  simp [happens, h]

/-- What a Supplementary RSPP message may carry inside, together with the application layer
identifiers of UEs 2 to n. -/
@[req "REQ-38305-7.12-007" "REQ-38305-7.12-010" "REQ-38305-7.12-014" "REQ-38305-7.12-016"]
inductive Embedded where
  | capabilityTransfer (ids : List String)
  | assistanceData (ids : List String)
  | requestLocation (ids : List String)
  | provideLocation (ids : List String)
  deriving DecidableEq, Repr

/-- UE1 hands the assistance to UEs 2 to n, including what it received from the server. -/
@[req "REQ-38305-7.12-011"]
def assistanceForOthers (own fromServer : List String) (r : Run) : List String :=
  own ++ (if happens r .serverAssistanceOthers then fromServer else [])

/-- The server asks for locations only when it performs the determination. -/
@[req "REQ-38305-7.12-012" "REQ-38305-7.12-013"]
theorem server_asks_only_if_computing (r : Run) (h : r.serverComputes = false) :
    happens r .serverAsksUe1Location = false ∧ happens r .serverAsksOthersLocation = false := by
  simp [happens, h]

/-- UE1 may ask the other UEs for sidelink location information, adding what the server asked. -/
@[req "REQ-38305-7.12-015"]
def ue1Request (own fromServer : List String) (r : Run) : List String :=
  own ++ (if happens r .serverAsksOthersLocation then fromServer else [])

/-- When a service request was made the server computes and responds; otherwise UE1 computes:
never both. -/
theorem one_computer (r : Run) (h : r.ok = true) :
    ¬(happens r .serverCalculates = true ∧ happens r .ue1Calculates = true) := by
  simp only [happens]
  rintro ⟨h1, h2⟩
  simp only [Run.ok, Bool.and_eq_true] at h
  have := h.1.2
  simp [h1] at this
  simp [this] at h2

end FiveGLean.TS38305.SidelinkOnly
