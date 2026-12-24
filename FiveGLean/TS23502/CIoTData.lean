/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: CIoT data transport over the control plane and NIDD through the NEF
(clauses 4.24 and 4.25)
-/

namespace FiveGLean.TS23502.CIoT

open FiveGLean.Spec

/-- NAS Release Assistance Information with uplink data. -/
inductive ReleaseAssistance where
  | noFurtherData
  | oneDownlinkExpected
  | unspecified
  deriving DecidableEq, Repr

/-- The NAS message that carries uplink data over the control plane. -/
structure NasDataMessage where
  pduSessionId : Nat
  data : List UInt8
  rai : Option ReleaseAssistance
  deriving DecidableEq, Repr

/-- The UE may also include NAS Release Assistance Information in the NAS message. -/
@[req "REQ-23502-4.24.1-001"]
def nasMessage (pduSessionId : Nat) (data : List UInt8) (includeRai : Bool)
    (rai : ReleaseAssistance) : NasDataMessage :=
  ⟨pduSessionId, data, if includeRai then some rai else none⟩

/-- The release assistance signalled by MAC from the buffer status report is not used
with Control Plane CIoT 5GS Optimisation. -/
@[req "REQ-23502-4.24.1-005"]
def macBsrRaiUsed (controlPlaneCIoT configured : Bool) : Bool :=
  configured && !controlPlaneCIoT

/-- The N2 message of the AMF after uplink data, with or without End Indication. -/
structure AmfReply where
  message : String
  endIndication : Bool
  deriving DecidableEq, Repr

/-- With early data transmission, when the release assistance says that no downlink data
is expected and the AMF expects no other signalling, the AMF sends either a NAS service
accept or a Connection Establishment Indication, both with End Indication. -/
@[req "REQ-23502-4.24.1-006"]
def endReply (edtSession : Bool) (rai : ReleaseAssistance) (otherSignalling : Bool)
    (useServiceAccept : Bool) : Option AmfReply :=
  if edtSession && rai == .noFurtherData && !otherSignalling then
    some (if useServiceAccept then
        ⟨"N2 Downlink NAS Transport with NAS service accept", true⟩
      else ⟨"N2 Connection Establishment Indication", true⟩)
  else none

/-- Other expected signalling excludes the reply with End Indication. -/
theorem no_end_with_signalling (e u : Bool) (r : ReleaseAssistance) :
    endReply e r true u = none := by
  simp [endReply]

/-- With early data transmission, when more data or signalling may be pending, the AMF
answers without End Indication. -/
@[req "REQ-23502-4.24.1-007"]
def pendingReply (edtSession moreMayBePending initialContextSetup : Bool) : Option AmfReply :=
  if edtSession && moreMayBePending then
    some ⟨if initialContextSetup then "Initial Context Setup Request"
      else "N2 Downlink NAS Transport", false⟩
  else none

/-- In the NB-IoT case the NG-RAN, when configured and not done before, may retrieve from
the AMF the UE priority and the expected behaviour: (from, to, parameters). -/
@[req "REQ-23502-4.24.1-002" "REQ-23502-4.24.2-011"]
def retrievePriority (nbIot configured alreadyRetrieved retrieve : Bool) :
    Option (String × String × List String) :=
  if nbIot && configured && !alreadyRetrieved && retrieve then
    some ("NG-RAN", "AMF", ["NB-IoT UE Priority", "Expected UE Behaviour Parameters"])
  else none

/-- Based on the retrieved parameters, the NG-RAN may prioritise the requests of
different UEs. -/
@[req "REQ-23502-4.24.1-003" "REQ-23502-4.24.2-012"]
def prioritise (apply_ : Bool) (before : Nat → Nat → Bool) (requests : List Nat) : List Nat :=
  if apply_ then requests.mergeSort before else requests

/-- Prioritisation keeps every request. -/
theorem prioritise_length (a : Bool) (b : Nat → Nat → Bool) (r : List Nat) :
    (prioritise a b r).length = r.length := by
  cases a <;> simp [prioritise]

/-- In the NB-IoT case the NG-RAN may retrieve additional parameters, such as the UE
Radio Capabilities. -/
@[req "REQ-23502-4.24.1-004" "REQ-23502-4.24.2-013"]
def retrieveAdditional (nbIot retrieve : Bool) (parameters : List String) :
    Option (String × String × List String) :=
  if nbIot && retrieve then some ("NG-RAN", "AMF", parameters) else none

/-- For an NB-IoT UE whose message came as an Initial NAS message, the AMF may tell the
(H-)SMF whether the RRC establishment cause is "MO exception data". -/
@[req "REQ-23502-4.24.1-008"]
def informException (initialNas nbIot inform causeIsMoException : Bool) :
    Option (String × Bool) :=
  if initialNas && nbIot && inform then some ("(H-)SMF", causeIsMoException) else none

/-- In the same case the AMF may send the MO Exception Data Counter to the (H-)SMF at
once. -/
@[req "REQ-23502-4.24.1-009"]
def sendExceptionCounter (initialNas nbIot send : Bool) (counter : Nat) :
    Option (String × Nat) :=
  if initialNas && nbIot && send then some ("(H-)SMF", counter) else none

/-- The UPF forwards the data to the DN by its forwarding rule; unstructured data may be
tunnelled: (to, forwarded data, tunnelled). -/
@[req "REQ-23502-4.24.1-010"]
def upfForward (rule : Nat → Nat) (unstructured tunnel : Bool) (data : Nat) :
    String × Nat × Bool :=
  ("DN", rule data, unstructured && tunnel)

/-- When the AMF rejects its request, the SMF subscribes at the AMF to UE
reachability. -/
@[req "REQ-23502-4.24.2-001" "REQ-23502-4.24.2-005"]
def subscribeReachability (rejected : Bool) : Option (String × String) :=
  if rejected then some ("AMF", "Namf_EventExposure UE reachability") else none

/-- With an Estimated Maximum Wait time and Extended Buffering, the (H-)SMF determines an
Extended Buffering time that is at least the estimated wait. -/
@[req "REQ-23502-4.24.2-003" "REQ-23502-4.24.2-007" "REQ-23502-4.25.5-003"]
def extendedBufferingTime (estimatedWait : Option Nat) (applies : Bool) (determined : Nat) :
    Option Nat :=
  if applies then estimatedWait.map (max determined) else none

/-- The extended buffering time covers the estimated maximum wait. -/
theorem buffering_covers_wait (w d t : Nat) (a : Bool)
    (h : extendedBufferingTime (some w) a d = some t) : w ≤ t := by
  cases a
  · simp [extendedBufferingTime] at h
  · simp [extendedBufferingTime] at h
    exact h ▸ Nat.le_max_right d w

/-- The SMF determines the DL Buffering Suggested Packet Count, and may consider the
Suggested Number of Downlink Packets if it is available. -/
@[req "REQ-23502-4.24.2-004"]
def suggestedPacketCount (determine : Option Nat → Nat) (suggested : Option Nat)
    (consider : Bool) : Nat :=
  determine (if consider then suggested else none)

/-- With Paging Restriction Information in the UE context, the AMF may block a paging
that this information restricts. -/
@[req "REQ-23502-4.24.2-002" "REQ-23502-4.24.2-006"]
def pagingBlocked (restriction : Option (Nat → Bool)) (block : Bool) (paging : Nat) : Bool :=
  block && restriction.any (· paging)

/-- The N2 Paging message for a reachable UE in CM-IDLE, where the AMF may include
available WUS Assistance Information: (message, assistance). -/
@[req "REQ-23502-4.24.2-008"]
def n2Paging (cmIdle reachable include_ : Bool) (wus : Option Nat) :
    Option (String × Option Nat) :=
  if cmIdle && reachable then some ("N2 Paging", if include_ then wus else none) else none

/-- Cells where the NG-RAN broadcasts the Wake Up Signal for a received paging when UE
and NG-RAN support WUS: only the last used cell with Assistance Data for Recommended
Cells, none otherwise. -/
@[req "REQ-23502-4.24.2-009" "REQ-23502-4.24.2-010"]
def wakeUpCells (pagingReceived ueSupports ngranSupports : Bool)
    (recommendedCells : Option (List Nat)) (lastUsed : Nat) : List Nat :=
  if pagingReceived && ueSupports && ngranSupports && recommendedCells.isSome then [lastUsed]
  else []

/-- After paging the UE to trigger the NAS procedure, the AMF initiates the UE
Configuration Update procedure to assign a new 5G-GUTI. -/
@[req "REQ-23502-4.24.2-014" "REQ-23502-4.25.5-005"]
def ucuAfterPaging (paged : Bool) : Option (String × String) :=
  if paged then some ("UE Configuration Update", "new 5G-GUTI") else none

/-- With a NEF Identity for NIDD in the subscription of the DNN and S-NSSAI, the SMF
creates a PDU session towards that NEF: (request, NEF ID). -/
@[req "REQ-23502-4.25.2-001"]
def pduSessionTowardsNef (nefId : Option Nat) : Option (String × Nat) :=
  nefId.map fun n => ("Nnef_SMContext_Create Request", n)

/-- When the Serving PLMN enforces its rate control, the SMF gives the NEF the parameters
that limit the rate of downlink control plane data packets. -/
@[req "REQ-23502-4.25.2-002"]
def servingPlmnRateToNef (enforce : Bool) (downlinkLimit : Nat) : Option (String × Nat) :=
  if enforce then some ("NEF", downlinkLimit) else none

/-- Reliable Data Service Configuration: serialization formats (port, format), the
request for acknowledgement and the application ports. -/
structure ReliableData where
  mtFormats : List (Nat × Nat) := []
  moFormats : List (Nat × Nat) := []
  ackRequested : Bool := false
  originatorPort : Option Nat := none
  receiverPort : Option Nat := none
  deriving DecidableEq, Repr

/-- A present configuration may name the mobile terminated and the mobile originated
serialization formats of each port: (MT formats, MO formats). -/
@[req "REQ-23502-4.25.3-001"]
def serializationFormats (c : Option ReliableData) (port : Nat) : List Nat × List Nat :=
  c.elim ([], []) fun r =>
    ((r.mtFormats.filter (·.1 == port)).map (·.2), (r.moFormats.filter (·.1 == port)).map (·.2))

/-- The optional configuration may say whether an acknowledgement is requested, and the
originator and receiver application ports. -/
@[req "REQ-23502-4.25.5-001"]
def reliableDataIndications (c : Option ReliableData) : Bool × Option Nat × Option Nat :=
  c.elim (false, none, none) fun r => (r.ackRequested, r.originatorPort, r.receiverPort)

/-- Depending on its configuration, the NEF may change the NIDD Duration. -/
@[req "REQ-23502-4.25.3-002"]
def nefDuration (configured : Option Nat) (requested : Nat) : Nat := configured.getD requested

/-- Depending on the configuration for the DNN, the UDM may change the NIDD Duration and
include the new value in its response to the NEF: (duration, updated value). -/
@[req "REQ-23502-4.25.3-004"]
def udmDurationResponse (configuredForDnn : Option Nat) (requested : Nat) : Nat × Option Nat :=
  (configuredForDnn.getD requested, configuredForDnn.filter (· != requested))

/-- The configuration response to the AF may include an updated NIDD Duration. -/
@[req "REQ-23502-4.25.3-005"]
def configurationResponse (tltri requested accepted : Nat) (include_ : Bool) :
    String × Nat × Option Nat :=
  ("Nnef_NIDDConfiguration_Create Response", tltri,
    if include_ && accepted != requested then some accepted else none)

/-- The UDM segments a list over the message capacity. -/
@[req "REQ-23502-4.25.3-003"]
def segment (capacity : Nat) (l : List Nat) : List (List Nat) :=
  if _h : capacity = 0 ∨ l.length ≤ capacity then [l]
  else l.take capacity :: segment capacity (l.drop capacity)
termination_by l.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- Segmentation loses nothing. -/
theorem segment_flatten (c : Nat) (l : List Nat) : (segment c l).flatten = l := by
  fun_induction segment c l with
  | case1 l h => simp
  | case2 l h ih => simp [ih, List.take_append_drop]

/-- In the message rejecting the request for an unreachable UE, the AMF may tell an SMF
that has not subscribed to reachability that it need not send the request again: the
indication of the rejection, if there is one. -/
@[req "REQ-23502-4.25.5-002"]
def rejectionNoRetry (unreachable subscribed include_ : Bool) : Option Bool :=
  if unreachable then some (include_ && !subscribed) else none

/-- A downlink datum that requests acknowledgement is acknowledged by the UE. -/
@[req "REQ-23502-4.25.5-004"]
def acknowledge (requested : Bool) (sequence : Nat) : Option Nat :=
  if requested then some sequence else none

/-- The UDM may initiate the NIDD Authorization Update to send the NEF updated
authorization information: (from, to, authorization). -/
@[req "REQ-23502-4.25.6-001"]
def authorizationUpdateToNef (initiate : Bool) (authorization : Nat) :
    Option (String × String × Nat) :=
  if initiate then some ("UDM", "NEF", authorization) else none

/-- Reasons to release the SMF to NEF connection. -/
inductive ReleaseReason where
  | authorizationRemoved
  | configurationDeleted
  | authorizationUpdate
  deriving DecidableEq, Repr

/-- A removed NIDD authorization, or the deletion of the configuration by the AF,
releases the connection; after an update it is released when no longer needed. -/
@[req "REQ-23502-4.25.6-002"]
def releaseConnection (r : ReleaseReason) (needed : Bool) : Bool :=
  match r with
  | .authorizationRemoved | .configurationDeleted => true
  | .authorizationUpdate => !needed

/-- The AF may tell the NEF that the NIDD connection of a user is no longer needed with a
Delete Request for its TLTRI: (from, to, message, TLTRI). -/
@[req "REQ-23502-4.25.8-001"]
def configurationDelete (indicate : Bool) (tltri : Nat) :
    Option (String × String × String × Nat) :=
  if indicate then some ("AF", "NEF", "Nnef_NIDDConfiguration_Delete Request", tltri) else none

/-- On a NIDD Authorization Update by the UDM, the NEF may determine that it needs to
release the corresponding connection. -/
@[req "REQ-23502-4.25.8-002"]
def releaseOnAuthorizationUpdate (updated : Bool) (determinesRelease : Nat → Bool)
    (connection : Nat) : Bool :=
  updated && determinesRelease connection

/-- For data sent to an External Group Identifier, the AF requests no
acknowledgement. -/
@[req "REQ-23502-4.25.9-001"]
def groupReliableData (c : Option ReliableData) : Option ReliableData :=
  c.map fun r => { r with ackRequested := false }

/-- Result of group delivery for one UE. -/
inductive Delivery where
  | delivered
  | unreachable (expected : Option Nat)
  | failed (cause : Option Nat)
  deriving DecidableEq, Repr

/-- What the NEF keeps and reports after a group delivery. -/
structure GroupResult where
  buffered : List Nat
  report : List (Nat × Delivery)
  deriving DecidableEq, Repr

/-- The NEF buffers nothing for unreachable UEs; it may report when they are expected to
be reachable, and the cause of a failed delivery. -/
@[req "REQ-23502-4.25.9-002" "REQ-23502-4.25.9-003"]
def groupDeliver (reach : Nat → Delivery) (includeExpected includeCause : Bool)
    (ues : List Nat) : GroupResult :=
  ⟨[], ues.map fun u => (u, match reach u with
    | .delivered => .delivered
    | .unreachable expected => .unreachable (if includeExpected then expected else none)
    | .failed cause => .failed (if includeCause then cause else none))⟩

/-- Every UE of the group gets a result. -/
theorem groupDeliver_complete (r : Nat → Delivery) (a b : Bool) (u : List Nat) :
    (groupDeliver r a b u).report.map (·.1) = u := by
  simp [groupDeliver, Function.comp_def]

end FiveGLean.TS23502.CIoT
