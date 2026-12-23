/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.RelaySecurity
import FiveGLean.TS24554.U2UDiscovery

/-!
# TS 24.554 clauses 8a.2.11 to 8a.2.13: security material over PC3a and PC8, and the direct
discovery set transfer

The request and response of clause 8a.2 have the shape of those of clause 8.2, so the
server and UE behaviour are those of `RelaySecurity`.
-/

namespace FiveGLean.TS24554.U2U.Server

open Relay Discovery

/-! ## PC3a, 5G DDNMF (8a.2.11)

The end UE takes the role of the remote UE of `RelaySecurity`. The expiry timers are T5103
and T5104 (PC3a), T5105 and T5016 (PC8). -/

@[req "REQ-24554-8.2.15.3-272" "REQ-24554-8.2.15.3-273"]
def acceptsOnSecureChannel (tls : Bool) : Bool := tls

@[req "REQ-24554-8.2.15.3-274" "REQ-24554-8.2.15.3-275"
  "REQ-24554-8.2.15.3-276" "REQ-24554-8.2.15.3-277"]
def shouldRequestMaterial (authorised hasMaterial timerExpired inCoverage : Bool) : Bool :=
  shouldRequest authorised hasMaterial timerExpired inCoverage

@[req "REQ-24554-8.2.15.3-278" "REQ-24554-8.2.15.3-279"
  "REQ-24554-8.2.15.3-280" "REQ-24554-8.2.15.3-281"]
def materialRequest (next : Nat) (roles : Roles) (capabilities visited : List Nat)
    (model : Option RequestedModel) (rsc : Nat) : ParamRequest :=
  makeRequest next roles capabilities visited model rsc

@[req "REQ-24554-8.2.15.3-282" "REQ-24554-8.2.15.3-283"]
theorem materialRequest_rsc (n : Nat) (r : Roles) (c v : List Nat)
    (m : Option RequestedModel) (rsc : Nat) :
    (materialRequest n r c v m rsc).rsc = rsc ∧ (materialRequest n r c v m rsc).model = m :=
  ⟨rfl, rfl⟩

@[req "REQ-24554-8.2.15.3-284" "REQ-24554-8.2.15.3-285"
  "REQ-24554-8.2.15.3-286" "REQ-24554-8.2.15.3-287"]
def handleMaterial (s : KeyServer) (ue : Nat) (r : ParamRequest) : ParamAnswer :=
  handleRequest s ue r

@[req "REQ-24554-8.2.15.3-288" "REQ-24554-8.2.15.3-289"
  "REQ-24554-8.2.15.3-296" "REQ-24554-8.2.15.3-297"]
theorem material_model (s : KeyServer) (a : Bool) (p c : Nat) :
    (parametersFor s a p c (some .modelA)).modelB = none ∧
    (parametersFor s a p c (some .modelB)).modelA = none :=
  requested_model_only s a p c

@[req "REQ-24554-8.2.15.3-290" "REQ-24554-8.2.15.3-291"
  "REQ-24554-8.2.15.3-298"]
theorem material_keys (s : KeyServer) (p c : Nat) :
    (parametersFor s true p c none).modelA = s.keys p c .modelA ∧
    (parametersFor s true p c none).modelB = s.keys p c .modelB ∧
    (parametersFor s true p c none).plmn = p := by simp [parametersFor]

@[req "REQ-24554-8.2.15.3-292" "REQ-24554-8.2.15.3-293"
  "REQ-24554-8.2.15.3-299" "REQ-24554-8.2.15.3-300"]
theorem material_policies (s : KeyServer) (a : Bool) (p c : Nat) (m : Option RequestedModel) :
    (parametersFor s a p c m).policies = if a then s.policies c else none := rfl

@[req "REQ-24554-8.2.15.3-294" "REQ-24554-8.2.15.3-295"]
theorem material_relay (s : KeyServer) (u : Nat) (r : ParamRequest) (x : ParamResponse)
    (h : handleMaterial s u r = .accept x) (role : r.roles.hasRelay = true) :
    x.relay = some (parametersFor s (s.relayRsc u r.rsc) s.ownPlmn r.rsc r.model) :=
  relay_gets_parameters s u r x h role

@[req "REQ-24554-8.2.15.3-301"]
theorem material_echoes (s : KeyServer) (u : Nat) (r : ParamRequest) (x : ParamResponse)
    (h : handleMaterial s u r = .accept x) :
    x.transaction = r.transaction ∧ x.currentTime = s.time ∧ x.maxOffset = s.maxOffset :=
  accepted_echoes s u r x h

@[req "REQ-24554-8.2.15.3-302"]
theorem material_plmns (s : KeyServer) (u : Nat) (r : ParamRequest) (x : ParamResponse)
    (h : handleMaterial s u r = .accept x) (role : r.roles.hasRemote = true)
    (v : r.visitedPlmns.isEmpty = false) : x.remote.map (·.plmn) = r.visitedPlmns :=
  (remote_parameters_cover_plmns s u r x h role v).1

/-- Each requested role needs its own authorisation. -/
theorem material_needs_authorisation (s : KeyServer) (u : Nat) (r : ParamRequest)
    (x : ParamResponse) (h : handleMaterial s u r = .accept x) :
    (r.roles.hasRemote = true → s.remoteUe u = true) ∧
    (r.roles.hasRelay = true → s.relayUe u = true) :=
  accept_needs_authorisation s u r x h

@[req "REQ-24554-8.2.15.3-303" "REQ-24554-8.2.15.3-304"
  "REQ-24554-8.2.15.3-305" "REQ-24554-8.2.15.3-306"]
def onMaterial (u : UeKeys) (x : ParamResponse) : UeKeys := onParamAccept u x

@[req "REQ-24554-8.2.15.3-307"]
theorem onMaterial_clock (u : UeKeys) (x : ParamResponse)
    (h : u.pending = some x.transaction) : (onMaterial u x).clock = x.currentTime := by
  simp [onMaterial, onParamAccept, h]

@[req "REQ-24554-8.2.15.3-308" "REQ-24554-8.2.15.3-309"
  "REQ-24554-8.2.15.3-310"]
def onMaterialReject (u : UeKeys) (transaction : Nat) : UeKeys := onParamReject u transaction

@[req "REQ-24554-8.2.15.3-311" "REQ-24554-8.2.15.3-312"]
def materialRecovery (a : Abnormal) : Recovery := recover a

@[req "REQ-24554-8.2.15.3-313"]
def ddnmfAborts (acknowledged : Bool) : Bool := !acknowledged

/-! ## PC8, 5G PKMF (8a.2.12) -/

@[req "REQ-24554-8.2.15.3-314"]
def acceptsOnGbaOrAkma (secured : Bool) : Bool := secured

@[req "REQ-24554-8.2.15.3-315" "REQ-24554-8.2.15.3-316"
  "REQ-24554-8.2.15.3-317" "REQ-24554-8.2.15.3-318"]
def shouldRequestParameters (authorised hasParameters timerExpired inCoverage : Bool) : Bool :=
  shouldRequest authorised hasParameters timerExpired inCoverage

@[req "REQ-24554-8.2.15.3-319" "REQ-24554-8.2.15.3-320"
  "REQ-24554-8.2.15.3-321" "REQ-24554-8.2.15.3-322"]
def parameterRequest (next : Nat) (roles : Roles) (capabilities visited : List Nat)
    (model : Option RequestedModel) (rsc : Nat) : ParamRequest :=
  makeRequest next roles capabilities visited model rsc

@[req "REQ-24554-8.2.15.3-323" "REQ-24554-8.2.15.3-324"]
theorem parameterRequest_rsc (n : Nat) (r : Roles) (c v : List Nat)
    (m : Option RequestedModel) (rsc : Nat) :
    (parameterRequest n r c v m rsc).rsc = rsc ∧ (parameterRequest n r c v m rsc).model = m :=
  ⟨rfl, rfl⟩

@[req "REQ-24554-8.2.15.3-325" "REQ-24554-8.2.15.3-326"
  "REQ-24554-8.2.15.3-327" "REQ-24554-8.2.15.3-328"]
def handleParameters (s : KeyServer) (ue : Nat) (r : ParamRequest) : ParamAnswer :=
  handleRequest s ue r

@[req "REQ-24554-8.2.15.3-329" "REQ-24554-8.2.15.3-330"
  "REQ-24554-8.2.15.3-337" "REQ-24554-8.2.15.3-338"]
theorem parameters_model (s : KeyServer) (a : Bool) (p c : Nat) :
    (parametersFor s a p c (some .modelA)).modelB = none ∧
    (parametersFor s a p c (some .modelB)).modelA = none :=
  requested_model_only s a p c

@[req "REQ-24554-8.2.15.3-331" "REQ-24554-8.2.15.3-332"
  "REQ-24554-8.2.15.3-339"]
theorem parameters_keys (s : KeyServer) (p c : Nat) :
    (parametersFor s true p c none).modelA = s.keys p c .modelA ∧
    (parametersFor s true p c none).modelB = s.keys p c .modelB ∧
    (parametersFor s true p c none).plmn = p := by simp [parametersFor]

@[req "REQ-24554-8.2.15.3-333" "REQ-24554-8.2.15.3-334"
  "REQ-24554-8.2.15.3-340" "REQ-24554-8.2.15.3-341"]
theorem parameters_policies (s : KeyServer) (a : Bool) (p c : Nat) (m : Option RequestedModel) :
    (parametersFor s a p c m).policies = if a then s.policies c else none := rfl

@[req "REQ-24554-8.2.15.3-335" "REQ-24554-8.2.15.3-336"]
theorem parameters_relay (s : KeyServer) (u : Nat) (r : ParamRequest) (x : ParamResponse)
    (h : handleParameters s u r = .accept x) (role : r.roles.hasRelay = true) :
    x.relay = some (parametersFor s (s.relayRsc u r.rsc) s.ownPlmn r.rsc r.model) :=
  relay_gets_parameters s u r x h role

@[req "REQ-24554-8.2.15.3-342"]
theorem parameters_echoes (s : KeyServer) (u : Nat) (r : ParamRequest) (x : ParamResponse)
    (h : handleParameters s u r = .accept x) :
    x.transaction = r.transaction ∧ x.currentTime = s.time ∧ x.maxOffset = s.maxOffset :=
  accepted_echoes s u r x h

@[req "REQ-24554-8.2.15.3-343"]
theorem parameters_plmns (s : KeyServer) (u : Nat) (r : ParamRequest) (x : ParamResponse)
    (h : handleParameters s u r = .accept x) (role : r.roles.hasRemote = true)
    (v : r.visitedPlmns.isEmpty = false) : x.remote.map (·.plmn) = r.visitedPlmns :=
  (remote_parameters_cover_plmns s u r x h role v).1

/-- Each requested role needs its own authorisation. -/
theorem parameters_needs_authorisation (s : KeyServer) (u : Nat) (r : ParamRequest)
    (x : ParamResponse) (h : handleParameters s u r = .accept x) :
    (r.roles.hasRemote = true → s.remoteUe u = true) ∧
    (r.roles.hasRelay = true → s.relayUe u = true) :=
  accept_needs_authorisation s u r x h

@[req "REQ-24554-8.2.15.3-344" "REQ-24554-8.2.15.3-345"
  "REQ-24554-8.2.15.3-346" "REQ-24554-8.2.15.3-347"]
def onParameters (u : UeKeys) (x : ParamResponse) : UeKeys := onParamAccept u x

@[req "REQ-24554-8.2.15.3-348"]
theorem onParameters_clock (u : UeKeys) (x : ParamResponse)
    (h : u.pending = some x.transaction) : (onParameters u x).clock = x.currentTime := by
  simp [onParameters, onParamAccept, h]

@[req "REQ-24554-8.2.15.3-349" "REQ-24554-8.2.15.3-350"
  "REQ-24554-8.2.15.3-351"]
def onParametersReject (u : UeKeys) (transaction : Nat) : UeKeys := onParamReject u transaction

@[req "REQ-24554-8.2.15.3-352" "REQ-24554-8.2.15.3-353"]
def parametersRecovery (a : Abnormal) : Recovery := recover a

@[req "REQ-24554-8.2.15.3-354"]
def pkmfAborts (acknowledged : Bool) : Bool := !acknowledged

/-! ## Direct discovery set transfer (8a.2.13) -/

structure SetTransfer where
  linkEstablished : Bool
  announcesViaRelay : Bool
  t5202Running : Bool := false
  retransmissions : Nat := 0
  maximum : Nat
  aborted : Bool := false
  deriving Repr, DecidableEq

structure TransferInd where
  info : U2U.ProtectedInfo
  rsc : Nat
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-355" "REQ-24554-8.2.15.3-356" "REQ-24554-8.2.15.3-357"
  "REQ-24554-8.2.15.3-358"]
def startTransfer (s : SetTransfer) (info : U2U.ProtectedInfo) (rsc : Nat) :
    Option (SetTransfer × TransferInd) :=
  if s.linkEstablished && s.announcesViaRelay && !s.t5202Running && !s.aborted then
    some ({ s with t5202Running := true }, ⟨info, rsc⟩)
  else none

@[req "REQ-24554-8.2.15.3-359" "REQ-24554-8.2.15.3-360" "REQ-24554-8.2.15.3-361"
  "REQ-24554-8.2.15.3-362"]
theorem startTransfer_fields (s s' : SetTransfer) (i : U2U.ProtectedInfo) (rsc : Nat)
    (m : TransferInd) (h : startTransfer s i rsc = some (s', m)) :
    m.info = i ∧ m.rsc = rsc ∧ s'.t5202Running = true := by
  unfold startTransfer at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-363"]
theorem no_second_transfer (s : SetTransfer) (i : U2U.ProtectedInfo) (rsc : Nat)
    (h : s.t5202Running = true) : startTransfer s i rsc = none := by
  simp [startTransfer, h]

/-- The target stores the info with its validity and acknowledges it while valid. -/
@[req "REQ-24554-8.2.15.3-364" "REQ-24554-8.2.15.3-365" "REQ-24554-8.2.15.3-366"]
def receiveTransfer (store : U2U.Store) (m : TransferInd) (now : Nat) : U2U.Store × Bool :=
  (U2U.remember store m.info, decide (now < m.info.validity))

@[req "REQ-24554-8.2.15.3-367"]
def onAck (s : SetTransfer) : SetTransfer := { s with t5202Running := false }

@[req "REQ-24554-8.2.15.3-368" "REQ-24554-8.2.15.3-369"]
def onExpiry (s : SetTransfer) : SetTransfer × Bool :=
  if s.retransmissions < s.maximum then
    ({ s with retransmissions := s.retransmissions + 1 }, true)
  else ({ s with t5202Running := false, aborted := true }, false)

/-- A link release stops the timer and aborts the transfer. -/
@[req "REQ-24554-8.2.15.3-370" "REQ-24554-8.2.15.3-371"]
def onRelease (s : SetTransfer) : SetTransfer :=
  { s with t5202Running := false, aborted := true, linkEstablished := false }

theorem released_transfers_nothing (s : SetTransfer) (i : U2U.ProtectedInfo) (rsc : Nat) :
    startTransfer (onRelease s) i rsc = none := by simp [startTransfer, onRelease]

end FiveGLean.TS24554.U2U.Server
