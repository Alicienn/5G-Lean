/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29510.Management

/-!
# TS 29.510: tests of the NRF NF management model
-/

namespace FiveGLean.TS29510.Tests

def id1 : String := "4947a69a-f61b-4bc1-b9da-47c9c5d14b64"
def idUpper : String := "4947A69A-F61B-4BC1-B9DA-47C9C5D14B64"
def sd1 : String := "0a0a0a0a-1b1b-4c1c-8d1d-2e2e2e2e2e2e"

def amf : NfProfile := { nfInstanceId := id1, nfType := "AMF", nfServices := ["namf-comm"] }

def s0 : NrfState := {}

#guard isUuid4 id1
#guard !isUuid4 "not-a-uuid"
#guard !isUuid4 "4947a69a-f61b-1bc1-b9da-47c9c5d14b64"

-- registration: 201 with Location and the NRF heart-beat interval
#guard (step s0 (.putNf id1 (some amf))).2.code == 201
#guard (step s0 (.putNf id1 (some amf))).2.location == some (nfLocation id1)
#guard (step s0 (.putNf id1 (some amf))).2.body ==
  .profile { amf with heartBeatTimer := some 10 }
-- upper-case identifier in the URI
#guard (step s0 (.putNf idUpper (some amf))).2.code == 201

def s1 : NrfState := (step s0 (.putNf id1 (some amf))).1

-- complete replacement: 200
#guard (step s1 (.putNf id1 (some { amf with nfServices := [] }))).2.code == 200
-- body that does not decode, identifier mismatch, bad UUID
#guard (step s0 (.putNf id1 none)).2.code == 400
#guard (step s0 (.putNf sd1 (some amf))).2.code == 400
#guard (step s0 (.putNf "x" (some amf))).2.code == 400
-- NRF registration needs the two services
def nrfP : NfProfile := { nfInstanceId := id1, nfType := "NRF", nfServices := ["nnrf-disc"] }
#guard (step s0 (.putNf id1 (some nrfP))).2.code == 400
#guard (step s0 (.putNf id1 (some { nrfP with nfServices := ["nnrf-disc", "nnrf-nfm"] }))).2.code == 201
#guard ((step s0 (.putNf id1 (some { nrfP with nfServices := ["nnrf-disc", "nnrf-nfm"] }))).1).nrfTargets
  == [id1]
-- custom NF type and vendor-specific attribute
#guard (step s0 (.putNf id1 (some { amf with nfType := "VENDOR_NF", other := [("v", "1")] }))).2.code == 201

-- heart-beat: 204, status and load only
def hb : List PatchOp := [.replaceStatus .undiscoverable, .replaceLoad 30]
#guard isHeartBeat hb
#guard !isHeartBeat [.addService "x"]
#guard (step s1 (.patchNf id1 hb none)).2.code == 204
#guard ((step s1 (.patchNf id1 hb none)).1.findNf id1).map (·.profile.nfStatus) == some .undiscoverable
#guard ((step s1 (.patchNf id1 [.replaceStatus .registered] none)).1.findNf id1).map (·.etag) == some 0
#guard ((step s1 (.patchNf id1 hb none)).1.findNf id1).map (·.etag) == some 1
-- unknown instance
#guard (step s0 (.patchNf id1 hb none)).2.code == 404
-- precondition and conflict
#guard (step s1 (.patchNf id1 hb (some 5))).2.code == 412
#guard (step s1 (.patchNf id1 [.removeCustomInfo] none)).2.code == 409
#guard (step s1 (.patchNf id1 [.addService "a", .removeCustomInfo] none)).1 == s1
-- OA&M interval change returned at the next heart-beat only
def s2 : NrfState := (step s1 (.oamSetHeartBeat id1 60)).1
#guard (s2.findNf id1).map (·.profile.heartBeatTimer) == some (some 10)
#guard (step s2 (.patchNf id1 hb none)).2.code == 200
#guard ((step s2 (.patchNf id1 hb none)).1.findNf id1).map (·.profile.heartBeatTimer) == some (some 60)

-- deregistration
#guard (step s1 (.deleteNf id1)).2.code == 204
#guard ((step s1 (.deleteNf id1)).1.findNf id1).isNone
#guard step s0 (.deleteNf id1) == (s0, problem 404 none)

-- shared data
def sdBody : List (String × String) := [("a", "1")]
#guard (step s0 (.putShared sd1 (some sdBody) true)).2.code == 201
#guard (step s0 (.putShared sd1 (some sdBody) false)).2.code == 403
def s3 : NrfState := (step s0 (.putShared sd1 (some sdBody) true)).1
#guard (step s3 (.putShared sd1 (some []) true)).2.code == 200
#guard (step s3 (.patchShared sd1 [.set "b" "2"] none true)).2.code == 204
#guard (step s3 (.patchShared sd1 [.remove "z"] none true)).2.code == 409
#guard (step s3 (.deleteShared sd1 true)).2.code == 204
#guard (step s3 (.deleteShared sd1 false)).2.code == 403
#guard (step s0 (.deleteShared sd1 true)).2.code == 404
-- unknown shared data identifier in a profile
#guard (step s0 (.putNf id1 (some { amf with sharedProfileDataId := some sd1 }))).2.body ==
  .problem (some "SHARED_DATA_ID_UNKNOWN") [sd1]
#guard (step s3 (.putNf id1 (some { amf with sharedProfileDataId := some sd1 }))).2.code == 201

-- redirection and internal error
#guard (step { s0 with cfg := { redirectTo := some "https://nrf2" } } (.deleteNf id1)).2.code == 307
#guard (step { s0 with cfg := { internalError := true } } (.deleteNf id1)).2.code == 500

-- tightened helper checks
#guard formatNfProfileRepr .complete amf == amf
#guard (formatNfProfileRepr .minimal amf).nfServices == []
#guard (formatNfProfileRepr .minimal amf).nfInstanceId == id1
#guard sharedDataErrorCause false == "SHARED_DATA_ID_UNKNOWN"
#guard sharedDataErrorCause true == "SHARED_DATA_NOT_CONFIGURED"
#guard nrfSupportsOauth2 { nrfP with nfServices := ["nnrf-disc", "nnrf-nfm", "nnrf-oauth2"] }
#guard !nrfSupportsOauth2 nrfP
#guard requestMethod (.putNf id1 (some amf)) == .put
#guard requestMethod (.patchNf id1 hb none) == .patch
#guard requestMethod (.deleteNf id1) == .delete
#guard !requestHasBody (.deleteNf id1)
#guard !requestHasBody (.deleteShared sd1 true)
#guard requestTargetUri (.deleteNf idUpper) == nfLocation id1
#guard requestTargetUri (.deleteShared sd1 true) == sdLocation sd1

end FiveGLean.TS29510.Tests
