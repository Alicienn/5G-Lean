/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29518.ApiCommon

/-! # Tests of the common Namf API conventions -/

namespace FiveGLean.TS29518.Api.Tests

open FiveGLean.TS29518.Api

#guard apiUri "https://amf.example.com" communication == "https://amf.example.com/namf-comm/v1"
#guard apiUri "r" aiot == "r/namf-aiot/v1"
-- Feature 7 (ES3XX) is bit 3 of the second character from the right.
#guard negotiate communication "40" "7f" == [7]
#guard mandatoryOk communication "40"
#guard !mandatoryOk communication "0"
#guard causeOk communication 404 "CONTEXT_NOT_FOUND"
#guard !causeOk mt 403 "CONTEXT_NOT_FOUND"
#guard causeOk eventExposure 501 "UNSUPPORTED_EVENT_TYPE"
#guard multipartOk communication
  { typeParam := "application/json",
    parts := [{ contentType := "application/json" },
      { contentType := "vnd.3gpp.5gnas", contentId := some "n1" }],
    refs := ["n1"] }
-- A binary part that the JSON body does not reference is refused.
#guard !multipartOk communication
  { typeParam := "application/json",
    parts := [{ contentType := "application/json" },
      { contentType := "vnd.3gpp.ngap", contentId := some "x" }],
    refs := [] }
#guard !authorized true (some ["namf-mt"]) location
#guard authorized true (some ["namf-loc"]) location
#guard !redirectOk ⟨307, true, none⟩
#guard redirectOk ⟨308, true, some "amf-2"⟩

end FiveGLean.TS29518.Api.Tests
