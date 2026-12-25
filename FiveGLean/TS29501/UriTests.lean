/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.Uri

/-!
# TS 29.501 URI tests

Executable `#guard` tests for `FiveGLean.TS29501.Uri`.
-/

namespace FiveGLean.TS29501.UriTests

open FiveGLean.TS29501

private def smf : ApiUri :=
  { scheme := .https, host := "smf.example.org", port := some 8080, prefixSegs := ["pre", "fix"],
    apiName := "nsmf-pdusession", major := 1 }

#guard apiRoot smf == "https://smf.example.org:8080/pre/fix"
#guard apiUri smf == "https://smf.example.org:8080/pre/fix/nsmf-pdusession/v1"
#guard resourceUri smf ["sm-contexts", "ctx1"] ==
  "https://smf.example.org:8080/pre/fix/nsmf-pdusession/v1/sm-contexts/ctx1"
#guard apiUri { smf with port := none, prefixSegs := [], major := 2 } ==
  "https://smf.example.org/nsmf-pdusession/v2"
#guard stripTrailingSlash "https://a.b/x/v1/" == "https://a.b/x/v1"
#guard stripTrailingSlash "https://a.b/x/v1" == "https://a.b/x/v1"
#guard customOpUri smf (some ["sm-contexts", "c1"]) "modify" ==
  "https://smf.example.org:8080/pre/fix/nsmf-pdusession/v1/sm-contexts/c1/modify"
#guard customOpUri smf none "retrieve" ==
  "https://smf.example.org:8080/pre/fix/nsmf-pdusession/v1/retrieve"

#guard validCallbackUri "https://amf.example.org:443/pre/notify/42"
#guard validCallbackUri "http://10.0.0.1/cb"
#guard validCallbackUri "HTTPS://amf.example.org/cb"
#guard !validCallbackUri "https://amf.example.org/cb?x=1"
#guard !validCallbackUri "https://amf.example.org/cb#frag"
#guard !validCallbackUri "https://user@amf.example.org/cb"
#guard !validCallbackUri "ftp://amf.example.org/cb"
#guard !validCallbackUri "https://amf.example.org"
#guard !validCallbackUri "/relative/cb"
#guard validCallbackUri (callbackUri .https "amf.example.org" (some 443) ["pre"] "notify/42")

end FiveGLean.TS29501.UriTests
