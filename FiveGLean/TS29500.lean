/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Http
import FiveGLean.TS29500.StatusCodes
import FiveGLean.TS29500.RespHeaders
import FiveGLean.TS29500.Tests
import FiveGLean.TS29500.ReqHeaders
import FiveGLean.TS29500.ReqHeadersTests
import FiveGLean.TS29500.RespHeadersTests
import FiveGLean.TS29500.Framework
import FiveGLean.TS29500.Routing
import FiveGLean.TS29500.Subscriptions
import FiveGLean.TS29500.FrameworkTests

/-!
# TS 29.500: 5G System; Technical Realization of Service Based Architecture

Umbrella module for clauses 5.2.1, 5.2.2, 5.2.3.3, 5.2.4, 5.2.5, 5.2.6, 5.2.7, 5.2.8,
5.2.9, and 5.2.10:

* `FiveGLean.TS29500.Http`: HTTP/2 usage (5.2.1), mandatory-to-support standard headers
  (5.2.2.1, 5.2.2.2), message records, and request/response checkers;
* `FiveGLean.TS29500.StatusCodes`: HTTP status code tables (5.2.7.1), server/client and
  SCP/SEPP error and redirect tables (5.2.7.2-5.2.7.4), and consistency proofs;
* `FiveGLean.TS29500.RespHeaders`: optional custom headers (5.2.3.3), HTTP/2 error handling
  (5.2.4), server push (5.2.5), connection management (5.2.6), request retries and
  idempotency (5.2.8), unsupported query parameter handling (5.2.9), and URL encoding with
  round-trip proofs (5.2.10);
* `FiveGLean.TS29500.Tests`: executable `#guard` and `decide` tests for Http/StatusCodes;
* `FiveGLean.TS29500.RespHeadersTests`: executable `#guard` and `decide` tests for
  RespHeaders.

Waivers and abstractions: `FiveGLean/TS29500/Waivers.md` and
`FiveGLean/TS29500/WaiversRespHeaders.md`.
-/
