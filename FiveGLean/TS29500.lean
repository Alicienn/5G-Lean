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
import FiveGLean.TS29500.LoadControl
import FiveGLean.TS29500.Overload
import FiveGLean.TS29500.OverloadTests
import FiveGLean.TS29500.Stateless
import FiveGLean.TS29500.Extensibility
import FiveGLean.TS29500.Security
import FiveGLean.TS29500.Priority
import FiveGLean.TS29500.ClauseSixTests
import FiveGLean.TS29500.Indirect
import FiveGLean.TS29500.IndirectDiscovery
import FiveGLean.TS29500.IndirectErrors
import FiveGLean.TS29500.IndirectAuth
import FiveGLean.TS29500.IndirectTests
import FiveGLean.TS29500.Timeout
import FiveGLean.TS29500.Binding
import FiveGLean.TS29500.PeerInfo
import FiveGLean.TS29500.LateBindingTests
import FiveGLean.TS29500.Resilience
import FiveGLean.TS29500.LoadSharing
import FiveGLean.TS29500.ScpRouting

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

Clauses 4, 5 and 6 and Annexes B and D, the framework reused by the service specifications:
`Framework` (clauses 4, 5), `Routing` (6.1), `Subscriptions` (6.2), `LoadControl` (6.3),
`Overload` (6.4), `Stateless` (6.5), `Extensibility` (6.6), `Security` (6.7), `Priority`
(6.8, 6.9), `Indirect*` (6.10), `Timeout` (6.11), `Binding` (6.12), `PeerInfo` (6.13, 6.14,
annexes). Network dependent decisions (policy, reachability, local configuration) are
parameters.
-/
