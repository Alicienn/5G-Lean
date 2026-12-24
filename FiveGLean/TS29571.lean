/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29571.Generic
import FiveGLean.TS29571.Tests
import FiveGLean.TS29571.Subscription
import FiveGLean.TS29571.SubscriptionTests
import FiveGLean.TS29571.Subscription2
import FiveGLean.TS29571.Muting
import FiveGLean.TS29571.Subscription2Tests
import FiveGLean.TS29571.Identifiers
import FiveGLean.TS29571.Qos
import FiveGLean.TS29571.Trace
import FiveGLean.TS29571.Mbs
import FiveGLean.TS29571.Ims
import FiveGLean.TS29571.Misc
import FiveGLean.TS29571.Extra
import FiveGLean.TS29571.HexOrder
import FiveGLean.TS29571.OpenApi

/-!
# TS 29.571: 5G System; Common Data Types for Service Based Interfaces

Umbrella of the TS 29.571 formalization:

* clause 5.2: `FiveGLean/TS29571/Generic.lean`, waivers in `FiveGLean/TS29571/Waivers.md`;
* clause 5.3: `FiveGLean/TS29571/Identifiers.lean`;
* clause 5.4, first half: `FiveGLean/TS29571/Subscription.lean`, waivers in
  `FiveGLean/TS29571/WaiversSubscription.md`;
* clause 5.4, second half (namespace `FiveGLean.TS29571.Part2`):
  `FiveGLean/TS29571/Subscription2.lean`, waivers in `FiveGLean/TS29571/WaiversSubscription2.md`;
* clause 5.5: `FiveGLean/TS29571/Qos.lean`;
* clause 5.6: `FiveGLean/TS29571/Trace.lean`;
* clauses 5.7, 5.8, 5.10, 5.12: `FiveGLean/TS29571/Misc.lean`;
* clause 5.9: `FiveGLean/TS29571/Mbs.lean`;
* clause 5.11: `FiveGLean/TS29571/Ims.lean`;
* types without requirement sentences: `FiveGLean/TS29571/Extra.lean`;
* annex A.2: `FiveGLean/TS29571/OpenApi.lean`, waivers in
  `FiveGLean/TS29571/WaiversOpenApi.md`.

Service specifications (TS 29.5xx) should import these definitions instead of
redeclaring the common types.
-/
