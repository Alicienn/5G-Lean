# F29573-01: the N32 handshake identifier used to correlate N32-f connections

TS 29.573 V19.7.0; the sentence of clause 5.3.3.2.1 is the same in V20.1.0.
Kind: contradiction between two statements. Severity: low to medium.

## Text

* Clause 5.2.2: the responding SEPP includes the **received** N32 handshake identifier in the
  messages it sends towards the initiating SEPP, and the initiating SEPP does the same with the
  identifier received in the response. Clauses 6.1.5.2.2 and 6.1.5.2.3 say the same from the
  side of the IE: `n32HandshakeId` is the identifier "to be used by" the other SEPP.
* Clause 6.1.5.2.3: the identifier in the response may differ from the one in the request.
* Clause 5.3.3.2.1: with several contexts, a SEPP matches the identifier of the incoming
  message (`3gpp-Sbi-N32-Handshake-Id`) with the "**received** N32 Handshake Id (carried in the
  `n32HandshakeId` IE)".

## Why it matters

Let SEPP A send `1` and receive `2` for a context. By clause 5.2.2 SEPP B puts `1` in its
messages to A. A that follows clause 5.3.3.2.1 literally looks for the identifier it received,
`2`, and does not find the context. The message should be matched with the identifier that the
correlating SEPP **sent**.

## Witness

`FiveGLean.TS29573.literal_reading_fails` and `correct_reading_succeeds`
(`FiveGLean/TS29573/Correlation.lean`). The model uses the correct reading
(`FiveGLean.TS29573.correlate`, AMB-2957303).

## Suggested change

In clause 5.3.3.2.1 replace "with the received N32 Handshake Id" by "with the N32 Handshake Id
that it has sent to the peer SEPP".
