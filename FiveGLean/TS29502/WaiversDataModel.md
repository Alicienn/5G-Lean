# TS 29.502 data model (clause 6.1.6): modelling abstractions

The attribute tables are modelled with `FiveGLean.TS29502.DataRules`.

* **Values are tags.** A rule names what the value of an attribute denotes (for example "the
  GPSI of the user"), not its JSON encoding. Encodings that another module or TS defines (URI syntax,
  Base64 containers of TS 29.274, binary N1 and N2 parts) are not re-modelled here.
* **Conditions are facts.** A condition of a table that depends on the procedure or on the node
  state is a Boolean fact of the context (`F`). The model does not derive the facts.
* **"May be present"** sentences never make a message invalid.
* **"Should"** sentences are reported by `missingRecommended` and never make a message invalid.
* Sentences that state what a receiver does (selection of an alternative anchor SMF, defaults of an
  absent attribute, replacement of an earlier value) are separate functions next to the rules.

- `REQ-29502-C.1-001`: the ABNF grammar of the 3GPP custom headers is offered as input for
  parsing tools; it is not behaviour of the SMF services.
