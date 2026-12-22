# Waivers: TS 26.114

* REQ-26114-5.2.1.1-005 and -009 ("capable of operating with any subset of the codec modes"):
  internal codec capability; the negotiated mode set is the parameter `ModeControl.modeSet`.
* REQ-26114-5.2.1.1-006, -010 and -014: cross references to clauses 5.2.1.2 to 5.2.1.4, which
  carry their own requirements.
* REQ-26114-6.2.10.1-030 and -031: text of NOTE 5 (quoted block) and a remark that a launched
  application may use further data channels; the offer rules are formalized in `DataChannel.lean`.
