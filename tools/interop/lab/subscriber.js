// The one subscriber of the interop lab (test keys of TS 35.207, test set 1).
db.subscribers.insertOne({
  schema_version: 1,
  imsi: "999700000000001",
  subscriber_status: 0,
  network_access_mode: 0,
  access_restriction_data: 32,
  ambr: { downlink: { value: 1, unit: 3 }, uplink: { value: 1, unit: 3 } },
  security: {
    k: "465B5CE8B199B49FAA5F0A2EE238A6BC",
    op: "CDC202D5123E20F62B6D676AC72CB318",
    opc: null,
    amf: "8000",
    sqn: NumberLong(1024)
  },
  slice: [{
    sst: 1,
    default_indicator: true,
    session: [{
      name: "internet",
      type: 1,
      qos: { index: 9, arp: { priority_level: 8, pre_emption_capability: 1, pre_emption_vulnerability: 1 } },
      ambr: { downlink: { value: 1, unit: 3 }, uplink: { value: 1, unit: 3 } }
    }]
  }]
});
