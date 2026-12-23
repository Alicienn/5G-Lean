/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29272.Features
import FiveGLean.TS23003.Plmn

/-!
# TS 29.272 clause 7.3: the AVPs

The AVP registry of table 7.3.1/1 (name, code, value type, whether the M flag is set; every one
carries the 3GPP Vendor-Id) and the content rules of the individual AVPs.

The table rows are generated from the converted specification.
-/

namespace FiveGLean.TS29272

open FiveGLean.Spec FiveGLean.TS29212 FiveGLean.TS23003

/-- One row of table 7.3.1/1. -/
structure AvpInfo where
  name : String
  code : Nat
  type : String
  mandatory : Bool
  deriving DecidableEq, Repr

/-- Rows 1 to 40 of the table, in code order. -/
def avpTable1 : List AvpInfo := [
  ⟨"Subscription-Data", 1400, "Grouped", true⟩,
  ⟨"Terminal-Information", 1401, "Grouped", true⟩,
  ⟨"IMEI", 1402, "UTF8String", true⟩,
  ⟨"Software-Version", 1403, "UTF8String", true⟩,
  ⟨"QoS-Subscribed", 1404, "OctetString", true⟩,
  ⟨"ULR-Flags", 1405, "Unsigned32", true⟩,
  ⟨"ULA-Flags", 1406, "Unsigned32", true⟩,
  ⟨"Visited-PLMN-Id", 1407, "OctetString", true⟩,
  ⟨"Requested-EUTRAN-Authentication-Info", 1408, "Grouped", true⟩,
  ⟨"Requested-UTRAN-GERAN-Authentication-Info", 1409, "Grouped", true⟩,
  ⟨"Number-Of-Requested-Vectors", 1410, "Unsigned32", true⟩,
  ⟨"Re-Synchronization-Info", 1411, "OctetString", true⟩,
  ⟨"Immediate-Response-Preferred", 1412, "Unsigned32", true⟩,
  ⟨"Authentication-Info", 1413, "Grouped", true⟩,
  ⟨"E-UTRAN-Vector", 1414, "Grouped", true⟩,
  ⟨"UTRAN-Vector", 1415, "Grouped", true⟩,
  ⟨"GERAN-Vector", 1416, "Grouped", true⟩,
  ⟨"Network-Access-Mode", 1417, "Enumerated", true⟩,
  ⟨"HPLMN-ODB", 1418, "Unsigned32", true⟩,
  ⟨"Item-Number", 1419, "Unsigned32", true⟩,
  ⟨"Cancellation-Type", 1420, "Enumerated", true⟩,
  ⟨"DSR-Flags", 1421, "Unsigned32", true⟩,
  ⟨"DSA-Flags", 1422, "Unsigned32", true⟩,
  ⟨"Context-Identifier", 1423, "Unsigned32", true⟩,
  ⟨"Subscriber-Status", 1424, "Enumerated", true⟩,
  ⟨"Operator-Determined-Barring", 1425, "Unsigned32", true⟩,
  ⟨"Access-Restriction-Data", 1426, "Unsigned32", true⟩,
  ⟨"APN-OI-Replacement", 1427, "UTF8String", true⟩,
  ⟨"All-APN-Configurations-Included-Indicator", 1428, "Enumerated", true⟩,
  ⟨"APN-Configuration-Profile", 1429, "Grouped", true⟩,
  ⟨"APN-Configuration", 1430, "Grouped", true⟩,
  ⟨"EPS-Subscribed-QoS-Profile", 1431, "Grouped", true⟩,
  ⟨"VPLMN-Dynamic-Address-Allowed", 1432, "Enumerated", true⟩,
  ⟨"STN-SR", 1433, "OctetString", true⟩,
  ⟨"Alert-Reason", 1434, "Enumerated", true⟩,
  ⟨"AMBR", 1435, "Grouped", true⟩,
  ⟨"CSG-Subscription-Data", 1436, "Grouped", true⟩,
  ⟨"CSG-Id", 1437, "Unsigned32", true⟩,
  ⟨"PDN-GW-Allocation-Type", 1438, "Enumerated", true⟩,
  ⟨"Expiration-Date", 1439, "Time", true⟩]

/-- Rows 41 to 80 of the table, in code order. -/
def avpTable2 : List AvpInfo := [
  ⟨"RAT-Frequency-Selection-Priority-ID", 1440, "Unsigned32", true⟩,
  ⟨"IDA-Flags", 1441, "Unsigned32", true⟩,
  ⟨"PUA-Flags", 1442, "Unsigned32", true⟩,
  ⟨"NOR-Flags", 1443, "Unsigned32", true⟩,
  ⟨"User-Id", 1444, "UTF8String", false⟩,
  ⟨"Equipment-Status", 1445, "Enumerated", true⟩,
  ⟨"Regional-Subscription-Zone-Code", 1446, "OctetString", true⟩,
  ⟨"RAND", 1447, "OctetString", true⟩,
  ⟨"XRES", 1448, "OctetString", true⟩,
  ⟨"AUTN", 1449, "OctetString", true⟩,
  ⟨"KASME", 1450, "OctetString", true⟩,
  ⟨"Trace-Collection-Entity", 1452, "Address", true⟩,
  ⟨"Kc", 1453, "OctetString", true⟩,
  ⟨"SRES", 1454, "OctetString", true⟩,
  ⟨"PDN-Type", 1456, "Enumerated", true⟩,
  ⟨"Roaming-Restricted-Due-To-Unsupported-Feature", 1457, "Enumerated", true⟩,
  ⟨"Trace-Data", 1458, "Grouped", true⟩,
  ⟨"Trace-Reference", 1459, "OctetString", true⟩,
  ⟨"Trace-Depth", 1462, "Enumerated", true⟩,
  ⟨"Trace-NE-Type-List", 1463, "OctetString", true⟩,
  ⟨"Trace-Interface-List", 1464, "OctetString", true⟩,
  ⟨"Trace-Event-List", 1465, "OctetString", true⟩,
  ⟨"OMC-Id", 1466, "OctetString", true⟩,
  ⟨"GPRS-Subscription-Data", 1467, "Grouped", true⟩,
  ⟨"Complete-Data-List-Included-Indicator", 1468, "Enumerated", true⟩,
  ⟨"PDP-Context", 1469, "Grouped", true⟩,
  ⟨"PDP-Type", 1470, "OctetString", true⟩,
  ⟨"3GPP2-MEID", 1471, "OctetString", true⟩,
  ⟨"Specific-APN-Info", 1472, "Grouped", true⟩,
  ⟨"LCS-Info", 1473, "Grouped", true⟩,
  ⟨"GMLC-Number", 1474, "OctetString", true⟩,
  ⟨"LCS-PrivacyException", 1475, "Grouped", true⟩,
  ⟨"SS-Code", 1476, "OctetString", true⟩,
  ⟨"SS-Status", 1477, "OctetString", true⟩,
  ⟨"Notification-To-UE-User", 1478, "Enumerated", true⟩,
  ⟨"External-Client", 1479, "Grouped", true⟩,
  ⟨"Client-Identity", 1480, "OctetString", true⟩,
  ⟨"GMLC-Restriction", 1481, "Enumerated", true⟩,
  ⟨"PLMN-Client", 1482, "Enumerated", true⟩,
  ⟨"Service-Type", 1483, "Grouped", true⟩]

/-- Rows 81 to 120 of the table, in code order. -/
def avpTable3 : List AvpInfo := [
  ⟨"ServiceTypeIdentity", 1484, "Unsigned32", true⟩,
  ⟨"MO-LR", 1485, "Grouped", true⟩,
  ⟨"Teleservice-List", 1486, "Grouped", true⟩,
  ⟨"TS-Code", 1487, "OctetString", true⟩,
  ⟨"Call-Barring-Info", 1488, "Grouped", true⟩,
  ⟨"SGSN-Number", 1489, "OctetString", true⟩,
  ⟨"IDR-Flags", 1490, "Unsigned32", true⟩,
  ⟨"ICS-Indicator", 1491, "Enumerated", false⟩,
  ⟨"IMS-Voice-Over-PS-Sessions-Supported", 1492, "Enumerated", false⟩,
  ⟨"Homogeneous-Support-of-IMS-Voice-Over-PS-Sessions", 1493, "Enumerated", false⟩,
  ⟨"Last-UE-Activity-Time", 1494, "Time", false⟩,
  ⟨"EPS-User-State", 1495, "Grouped", false⟩,
  ⟨"EPS-Location-Information", 1496, "Grouped", false⟩,
  ⟨"MME-User-State", 1497, "Grouped", false⟩,
  ⟨"SGSN-User-State", 1498, "Grouped", false⟩,
  ⟨"User-State", 1499, "Enumerated", false⟩,
  ⟨"MME-Location Information", 1600, "Grouped", false⟩,
  ⟨"SGSN-Location-Information", 1601, "Grouped", false⟩,
  ⟨"E-UTRAN-Cell-Global-Identity", 1602, "OctetString", false⟩,
  ⟨"Tracking-Area-Identity", 1603, "OctetString", false⟩,
  ⟨"Cell-Global-Identity", 1604, "OctetString", false⟩,
  ⟨"Routing-Area-Identity", 1605, "OctetString", false⟩,
  ⟨"Location-Area-Identity", 1606, "OctetString", false⟩,
  ⟨"Service-Area-Identity", 1607, "OctetString", false⟩,
  ⟨"Geographical-Information", 1608, "OctetString", false⟩,
  ⟨"Geodetic-Information", 1609, "OctetString", false⟩,
  ⟨"Current-Location-Retrieved", 1610, "Enumerated", false⟩,
  ⟨"Age-Of-Location-Information", 1611, "Unsigned32", false⟩,
  ⟨"Active-APN", 1612, "Grouped", false⟩,
  ⟨"SIPTO-Permission", 1613, "Enumerated", false⟩,
  ⟨"Error-Diagnostic", 1614, "Enumerated", false⟩,
  ⟨"UE-SRVCC-Capability", 1615, "Enumerated", false⟩,
  ⟨"MPS-Priority", 1616, "Unsigned32", false⟩,
  ⟨"VPLMN-LIPA-Allowed", 1617, "Enumerated", false⟩,
  ⟨"LIPA-Permission", 1618, "Enumerated", false⟩,
  ⟨"Subscribed-Periodic-RAU-TAU-Timer", 1619, "Unsigned32", false⟩,
  ⟨"Ext-PDP-Type", 1620, "OctetString", false⟩,
  ⟨"Ext-PDP-Address", 1621, "Address", false⟩,
  ⟨"MDT-Configuration", 1622, "Grouped", false⟩,
  ⟨"Job-Type", 1623, "Enumerated", false⟩]

/-- Rows 121 to 160 of the table, in code order. -/
def avpTable4 : List AvpInfo := [
  ⟨"Area-Scope", 1624, "Grouped", false⟩,
  ⟨"List-Of-Measurements", 1625, "Unsigned32", false⟩,
  ⟨"Reporting-Trigger", 1626, "Unsigned32", false⟩,
  ⟨"Report-Interval", 1627, "Enumerated", false⟩,
  ⟨"Report-Amount", 1628, "Enumerated", false⟩,
  ⟨"Event-Threshold-RSRP", 1629, "Unsigned32", false⟩,
  ⟨"Event-Threshold-RSRQ", 1630, "Unsigned32", false⟩,
  ⟨"Logging-Interval", 1631, "Enumerated", false⟩,
  ⟨"Logging-Duration", 1632, "Enumerated", false⟩,
  ⟨"Relay-Node-Indicator", 1633, "Enumerated", false⟩,
  ⟨"MDT-User-Consent", 1634, "Enumerated", false⟩,
  ⟨"PUR-Flags", 1635, "Unsigned32", false⟩,
  ⟨"Subscribed-VSRVCC", 1636, "Enumerated", false⟩,
  ⟨"Equivalent-PLMN-List", 1637, "Grouped", false⟩,
  ⟨"CLR-Flags", 1638, "Unsigned32", false⟩,
  ⟨"UVR-Flags", 1639, "Unsigned32", true⟩,
  ⟨"UVA-Flags", 1640, "Unsigned32", true⟩,
  ⟨"VPLMN-CSG-Subscription-Data", 1641, "Grouped", true⟩,
  ⟨"Time-Zone", 1642, "UTF8String", false⟩,
  ⟨"A-MSISDN", 1643, "OctetString", false⟩,
  ⟨"MME-Number-for-MT-SMS", 1645, "OctetString", false⟩,
  ⟨"SMS-Register-Request", 1648, "Enumerated", false⟩,
  ⟨"Local-Time-Zone", 1649, "Grouped", false⟩,
  ⟨"Daylight-Saving-Time", 1650, "Enumerated", false⟩,
  ⟨"Subscription-Data-Flags", 1654, "Unsigned32", false⟩,
  ⟨"Measurement-Period-LTE", 1655, "Enumerated", false⟩,
  ⟨"Measurement-Period-UMTS", 1656, "Enumerated", false⟩,
  ⟨"Collection-Period-RRM-LTE", 1657, "Enumerated", false⟩,
  ⟨"Collection-Period-RRM-UMTS", 1658, "Enumerated", false⟩,
  ⟨"Positioning-Method", 1659, "OctetString", false⟩,
  ⟨"Measurement-Quantity", 1660, "OctetString", false⟩,
  ⟨"Event-Threshold-Event-1F", 1661, "Integer32", false⟩,
  ⟨"Event-Threshold-Event-1I", 1662, "Integer32", false⟩,
  ⟨"Restoration-Priority", 1663, "Unsigned32", false⟩,
  ⟨"SGs-MME-Identity", 1664, "UTF8String", false⟩,
  ⟨"SIPTO-Local-Network-Permission", 1665, "Unsigned32", false⟩,
  ⟨"Coupled-Node-Diameter-ID", 1666, "DiameterIdentity", false⟩,
  ⟨"WLAN-offloadability", 1667, "Grouped", false⟩,
  ⟨"WLAN-offloadability-EUTRAN", 1668, "Unsigned32", false⟩,
  ⟨"WLAN-offloadability-UTRAN", 1669, "Unsigned32", false⟩]

/-- Rows 161 to 200 of the table, in code order. -/
def avpTable5 : List AvpInfo := [
  ⟨"Reset-ID", 1670, "OctetString", false⟩,
  ⟨"MDT-Allowed-PLMN-Id", 1671, "OctetString", false⟩,
  ⟨"Adjacent-PLMNs", 1672, "Grouped", false⟩,
  ⟨"Adjacent-Access-Restriction-Data", 1673, "Grouped", false⟩,
  ⟨"DL-Buffering-Suggested-Packet-Count", 1674, "Integer32", false⟩,
  ⟨"IMSI-Group-Id", 1675, "Grouped", false⟩,
  ⟨"Group-Service-Id", 1676, "Unsigned32", false⟩,
  ⟨"Group-PLMN-Id", 1677, "OctetString", false⟩,
  ⟨"Local-Group-Id", 1678, "OctetString", false⟩,
  ⟨"AIR-Flags", 1679, "Unsigned32", false⟩,
  ⟨"UE-Usage-Type", 1680, "Unsigned32", false⟩,
  ⟨"Non-IP-PDN-Type-Indicator", 1681, "Enumerated", false⟩,
  ⟨"Non-IP-Data-Delivery-Mechanism", 1682, "Unsigned32", false⟩,
  ⟨"Additional-Context-ID", 1683, "Unsigned32", false⟩,
  ⟨"SCEF-Realm", 1684, "DiameterIdentity", false⟩,
  ⟨"Subscription-Data-Deletion", 1685, "Grouped", false⟩,
  ⟨"Preferred-Data-Mode", 1686, "Unsigned32", false⟩,
  ⟨"Emergency-Info", 1687, "Grouped", false⟩,
  ⟨"V2X-Subscription-Data", 1688, "Grouped", false⟩,
  ⟨"V2X-Permission", 1689, "Unsigned32", false⟩,
  ⟨"PDN-Connection-Continuity", 1690, "Unsigned32", false⟩,
  ⟨"eDRX-Cycle-Length", 1691, "Grouped", false⟩,
  ⟨"eDRX-Cycle-Length-Value", 1692, "OctetString", false⟩,
  ⟨"UE-PC5-AMBR", 1693, "Unsigned32", false⟩,
  ⟨"MBSFN-Area", 1694, "Grouped", false⟩,
  ⟨"MBSFN-Area-ID", 1695, "Unsigned32", false⟩,
  ⟨"Carrier-Frequency", 1696, "Unsigned32", false⟩,
  ⟨"RDS-Indicator", 1697, "Enumerated", false⟩,
  ⟨"Service-Gap-Time", 1698, "Unsigned32", false⟩,
  ⟨"Aerial-UE-Subscription-Information", 1699, "Unsigned32", false⟩,
  ⟨"Broadcast-Location-Assistance-Data-Types", 1700, "Unsigned64", false⟩,
  ⟨"Paging-Time-Window", 1701, "Grouped", false⟩,
  ⟨"Operation-Mode", 1702, "Unsigned32", false⟩,
  ⟨"Paging-Time-Window-Length", 1703, "OctetString", false⟩,
  ⟨"Core-Network-Restrictions", 1704, "Unsigned32", false⟩,
  ⟨"eDRX-Related-RAT", 1705, "Grouped", false⟩,
  ⟨"Interworking-5GS-Indicator", 1706, "Enumerated", false⟩,
  ⟨"Ethernet-PDN-Type-Indicator", 1707, "Enumerated", false⟩,
  ⟨"Subscribed-ARPI", 1708, "Unsigned32", false⟩,
  ⟨"IAB-Operation-Permission", 1709, "Enumerated", false⟩]

/-- Rows 201 to 221 of the table, in code order. -/
def avpTable6 : List AvpInfo := [
  ⟨"V2X-Subscription-Data-Nr", 1710, "Grouped", false⟩,
  ⟨"UE-PC5-QoS", 1711, "Grouped", false⟩,
  ⟨"PC5-QoS-Flow", 1712, "Grouped", false⟩,
  ⟨"5QI", 1713, "Integer32", false⟩,
  ⟨"PC5-Flow-Bitrates", 1714, "Grouped", false⟩,
  ⟨"Guaranteed-Flow-Bitrates", 1715, "Integer32", false⟩,
  ⟨"Maximum-Flow-Bitrates", 1716, "Integer32", false⟩,
  ⟨"PC5-Range", 1717, "Integer32", false⟩,
  ⟨"PC5-Link-AMBR", 1718, "Integer32", false⟩,
  ⟨"Third-Context-Identifier", 1719, "Unsigned32", false⟩,
  ⟨"MDT-Configuration-NR", 1720, "Grouped", false⟩,
  ⟨"Event-Threshold-SINR", 1721, "Unsigned32", false⟩,
  ⟨"Collection-Period-RRM-NR", 1722, "Enumerated", false⟩,
  ⟨"Collection-Period-M6-NR", 1723, "Enumerated", false⟩,
  ⟨"Collection-Period-M7-NR", 1724, "Unsigned32", false⟩,
  ⟨"Sensor-Measurement", 1725, "Enumerated", false⟩,
  ⟨"NR-Cell-Global-Identity", 1726, "OctetString", false⟩,
  ⟨"Trace-Reporting-Consumer-Uri", 1727, "DiameterURI", false⟩,
  ⟨"PLMN-RAT-Usage-Control", 1728, "Unsigned32", false⟩,
  ⟨"SF-ULR-Timestamp", 1729, "Time", false⟩,
  ⟨"SF-Provisional-Indication", 1730, "Enumerated", false⟩]

/-- The AVPs defined for S6a/S6d, S7a/S7d and S13/S13'. -/
@[req "REQ-29272-7.3.1-001"]
def avpTable : List AvpInfo :=
  avpTable1 ++ avpTable2 ++ avpTable3 ++ avpTable4 ++ avpTable5 ++ avpTable6

/-- Codes strictly increase along the list. -/
def codesIncrease : List AvpInfo → Bool
  | a :: b :: rest => a.code < b.code && codesIncrease (b :: rest)
  | _ => true

/-- The registry is in strictly increasing code order, so no code is defined twice. -/
theorem avpTable_codes_increase : codesIncrease avpTable = true := by decide +kernel

/-- The registry holds the 221 AVPs. -/
theorem avpTable_length : avpTable.length = 221 := by decide +kernel

end FiveGLean.TS29272
