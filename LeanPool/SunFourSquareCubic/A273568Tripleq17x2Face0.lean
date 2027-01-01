/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x2 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x2f0` for the tripleq17x2face0 case. -/
noncomputable def q17x2f0_part_0000 : Tree := (.leaf [o17x1589, o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0001 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0002 : Tree := (.leaf [o17x1594,o17x1595])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0003 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0004 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0005 : Tree := (.split [o17x1590,o17x1591,o17x1592,o17x1593]
    q17x2f0_part_0001 q17x2f0_part_0002 q17x2f0_part_0003 q17x2f0_part_0004)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0006 : Tree := (.leaf [o17x1589,o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0007 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0008 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0009 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0011 : Tree := (.split
    [o17x1596,o17x1597,o17x1598,o17x1599,o17x1600,o17x1601] q17x2f0_part_0007 q17x2f0_part_0008
    q17x2f0_part_0009 q17x2f0_part_0010)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0012 : Tree := (.split [o17x1567, o17x1568, o17x1569,
    o17x1570, o17x1571, o17x1572, o17x1573, o17x1574, o17x1575, o17x1576, o17x1577, o17x1578,
    o17x1579, o17x1580, o17x1581, o17x1582, o17x1583, o17x1584, o17x1585, o17x1586, o17x1587,
    o17x1588] q17x2f0_part_0000 q17x2f0_part_0005 q17x2f0_part_0006 q17x2f0_part_0011)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0013 : Tree := (.leaf [o17x1625])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0014 : Tree := (.leaf [o17x1625])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0015 : Tree := (.leaf [o17x1625])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0016 : Tree := (.leaf [o17x1596,o17x1597,o17x1626])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0017 : Tree := (.split [o17x1568,
   o17x1570, o17x1594, o17x1571, o17x1622, o17x1623, o17x1575, o17x1587, o17x1624] q17x2f0_part_0013
    q17x2f0_part_0014 q17x2f0_part_0015 q17x2f0_part_0016)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0018 : Tree := (.leaf [o17x1568, o17x1591, o17x1632])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0019 : Tree := (.leaf [o17x1568,o17x1633])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0020 : Tree := (.leaf [o17x1625])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0021 : Tree := (.leaf [o17x1596,o17x1597])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0022 : Tree := (.split [o17x1570, o17x1594, o17x1627,
    o17x1628, o17x1622, o17x1629, o17x1623, o17x1630,
   o17x1631] q17x2f0_part_0018 q17x2f0_part_0019 q17x2f0_part_0020 q17x2f0_part_0021)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0023 : Tree := (.leaf [o17x1636])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0024 : Tree := (.leaf [o17x1631])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0025 : Tree := (.leaf [o17x1636,o17x1631])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0026 : Tree := (.leaf [o17x1575,o17x1637])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0027 : Tree := (.split
    [o17x1625,o17x1570,o17x1571,o17x1634,o17x1635] q17x2f0_part_0023 q17x2f0_part_0024
    q17x2f0_part_0025 q17x2f0_part_0026)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0028 : Tree := (.leaf [o17x1575])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0029 : Tree := (.leaf [o17x1628])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0030 : Tree := (.leaf [o17x1570,o17x1575,o17x1639])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0031 : Tree := (.leaf [o17x1599,o17x1575,o17x1640])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0032 : Tree := (.split
    [o17x1596,o17x1638,o17x1627,o17x1597,o17x1629,o17x1630] q17x2f0_part_0028 q17x2f0_part_0029
    q17x2f0_part_0030 q17x2f0_part_0031)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0033 : Tree := (.split [o17x1567, o17x1602, o17x1603,
    o17x1604, o17x1605, o17x1606, o17x1607, o17x1572,
   o17x1608, o17x1609, o17x1610, o17x1611, o17x1579, o17x1612, o17x1613, o17x1614, o17x1615,
   o17x1616, o17x1617, o17x1618, o17x1619, o17x1620, o17x1593, o17x1621] q17x2f0_part_0017
    q17x2f0_part_0022 q17x2f0_part_0027 q17x2f0_part_0032)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0034 : Tree := (.leaf [o17x1590, o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0035 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0036 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0037 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0038 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0039 : Tree := (.split
    [o17x1625,o17x1648,o17x1649,o17x1650,o17x1651] q17x2f0_part_0035 q17x2f0_part_0036
    q17x2f0_part_0037 q17x2f0_part_0038)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0040 : Tree := (.leaf [o17x1589,o17x1625,o17x1649])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0041 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0042 : Tree := (.leaf [o17x1625])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0043 : Tree := (.leaf [o17x1625])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0044 : Tree := (.leaf [o17x1594,o17x1577,o17x1585])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0045 : Tree := (.split
    [o17x1568,o17x1572,o17x1576,o17x1578,o17x1579,o17x1652] q17x2f0_part_0041 q17x2f0_part_0042
    q17x2f0_part_0043 q17x2f0_part_0044)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0046 : Tree := (.split [o17x1567, o17x1636, o17x1602,
    o17x1570, o17x1571, o17x1604, o17x1605, o17x1608,
   o17x1609, o17x1591, o17x1574, o17x1641, o17x1634, o17x1581, o17x1642, o17x1643, o17x1644,
   o17x1645, o17x1646, o17x1635, o17x1619, o17x1583, o17x1584, o17x1586, o17x1587, o17x1593,
   o17x1647] q17x2f0_part_0034 q17x2f0_part_0039 q17x2f0_part_0040 q17x2f0_part_0045)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0047 : Tree := (.leaf [o17x1585])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0049 : Tree := (.leaf [o17x1570,o17x1585])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0050 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0051 : Tree := (.split [o17x1599,
   o17x1654, o17x1595, o17x1577, o17x1655, o17x1601, o17x1656] q17x2f0_part_0047 q17x2f0_part_0048
    q17x2f0_part_0049 q17x2f0_part_0050)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0052 : Tree := (.leaf [o17x1595,o17x1577,o17x1601,o17x1656])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0053 : Tree := (.leaf
    [o17x1613,o17x1614,o17x1640,o17x1593,o17x1621])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0054 : Tree := (.leaf
    [o17x1595,o17x1577,o17x1613,o17x1614,o17x1593])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0055 : Tree := (.leaf
    [o17x1658,o17x1595,o17x1614,o17x1601,o17x1656])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0056 : Tree := (.split [o17x1599,o17x1609,o17x1657,o17x1618]
    q17x2f0_part_0052 q17x2f0_part_0053 q17x2f0_part_0054 q17x2f0_part_0055)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0057 : Tree := (.leaf [o17x1599, o17x1576,
   o17x1585])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0058 : Tree := (.leaf [o17x1657])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0059 : Tree := (.leaf [o17x1576,o17x1619])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0060 : Tree := (.leaf [o17x1599,o17x1601,o17x1656])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0061 : Tree := (.split [o17x1609, o17x1654, o17x1595,
    o17x1577, o17x1618, o17x1593] q17x2f0_part_0057 q17x2f0_part_0058 q17x2f0_part_0059
    q17x2f0_part_0060)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0062 : Tree := (.leaf [o17x1654])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0063 : Tree := (.leaf [o17x1659,o17x1657])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0064 : Tree := (.leaf [o17x1654,o17x1657,o17x1618])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0065 : Tree := (.leaf [o17x1659,o17x1657])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0066 : Tree := (.split
    [o17x1599,o17x1658,o17x1609,o17x1595,o17x1655,o17x1601,o17x1656] q17x2f0_part_0062
    q17x2f0_part_0063 q17x2f0_part_0064 q17x2f0_part_0065)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0067 : Tree := (.split [o17x1596, o17x1567, o17x1568,
    o17x1594, o17x1571, o17x1597, o17x1574, o17x1623,
   o17x1575, o17x1630, o17x1579, o17x1592, o17x1653, o17x1583, o17x1588] q17x2f0_part_0051
    q17x2f0_part_0056 q17x2f0_part_0061 q17x2f0_part_0066)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0068 : Tree := (.split [o17x1537, o17x1538, o17x1539,
    o17x1540, o17x1541, o17x1542, o17x1543,
    o17x1544, o17x1545, o17x1546, o17x1547, o17x1548, o17x1549, o17x1550, o17x1551, o17x1552,
    o17x1553, o17x1554, o17x1555, o17x1556, o17x1557, o17x1558, o17x1559, o17x1560, o17x1561,
    o17x1562, o17x1563, o17x1564, o17x1565, o17x1566] q17x2f0_part_0012 q17x2f0_part_0033
    q17x2f0_part_0046 q17x2f0_part_0067)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0069 : Tree := (.leaf [o17x1537, o17x1570, o17x1709,
    o17x1619])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0070 : Tree := (.leaf
    [o17x1710,o17x1711,o17x1712,o17x1713,o17x1714,o17x1715])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0071 : Tree := (.leaf [o17x1710,o17x1537,o17x1711,o17x1619])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0072 : Tree := (.leaf [o17x1710,o17x1716,o17x1597,o17x1715])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0073 : Tree := (.split [o17x1648, o17x1594, o17x1605,
    o17x1700, o17x1701, o17x1702,
   o17x1703, o17x1544, o17x1545, o17x1623, o17x1550, o17x1704, o17x1705, o17x1561, o17x1706,
   o17x1707, o17x1708] q17x2f0_part_0069 q17x2f0_part_0070 q17x2f0_part_0071 q17x2f0_part_0072)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0074 : Tree := (.leaf [o17x1648, o17x1701, o17x1722])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0075 : Tree := (.leaf [o17x1723,o17x1724,o17x1725])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0076 : Tree := (.leaf [o17x1648,o17x1723])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0077 : Tree := (.leaf [o17x1724,o17x1726,o17x1725])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0078 : Tree := (.split [o17x1710, o17x1711, o17x1638,
    o17x1605, o17x1717, o17x1718, o17x1719, o17x1702,
   o17x1712, o17x1713, o17x1714, o17x1704, o17x1720, o17x1721, o17x1715, o17x1707, o17x1708]
    q17x2f0_part_0074 q17x2f0_part_0075 q17x2f0_part_0076 q17x2f0_part_0077)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0079 : Tree := (.leaf [o17x1537, o17x1619])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0080 : Tree := (.leaf
    [o17x1718,o17x1712,o17x1713,o17x1720,o17x1730,o17x1731])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0081 : Tree := (.leaf [o17x1537,o17x1712,o17x1713])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0082 : Tree := (.leaf [o17x1544,o17x1712,o17x1713,o17x1708])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0083 : Tree := (.split [o17x1710, o17x1570, o17x1711,
    o17x1727, o17x1648, o17x1605, o17x1701, o17x1702,
   o17x1703, o17x1545, o17x1704, o17x1728, o17x1729, o17x1707] q17x2f0_part_0079 q17x2f0_part_0080
    q17x2f0_part_0081 q17x2f0_part_0082)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0084 : Tree := (.leaf [o17x1716, o17x1605, o17x1701,
   o17x1543, o17x1732, o17x1733, o17x1734, o17x1735])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0085 : Tree := (.leaf
    [o17x1605,o17x1719,o17x1702,o17x1704,o17x1720,o17x1726,o17x1736,o17x1735])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0086 : Tree := (.leaf
    [o17x1605,o17x1719,o17x1701,o17x1543,o17x1702,o17x1704])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0087 : Tree := (.leaf
    [o17x1737,o17x1701,o17x1543,o17x1732,o17x1738,o17x1726,o17x1733,o17x1735])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0088 : Tree := (.split [o17x1710, o17x1711, o17x1638,
    o17x1717, o17x1712, o17x1713, o17x1714, o17x1721,
   o17x1722, o17x1715, o17x1706, o17x1725, o17x1708] q17x2f0_part_0084 q17x2f0_part_0085
    q17x2f0_part_0086 q17x2f0_part_0087)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0089 : Tree := (.split [o17x1568, o17x1538, o17x1686,
    o17x1627, o17x1633, o17x1609, o17x1546,
   o17x1687, o17x1688, o17x1610, o17x1689, o17x1690, o17x1691, o17x1692, o17x1553, o17x1612,
   o17x1693, o17x1694, o17x1695, o17x1696, o17x1584, o17x1593, o17x1621, o17x1697, o17x1698,
   o17x1564, o17x1699] q17x2f0_part_0073 q17x2f0_part_0078 q17x2f0_part_0083 q17x2f0_part_0088)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0090 : Tree := (.leaf [o17x1726, o17x1708])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0091 : Tree := (.leaf [o17x1754,o17x1755,o17x1726,o17x1756])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0092 : Tree := (.leaf [o17x1754,o17x1755])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0093 : Tree := (.leaf [o17x1726,o17x1708])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0094 : Tree := (.split [o17x1568, o17x1605, o17x1690,
    o17x1612] q17x2f0_part_0090 q17x2f0_part_0091 q17x2f0_part_0092 q17x2f0_part_0093)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0095 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0096 : Tree := (.leaf [o17x1762,o17x1763])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0097 : Tree := (.leaf [o17x1610,o17x1764,o17x1765])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0098 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0099 : Tree := (.split [o17x1754, o17x1727, o17x1757,
    o17x1758, o17x1726, o17x1759, o17x1756, o17x1760,
   o17x1761] q17x2f0_part_0095 q17x2f0_part_0096 q17x2f0_part_0097 q17x2f0_part_0098)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0100 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0101 : Tree := (.leaf [o17x1767,o17x1764,o17x1765])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0102 : Tree := (.leaf [o17x1701,o17x1764,o17x1612,o17x1765])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0103 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0104 : Tree := (.split [o17x1754, o17x1727, o17x1605,
    o17x1757, o17x1610, o17x1766, o17x1756, o17x1760,
   o17x1761] q17x2f0_part_0100 q17x2f0_part_0101 q17x2f0_part_0102 q17x2f0_part_0103)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0106 : Tree := (.leaf [o17x1757])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0107 : Tree := (.leaf [o17x1757])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0109 : Tree := (.split
    [o17x1768,o17x1568,o17x1755,o17x1726,o17x1612,o17x1756,o17x1769,o17x1708] q17x2f0_part_0105
    q17x2f0_part_0106 q17x2f0_part_0107 q17x2f0_part_0108)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0110 : Tree := (.split [o17x1739, o17x1740, o17x1538,
    o17x1711, o17x1686, o17x1594, o17x1741, o17x1627,
   o17x1723, o17x1633, o17x1717, o17x1718, o17x1719, o17x1649, o17x1702, o17x1712, o17x1713,
   o17x1742, o17x1546, o17x1687, o17x1689, o17x1743, o17x1744, o17x1745, o17x1714, o17x1746,
   o17x1704, o17x1720, o17x1724, o17x1728, o17x1615, o17x1721, o17x1695, o17x1733, o17x1696,
   o17x1715, o17x1747, o17x1748, o17x1697, o17x1749, o17x1750, o17x1751, o17x1752, o17x1753]
    q17x2f0_part_0094 q17x2f0_part_0099 q17x2f0_part_0104 q17x2f0_part_0109)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0111 : Tree := (.leaf [o17x1625, o17x1701])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0112 : Tree := (.leaf [o17x1774,o17x1701])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0113 : Tree := (.leaf [o17x1590,o17x1764])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0114 : Tree := (.leaf [o17x1701,o17x1692])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0115 : Tree := (.split [o17x1754, o17x1568, o17x1538,
   o17x1713, o17x1734, o17x1730, o17x1706, o17x1697, o17x1731] q17x2f0_part_0111 q17x2f0_part_0112
    q17x2f0_part_0113 q17x2f0_part_0114)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0116 : Tree := (.leaf [o17x1568, o17x1775, o17x1730])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0117 : Tree := (.leaf [o17x1757,o17x1755,o17x1765])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0118 : Tree := (.leaf [o17x1757,o17x1755,o17x1765])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0119 : Tree := (.leaf [o17x1568,o17x1757,o17x1755])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0120 : Tree := (.split [o17x1754, o17x1774, o17x1701,
    o17x1713, o17x1764, o17x1745, o17x1724, o17x1766,
   o17x1761, o17x1753] q17x2f0_part_0116 q17x2f0_part_0117 q17x2f0_part_0118 q17x2f0_part_0119)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0121 : Tree := (.leaf [o17x1590, o17x1781])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0122 : Tree := (.leaf [o17x1590,o17x1632])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0123 : Tree := (.leaf [o17x1590,o17x1632])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0124 : Tree := (.leaf [o17x1713,o17x1697])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0125 : Tree := (.split [o17x1754, o17x1774, o17x1539,
    o17x1776, o17x1701, o17x1764, o17x1777, o17x1778,
   o17x1779, o17x1780, o17x1765] q17x2f0_part_0121 q17x2f0_part_0122 q17x2f0_part_0123
    q17x2f0_part_0124)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0126 : Tree := (.leaf [o17x1761, o17x1731])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0127 : Tree := (.leaf [o17x1754,o17x1724])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0128 : Tree := (.leaf [o17x1754,o17x1701,o17x1724,o17x1730])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0129 : Tree := (.leaf [o17x1724,o17x1761])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0130 : Tree := (.split [o17x1568, o17x1538, o17x1723,
    o17x1713, o17x1687, o17x1692, o17x1733, o17x1696,
   o17x1715, o17x1697] q17x2f0_part_0126 q17x2f0_part_0127 q17x2f0_part_0128 q17x2f0_part_0129)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0131 : Tree := (.split [o17x1710, o17x1740, o17x1711,
    o17x1727, o17x1686, o17x1648, o17x1594, o17x1605,
   o17x1633, o17x1717, o17x1718, o17x1649, o17x1702, o17x1712, o17x1591, o17x1610, o17x1689,
   o17x1690, o17x1746, o17x1704, o17x1770, o17x1728, o17x1771, o17x1772, o17x1612, o17x1615,
   o17x1773, o17x1584, o17x1747, o17x1707, o17x1752] q17x2f0_part_0115 q17x2f0_part_0120
    q17x2f0_part_0125 q17x2f0_part_0130)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0132 : Tree := (.leaf [o17x1737, o17x1787, o17x1722,
    o17x1788, o17x1706, o17x1789])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0133 : Tree := (.leaf [o17x1768,o17x1704,o17x1788])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0134 : Tree := (.leaf
    [o17x1718,o17x1719,o17x1746,o17x1704,o17x1722])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0135 : Tree := (.leaf [o17x1768,o17x1790,o17x1787,o17x1788])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0136 : Tree := (.split [o17x1786, o17x1610, o17x1689,
    o17x1690, o17x1720, o17x1593, o17x1750] q17x2f0_part_0132 q17x2f0_part_0133 q17x2f0_part_0134
    q17x2f0_part_0135)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0137 : Tree := (.leaf [o17x1788])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0138 : Tree := (.leaf [o17x1756])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0139 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0140 : Tree := (.leaf [o17x1792])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0141 : Tree := (.split [o17x1768,o17x1704,o17x1791,o17x1750]
    q17x2f0_part_0137 q17x2f0_part_0138 q17x2f0_part_0139 q17x2f0_part_0140)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0142 : Tree := (.leaf [o17x1605])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0143 : Tree := (.leaf [o17x1723,o17x1605])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0144 : Tree := (.leaf [o17x1723,o17x1605])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0145 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0146 : Tree := (.split [o17x1718, o17x1719, o17x1610,
    o17x1690, o17x1746, o17x1704, o17x1720, o17x1750] q17x2f0_part_0142 q17x2f0_part_0143
    q17x2f0_part_0144 q17x2f0_part_0145)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0147 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0148 : Tree := (.leaf [o17x1762])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0149 : Tree := (.leaf [o17x1704])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0150 : Tree := (.leaf [o17x1762])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0151 : Tree := (.split
    [o17x1768,o17x1790,o17x1791,o17x1793,o17x1788,o17x1750] q17x2f0_part_0147 q17x2f0_part_0148
    q17x2f0_part_0149 q17x2f0_part_0150)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0152 : Tree := (.split [o17x1710, o17x1568, o17x1774,
    o17x1538, o17x1711, o17x1686, o17x1594, o17x1638,
   o17x1633, o17x1717, o17x1597, o17x1712, o17x1713, o17x1546, o17x1687, o17x1743, o17x1692,
   o17x1714, o17x1724, o17x1782, o17x1726, o17x1783, o17x1612, o17x1693, o17x1784, o17x1721,
   o17x1733, o17x1769, o17x1640, o17x1715, o17x1725, o17x1749, o17x1785, o17x1751, o17x1708]
    q17x2f0_part_0136 q17x2f0_part_0141 q17x2f0_part_0146 q17x2f0_part_0151)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0153 : Tree := (.split [o17x1660, o17x1602, o17x1661,
    o17x1662, o17x1604, o17x1606, o17x1663, o17x1664,
   o17x1608, o17x1665, o17x1659, o17x1666, o17x1626, o17x1667, o17x1668, o17x1669, o17x1611,
   o17x1549, o17x1630, o17x1670, o17x1671, o17x1672, o17x1673, o17x1674, o17x1675, o17x1676,
   o17x1677, o17x1558, o17x1678, o17x1679, o17x1680, o17x1681, o17x1682, o17x1683, o17x1684,
   o17x1685] q17x2f0_part_0089 q17x2f0_part_0110 q17x2f0_part_0131 q17x2f0_part_0152)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0154 : Tree := (.leaf [o17x1817])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0155 : Tree := (.leaf [o17x1671])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0156 : Tree := (.leaf [o17x1817])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0157 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0158 : Tree := (.split [o17x1589, o17x1812, o17x1813,
    o17x1814, o17x1815, o17x1816] q17x2f0_part_0154 q17x2f0_part_0155 q17x2f0_part_0156
    q17x2f0_part_0157)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0159 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0160 : Tree := (.leaf [o17x1665,o17x1820])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0161 : Tree := (.leaf [o17x1665,o17x1820])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0162 : Tree := (.leaf [o17x1665])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0163 : Tree := (.split [o17x1776, o17x1818, o17x1689,
    o17x1611, o17x1819, o17x1671, o17x1672, o17x1813] q17x2f0_part_0159 q17x2f0_part_0160
    q17x2f0_part_0161 q17x2f0_part_0162)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0164 : Tree := (.leaf [o17x1821])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0165 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0166 : Tree := (.leaf [o17x1822])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0167 : Tree := (.leaf [o17x1816])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0168 : Tree := (.split [o17x1589,o17x1671,o17x1813,o17x1815]
    q17x2f0_part_0164 q17x2f0_part_0165 q17x2f0_part_0166 q17x2f0_part_0167)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0169 : Tree := (.leaf [o17x1589,
   o17x1812, o17x1586, o17x1816])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0170 : Tree := (.leaf
    [o17x1776,o17x1818,o17x1671,o17x1672,o17x1564])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0171 : Tree := (.leaf [o17x1589,o17x1671,o17x1816])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0172 : Tree := (.leaf
    [o17x1571,o17x1615,o17x1556,o17x1586,o17x1564,o17x1816])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0173 : Tree := (.split [o17x1823, o17x1610, o17x1689,
    o17x1611, o17x1819, o17x1613, o17x1813] q17x2f0_part_0169 q17x2f0_part_0170 q17x2f0_part_0171
    q17x2f0_part_0172)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0174 : Tree := (.split [o17x1625, o17x1537, o17x1636,
    o17x1538, o17x1727, o17x1648, o17x1539,
   o17x1540, o17x1541, o17x1801, o17x1702, o17x1609, o17x1548, o17x1632, o17x1802, o17x1803,
   o17x1804, o17x1552, o17x1805, o17x1634, o17x1554, o17x1643, o17x1806, o17x1807, o17x1645,
   o17x1617, o17x1808, o17x1583, o17x1584, o17x1809, o17x1647, o17x1562, o17x1810, o17x1811,
   o17x1565] q17x2f0_part_0158 q17x2f0_part_0163 q17x2f0_part_0168 q17x2f0_part_0173)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0175 : Tree := (.leaf [o17x1805, o17x1832])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0176 : Tree := (.leaf [o17x1833,o17x1606,o17x1805,o17x1834])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0177 : Tree := (.leaf [o17x1833,o17x1805])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0178 : Tree := (.leaf [o17x1832,o17x1835])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0179 : Tree := (.split [o17x1537, o17x1829, o17x1820,
   o17x1548, o17x1803, o17x1552, o17x1830, o17x1634, o17x1831] q17x2f0_part_0175 q17x2f0_part_0176
    q17x2f0_part_0177 q17x2f0_part_0178)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0180 : Tree := (.leaf [o17x1803, o17x1831])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0181 : Tree := (.leaf [o17x1739,o17x1743])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0182 : Tree := (.leaf [o17x1739,o17x1743])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0183 : Tree := (.leaf [o17x1739,o17x1772])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0184 : Tree := (.split [o17x1754, o17x1636, o17x1594,
    o17x1606, o17x1718, o17x1764, o17x1777, o17x1670,
   o17x1770, o17x1624, o17x1747] q17x2f0_part_0180 q17x2f0_part_0181 q17x2f0_part_0182
    q17x2f0_part_0183)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0185 : Tree := (.leaf [o17x1537, o17x1837, o17x1838])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0186 : Tree := (.leaf [o17x1837,o17x1838,o17x1839])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0187 : Tree := (.leaf [o17x1837,o17x1838,o17x1839])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0188 : Tree := (.leaf [o17x1537,o17x1840,o17x1834])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0189 : Tree := (.split [o17x1754, o17x1636, o17x1606,
    o17x1777, o17x1803, o17x1836, o17x1805, o17x1831,
   o17x1832, o17x1679] q17x2f0_part_0185 q17x2f0_part_0186 q17x2f0_part_0187 q17x2f0_part_0188)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0190 : Tree := (.leaf [o17x1606, o17x1552])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0191 : Tree := (.leaf [o17x1739,o17x1777])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0192 : Tree := (.leaf [o17x1636,o17x1606])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0193 : Tree := (.leaf [o17x1710,o17x1606])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0194 : Tree := (.split [o17x1833, o17x1537, o17x1829,
    o17x1803, o17x1615, o17x1831, o17x1835, o17x1685,
   o17x1834] q17x2f0_part_0190 q17x2f0_part_0191 q17x2f0_part_0192 q17x2f0_part_0193)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0195 : Tree := (.split [o17x1625, o17x1824, o17x1711,
    o17x1727, o17x1686, o17x1648, o17x1539, o17x1776,
   o17x1662, o17x1633, o17x1665, o17x1801, o17x1702, o17x1669, o17x1610, o17x1689, o17x1611,
   o17x1802, o17x1778, o17x1671, o17x1672, o17x1612, o17x1766, o17x1676, o17x1825, o17x1826,
   o17x1584, o17x1781, o17x1827, o17x1828, o17x1706] q17x2f0_part_0179 q17x2f0_part_0184
    q17x2f0_part_0189 q17x2f0_part_0194)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0196 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0197 : Tree := (.leaf [o17x1837])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0198 : Tree := (.leaf [o17x1837])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0199 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0200 : Tree := (.split [o17x1589, o17x1537, o17x1838,
    o17x1617, o17x1583, o17x1584, o17x1822, o17x1811] q17x2f0_part_0196 q17x2f0_part_0197
    q17x2f0_part_0198 q17x2f0_part_0199)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0201 : Tree := (.leaf [o17x1537])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0202 : Tree := (.leaf [o17x1606,o17x1777,o17x1584,o17x1839])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0203 : Tree := (.leaf [o17x1846,o17x1777,o17x1839])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0204 : Tree := (.leaf [o17x1537])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0205 : Tree := (.split [o17x1833, o17x1711, o17x1665,
    o17x1837, o17x1689, o17x1832, o17x1845, o17x1747,
   o17x1822] q17x2f0_part_0201 q17x2f0_part_0202 q17x2f0_part_0203 q17x2f0_part_0204)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0206 : Tree := (.leaf [o17x1537])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0207 : Tree := (.leaf [o17x1689,o17x1777,o17x1839])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0208 : Tree := (.leaf [o17x1817,o17x1849])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0209 : Tree := (.leaf [o17x1537])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0210 : Tree := (.split [o17x1833, o17x1711, o17x1837,
    o17x1847, o17x1832, o17x1845, o17x1583, o17x1848,
   o17x1822] q17x2f0_part_0206 q17x2f0_part_0207 q17x2f0_part_0208 q17x2f0_part_0209)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0211 : Tree := (.leaf [o17x1617,o17x1583])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0212 : Tree := (.leaf [o17x1833,o17x1838])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0213 : Tree := (.leaf [o17x1833,o17x1838,o17x1583,o17x1822])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0214 : Tree := (.leaf [o17x1617,o17x1583])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0215 : Tree := (.split [o17x1537,o17x1665,o17x1611,o17x1584]
    q17x2f0_part_0211 q17x2f0_part_0212 q17x2f0_part_0213 q17x2f0_part_0214)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0216 : Tree := (.split [o17x1590, o17x1824, o17x1829,
    o17x1727, o17x1648, o17x1539, o17x1776, o17x1818,
   o17x1662, o17x1633, o17x1841, o17x1628, o17x1820, o17x1801, o17x1702, o17x1842, o17x1609,
   o17x1548, o17x1610, o17x1632, o17x1600, o17x1802, o17x1803, o17x1836, o17x1804, o17x1819,
   o17x1805, o17x1671, o17x1672, o17x1830, o17x1634, o17x1831, o17x1843, o17x1766, o17x1806,
   o17x1813, o17x1645, o17x1679, o17x1825, o17x1827, o17x1706, o17x1810, o17x1565, o17x1844]
    q17x2f0_part_0200 q17x2f0_part_0205 q17x2f0_part_0210 q17x2f0_part_0215)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0217 : Tree := (.leaf [o17x1571, o17x1606,
   o17x1607, o17x1650, o17x1651, o17x1635, o17x1583, o17x1810])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0218 : Tree := (.leaf
    [o17x1818,o17x1606,o17x1607,o17x1633,o17x1665,o17x1671])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0219 : Tree := (.leaf
    [o17x1818,o17x1633,o17x1665,o17x1819,o17x1671,o17x1851,o17x1635,o17x1583])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0220 : Tree := (.leaf
    [o17x1603,o17x1606,o17x1607,o17x1665,o17x1650,o17x1635,o17x1810,o17x1685])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0221 : Tree := (.split [o17x1625, o17x1727, o17x1541,
    o17x1801, o17x1802, o17x1803, o17x1804,
   o17x1634, o17x1615, o17x1643, o17x1617, o17x1564, o17x1565] q17x2f0_part_0217 q17x2f0_part_0218
    q17x2f0_part_0219 q17x2f0_part_0220)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0222 : Tree := (.leaf [o17x1623, o17x1802, o17x1803,
   o17x1617])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0223 : Tree := (.leaf [o17x1568,o17x1802,o17x1803])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0224 : Tree := (.leaf
    [o17x1776,o17x1802,o17x1803,o17x1819,o17x1835,o17x1834])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0225 : Tree := (.leaf [o17x1568,o17x1674])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0226 : Tree := (.split [o17x1625, o17x1660, o17x1711,
    o17x1686, o17x1606, o17x1633, o17x1663, o17x1665,
   o17x1630, o17x1671, o17x1676, o17x1827, o17x1852] q17x2f0_part_0222 q17x2f0_part_0223
    q17x2f0_part_0224 q17x2f0_part_0225)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0227 : Tree := (.leaf [o17x1805, o17x1643, o17x1583])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0228 : Tree := (.leaf [o17x1686,o17x1820])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0229 : Tree := (.leaf [o17x1820,o17x1805,o17x1643])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0230 : Tree := (.leaf [o17x1686,o17x1606,o17x1564])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0231 : Tree := (.split [o17x1625, o17x1727, o17x1776,
    o17x1818, o17x1633, o17x1541, o17x1665, o17x1801,
   o17x1802, o17x1803, o17x1804, o17x1819, o17x1671, o17x1634, o17x1676, o17x1617, o17x1565]
    q17x2f0_part_0227 q17x2f0_part_0228 q17x2f0_part_0229 q17x2f0_part_0230)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0232 : Tree := (.leaf [o17x1625, o17x1603, o17x1540,
    o17x1634])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0233 : Tree := (.leaf [o17x1625,o17x1568,o17x1711,o17x1674])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0234 : Tree := (.leaf
    [o17x1625,o17x1727,o17x1802,o17x1803,o17x1804,o17x1634])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0235 : Tree := (.leaf [o17x1568,o17x1660,o17x1700,o17x1674])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0236 : Tree := (.split [o17x1686, o17x1539, o17x1606,
    o17x1633, o17x1663, o17x1665, o17x1709, o17x1544,
   o17x1629, o17x1623, o17x1630, o17x1551, o17x1671, o17x1553, o17x1615, o17x1676, o17x1617,
   o17x1564] q17x2f0_part_0232 q17x2f0_part_0233 q17x2f0_part_0234 q17x2f0_part_0235)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0237 : Tree := (.split [o17x1537, o17x1538, o17x1648,
    o17x1628, o17x1702, o17x1667, o17x1609, o17x1546,
   o17x1547, o17x1548, o17x1610, o17x1689, o17x1611, o17x1552, o17x1830, o17x1612, o17x1613,
   o17x1614, o17x1831, o17x1631, o17x1705, o17x1558, o17x1584, o17x1561, o17x1562, o17x1850,
   o17x1844] q17x2f0_part_0221 q17x2f0_part_0226 q17x2f0_part_0231 q17x2f0_part_0236)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0238 : Tree := (.split [o17x1602, o17x1570, o17x1661,
    o17x1794, o17x1604, o17x1605, o17x1608, o17x1649,
   o17x1701, o17x1703, o17x1659, o17x1545, o17x1795, o17x1591, o17x1690, o17x1549, o17x1639,
   o17x1796, o17x1691, o17x1641, o17x1779, o17x1746, o17x1704, o17x1616, o17x1797, o17x1798,
   o17x1677, o17x1799, o17x1734, o17x1619, o17x1563, o17x1707, o17x1682, o17x1699, o17x1800,
   o17x1753] q17x2f0_part_0174 q17x2f0_part_0195 q17x2f0_part_0216 q17x2f0_part_0237)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0239 : Tree := (.leaf [o17x1549, o17x1588])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0240 : Tree := (.leaf [o17x1862,o17x1863,o17x1588])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0241 : Tree := (.leaf [o17x1549,o17x1588])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0242 : Tree := (.leaf [o17x1862])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0243 : Tree := (.split [o17x1658, o17x1546, o17x1575,
    o17x1595, o17x1601, o17x1656,
   o17x1861] q17x2f0_part_0239 q17x2f0_part_0240 q17x2f0_part_0241 q17x2f0_part_0242)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0244 : Tree := (.leaf [o17x1575,o17x1601])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0245 : Tree := (.leaf [o17x1674,o17x1865])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0246 : Tree := (.leaf [o17x1588])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0247 : Tree := (.leaf [o17x1575,o17x1866,o17x1601])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0248 : Tree := (.split
    [o17x1658,o17x1546,o17x1862,o17x1613,o17x1863,o17x1864] q17x2f0_part_0244 q17x2f0_part_0245
    q17x2f0_part_0246 q17x2f0_part_0247)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0249 : Tree := (.leaf [o17x1658, o17x1595, o17x1554,
    o17x1601,
   o17x1656])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0250 : Tree := (.leaf
    [o17x1658,o17x1613,o17x1593,o17x1621,o17x1864])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0251 : Tree := (.leaf
    [o17x1554,o17x1613,o17x1614,o17x1593,o17x1621])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0252 : Tree := (.leaf [o17x1658,o17x1601,o17x1656,o17x1864])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0253 : Tree := (.split [o17x1546, o17x1575, o17x1863,
    o17x1588] q17x2f0_part_0249 q17x2f0_part_0250 q17x2f0_part_0251 q17x2f0_part_0252)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0254 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0255 : Tree := (.leaf [o17x1660,o17x1866])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0256 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0257 : Tree := (.leaf [o17x1866])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0258 : Tree := (.split
    [o17x1658,o17x1862,o17x1575,o17x1601,o17x1656,o17x1861,o17x1864] q17x2f0_part_0254
    q17x2f0_part_0255 q17x2f0_part_0256 q17x2f0_part_0257)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0259 : Tree := (.split [o17x1596, o17x1567, o17x1537,
    o17x1539,
   o17x1540, o17x1737, o17x1544, o17x1599, o17x1545, o17x1859, o17x1657, o17x1592, o17x1726,
   o17x1860, o17x1653] q17x2f0_part_0243 q17x2f0_part_0248 q17x2f0_part_0253 q17x2f0_part_0258)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0260 : Tree := (.leaf [o17x1539, o17x1866, o17x1621])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0261 : Tree := (.leaf [o17x1710])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0262 : Tree := (.leaf [o17x1710])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0263 : Tree := (.leaf [o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0264 : Tree := (.split [o17x1537, o17x1871, o17x1860,
    o17x1872, o17x1865, o17x1873] q17x2f0_part_0260 q17x2f0_part_0261 q17x2f0_part_0262
    q17x2f0_part_0263)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0265 : Tree := (.leaf [o17x1768,o17x1710,o17x1662])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0266 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0267 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0268 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0269 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0270 : Tree := (.split
    [o17x1710,o17x1686,o17x1662,o17x1732,o17x1738] q17x2f0_part_0266 q17x2f0_part_0267
    q17x2f0_part_0268 q17x2f0_part_0269)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0271 : Tree := (.leaf [o17x1739,o17x1537])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0272 : Tree := (.split [o17x1596, o17x1660, o17x1774,
    o17x1661, o17x1604, o17x1737, o17x1608, o17x1665,
   o17x1546, o17x1669, o17x1859, o17x1673, o17x1726, o17x1612, o17x1613, o17x1637, o17x1787,
   o17x1674, o17x1784, o17x1715, o17x1867, o17x1868, o17x1725, o17x1869, o17x1751, o17x1870,
   o17x1735] q17x2f0_part_0264 q17x2f0_part_0265 q17x2f0_part_0270 q17x2f0_part_0271)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0273 : Tree := (.leaf [o17x1599, o17x1626, o17x1575,
   o17x1554])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0274 : Tree := (.leaf [o17x1660,o17x1599,o17x1626])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0275 : Tree := (.leaf [o17x1627])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0276 : Tree := (.leaf [o17x1599])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0277 : Tree := (.split [o17x1567,
   o17x1540, o17x1541, o17x1628, o17x1545, o17x1550] q17x2f0_part_0273 q17x2f0_part_0274
    q17x2f0_part_0275 q17x2f0_part_0276)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0278 : Tree := (.leaf [o17x1599,o17x1587])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0279 : Tree := (.leaf [o17x1774,o17x1698])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0280 : Tree := (.leaf [o17x1698])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0281 : Tree := (.leaf [o17x1774])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0282 : Tree := (.split
    [o17x1710,o17x1660,o17x1737,o17x1715,o17x1735] q17x2f0_part_0278 q17x2f0_part_0279
    q17x2f0_part_0280 q17x2f0_part_0281)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0283 : Tree := (.leaf [o17x1567, o17x1540])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0284 : Tree := (.leaf [o17x1710])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0285 : Tree := (.leaf [o17x1537,o17x1702])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0286 : Tree := (.leaf [o17x1537,o17x1669,o17x1743])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0287 : Tree := (.split [o17x1660, o17x1539, o17x1627,
    o17x1628, o17x1544, o17x1545, o17x1550, o17x1551,
   o17x1698] q17x2f0_part_0283 q17x2f0_part_0284 q17x2f0_part_0285 q17x2f0_part_0286)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0288 : Tree := (.leaf [o17x1567, o17x1540, o17x1639])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0289 : Tree := (.leaf [o17x1710])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0290 : Tree := (.leaf [o17x1710])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0291 : Tree := (.leaf [o17x1710])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0292 : Tree := (.split [o17x1537, o17x1660, o17x1539,
    o17x1737, o17x1544, o17x1599, o17x1551, o17x1780,
   o17x1637] q17x2f0_part_0288 q17x2f0_part_0289 q17x2f0_part_0290 q17x2f0_part_0291)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0293 : Tree := (.split [o17x1596, o17x1716, o17x1661,
    o17x1604, o17x1608, o17x1665, o17x1701, o17x1871,
   o17x1543, o17x1546, o17x1689, o17x1690, o17x1874, o17x1613, o17x1614, o17x1863, o17x1674,
   o17x1860, o17x1584, o17x1593, o17x1621, o17x1706, o17x1680, o17x1708] q17x2f0_part_0277
    q17x2f0_part_0282 q17x2f0_part_0287 q17x2f0_part_0292)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0294 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0295 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0296 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0297 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0298 : Tree := (.split [o17x1567, o17x1540,
   o17x1544, o17x1658, o17x1575, o17x1656] q17x2f0_part_0294 q17x2f0_part_0295 q17x2f0_part_0296
    q17x2f0_part_0297)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0299 : Tree := (.leaf [o17x1768,o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0300 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0301 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0302 : Tree := (.leaf [o17x1539,o17x1658])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0303 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0304 : Tree := (.split [o17x1739,o17x1669,o17x1613,o17x1653]
    q17x2f0_part_0300 q17x2f0_part_0301 q17x2f0_part_0302 q17x2f0_part_0303)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0305 : Tree := (.leaf [o17x1768,o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0306 : Tree := (.split [o17x1596, o17x1537, o17x1660,
    o17x1875, o17x1876, o17x1737, o17x1871, o17x1599,
   o17x1859, o17x1657, o17x1780, o17x1726, o17x1866, o17x1612, o17x1637, o17x1787, o17x1860,
   o17x1877, o17x1867, o17x1878, o17x1865, o17x1864, o17x1879] q17x2f0_part_0298 q17x2f0_part_0299
    q17x2f0_part_0304 q17x2f0_part_0305)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0307 : Tree := (.split [o17x1568, o17x1829, o17x1594,
    o17x1638, o17x1853, o17x1607, o17x1597, o17x1659,
   o17x1622, o17x1629, o17x1609, o17x1687, o17x1688, o17x1623, o17x1630, o17x1692, o17x1553,
   o17x1854, o17x1855, o17x1693, o17x1721, o17x1856, o17x1675, o17x1722, o17x1640, o17x1561,
   o17x1857, o17x1789, o17x1858, o17x1699] q17x2f0_part_0259 q17x2f0_part_0272 q17x2f0_part_0293
    q17x2f0_part_0306)
/-- Generated certificate helper. -/
noncomputable def q17x2f0_part_0308 : Tree := (.split [] q17x2f0_part_0068 q17x2f0_part_0153
    q17x2f0_part_0238 q17x2f0_part_0307)

/-- Generated certificate tree. -/
noncomputable def q17x2f0 : Tree := q17x2f0_part_0308
theorem okq17x2f0 : (covered 17 dirs17 (1, 0, 3) (1, 0, 0) (0, 1, 1) q17x2f0 |||
  (sunMask% [
      "6z22/8z91/2z130/648z17/1z18/2z125/802z10/80000000042z25/50c0002z13/4z17/782300",
      "30400008z62/4z40/40002000021810000004000000az15/1000000800000002z93/4040002480",
      "008z12/20002z37/40000002z28/4z377/102z13/8z75/102402z12/4040000040008z23/182z3",
      "6/8z39/842z138/16008000401z114/240008z119/240000000004z95/1z10/20000008z17/c00",
      "8z336/400000002z40/10004z24/40000000008z13/2z21/2z58/4c0000001000608z29/4c0000",
      "1c01z428/8z74/2z26/2z37/10300200000404z26/4z83/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
