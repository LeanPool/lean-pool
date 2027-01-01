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
noncomputable def q17x2f0Part0000 : Tree := (.leaf [o17x1589, o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0001 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0002 : Tree := (.leaf [o17x1594,o17x1595])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0003 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0004 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0005 : Tree := (.split [o17x1590,o17x1591,o17x1592,o17x1593]
    q17x2f0Part0001 q17x2f0Part0002 q17x2f0Part0003 q17x2f0Part0004)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0006 : Tree := (.leaf [o17x1589,o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0007 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0008 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0009 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0011 : Tree := (.split
    [o17x1596,o17x1597,o17x1598,o17x1599,o17x1600,o17x1601] q17x2f0Part0007 q17x2f0Part0008
    q17x2f0Part0009 q17x2f0Part0010)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0012 : Tree := (.split [o17x1567, o17x1568, o17x1569,
    o17x1570, o17x1571, o17x1572, o17x1573, o17x1574, o17x1575, o17x1576, o17x1577, o17x1578,
    o17x1579, o17x1580, o17x1581, o17x1582, o17x1583, o17x1584, o17x1585, o17x1586, o17x1587,
    o17x1588] q17x2f0Part0000 q17x2f0Part0005 q17x2f0Part0006 q17x2f0Part0011)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0013 : Tree := (.leaf [o17x1625])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0014 : Tree := (.leaf [o17x1625])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0015 : Tree := (.leaf [o17x1625])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0016 : Tree := (.leaf [o17x1596,o17x1597,o17x1626])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0017 : Tree := (.split [o17x1568,
   o17x1570, o17x1594, o17x1571, o17x1622, o17x1623, o17x1575, o17x1587, o17x1624] q17x2f0Part0013
    q17x2f0Part0014 q17x2f0Part0015 q17x2f0Part0016)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0018 : Tree := (.leaf [o17x1568, o17x1591, o17x1632])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0019 : Tree := (.leaf [o17x1568,o17x1633])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0020 : Tree := (.leaf [o17x1625])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0021 : Tree := (.leaf [o17x1596,o17x1597])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0022 : Tree := (.split [o17x1570, o17x1594, o17x1627,
    o17x1628, o17x1622, o17x1629, o17x1623, o17x1630,
   o17x1631] q17x2f0Part0018 q17x2f0Part0019 q17x2f0Part0020 q17x2f0Part0021)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0023 : Tree := (.leaf [o17x1636])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0024 : Tree := (.leaf [o17x1631])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0025 : Tree := (.leaf [o17x1636,o17x1631])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0026 : Tree := (.leaf [o17x1575,o17x1637])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0027 : Tree := (.split
    [o17x1625,o17x1570,o17x1571,o17x1634,o17x1635] q17x2f0Part0023 q17x2f0Part0024
    q17x2f0Part0025 q17x2f0Part0026)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0028 : Tree := (.leaf [o17x1575])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0029 : Tree := (.leaf [o17x1628])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0030 : Tree := (.leaf [o17x1570,o17x1575,o17x1639])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0031 : Tree := (.leaf [o17x1599,o17x1575,o17x1640])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0032 : Tree := (.split
    [o17x1596,o17x1638,o17x1627,o17x1597,o17x1629,o17x1630] q17x2f0Part0028 q17x2f0Part0029
    q17x2f0Part0030 q17x2f0Part0031)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0033 : Tree := (.split [o17x1567, o17x1602, o17x1603,
    o17x1604, o17x1605, o17x1606, o17x1607, o17x1572,
   o17x1608, o17x1609, o17x1610, o17x1611, o17x1579, o17x1612, o17x1613, o17x1614, o17x1615,
   o17x1616, o17x1617, o17x1618, o17x1619, o17x1620, o17x1593, o17x1621] q17x2f0Part0017
    q17x2f0Part0022 q17x2f0Part0027 q17x2f0Part0032)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0034 : Tree := (.leaf [o17x1590, o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0035 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0036 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0037 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0038 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0039 : Tree := (.split
    [o17x1625,o17x1648,o17x1649,o17x1650,o17x1651] q17x2f0Part0035 q17x2f0Part0036
    q17x2f0Part0037 q17x2f0Part0038)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0040 : Tree := (.leaf [o17x1589,o17x1625,o17x1649])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0041 : Tree := (.leaf [o17x1590])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0042 : Tree := (.leaf [o17x1625])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0043 : Tree := (.leaf [o17x1625])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0044 : Tree := (.leaf [o17x1594,o17x1577,o17x1585])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0045 : Tree := (.split
    [o17x1568,o17x1572,o17x1576,o17x1578,o17x1579,o17x1652] q17x2f0Part0041 q17x2f0Part0042
    q17x2f0Part0043 q17x2f0Part0044)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0046 : Tree := (.split [o17x1567, o17x1636, o17x1602,
    o17x1570, o17x1571, o17x1604, o17x1605, o17x1608,
   o17x1609, o17x1591, o17x1574, o17x1641, o17x1634, o17x1581, o17x1642, o17x1643, o17x1644,
   o17x1645, o17x1646, o17x1635, o17x1619, o17x1583, o17x1584, o17x1586, o17x1587, o17x1593,
   o17x1647] q17x2f0Part0034 q17x2f0Part0039 q17x2f0Part0040 q17x2f0Part0045)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0047 : Tree := (.leaf [o17x1585])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0049 : Tree := (.leaf [o17x1570,o17x1585])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0050 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0051 : Tree := (.split [o17x1599,
   o17x1654, o17x1595, o17x1577, o17x1655, o17x1601, o17x1656] q17x2f0Part0047 q17x2f0Part0048
    q17x2f0Part0049 q17x2f0Part0050)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0052 : Tree := (.leaf [o17x1595,o17x1577,o17x1601,o17x1656])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0053 : Tree := (.leaf
    [o17x1613,o17x1614,o17x1640,o17x1593,o17x1621])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0054 : Tree := (.leaf
    [o17x1595,o17x1577,o17x1613,o17x1614,o17x1593])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0055 : Tree := (.leaf
    [o17x1658,o17x1595,o17x1614,o17x1601,o17x1656])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0056 : Tree := (.split [o17x1599,o17x1609,o17x1657,o17x1618]
    q17x2f0Part0052 q17x2f0Part0053 q17x2f0Part0054 q17x2f0Part0055)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0057 : Tree := (.leaf [o17x1599, o17x1576,
   o17x1585])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0058 : Tree := (.leaf [o17x1657])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0059 : Tree := (.leaf [o17x1576,o17x1619])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0060 : Tree := (.leaf [o17x1599,o17x1601,o17x1656])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0061 : Tree := (.split [o17x1609, o17x1654, o17x1595,
    o17x1577, o17x1618, o17x1593] q17x2f0Part0057 q17x2f0Part0058 q17x2f0Part0059
    q17x2f0Part0060)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0062 : Tree := (.leaf [o17x1654])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0063 : Tree := (.leaf [o17x1659,o17x1657])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0064 : Tree := (.leaf [o17x1654,o17x1657,o17x1618])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0065 : Tree := (.leaf [o17x1659,o17x1657])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0066 : Tree := (.split
    [o17x1599,o17x1658,o17x1609,o17x1595,o17x1655,o17x1601,o17x1656] q17x2f0Part0062
    q17x2f0Part0063 q17x2f0Part0064 q17x2f0Part0065)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0067 : Tree := (.split [o17x1596, o17x1567, o17x1568,
    o17x1594, o17x1571, o17x1597, o17x1574, o17x1623,
   o17x1575, o17x1630, o17x1579, o17x1592, o17x1653, o17x1583, o17x1588] q17x2f0Part0051
    q17x2f0Part0056 q17x2f0Part0061 q17x2f0Part0066)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0068 : Tree := (.split [o17x1537, o17x1538, o17x1539,
    o17x1540, o17x1541, o17x1542, o17x1543,
    o17x1544, o17x1545, o17x1546, o17x1547, o17x1548, o17x1549, o17x1550, o17x1551, o17x1552,
    o17x1553, o17x1554, o17x1555, o17x1556, o17x1557, o17x1558, o17x1559, o17x1560, o17x1561,
    o17x1562, o17x1563, o17x1564, o17x1565, o17x1566] q17x2f0Part0012 q17x2f0Part0033
    q17x2f0Part0046 q17x2f0Part0067)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0069 : Tree := (.leaf [o17x1537, o17x1570, o17x1709,
    o17x1619])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0070 : Tree := (.leaf
    [o17x1710,o17x1711,o17x1712,o17x1713,o17x1714,o17x1715])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0071 : Tree := (.leaf [o17x1710,o17x1537,o17x1711,o17x1619])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0072 : Tree := (.leaf [o17x1710,o17x1716,o17x1597,o17x1715])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0073 : Tree := (.split [o17x1648, o17x1594, o17x1605,
    o17x1700, o17x1701, o17x1702,
   o17x1703, o17x1544, o17x1545, o17x1623, o17x1550, o17x1704, o17x1705, o17x1561, o17x1706,
   o17x1707, o17x1708] q17x2f0Part0069 q17x2f0Part0070 q17x2f0Part0071 q17x2f0Part0072)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0074 : Tree := (.leaf [o17x1648, o17x1701, o17x1722])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0075 : Tree := (.leaf [o17x1723,o17x1724,o17x1725])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0076 : Tree := (.leaf [o17x1648,o17x1723])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0077 : Tree := (.leaf [o17x1724,o17x1726,o17x1725])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0078 : Tree := (.split [o17x1710, o17x1711, o17x1638,
    o17x1605, o17x1717, o17x1718, o17x1719, o17x1702,
   o17x1712, o17x1713, o17x1714, o17x1704, o17x1720, o17x1721, o17x1715, o17x1707, o17x1708]
    q17x2f0Part0074 q17x2f0Part0075 q17x2f0Part0076 q17x2f0Part0077)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0079 : Tree := (.leaf [o17x1537, o17x1619])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0080 : Tree := (.leaf
    [o17x1718,o17x1712,o17x1713,o17x1720,o17x1730,o17x1731])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0081 : Tree := (.leaf [o17x1537,o17x1712,o17x1713])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0082 : Tree := (.leaf [o17x1544,o17x1712,o17x1713,o17x1708])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0083 : Tree := (.split [o17x1710, o17x1570, o17x1711,
    o17x1727, o17x1648, o17x1605, o17x1701, o17x1702,
   o17x1703, o17x1545, o17x1704, o17x1728, o17x1729, o17x1707] q17x2f0Part0079 q17x2f0Part0080
    q17x2f0Part0081 q17x2f0Part0082)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0084 : Tree := (.leaf [o17x1716, o17x1605, o17x1701,
   o17x1543, o17x1732, o17x1733, o17x1734, o17x1735])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0085 : Tree := (.leaf
    [o17x1605,o17x1719,o17x1702,o17x1704,o17x1720,o17x1726,o17x1736,o17x1735])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0086 : Tree := (.leaf
    [o17x1605,o17x1719,o17x1701,o17x1543,o17x1702,o17x1704])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0087 : Tree := (.leaf
    [o17x1737,o17x1701,o17x1543,o17x1732,o17x1738,o17x1726,o17x1733,o17x1735])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0088 : Tree := (.split [o17x1710, o17x1711, o17x1638,
    o17x1717, o17x1712, o17x1713, o17x1714, o17x1721,
   o17x1722, o17x1715, o17x1706, o17x1725, o17x1708] q17x2f0Part0084 q17x2f0Part0085
    q17x2f0Part0086 q17x2f0Part0087)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0089 : Tree := (.split [o17x1568, o17x1538, o17x1686,
    o17x1627, o17x1633, o17x1609, o17x1546,
   o17x1687, o17x1688, o17x1610, o17x1689, o17x1690, o17x1691, o17x1692, o17x1553, o17x1612,
   o17x1693, o17x1694, o17x1695, o17x1696, o17x1584, o17x1593, o17x1621, o17x1697, o17x1698,
   o17x1564, o17x1699] q17x2f0Part0073 q17x2f0Part0078 q17x2f0Part0083 q17x2f0Part0088)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0090 : Tree := (.leaf [o17x1726, o17x1708])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0091 : Tree := (.leaf [o17x1754,o17x1755,o17x1726,o17x1756])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0092 : Tree := (.leaf [o17x1754,o17x1755])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0093 : Tree := (.leaf [o17x1726,o17x1708])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0094 : Tree := (.split [o17x1568, o17x1605, o17x1690,
    o17x1612] q17x2f0Part0090 q17x2f0Part0091 q17x2f0Part0092 q17x2f0Part0093)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0095 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0096 : Tree := (.leaf [o17x1762,o17x1763])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0097 : Tree := (.leaf [o17x1610,o17x1764,o17x1765])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0098 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0099 : Tree := (.split [o17x1754, o17x1727, o17x1757,
    o17x1758, o17x1726, o17x1759, o17x1756, o17x1760,
   o17x1761] q17x2f0Part0095 q17x2f0Part0096 q17x2f0Part0097 q17x2f0Part0098)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0100 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0101 : Tree := (.leaf [o17x1767,o17x1764,o17x1765])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0102 : Tree := (.leaf [o17x1701,o17x1764,o17x1612,o17x1765])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0103 : Tree := (.leaf [o17x1568])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0104 : Tree := (.split [o17x1754, o17x1727, o17x1605,
    o17x1757, o17x1610, o17x1766, o17x1756, o17x1760,
   o17x1761] q17x2f0Part0100 q17x2f0Part0101 q17x2f0Part0102 q17x2f0Part0103)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0106 : Tree := (.leaf [o17x1757])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0107 : Tree := (.leaf [o17x1757])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0109 : Tree := (.split
    [o17x1768,o17x1568,o17x1755,o17x1726,o17x1612,o17x1756,o17x1769,o17x1708] q17x2f0Part0105
    q17x2f0Part0106 q17x2f0Part0107 q17x2f0Part0108)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0110 : Tree := (.split [o17x1739, o17x1740, o17x1538,
    o17x1711, o17x1686, o17x1594, o17x1741, o17x1627,
   o17x1723, o17x1633, o17x1717, o17x1718, o17x1719, o17x1649, o17x1702, o17x1712, o17x1713,
   o17x1742, o17x1546, o17x1687, o17x1689, o17x1743, o17x1744, o17x1745, o17x1714, o17x1746,
   o17x1704, o17x1720, o17x1724, o17x1728, o17x1615, o17x1721, o17x1695, o17x1733, o17x1696,
   o17x1715, o17x1747, o17x1748, o17x1697, o17x1749, o17x1750, o17x1751, o17x1752, o17x1753]
    q17x2f0Part0094 q17x2f0Part0099 q17x2f0Part0104 q17x2f0Part0109)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0111 : Tree := (.leaf [o17x1625, o17x1701])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0112 : Tree := (.leaf [o17x1774,o17x1701])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0113 : Tree := (.leaf [o17x1590,o17x1764])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0114 : Tree := (.leaf [o17x1701,o17x1692])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0115 : Tree := (.split [o17x1754, o17x1568, o17x1538,
   o17x1713, o17x1734, o17x1730, o17x1706, o17x1697, o17x1731] q17x2f0Part0111 q17x2f0Part0112
    q17x2f0Part0113 q17x2f0Part0114)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0116 : Tree := (.leaf [o17x1568, o17x1775, o17x1730])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0117 : Tree := (.leaf [o17x1757,o17x1755,o17x1765])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0118 : Tree := (.leaf [o17x1757,o17x1755,o17x1765])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0119 : Tree := (.leaf [o17x1568,o17x1757,o17x1755])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0120 : Tree := (.split [o17x1754, o17x1774, o17x1701,
    o17x1713, o17x1764, o17x1745, o17x1724, o17x1766,
   o17x1761, o17x1753] q17x2f0Part0116 q17x2f0Part0117 q17x2f0Part0118 q17x2f0Part0119)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0121 : Tree := (.leaf [o17x1590, o17x1781])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0122 : Tree := (.leaf [o17x1590,o17x1632])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0123 : Tree := (.leaf [o17x1590,o17x1632])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0124 : Tree := (.leaf [o17x1713,o17x1697])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0125 : Tree := (.split [o17x1754, o17x1774, o17x1539,
    o17x1776, o17x1701, o17x1764, o17x1777, o17x1778,
   o17x1779, o17x1780, o17x1765] q17x2f0Part0121 q17x2f0Part0122 q17x2f0Part0123
    q17x2f0Part0124)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0126 : Tree := (.leaf [o17x1761, o17x1731])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0127 : Tree := (.leaf [o17x1754,o17x1724])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0128 : Tree := (.leaf [o17x1754,o17x1701,o17x1724,o17x1730])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0129 : Tree := (.leaf [o17x1724,o17x1761])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0130 : Tree := (.split [o17x1568, o17x1538, o17x1723,
    o17x1713, o17x1687, o17x1692, o17x1733, o17x1696,
   o17x1715, o17x1697] q17x2f0Part0126 q17x2f0Part0127 q17x2f0Part0128 q17x2f0Part0129)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0131 : Tree := (.split [o17x1710, o17x1740, o17x1711,
    o17x1727, o17x1686, o17x1648, o17x1594, o17x1605,
   o17x1633, o17x1717, o17x1718, o17x1649, o17x1702, o17x1712, o17x1591, o17x1610, o17x1689,
   o17x1690, o17x1746, o17x1704, o17x1770, o17x1728, o17x1771, o17x1772, o17x1612, o17x1615,
   o17x1773, o17x1584, o17x1747, o17x1707, o17x1752] q17x2f0Part0115 q17x2f0Part0120
    q17x2f0Part0125 q17x2f0Part0130)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0132 : Tree := (.leaf [o17x1737, o17x1787, o17x1722,
    o17x1788, o17x1706, o17x1789])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0133 : Tree := (.leaf [o17x1768,o17x1704,o17x1788])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0134 : Tree := (.leaf
    [o17x1718,o17x1719,o17x1746,o17x1704,o17x1722])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0135 : Tree := (.leaf [o17x1768,o17x1790,o17x1787,o17x1788])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0136 : Tree := (.split [o17x1786, o17x1610, o17x1689,
    o17x1690, o17x1720, o17x1593, o17x1750] q17x2f0Part0132 q17x2f0Part0133 q17x2f0Part0134
    q17x2f0Part0135)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0137 : Tree := (.leaf [o17x1788])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0138 : Tree := (.leaf [o17x1756])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0139 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0140 : Tree := (.leaf [o17x1792])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0141 : Tree := (.split [o17x1768,o17x1704,o17x1791,o17x1750]
    q17x2f0Part0137 q17x2f0Part0138 q17x2f0Part0139 q17x2f0Part0140)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0142 : Tree := (.leaf [o17x1605])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0143 : Tree := (.leaf [o17x1723,o17x1605])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0144 : Tree := (.leaf [o17x1723,o17x1605])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0145 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0146 : Tree := (.split [o17x1718, o17x1719, o17x1610,
    o17x1690, o17x1746, o17x1704, o17x1720, o17x1750] q17x2f0Part0142 q17x2f0Part0143
    q17x2f0Part0144 q17x2f0Part0145)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0147 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0148 : Tree := (.leaf [o17x1762])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0149 : Tree := (.leaf [o17x1704])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0150 : Tree := (.leaf [o17x1762])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0151 : Tree := (.split
    [o17x1768,o17x1790,o17x1791,o17x1793,o17x1788,o17x1750] q17x2f0Part0147 q17x2f0Part0148
    q17x2f0Part0149 q17x2f0Part0150)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0152 : Tree := (.split [o17x1710, o17x1568, o17x1774,
    o17x1538, o17x1711, o17x1686, o17x1594, o17x1638,
   o17x1633, o17x1717, o17x1597, o17x1712, o17x1713, o17x1546, o17x1687, o17x1743, o17x1692,
   o17x1714, o17x1724, o17x1782, o17x1726, o17x1783, o17x1612, o17x1693, o17x1784, o17x1721,
   o17x1733, o17x1769, o17x1640, o17x1715, o17x1725, o17x1749, o17x1785, o17x1751, o17x1708]
    q17x2f0Part0136 q17x2f0Part0141 q17x2f0Part0146 q17x2f0Part0151)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0153 : Tree := (.split [o17x1660, o17x1602, o17x1661,
    o17x1662, o17x1604, o17x1606, o17x1663, o17x1664,
   o17x1608, o17x1665, o17x1659, o17x1666, o17x1626, o17x1667, o17x1668, o17x1669, o17x1611,
   o17x1549, o17x1630, o17x1670, o17x1671, o17x1672, o17x1673, o17x1674, o17x1675, o17x1676,
   o17x1677, o17x1558, o17x1678, o17x1679, o17x1680, o17x1681, o17x1682, o17x1683, o17x1684,
   o17x1685] q17x2f0Part0089 q17x2f0Part0110 q17x2f0Part0131 q17x2f0Part0152)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0154 : Tree := (.leaf [o17x1817])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0155 : Tree := (.leaf [o17x1671])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0156 : Tree := (.leaf [o17x1817])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0157 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0158 : Tree := (.split [o17x1589, o17x1812, o17x1813,
    o17x1814, o17x1815, o17x1816] q17x2f0Part0154 q17x2f0Part0155 q17x2f0Part0156
    q17x2f0Part0157)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0159 : Tree := (.leaf [o17x1589])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0160 : Tree := (.leaf [o17x1665,o17x1820])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0161 : Tree := (.leaf [o17x1665,o17x1820])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0162 : Tree := (.leaf [o17x1665])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0163 : Tree := (.split [o17x1776, o17x1818, o17x1689,
    o17x1611, o17x1819, o17x1671, o17x1672, o17x1813] q17x2f0Part0159 q17x2f0Part0160
    q17x2f0Part0161 q17x2f0Part0162)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0164 : Tree := (.leaf [o17x1821])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0165 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0166 : Tree := (.leaf [o17x1822])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0167 : Tree := (.leaf [o17x1816])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0168 : Tree := (.split [o17x1589,o17x1671,o17x1813,o17x1815]
    q17x2f0Part0164 q17x2f0Part0165 q17x2f0Part0166 q17x2f0Part0167)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0169 : Tree := (.leaf [o17x1589,
   o17x1812, o17x1586, o17x1816])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0170 : Tree := (.leaf
    [o17x1776,o17x1818,o17x1671,o17x1672,o17x1564])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0171 : Tree := (.leaf [o17x1589,o17x1671,o17x1816])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0172 : Tree := (.leaf
    [o17x1571,o17x1615,o17x1556,o17x1586,o17x1564,o17x1816])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0173 : Tree := (.split [o17x1823, o17x1610, o17x1689,
    o17x1611, o17x1819, o17x1613, o17x1813] q17x2f0Part0169 q17x2f0Part0170 q17x2f0Part0171
    q17x2f0Part0172)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0174 : Tree := (.split [o17x1625, o17x1537, o17x1636,
    o17x1538, o17x1727, o17x1648, o17x1539,
   o17x1540, o17x1541, o17x1801, o17x1702, o17x1609, o17x1548, o17x1632, o17x1802, o17x1803,
   o17x1804, o17x1552, o17x1805, o17x1634, o17x1554, o17x1643, o17x1806, o17x1807, o17x1645,
   o17x1617, o17x1808, o17x1583, o17x1584, o17x1809, o17x1647, o17x1562, o17x1810, o17x1811,
   o17x1565] q17x2f0Part0158 q17x2f0Part0163 q17x2f0Part0168 q17x2f0Part0173)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0175 : Tree := (.leaf [o17x1805, o17x1832])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0176 : Tree := (.leaf [o17x1833,o17x1606,o17x1805,o17x1834])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0177 : Tree := (.leaf [o17x1833,o17x1805])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0178 : Tree := (.leaf [o17x1832,o17x1835])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0179 : Tree := (.split [o17x1537, o17x1829, o17x1820,
   o17x1548, o17x1803, o17x1552, o17x1830, o17x1634, o17x1831] q17x2f0Part0175 q17x2f0Part0176
    q17x2f0Part0177 q17x2f0Part0178)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0180 : Tree := (.leaf [o17x1803, o17x1831])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0181 : Tree := (.leaf [o17x1739,o17x1743])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0182 : Tree := (.leaf [o17x1739,o17x1743])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0183 : Tree := (.leaf [o17x1739,o17x1772])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0184 : Tree := (.split [o17x1754, o17x1636, o17x1594,
    o17x1606, o17x1718, o17x1764, o17x1777, o17x1670,
   o17x1770, o17x1624, o17x1747] q17x2f0Part0180 q17x2f0Part0181 q17x2f0Part0182
    q17x2f0Part0183)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0185 : Tree := (.leaf [o17x1537, o17x1837, o17x1838])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0186 : Tree := (.leaf [o17x1837,o17x1838,o17x1839])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0187 : Tree := (.leaf [o17x1837,o17x1838,o17x1839])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0188 : Tree := (.leaf [o17x1537,o17x1840,o17x1834])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0189 : Tree := (.split [o17x1754, o17x1636, o17x1606,
    o17x1777, o17x1803, o17x1836, o17x1805, o17x1831,
   o17x1832, o17x1679] q17x2f0Part0185 q17x2f0Part0186 q17x2f0Part0187 q17x2f0Part0188)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0190 : Tree := (.leaf [o17x1606, o17x1552])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0191 : Tree := (.leaf [o17x1739,o17x1777])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0192 : Tree := (.leaf [o17x1636,o17x1606])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0193 : Tree := (.leaf [o17x1710,o17x1606])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0194 : Tree := (.split [o17x1833, o17x1537, o17x1829,
    o17x1803, o17x1615, o17x1831, o17x1835, o17x1685,
   o17x1834] q17x2f0Part0190 q17x2f0Part0191 q17x2f0Part0192 q17x2f0Part0193)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0195 : Tree := (.split [o17x1625, o17x1824, o17x1711,
    o17x1727, o17x1686, o17x1648, o17x1539, o17x1776,
   o17x1662, o17x1633, o17x1665, o17x1801, o17x1702, o17x1669, o17x1610, o17x1689, o17x1611,
   o17x1802, o17x1778, o17x1671, o17x1672, o17x1612, o17x1766, o17x1676, o17x1825, o17x1826,
   o17x1584, o17x1781, o17x1827, o17x1828, o17x1706] q17x2f0Part0179 q17x2f0Part0184
    q17x2f0Part0189 q17x2f0Part0194)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0196 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0197 : Tree := (.leaf [o17x1837])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0198 : Tree := (.leaf [o17x1837])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0199 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0200 : Tree := (.split [o17x1589, o17x1537, o17x1838,
    o17x1617, o17x1583, o17x1584, o17x1822, o17x1811] q17x2f0Part0196 q17x2f0Part0197
    q17x2f0Part0198 q17x2f0Part0199)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0201 : Tree := (.leaf [o17x1537])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0202 : Tree := (.leaf [o17x1606,o17x1777,o17x1584,o17x1839])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0203 : Tree := (.leaf [o17x1846,o17x1777,o17x1839])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0204 : Tree := (.leaf [o17x1537])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0205 : Tree := (.split [o17x1833, o17x1711, o17x1665,
    o17x1837, o17x1689, o17x1832, o17x1845, o17x1747,
   o17x1822] q17x2f0Part0201 q17x2f0Part0202 q17x2f0Part0203 q17x2f0Part0204)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0206 : Tree := (.leaf [o17x1537])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0207 : Tree := (.leaf [o17x1689,o17x1777,o17x1839])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0208 : Tree := (.leaf [o17x1817,o17x1849])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0209 : Tree := (.leaf [o17x1537])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0210 : Tree := (.split [o17x1833, o17x1711, o17x1837,
    o17x1847, o17x1832, o17x1845, o17x1583, o17x1848,
   o17x1822] q17x2f0Part0206 q17x2f0Part0207 q17x2f0Part0208 q17x2f0Part0209)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0211 : Tree := (.leaf [o17x1617,o17x1583])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0212 : Tree := (.leaf [o17x1833,o17x1838])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0213 : Tree := (.leaf [o17x1833,o17x1838,o17x1583,o17x1822])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0214 : Tree := (.leaf [o17x1617,o17x1583])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0215 : Tree := (.split [o17x1537,o17x1665,o17x1611,o17x1584]
    q17x2f0Part0211 q17x2f0Part0212 q17x2f0Part0213 q17x2f0Part0214)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0216 : Tree := (.split [o17x1590, o17x1824, o17x1829,
    o17x1727, o17x1648, o17x1539, o17x1776, o17x1818,
   o17x1662, o17x1633, o17x1841, o17x1628, o17x1820, o17x1801, o17x1702, o17x1842, o17x1609,
   o17x1548, o17x1610, o17x1632, o17x1600, o17x1802, o17x1803, o17x1836, o17x1804, o17x1819,
   o17x1805, o17x1671, o17x1672, o17x1830, o17x1634, o17x1831, o17x1843, o17x1766, o17x1806,
   o17x1813, o17x1645, o17x1679, o17x1825, o17x1827, o17x1706, o17x1810, o17x1565, o17x1844]
    q17x2f0Part0200 q17x2f0Part0205 q17x2f0Part0210 q17x2f0Part0215)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0217 : Tree := (.leaf [o17x1571, o17x1606,
   o17x1607, o17x1650, o17x1651, o17x1635, o17x1583, o17x1810])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0218 : Tree := (.leaf
    [o17x1818,o17x1606,o17x1607,o17x1633,o17x1665,o17x1671])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0219 : Tree := (.leaf
    [o17x1818,o17x1633,o17x1665,o17x1819,o17x1671,o17x1851,o17x1635,o17x1583])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0220 : Tree := (.leaf
    [o17x1603,o17x1606,o17x1607,o17x1665,o17x1650,o17x1635,o17x1810,o17x1685])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0221 : Tree := (.split [o17x1625, o17x1727, o17x1541,
    o17x1801, o17x1802, o17x1803, o17x1804,
   o17x1634, o17x1615, o17x1643, o17x1617, o17x1564, o17x1565] q17x2f0Part0217 q17x2f0Part0218
    q17x2f0Part0219 q17x2f0Part0220)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0222 : Tree := (.leaf [o17x1623, o17x1802, o17x1803,
   o17x1617])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0223 : Tree := (.leaf [o17x1568,o17x1802,o17x1803])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0224 : Tree := (.leaf
    [o17x1776,o17x1802,o17x1803,o17x1819,o17x1835,o17x1834])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0225 : Tree := (.leaf [o17x1568,o17x1674])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0226 : Tree := (.split [o17x1625, o17x1660, o17x1711,
    o17x1686, o17x1606, o17x1633, o17x1663, o17x1665,
   o17x1630, o17x1671, o17x1676, o17x1827, o17x1852] q17x2f0Part0222 q17x2f0Part0223
    q17x2f0Part0224 q17x2f0Part0225)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0227 : Tree := (.leaf [o17x1805, o17x1643, o17x1583])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0228 : Tree := (.leaf [o17x1686,o17x1820])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0229 : Tree := (.leaf [o17x1820,o17x1805,o17x1643])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0230 : Tree := (.leaf [o17x1686,o17x1606,o17x1564])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0231 : Tree := (.split [o17x1625, o17x1727, o17x1776,
    o17x1818, o17x1633, o17x1541, o17x1665, o17x1801,
   o17x1802, o17x1803, o17x1804, o17x1819, o17x1671, o17x1634, o17x1676, o17x1617, o17x1565]
    q17x2f0Part0227 q17x2f0Part0228 q17x2f0Part0229 q17x2f0Part0230)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0232 : Tree := (.leaf [o17x1625, o17x1603, o17x1540,
    o17x1634])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0233 : Tree := (.leaf [o17x1625,o17x1568,o17x1711,o17x1674])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0234 : Tree := (.leaf
    [o17x1625,o17x1727,o17x1802,o17x1803,o17x1804,o17x1634])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0235 : Tree := (.leaf [o17x1568,o17x1660,o17x1700,o17x1674])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0236 : Tree := (.split [o17x1686, o17x1539, o17x1606,
    o17x1633, o17x1663, o17x1665, o17x1709, o17x1544,
   o17x1629, o17x1623, o17x1630, o17x1551, o17x1671, o17x1553, o17x1615, o17x1676, o17x1617,
   o17x1564] q17x2f0Part0232 q17x2f0Part0233 q17x2f0Part0234 q17x2f0Part0235)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0237 : Tree := (.split [o17x1537, o17x1538, o17x1648,
    o17x1628, o17x1702, o17x1667, o17x1609, o17x1546,
   o17x1547, o17x1548, o17x1610, o17x1689, o17x1611, o17x1552, o17x1830, o17x1612, o17x1613,
   o17x1614, o17x1831, o17x1631, o17x1705, o17x1558, o17x1584, o17x1561, o17x1562, o17x1850,
   o17x1844] q17x2f0Part0221 q17x2f0Part0226 q17x2f0Part0231 q17x2f0Part0236)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0238 : Tree := (.split [o17x1602, o17x1570, o17x1661,
    o17x1794, o17x1604, o17x1605, o17x1608, o17x1649,
   o17x1701, o17x1703, o17x1659, o17x1545, o17x1795, o17x1591, o17x1690, o17x1549, o17x1639,
   o17x1796, o17x1691, o17x1641, o17x1779, o17x1746, o17x1704, o17x1616, o17x1797, o17x1798,
   o17x1677, o17x1799, o17x1734, o17x1619, o17x1563, o17x1707, o17x1682, o17x1699, o17x1800,
   o17x1753] q17x2f0Part0174 q17x2f0Part0195 q17x2f0Part0216 q17x2f0Part0237)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0239 : Tree := (.leaf [o17x1549, o17x1588])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0240 : Tree := (.leaf [o17x1862,o17x1863,o17x1588])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0241 : Tree := (.leaf [o17x1549,o17x1588])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0242 : Tree := (.leaf [o17x1862])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0243 : Tree := (.split [o17x1658, o17x1546, o17x1575,
    o17x1595, o17x1601, o17x1656,
   o17x1861] q17x2f0Part0239 q17x2f0Part0240 q17x2f0Part0241 q17x2f0Part0242)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0244 : Tree := (.leaf [o17x1575,o17x1601])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0245 : Tree := (.leaf [o17x1674,o17x1865])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0246 : Tree := (.leaf [o17x1588])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0247 : Tree := (.leaf [o17x1575,o17x1866,o17x1601])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0248 : Tree := (.split
    [o17x1658,o17x1546,o17x1862,o17x1613,o17x1863,o17x1864] q17x2f0Part0244 q17x2f0Part0245
    q17x2f0Part0246 q17x2f0Part0247)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0249 : Tree := (.leaf [o17x1658, o17x1595, o17x1554,
    o17x1601,
   o17x1656])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0250 : Tree := (.leaf
    [o17x1658,o17x1613,o17x1593,o17x1621,o17x1864])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0251 : Tree := (.leaf
    [o17x1554,o17x1613,o17x1614,o17x1593,o17x1621])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0252 : Tree := (.leaf [o17x1658,o17x1601,o17x1656,o17x1864])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0253 : Tree := (.split [o17x1546, o17x1575, o17x1863,
    o17x1588] q17x2f0Part0249 q17x2f0Part0250 q17x2f0Part0251 q17x2f0Part0252)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0254 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0255 : Tree := (.leaf [o17x1660,o17x1866])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0256 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0257 : Tree := (.leaf [o17x1866])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0258 : Tree := (.split
    [o17x1658,o17x1862,o17x1575,o17x1601,o17x1656,o17x1861,o17x1864] q17x2f0Part0254
    q17x2f0Part0255 q17x2f0Part0256 q17x2f0Part0257)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0259 : Tree := (.split [o17x1596, o17x1567, o17x1537,
    o17x1539,
   o17x1540, o17x1737, o17x1544, o17x1599, o17x1545, o17x1859, o17x1657, o17x1592, o17x1726,
   o17x1860, o17x1653] q17x2f0Part0243 q17x2f0Part0248 q17x2f0Part0253 q17x2f0Part0258)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0260 : Tree := (.leaf [o17x1539, o17x1866, o17x1621])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0261 : Tree := (.leaf [o17x1710])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0262 : Tree := (.leaf [o17x1710])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0263 : Tree := (.leaf [o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0264 : Tree := (.split [o17x1537, o17x1871, o17x1860,
    o17x1872, o17x1865, o17x1873] q17x2f0Part0260 q17x2f0Part0261 q17x2f0Part0262
    q17x2f0Part0263)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0265 : Tree := (.leaf [o17x1768,o17x1710,o17x1662])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0266 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0267 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0268 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0269 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0270 : Tree := (.split
    [o17x1710,o17x1686,o17x1662,o17x1732,o17x1738] q17x2f0Part0266 q17x2f0Part0267
    q17x2f0Part0268 q17x2f0Part0269)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0271 : Tree := (.leaf [o17x1739,o17x1537])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0272 : Tree := (.split [o17x1596, o17x1660, o17x1774,
    o17x1661, o17x1604, o17x1737, o17x1608, o17x1665,
   o17x1546, o17x1669, o17x1859, o17x1673, o17x1726, o17x1612, o17x1613, o17x1637, o17x1787,
   o17x1674, o17x1784, o17x1715, o17x1867, o17x1868, o17x1725, o17x1869, o17x1751, o17x1870,
   o17x1735] q17x2f0Part0264 q17x2f0Part0265 q17x2f0Part0270 q17x2f0Part0271)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0273 : Tree := (.leaf [o17x1599, o17x1626, o17x1575,
   o17x1554])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0274 : Tree := (.leaf [o17x1660,o17x1599,o17x1626])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0275 : Tree := (.leaf [o17x1627])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0276 : Tree := (.leaf [o17x1599])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0277 : Tree := (.split [o17x1567,
   o17x1540, o17x1541, o17x1628, o17x1545, o17x1550] q17x2f0Part0273 q17x2f0Part0274
    q17x2f0Part0275 q17x2f0Part0276)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0278 : Tree := (.leaf [o17x1599,o17x1587])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0279 : Tree := (.leaf [o17x1774,o17x1698])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0280 : Tree := (.leaf [o17x1698])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0281 : Tree := (.leaf [o17x1774])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0282 : Tree := (.split
    [o17x1710,o17x1660,o17x1737,o17x1715,o17x1735] q17x2f0Part0278 q17x2f0Part0279
    q17x2f0Part0280 q17x2f0Part0281)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0283 : Tree := (.leaf [o17x1567, o17x1540])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0284 : Tree := (.leaf [o17x1710])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0285 : Tree := (.leaf [o17x1537,o17x1702])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0286 : Tree := (.leaf [o17x1537,o17x1669,o17x1743])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0287 : Tree := (.split [o17x1660, o17x1539, o17x1627,
    o17x1628, o17x1544, o17x1545, o17x1550, o17x1551,
   o17x1698] q17x2f0Part0283 q17x2f0Part0284 q17x2f0Part0285 q17x2f0Part0286)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0288 : Tree := (.leaf [o17x1567, o17x1540, o17x1639])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0289 : Tree := (.leaf [o17x1710])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0290 : Tree := (.leaf [o17x1710])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0291 : Tree := (.leaf [o17x1710])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0292 : Tree := (.split [o17x1537, o17x1660, o17x1539,
    o17x1737, o17x1544, o17x1599, o17x1551, o17x1780,
   o17x1637] q17x2f0Part0288 q17x2f0Part0289 q17x2f0Part0290 q17x2f0Part0291)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0293 : Tree := (.split [o17x1596, o17x1716, o17x1661,
    o17x1604, o17x1608, o17x1665, o17x1701, o17x1871,
   o17x1543, o17x1546, o17x1689, o17x1690, o17x1874, o17x1613, o17x1614, o17x1863, o17x1674,
   o17x1860, o17x1584, o17x1593, o17x1621, o17x1706, o17x1680, o17x1708] q17x2f0Part0277
    q17x2f0Part0282 q17x2f0Part0287 q17x2f0Part0292)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0294 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0295 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0296 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0297 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0298 : Tree := (.split [o17x1567, o17x1540,
   o17x1544, o17x1658, o17x1575, o17x1656] q17x2f0Part0294 q17x2f0Part0295 q17x2f0Part0296
    q17x2f0Part0297)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0299 : Tree := (.leaf [o17x1768,o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0300 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0301 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0302 : Tree := (.leaf [o17x1539,o17x1658])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0303 : Tree := (.leaf [o17x1768])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0304 : Tree := (.split [o17x1739,o17x1669,o17x1613,o17x1653]
    q17x2f0Part0300 q17x2f0Part0301 q17x2f0Part0302 q17x2f0Part0303)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0305 : Tree := (.leaf [o17x1768,o17x1739])
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0306 : Tree := (.split [o17x1596, o17x1537, o17x1660,
    o17x1875, o17x1876, o17x1737, o17x1871, o17x1599,
   o17x1859, o17x1657, o17x1780, o17x1726, o17x1866, o17x1612, o17x1637, o17x1787, o17x1860,
   o17x1877, o17x1867, o17x1878, o17x1865, o17x1864, o17x1879] q17x2f0Part0298 q17x2f0Part0299
    q17x2f0Part0304 q17x2f0Part0305)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0307 : Tree := (.split [o17x1568, o17x1829, o17x1594,
    o17x1638, o17x1853, o17x1607, o17x1597, o17x1659,
   o17x1622, o17x1629, o17x1609, o17x1687, o17x1688, o17x1623, o17x1630, o17x1692, o17x1553,
   o17x1854, o17x1855, o17x1693, o17x1721, o17x1856, o17x1675, o17x1722, o17x1640, o17x1561,
   o17x1857, o17x1789, o17x1858, o17x1699] q17x2f0Part0259 q17x2f0Part0272 q17x2f0Part0293
    q17x2f0Part0306)
/-- Generated certificate helper. -/
noncomputable def q17x2f0Part0308 : Tree := (.split [] q17x2f0Part0068 q17x2f0Part0153
    q17x2f0Part0238 q17x2f0Part0307)

/-- Generated certificate tree. -/
noncomputable def q17x2f0 : Tree := q17x2f0Part0308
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
