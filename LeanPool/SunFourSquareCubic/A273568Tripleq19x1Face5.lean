/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x1 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x1f5` for the tripleq19x1face5 case. -/
noncomputable def q19x1f5 : Tree :=
  (.split [] (.split [o19x1018, o19x957, o19x883, o19x934, o19x1298, o19x819, o19x1002, o19x1026,
    o19x850, o19x989, o19x938, o19x898, o19x991, o19x993, o19x1625, o19x911, o19x1445, o19x1626,
    o19x1478, o19x1627, o19x1628, o19x1629, o19x1501, o19x1462, o19x1630] (.split [o19x959,
    o19x844, o19x877, o19x946, o19x988, o19x1008, o19x990, o19x992, o19x975, o19x931, o19x1631,
    o19x1022, o19x795, o19x982, o19x996, o19x1455, o19x1054] (.leaf [o19x1296, o19x936])
 (.leaf [o19x761,o19x936])
 (.split [o19x1296] (.leaf [o19x1474])
 (.leaf [])
 (.leaf [o19x1474])
 (.leaf [o19x1474]))
 (.split [o19x1296] (.leaf [o19x936])
 (.leaf [o19x936])
 (.leaf [o19x1474])
 (.leaf [o19x936])))
 (.split [o19x844, o19x1030, o19x877, o19x935, o19x936, o19x946, o19x1008, o19x992, o19x975,
   o19x931, o19x979, o19x1022, o19x982, o19x1632, o19x1099, o19x955] (.leaf [o19x795])
 (.leaf [o19x1032])
 (.split [] (.leaf [o19x795])
 (.leaf [o19x1032])
 (.leaf [o19x795])
 (.leaf [o19x1032]))
 (.leaf [o19x1032]))
 (.split [o19x1296, o19x959, o19x1275, o19x1346, o19x961, o19x1008, o19x1317, o19x1034, o19x1353,
   o19x1200, o19x992, o19x1292, o19x1476, o19x1474, o19x1325, o19x1461, o19x1410, o19x1456,
   o19x1479, o19x1471] (.split [o19x877, o19x988, o19x1037] (.leaf [o19x844])
 (.leaf [o19x844])
 (.leaf [])
 (.leaf []))
 (.split [o19x844,o19x988] (.leaf [o19x1037])
 (.leaf [o19x795])
 (.leaf [o19x1037])
 (.leaf [o19x1227]))
 (.split [o19x1173,o19x988,o19x1319,o19x1477] (.leaf [])
 (.leaf [o19x1227])
 (.leaf [o19x1227])
 (.leaf [o19x1227]))
 (.leaf [o19x1227,o19x1319,o19x1477,o19x1162]))
 (.split [o19x1296, o19x959, o19x940, o19x1275, o19x894, o19x961, o19x1008, o19x1200, o19x992,
   o19x1295, o19x1476, o19x1022, o19x1325, o19x1410, o19x1083, o19x1633, o19x1456, o19x1471,
   o19x1634] (.split [o19x844] (.leaf [o19x1474])
 (.leaf [o19x936])
 (.leaf [o19x1474])
 (.leaf [o19x1285]))
 (.leaf [o19x844,o19x936])
 (.leaf [o19x1285,o19x1319,o19x1484,o19x1461,o19x1479])
 (.leaf [o19x922,o19x1285])))
 (.split [o19x959, o19x844, o19x1007, o19x877, o19x935, o19x1288, o19x946, o19x1277, o19x1016,
   o19x948, o19x942, o19x1032, o19x989, o19x1635, o19x1636, o19x970, o19x944, o19x1637, o19x958,
   o19x1295, o19x993, o19x954, o19x1638, o19x982, o19x1639, o19x997, o19x864, o19x955, o19x1640,
   o19x1041] (.leaf [o19x1018, o19x957, o19x761, o19x762])
 (.leaf [o19x921,o19x957,o19x845,o19x761])
 (.leaf [o19x1018,o19x957,o19x1296,o19x1281,o19x934,o19x1237,o19x1285,o19x1625,o19x1641,o19x1642])
 (.leaf [o19x1296,o19x1006,o19x762,o19x1330,o19x1331]))
 (.split [o19x1018, o19x957, o19x1227, o19x1275, o19x1329, o19x1346, o19x1173, o19x961, o19x1317,
   o19x1240, o19x1009, o19x1200, o19x1319, o19x1321, o19x1643, o19x1445, o19x1644, o19x1454,
   o19x1645, o19x1646, o19x1251, o19x1501, o19x1633, o19x1505, o19x1647] (.split [o19x1296,
   o19x959, o19x934, o19x1298, o19x1026, o19x850, o19x1033, o19x1352, o19x1333, o19x991, o19x953,
   o19x1320, o19x1476, o19x1474, o19x1477, o19x1461, o19x1489, o19x1111, o19x997, o19x1456]
   (.split [o19x819, o19x989, o19x1318, o19x1479] (.leaf [o19x883])
 (.leaf [o19x883])
 (.leaf [])
 (.leaf [o19x883]))
 (.leaf [o19x883,o19x989,o19x796,o19x1479])
 (.split [o19x1220,o19x1318,o19x974] (.leaf [])
 (.leaf [])
 (.leaf [o19x1190])
 (.leaf [o19x1190]))
 (.split [o19x1190,o19x1318] (.leaf [o19x974])
 (.leaf [o19x883])
 (.leaf [o19x974])
 (.leaf [o19x1161])))
 (.split [o19x1296, o19x959, o19x1281, o19x934, o19x1237, o19x1298, o19x850, o19x1333, o19x958,
   o19x1320, o19x1474, o19x1625, o19x1461, o19x1489, o19x1648, o19x997, o19x1344, o19x1103,
   o19x1393] (.leaf [o19x989, o19x944, o19x1466, o19x1477, o19x1456])
 (.leaf [o19x1264,o19x944])
 (.split [o19x1190] (.leaf [o19x1476])
 (.leaf [o19x944])
 (.leaf [o19x1476])
 (.leaf [o19x1277]))
 (.leaf [o19x1190,o19x1277]))
 (.split [o19x1296, o19x1190, o19x1220, o19x1288, o19x1318, o19x1333, o19x1020, o19x1320,
   o19x1272, o19x1307, o19x1431, o19x1367, o19x1326, o19x1649, o19x1344, o19x1161, o19x1313]
   (.split [o19x959] (.leaf [o19x1476])
 (.leaf [o19x1476])
 (.leaf [o19x1476])
 (.leaf []))
 (.split [o19x959] (.leaf [o19x1476])
 (.leaf [o19x1277])
 (.leaf [o19x1277])
 (.leaf [o19x1277]))
 (.leaf [o19x959,o19x1277])
 (.leaf [o19x1120,o19x1277]))
 (.split [o19x1190, o19x1220, o19x1350, o19x1276, o19x1288, o19x1277, o19x1333, o19x1320,
   o19x1272, o19x1307, o19x1408, o19x1293, o19x1650, o19x1310, o19x1344, o19x1313] (.split []
   (.leaf [o19x1161])
 (.leaf [o19x970])
 (.leaf [o19x1343])
 (.leaf [o19x970]))
 (.leaf [o19x970])
 (.leaf [o19x1343])
 (.leaf [o19x970])))
 (.split [o19x1296, o19x1190, o19x1220, o19x1331, o19x1276, o19x1286, o19x1338, o19x1284,
   o19x936, o19x1288, o19x946, o19x1032, o19x1285, o19x1636, o19x970, o19x1319, o19x1651,
   o19x1637, o19x958, o19x1295, o19x1321, o19x1355, o19x1204, o19x1652, o19x1293, o19x1653,
   o19x1325, o19x1294, o19x1642, o19x1313] (.leaf [o19x1018, o19x957, o19x959, o19x940, o19x1275,
   o19x894, o19x944, o19x1638, o19x1633, o19x1654])
 (.leaf [o19x959,o19x1006,o19x1007,o19x1119,o19x1330])
 (.leaf [o19x1018,o19x957,o19x1119,o19x1120])
 (.leaf [o19x1018,o19x967,o19x1191,o19x1119])))
theorem okq19x1f5 : (covered 19 dirs19 (0, 4, 4) (0, 0, -1) (1, 1, 0) q19x1f5 |||
  (sunMask% [
      "8z79/2z364/2z65/8z1474/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
