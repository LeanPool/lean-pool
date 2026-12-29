/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x1 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x1f3` for the tripleq17x1face3 case. -/
noncomputable def q17x1f3 : Tree :=
  (.split [] (.split [o17x877, o17x900, o17x784, o17x1029, o17x1030, o17x880, o17x881, o17x897,
    o17x1023, o17x1003, o17x1021, o17x799, o17x1037, o17x1006, o17x1400, o17x1026, o17x1401,
    o17x1402, o17x1403, o17x1404, o17x932, o17x1405, o17x1406, o17x831, o17x996] (.split
    [o17x899, o17x813, o17x838, o17x853, o17x1004, o17x750, o17x869, o17x770] (.leaf [o17x1186])
 (.leaf [o17x740])
 (.leaf [o17x1186])
 (.leaf [o17x1186]))
 (.split [o17x813, o17x838, o17x919, o17x853, o17x1004, o17x750, o17x770, o17x889] (.leaf
   [o17x740, o17x869])
 (.leaf [o17x740,o17x869])
 (.split [o17x1186] (.leaf [o17x869])
 (.leaf [o17x739])
 (.leaf [o17x739])
 (.leaf []))
 (.leaf [o17x1186,o17x869]))
 (.split [o17x1186, o17x899, o17x1004, o17x818, o17x1407, o17x1303, o17x1408, o17x1409, o17x1410,
   o17x1411, o17x1412] (.split [o17x813, o17x1292, o17x770] (.leaf [o17x838])
 (.leaf [o17x838])
 (.leaf [o17x838])
 (.leaf []))
 (.split [o17x813,o17x838,o17x770] (.leaf [])
 (.leaf [o17x739])
 (.leaf [o17x739])
 (.leaf []))
 (.leaf [o17x838,o17x879,o17x1413,o17x770])
 (.split [o17x1292,o17x1413,o17x770,o17x1414] (.leaf [o17x813])
 (.leaf [o17x813,o17x838])
 (.leaf [o17x1081])
 (.leaf [o17x1081,o17x1061])))
 (.split [o17x1186, o17x899, o17x853, o17x1172, o17x1004, o17x1292, o17x1407, o17x1303, o17x1409,
   o17x1410, o17x770] (.split [o17x838, o17x1173, o17x1414] (.leaf [o17x813, o17x869])
 (.leaf [o17x813,o17x869])
 (.leaf [o17x1413,o17x1415])
 (.leaf [o17x1413,o17x1415]))
 (.split [o17x813,o17x750] (.leaf [o17x838,o17x869])
 (.leaf [o17x838])
 (.leaf [o17x1413])
 (.leaf [o17x1413]))
 (.split [o17x1173,o17x1413,o17x1414] (.leaf [o17x868,o17x1415])
 (.leaf [])
 (.leaf [o17x1081,o17x1061])
 (.leaf [o17x1081,o17x1061]))
 (.split [o17x1173,o17x1413,o17x1415,o17x1414] (.leaf [o17x780,o17x1017])
 (.leaf [o17x868])
 (.leaf [o17x1061])
 (.leaf [o17x1061,o17x868]))))
 (.split [o17x899, o17x813, o17x1002, o17x838, o17x923, o17x990, o17x1021, o17x1004, o17x818,
   o17x1199, o17x1416, o17x852, o17x1019, o17x841, o17x863, o17x1206, o17x1417, o17x1418,
   o17x1008, o17x1025, o17x1419, o17x1420, o17x1179, o17x1405, o17x912, o17x1421, o17x1422,
   o17x837, o17x996, o17x896, o17x915, o17x1423, o17x982, o17x1424, o17x892] (.leaf [o17x877,
   o17x900, o17x739, o17x740])
 (.leaf [o17x877,o17x900,o17x812,o17x739])
 (.leaf [o17x1186,o17x1001,o17x739,o17x1275,o17x1276])
 (.split [o17x877,o17x900,o17x1186,o17x1425] (.leaf [o17x739])
 (.leaf [o17x812])
 (.leaf [o17x1134])
 (.leaf [o17x1134])))
 (.split [o17x1186, o17x1109, o17x1134, o17x1276, o17x1208, o17x911, o17x1292, o17x1277,
   o17x1111, o17x1264, o17x1413, o17x1146, o17x1290, o17x1130, o17x1183, o17x1426, o17x1427,
   o17x1428, o17x1131, o17x1201, o17x1429, o17x1430, o17x1185, o17x1266, o17x1203, o17x1431,
   o17x1281, o17x1009, o17x1432, o17x889, o17x1433, o17x1300, o17x918, o17x1167, o17x1434]
   (.split [o17x877, o17x900, o17x899, o17x1435] (.leaf [o17x838])
 (.leaf [o17x838])
 (.leaf [o17x1108])
 (.leaf [o17x838]))
 (.leaf [o17x899,o17x1001,o17x1002,o17x1041,o17x1275])
 (.leaf [o17x877,o17x900,o17x1108,o17x1040])
 (.leaf [o17x877,o17x900,o17x1040,o17x1041]))
 (.split [o17x877, o17x900, o17x1081, o17x1029, o17x1030, o17x897, o17x1172, o17x1173, o17x1023,
   o17x1099, o17x1292, o17x1005, o17x1303, o17x991, o17x1125, o17x1220, o17x1430, o17x1436,
   o17x1266, o17x1404, o17x1437, o17x1410, o17x1295, o17x1438, o17x1439] (.split [o17x1186,
   o17x899, o17x1147, o17x881, o17x1021, o17x1440, o17x1277, o17x1037, o17x994, o17x1401,
   o17x1061] (.split [o17x880, o17x1416, o17x1441, o17x1409] (.leaf [o17x770, o17x1165])
 (.leaf [o17x770])
 (.leaf [o17x1165])
 (.leaf [o17x1079,o17x1288]))
 (.split [o17x880,o17x1416,o17x1409] (.leaf [o17x784,o17x770])
 (.leaf [o17x784,o17x770])
 (.leaf [])
 (.leaf [o17x1441,o17x1165]))
 (.split [o17x1109,o17x1051] (.leaf [o17x1416])
 (.leaf [o17x1416])
 (.leaf [o17x1134])
 (.leaf [o17x1134,o17x1159]))
 (.split [o17x1134,o17x880,o17x1409] (.leaf [o17x1416,o17x1441])
 (.leaf [o17x1416,o17x1441])
 (.leaf [o17x1109,o17x1159])
 (.leaf [o17x1109,o17x1159])))
 (.split [o17x1186, o17x899, o17x1440, o17x1277, o17x1111, o17x1037, o17x994, o17x1442, o17x1401,
   o17x1435, o17x1443] (.split [o17x1021, o17x1416, o17x1061, o17x1409] (.leaf [o17x784,
   o17x770])
 (.leaf [o17x784])
 (.leaf [o17x1109,o17x1134])
 (.leaf [o17x1109]))
 (.leaf [o17x1168,o17x1134,o17x1416,o17x1061])
 (.split [o17x1109,o17x1134,o17x1061] (.leaf [])
 (.leaf [o17x838])
 (.leaf [o17x1041])
 (.leaf []))
 (.split [o17x1109,o17x1021,o17x1061] (.leaf [])
 (.leaf [o17x1134])
 (.leaf [o17x1134])
 (.leaf [o17x1134])))
 (.split [o17x1109, o17x1207, o17x1134, o17x1147, o17x1277, o17x1051, o17x1061, o17x1179] (.leaf
   [o17x899, o17x1159])
 (.split [o17x899] (.leaf [])
 (.leaf [o17x1041])
 (.leaf [o17x1041])
 (.leaf [o17x1159]))
 (.leaf [o17x1040,o17x1159])
 (.leaf [o17x1040,o17x1159]))
 (.split [o17x1186, o17x1109, o17x1134, o17x1147, o17x1277, o17x1051, o17x1159, o17x1061] (.leaf
   [o17x899])
 (.leaf [o17x899])
 (.leaf [o17x1040])
 (.leaf [o17x899]))))
theorem okq17x1f3 : (covered 17 dirs17 (0, 4, 4) (0, -1, 0) (1, 0, 1) q17x1f3 |||
  (sunMask% [
      "2z25/1080090000001z26/8z44/4z24/4z11/82000000101z15/2z113/24000002z1148/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
