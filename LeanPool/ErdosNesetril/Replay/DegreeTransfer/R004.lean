/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMasks

/-! Check the graph relabelings and weight data used by the degree transfer identities. -/

@[expose] public section
namespace EN.Certificate.DegreeTransfer.R004

/-- The checked relabeling at position 1280 in the degree transfer data. -/
noncomputable def r1280 : CheckedMaskMove where
  level := 5
  source := 543191
  destination := 43891
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1281 in the degree transfer data. -/
noncomputable def r1281 : CheckedMaskMove where
  level := 5
  source := 657879
  destination := 43891
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1282 in the degree transfer data. -/
noncomputable def r1282 : CheckedMaskMove where
  level := 5
  source := 18903
  destination := 6887
  witness := ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1283 in the degree transfer data. -/
noncomputable def r1283 : CheckedMaskMove where
  level := 5
  source := 1067479
  destination := 43891
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1284 in the degree transfer data. -/
noncomputable def r1284 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[2, 3, 0, 1], #[2, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1285 in the degree transfer data. -/
noncomputable def r1285 : CheckedMaskMove where
  level := 3
  source := 503
  destination := 255
  witness := ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1286 in the degree transfer data. -/
noncomputable def r1286 : CheckedMaskMove where
  level := 5
  source := 134647
  destination := 7151
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1287 in the degree transfer data. -/
noncomputable def r1287 : CheckedMaskMove where
  level := 5
  source := 1051127
  destination := 41965
  witness := ⟨#[1, 0, 4, 3, 6, 2, 5], #[1, 0, 5, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1288 in the degree transfer data. -/
noncomputable def r1288 : CheckedMaskMove where
  level := 5
  source := 1052151
  destination := 41967
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1289 in the degree transfer data. -/
noncomputable def r1289 : CheckedMaskMove where
  level := 5
  source := 1198583
  destination := 48109
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1290 in the degree transfer data. -/
noncomputable def r1290 : CheckedMaskMove where
  level := 5
  source := 1199607
  destination := 48111
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1291 in the degree transfer data. -/
noncomputable def r1291 : CheckedMaskMove where
  level := 5
  source := 1707511
  destination := 48631
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1292 in the degree transfer data. -/
noncomputable def r1292 : CheckedMaskMove where
  level := 5
  source := 150999
  destination := 39663
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1293 in the degree transfer data. -/
noncomputable def r1293 : CheckedMaskMove where
  level := 5
  source := 1198551
  destination := 48045
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1294 in the degree transfer data. -/
noncomputable def r1294 : CheckedMaskMove where
  level := 5
  source := 1199575
  destination := 48047
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1295 in the degree transfer data. -/
noncomputable def r1295 : CheckedMaskMove where
  level := 5
  source := 1723863
  destination := 48637
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1296 in the degree transfer data. -/
noncomputable def r1296 : CheckedMaskMove where
  level := 5
  source := 1576407
  destination := 48625
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1297 in the degree transfer data. -/
noncomputable def r1297 : CheckedMaskMove where
  level := 5
  source := 1706455
  destination := 48628
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1298 in the degree transfer data. -/
noncomputable def r1298 : CheckedMaskMove where
  level := 5
  source := 133591
  destination := 6887
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1299 in the degree transfer data. -/
noncomputable def r1299 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1300 in the degree transfer data. -/
noncomputable def r1300 : CheckedMaskMove where
  level := 3
  source := 767
  destination := 511
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1301 in the degree transfer data. -/
noncomputable def r1301 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1302 in the degree transfer data. -/
noncomputable def r1302 : CheckedMaskMove where
  level := 5
  source := 2552
  destination := 2552
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1303 in the degree transfer data. -/
noncomputable def r1303 : CheckedMaskMove where
  level := 5
  source := 3576
  destination := 3064
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1304 in the degree transfer data. -/
noncomputable def r1304 : CheckedMaskMove where
  level := 5
  source := 18936
  destination := 6904
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1305 in the degree transfer data. -/
noncomputable def r1305 : CheckedMaskMove where
  level := 5
  source := 19960
  destination := 7156
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1306 in the degree transfer data. -/
noncomputable def r1306 : CheckedMaskMove where
  level := 5
  source := 133624
  destination := 6904
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1307 in the degree transfer data. -/
noncomputable def r1307 : CheckedMaskMove where
  level := 5
  source := 134648
  destination := 7156
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1308 in the degree transfer data. -/
noncomputable def r1308 : CheckedMaskMove where
  level := 5
  source := 150008
  destination := 39672
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1309 in the degree transfer data. -/
noncomputable def r1309 : CheckedMaskMove where
  level := 5
  source := 151032
  destination := 39922
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1310 in the degree transfer data. -/
noncomputable def r1310 : CheckedMaskMove where
  level := 5
  source := 526840
  destination := 39537
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1311 in the degree transfer data. -/
noncomputable def r1311 : CheckedMaskMove where
  level := 5
  source := 527864
  destination := 41964
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1312 in the degree transfer data. -/
noncomputable def r1312 : CheckedMaskMove where
  level := 5
  source := 543224
  destination := 43884
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1313 in the degree transfer data. -/
noncomputable def r1313 : CheckedMaskMove where
  level := 5
  source := 544248
  destination := 44012
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1314 in the degree transfer data. -/
noncomputable def r1314 : CheckedMaskMove where
  level := 5
  source := 657912
  destination := 43884
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1315 in the degree transfer data. -/
noncomputable def r1315 : CheckedMaskMove where
  level := 5
  source := 658936
  destination := 44012
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1316 in the degree transfer data. -/
noncomputable def r1316 : CheckedMaskMove where
  level := 5
  source := 674296
  destination := 48049
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1317 in the degree transfer data. -/
noncomputable def r1317 : CheckedMaskMove where
  level := 5
  source := 675320
  destination := 48113
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1318 in the degree transfer data. -/
noncomputable def r1318 : CheckedMaskMove where
  level := 5
  source := 1051128
  destination := 42418
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1319 in the degree transfer data. -/
noncomputable def r1319 : CheckedMaskMove where
  level := 5
  source := 1052152
  destination := 42422
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1320 in the degree transfer data. -/
noncomputable def r1320 : CheckedMaskMove where
  level := 5
  source := 1067512
  destination := 44466
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1321 in the degree transfer data. -/
noncomputable def r1321 : CheckedMaskMove where
  level := 5
  source := 1068536
  destination := 44470
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1322 in the degree transfer data. -/
noncomputable def r1322 : CheckedMaskMove where
  level := 5
  source := 1182200
  destination := 44466
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1323 in the degree transfer data. -/
noncomputable def r1323 : CheckedMaskMove where
  level := 5
  source := 1183224
  destination := 44470
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1324 in the degree transfer data. -/
noncomputable def r1324 : CheckedMaskMove where
  level := 5
  source := 1198584
  destination := 48561
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1325 in the degree transfer data. -/
noncomputable def r1325 : CheckedMaskMove where
  level := 5
  source := 1199608
  destination := 48625
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1326 in the degree transfer data. -/
noncomputable def r1326 : CheckedMaskMove where
  level := 5
  source := 1575416
  destination := 48689
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1327 in the degree transfer data. -/
noncomputable def r1327 : CheckedMaskMove where
  level := 5
  source := 1576440
  destination := 48691
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1328 in the degree transfer data. -/
noncomputable def r1328 : CheckedMaskMove where
  level := 5
  source := 1591800
  destination := 48693
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1329 in the degree transfer data. -/
noncomputable def r1329 : CheckedMaskMove where
  level := 5
  source := 1592824
  destination := 48695
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1330 in the degree transfer data. -/
noncomputable def r1330 : CheckedMaskMove where
  level := 5
  source := 1706488
  destination := 48693
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1331 in the degree transfer data. -/
noncomputable def r1331 : CheckedMaskMove where
  level := 5
  source := 1707512
  destination := 48695
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1332 in the degree transfer data. -/
noncomputable def r1332 : CheckedMaskMove where
  level := 5
  source := 1722872
  destination := 48701
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1333 in the degree transfer data. -/
noncomputable def r1333 : CheckedMaskMove where
  level := 5
  source := 1723896
  destination := 48703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1334 in the degree transfer data. -/
noncomputable def r1334 : CheckedMaskMove where
  level := 5
  source := 3544
  destination := 2862
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1335 in the degree transfer data. -/
noncomputable def r1335 : CheckedMaskMove where
  level := 5
  source := 19928
  destination := 7152
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1336 in the degree transfer data. -/
noncomputable def r1336 : CheckedMaskMove where
  level := 5
  source := 134616
  destination := 7152
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1337 in the degree transfer data. -/
noncomputable def r1337 : CheckedMaskMove where
  level := 5
  source := 151000
  destination := 39920
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1338 in the degree transfer data. -/
noncomputable def r1338 : CheckedMaskMove where
  level := 5
  source := 527832
  destination := 41954
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1339 in the degree transfer data. -/
noncomputable def r1339 : CheckedMaskMove where
  level := 5
  source := 544216
  destination := 44008
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1340 in the degree transfer data. -/
noncomputable def r1340 : CheckedMaskMove where
  level := 5
  source := 658904
  destination := 44008
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1341 in the degree transfer data. -/
noncomputable def r1341 : CheckedMaskMove where
  level := 5
  source := 675288
  destination := 48112
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1342 in the degree transfer data. -/
noncomputable def r1342 : CheckedMaskMove where
  level := 5
  source := 1052120
  destination := 42108
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1343 in the degree transfer data. -/
noncomputable def r1343 : CheckedMaskMove where
  level := 5
  source := 1068504
  destination := 44342
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1344 in the degree transfer data. -/
noncomputable def r1344 : CheckedMaskMove where
  level := 5
  source := 1183192
  destination := 44342
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1345 in the degree transfer data. -/
noncomputable def r1345 : CheckedMaskMove where
  level := 5
  source := 1199576
  destination := 48624
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1346 in the degree transfer data. -/
noncomputable def r1346 : CheckedMaskMove where
  level := 5
  source := 1576408
  destination := 48690
  witness := ⟨#[6, 2, 3, 4, 0, 1, 5], #[4, 5, 1, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1347 in the degree transfer data. -/
noncomputable def r1347 : CheckedMaskMove where
  level := 5
  source := 1592792
  destination := 48694
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1348 in the degree transfer data. -/
noncomputable def r1348 : CheckedMaskMove where
  level := 5
  source := 1707480
  destination := 48694
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1349 in the degree transfer data. -/
noncomputable def r1349 : CheckedMaskMove where
  level := 5
  source := 1723864
  destination := 48702
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1350 in the degree transfer data. -/
noncomputable def r1350 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1351 in the degree transfer data. -/
noncomputable def r1351 : CheckedMaskMove where
  level := 5
  source := 18904
  destination := 6826
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1352 in the degree transfer data. -/
noncomputable def r1352 : CheckedMaskMove where
  level := 5
  source := 149976
  destination := 39664
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1353 in the degree transfer data. -/
noncomputable def r1353 : CheckedMaskMove where
  level := 5
  source := 543192
  destination := 42220
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1354 in the degree transfer data. -/
noncomputable def r1354 : CheckedMaskMove where
  level := 5
  source := 674264
  destination := 48048
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1355 in the degree transfer data. -/
noncomputable def r1355 : CheckedMaskMove where
  level := 5
  source := 1067480
  destination := 44337
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1356 in the degree transfer data. -/
noncomputable def r1356 : CheckedMaskMove where
  level := 5
  source := 1198552
  destination := 48560
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1357 in the degree transfer data. -/
noncomputable def r1357 : CheckedMaskMove where
  level := 5
  source := 1591768
  destination := 48692
  witness := ⟨#[6, 3, 2, 4, 0, 1, 5], #[4, 5, 2, 1, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1358 in the degree transfer data. -/
noncomputable def r1358 : CheckedMaskMove where
  level := 5
  source := 1722840
  destination := 48700
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1359 in the degree transfer data. -/
noncomputable def r1359 : CheckedMaskMove where
  level := 5
  source := 526808
  destination := 39459
  witness := ⟨#[1, 2, 3, 4, 0, 5, 6], #[4, 0, 1, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1360 in the degree transfer data. -/
noncomputable def r1360 : CheckedMaskMove where
  level := 5
  source := 657880
  destination := 42220
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1361 in the degree transfer data. -/
noncomputable def r1361 : CheckedMaskMove where
  level := 5
  source := 1575384
  destination := 40498
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1362 in the degree transfer data. -/
noncomputable def r1362 : CheckedMaskMove where
  level := 5
  source := 1706456
  destination := 48692
  witness := ⟨#[6, 3, 4, 2, 0, 1, 5], #[4, 5, 3, 1, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1363 in the degree transfer data. -/
noncomputable def r1363 : CheckedMaskMove where
  level := 5
  source := 1051096
  destination := 39536
  witness := ⟨#[5, 2, 3, 4, 1, 0, 6], #[5, 4, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1364 in the degree transfer data. -/
noncomputable def r1364 : CheckedMaskMove where
  level := 5
  source := 1182168
  destination := 44337
  witness := ⟨#[2, 0, 6, 1, 5, 3, 4], #[1, 3, 0, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1365 in the degree transfer data. -/
noncomputable def r1365 : CheckedMaskMove where
  level := 5
  source := 1199576
  destination := 48624
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1366 in the degree transfer data. -/
noncomputable def r1366 : CheckedMaskMove where
  level := 5
  source := 1198552
  destination := 48560
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1367 in the degree transfer data. -/
noncomputable def r1367 : CheckedMaskMove where
  level := 5
  source := 1051128
  destination := 42418
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1368 in the degree transfer data. -/
noncomputable def r1368 : CheckedMaskMove where
  level := 5
  source := 1067512
  destination := 44466
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1369 in the degree transfer data. -/
noncomputable def r1369 : CheckedMaskMove where
  level := 5
  source := 1182200
  destination := 44466
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1370 in the degree transfer data. -/
noncomputable def r1370 : CheckedMaskMove where
  level := 5
  source := 133592
  destination := 6826
  witness := ⟨#[1, 2, 4, 0, 3, 5, 6], #[3, 0, 1, 4, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1371 in the degree transfer data. -/
noncomputable def r1371 : CheckedMaskMove where
  level := 5
  source := 1052120
  destination := 42108
  witness := ⟨#[2, 0, 3, 4, 5, 1, 6], #[1, 5, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1372 in the degree transfer data. -/
noncomputable def r1372 : CheckedMaskMove where
  level := 5
  source := 1067480
  destination := 44337
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1373 in the degree transfer data. -/
noncomputable def r1373 : CheckedMaskMove where
  level := 5
  source := 1182168
  destination := 44337
  witness := ⟨#[3, 1, 6, 0, 4, 2, 5], #[3, 1, 5, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1374 in the degree transfer data. -/
noncomputable def r1374 : CheckedMaskMove where
  level := 5
  source := 18936
  destination := 6904
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1375 in the degree transfer data. -/
noncomputable def r1375 : CheckedMaskMove where
  level := 5
  source := 133624
  destination := 6904
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1376 in the degree transfer data. -/
noncomputable def r1376 : CheckedMaskMove where
  level := 5
  source := 543224
  destination := 43884
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1377 in the degree transfer data. -/
noncomputable def r1377 : CheckedMaskMove where
  level := 5
  source := 657912
  destination := 43884
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1378 in the degree transfer data. -/
noncomputable def r1378 : CheckedMaskMove where
  level := 5
  source := 1576408
  destination := 48690
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1379 in the degree transfer data. -/
noncomputable def r1379 : CheckedMaskMove where
  level := 5
  source := 1591768
  destination := 48692
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1380 in the degree transfer data. -/
noncomputable def r1380 : CheckedMaskMove where
  level := 5
  source := 1706456
  destination := 48692
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1381 in the degree transfer data. -/
noncomputable def r1381 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1382 in the degree transfer data. -/
noncomputable def r1382 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1383 in the degree transfer data. -/
noncomputable def r1383 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1384 in the degree transfer data. -/
noncomputable def r1384 : CheckedMaskMove where
  level := 5
  source := 2553
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1385 in the degree transfer data. -/
noncomputable def r1385 : CheckedMaskMove where
  level := 5
  source := 3577
  destination := 3065
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1386 in the degree transfer data. -/
noncomputable def r1386 : CheckedMaskMove where
  level := 5
  source := 18937
  destination := 6905
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1387 in the degree transfer data. -/
noncomputable def r1387 : CheckedMaskMove where
  level := 5
  source := 19961
  destination := 7157
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1388 in the degree transfer data. -/
noncomputable def r1388 : CheckedMaskMove where
  level := 5
  source := 133625
  destination := 6905
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1389 in the degree transfer data. -/
noncomputable def r1389 : CheckedMaskMove where
  level := 5
  source := 134649
  destination := 7157
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1390 in the degree transfer data. -/
noncomputable def r1390 : CheckedMaskMove where
  level := 5
  source := 150009
  destination := 39673
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1391 in the degree transfer data. -/
noncomputable def r1391 : CheckedMaskMove where
  level := 5
  source := 151033
  destination := 39923
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1392 in the degree transfer data. -/
noncomputable def r1392 : CheckedMaskMove where
  level := 5
  source := 526841
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1393 in the degree transfer data. -/
noncomputable def r1393 : CheckedMaskMove where
  level := 5
  source := 527865
  destination := 41965
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1394 in the degree transfer data. -/
noncomputable def r1394 : CheckedMaskMove where
  level := 5
  source := 543225
  destination := 43885
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1395 in the degree transfer data. -/
noncomputable def r1395 : CheckedMaskMove where
  level := 5
  source := 544249
  destination := 44013
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1396 in the degree transfer data. -/
noncomputable def r1396 : CheckedMaskMove where
  level := 5
  source := 657913
  destination := 43885
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1397 in the degree transfer data. -/
noncomputable def r1397 : CheckedMaskMove where
  level := 5
  source := 658937
  destination := 44013
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1398 in the degree transfer data. -/
noncomputable def r1398 : CheckedMaskMove where
  level := 5
  source := 674297
  destination := 48051
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1399 in the degree transfer data. -/
noncomputable def r1399 : CheckedMaskMove where
  level := 5
  source := 675321
  destination := 48115
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1400 in the degree transfer data. -/
noncomputable def r1400 : CheckedMaskMove where
  level := 5
  source := 1051129
  destination := 42419
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1401 in the degree transfer data. -/
noncomputable def r1401 : CheckedMaskMove where
  level := 5
  source := 1052153
  destination := 42423
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1402 in the degree transfer data. -/
noncomputable def r1402 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1403 in the degree transfer data. -/
noncomputable def r1403 : CheckedMaskMove where
  level := 5
  source := 1068537
  destination := 44471
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1404 in the degree transfer data. -/
noncomputable def r1404 : CheckedMaskMove where
  level := 5
  source := 1182201
  destination := 44467
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1405 in the degree transfer data. -/
noncomputable def r1405 : CheckedMaskMove where
  level := 5
  source := 1183225
  destination := 44471
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1406 in the degree transfer data. -/
noncomputable def r1406 : CheckedMaskMove where
  level := 5
  source := 1198585
  destination := 48563
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1407 in the degree transfer data. -/
noncomputable def r1407 : CheckedMaskMove where
  level := 5
  source := 1199609
  destination := 48627
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1408 in the degree transfer data. -/
noncomputable def r1408 : CheckedMaskMove where
  level := 5
  source := 1575417
  destination := 48691
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1409 in the degree transfer data. -/
noncomputable def r1409 : CheckedMaskMove where
  level := 5
  source := 1576441
  destination := 48755
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1410 in the degree transfer data. -/
noncomputable def r1410 : CheckedMaskMove where
  level := 5
  source := 1591801
  destination := 48757
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1411 in the degree transfer data. -/
noncomputable def r1411 : CheckedMaskMove where
  level := 5
  source := 1592825
  destination := 48759
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1412 in the degree transfer data. -/
noncomputable def r1412 : CheckedMaskMove where
  level := 5
  source := 1706489
  destination := 48757
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1413 in the degree transfer data. -/
noncomputable def r1413 : CheckedMaskMove where
  level := 5
  source := 1707513
  destination := 48759
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1414 in the degree transfer data. -/
noncomputable def r1414 : CheckedMaskMove where
  level := 5
  source := 1722873
  destination := 48765
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1415 in the degree transfer data. -/
noncomputable def r1415 : CheckedMaskMove where
  level := 5
  source := 1723897
  destination := 48767
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1416 in the degree transfer data. -/
noncomputable def r1416 : CheckedMaskMove where
  level := 5
  source := 3545
  destination := 2863
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1417 in the degree transfer data. -/
noncomputable def r1417 : CheckedMaskMove where
  level := 5
  source := 19929
  destination := 7153
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1418 in the degree transfer data. -/
noncomputable def r1418 : CheckedMaskMove where
  level := 5
  source := 134617
  destination := 7153
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1419 in the degree transfer data. -/
noncomputable def r1419 : CheckedMaskMove where
  level := 5
  source := 151001
  destination := 39921
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1420 in the degree transfer data. -/
noncomputable def r1420 : CheckedMaskMove where
  level := 5
  source := 527833
  destination := 41955
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1421 in the degree transfer data. -/
noncomputable def r1421 : CheckedMaskMove where
  level := 5
  source := 544217
  destination := 44009
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1422 in the degree transfer data. -/
noncomputable def r1422 : CheckedMaskMove where
  level := 5
  source := 658905
  destination := 44009
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1423 in the degree transfer data. -/
noncomputable def r1423 : CheckedMaskMove where
  level := 5
  source := 675289
  destination := 48113
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1424 in the degree transfer data. -/
noncomputable def r1424 : CheckedMaskMove where
  level := 5
  source := 1052121
  destination := 42109
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1425 in the degree transfer data. -/
noncomputable def r1425 : CheckedMaskMove where
  level := 5
  source := 1068505
  destination := 44343
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1426 in the degree transfer data. -/
noncomputable def r1426 : CheckedMaskMove where
  level := 5
  source := 1183193
  destination := 44343
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1427 in the degree transfer data. -/
noncomputable def r1427 : CheckedMaskMove where
  level := 5
  source := 1199577
  destination := 48625
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1428 in the degree transfer data. -/
noncomputable def r1428 : CheckedMaskMove where
  level := 5
  source := 1576409
  destination := 48754
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1429 in the degree transfer data. -/
noncomputable def r1429 : CheckedMaskMove where
  level := 5
  source := 1592793
  destination := 48758
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1430 in the degree transfer data. -/
noncomputable def r1430 : CheckedMaskMove where
  level := 5
  source := 1707481
  destination := 48758
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1431 in the degree transfer data. -/
noncomputable def r1431 : CheckedMaskMove where
  level := 5
  source := 1723865
  destination := 48766
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1432 in the degree transfer data. -/
noncomputable def r1432 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1433 in the degree transfer data. -/
noncomputable def r1433 : CheckedMaskMove where
  level := 5
  source := 18905
  destination := 6890
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1434 in the degree transfer data. -/
noncomputable def r1434 : CheckedMaskMove where
  level := 5
  source := 149977
  destination := 39665
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1435 in the degree transfer data. -/
noncomputable def r1435 : CheckedMaskMove where
  level := 5
  source := 543193
  destination := 43878
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1436 in the degree transfer data. -/
noncomputable def r1436 : CheckedMaskMove where
  level := 5
  source := 674265
  destination := 48049
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1437 in the degree transfer data. -/
noncomputable def r1437 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1438 in the degree transfer data. -/
noncomputable def r1438 : CheckedMaskMove where
  level := 5
  source := 1198553
  destination := 48561
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1439 in the degree transfer data. -/
noncomputable def r1439 : CheckedMaskMove where
  level := 5
  source := 1591769
  destination := 48756
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1440 in the degree transfer data. -/
noncomputable def r1440 : CheckedMaskMove where
  level := 5
  source := 1722841
  destination := 48764
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1441 in the degree transfer data. -/
noncomputable def r1441 : CheckedMaskMove where
  level := 5
  source := 526809
  destination := 39523
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1442 in the degree transfer data. -/
noncomputable def r1442 : CheckedMaskMove where
  level := 5
  source := 657881
  destination := 43878
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1443 in the degree transfer data. -/
noncomputable def r1443 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1444 in the degree transfer data. -/
noncomputable def r1444 : CheckedMaskMove where
  level := 5
  source := 1706457
  destination := 48756
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1445 in the degree transfer data. -/
noncomputable def r1445 : CheckedMaskMove where
  level := 5
  source := 1051097
  destination := 41954
  witness := ⟨#[2, 1, 3, 4, 5, 0, 6], #[5, 1, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1446 in the degree transfer data. -/
noncomputable def r1446 : CheckedMaskMove where
  level := 5
  source := 1182169
  destination := 44339
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1447 in the degree transfer data. -/
noncomputable def r1447 : CheckedMaskMove where
  level := 5
  source := 1051129
  destination := 42419
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1448 in the degree transfer data. -/
noncomputable def r1448 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1449 in the degree transfer data. -/
noncomputable def r1449 : CheckedMaskMove where
  level := 5
  source := 1182201
  destination := 44467
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1450 in the degree transfer data. -/
noncomputable def r1450 : CheckedMaskMove where
  level := 5
  source := 133593
  destination := 6890
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1451 in the degree transfer data. -/
noncomputable def r1451 : CheckedMaskMove where
  level := 4
  source := 25231
  destination := 1883
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1452 in the degree transfer data. -/
noncomputable def r1452 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1453 in the degree transfer data. -/
noncomputable def r1453 : CheckedMaskMove where
  level := 5
  source := 1198585
  destination := 48563
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1454 in the degree transfer data. -/
noncomputable def r1454 : CheckedMaskMove where
  level := 5
  source := 1199609
  destination := 48627
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1455 in the degree transfer data. -/
noncomputable def r1455 : CheckedMaskMove where
  level := 5
  source := 18905
  destination := 6890
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1456 in the degree transfer data. -/
noncomputable def r1456 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1457 in the degree transfer data. -/
noncomputable def r1457 : CheckedMaskMove where
  level := 5
  source := 526809
  destination := 39523
  witness := ⟨#[1, 2, 3, 4, 0, 5, 6], #[4, 0, 1, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1458 in the degree transfer data. -/
noncomputable def r1458 : CheckedMaskMove where
  level := 5
  source := 1182169
  destination := 44339
  witness := ⟨#[2, 0, 6, 1, 5, 3, 4], #[1, 3, 0, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1459 in the degree transfer data. -/
noncomputable def r1459 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1460 in the degree transfer data. -/
noncomputable def r1460 : CheckedMaskMove where
  level := 4
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1461 in the degree transfer data. -/
noncomputable def r1461 : CheckedMaskMove where
  level := 4
  source := 17311
  destination := 5919
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1462 in the degree transfer data. -/
noncomputable def r1462 : CheckedMaskMove where
  level := 4
  source := 927
  destination := 927
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1463 in the degree transfer data. -/
noncomputable def r1463 : CheckedMaskMove where
  level := 5
  source := 133593
  destination := 6890
  witness := ⟨#[1, 2, 4, 0, 3, 5, 6], #[3, 0, 1, 4, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1464 in the degree transfer data. -/
noncomputable def r1464 : CheckedMaskMove where
  level := 4
  source := 762
  destination := 762
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1465 in the degree transfer data. -/
noncomputable def r1465 : CheckedMaskMove where
  level := 5
  source := 2554
  destination := 2554
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1466 in the degree transfer data. -/
noncomputable def r1466 : CheckedMaskMove where
  level := 5
  source := 3578
  destination := 3066
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1467 in the degree transfer data. -/
noncomputable def r1467 : CheckedMaskMove where
  level := 5
  source := 18938
  destination := 6905
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1468 in the degree transfer data. -/
noncomputable def r1468 : CheckedMaskMove where
  level := 5
  source := 19962
  destination := 7158
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1469 in the degree transfer data. -/
noncomputable def r1469 : CheckedMaskMove where
  level := 5
  source := 133626
  destination := 6908
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1470 in the degree transfer data. -/
noncomputable def r1470 : CheckedMaskMove where
  level := 5
  source := 134650
  destination := 7164
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1471 in the degree transfer data. -/
noncomputable def r1471 : CheckedMaskMove where
  level := 5
  source := 150010
  destination := 39674
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1472 in the degree transfer data. -/
noncomputable def r1472 : CheckedMaskMove where
  level := 5
  source := 151034
  destination := 39926
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1473 in the degree transfer data. -/
noncomputable def r1473 : CheckedMaskMove where
  level := 5
  source := 526842
  destination := 39541
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1474 in the degree transfer data. -/
noncomputable def r1474 : CheckedMaskMove where
  level := 5
  source := 527866
  destination := 41966
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1475 in the degree transfer data. -/
noncomputable def r1475 : CheckedMaskMove where
  level := 5
  source := 543226
  destination := 43885
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1476 in the degree transfer data. -/
noncomputable def r1476 : CheckedMaskMove where
  level := 5
  source := 544250
  destination := 44014
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1477 in the degree transfer data. -/
noncomputable def r1477 : CheckedMaskMove where
  level := 5
  source := 657914
  destination := 43900
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1478 in the degree transfer data. -/
noncomputable def r1478 : CheckedMaskMove where
  level := 5
  source := 658938
  destination := 44026
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1479 in the degree transfer data. -/
noncomputable def r1479 : CheckedMaskMove where
  level := 5
  source := 674298
  destination := 48053
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1480 in the degree transfer data. -/
noncomputable def r1480 : CheckedMaskMove where
  level := 5
  source := 675322
  destination := 48117
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1481 in the degree transfer data. -/
noncomputable def r1481 : CheckedMaskMove where
  level := 5
  source := 1051130
  destination := 42422
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1482 in the degree transfer data. -/
noncomputable def r1482 : CheckedMaskMove where
  level := 5
  source := 1052154
  destination := 42486
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1483 in the degree transfer data. -/
noncomputable def r1483 : CheckedMaskMove where
  level := 5
  source := 1067514
  destination := 44470
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1484 in the degree transfer data. -/
noncomputable def r1484 : CheckedMaskMove where
  level := 5
  source := 1068538
  destination := 44534
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1485 in the degree transfer data. -/
noncomputable def r1485 : CheckedMaskMove where
  level := 5
  source := 1182202
  destination := 44474
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1486 in the degree transfer data. -/
noncomputable def r1486 : CheckedMaskMove where
  level := 5
  source := 1183226
  destination := 44538
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1487 in the degree transfer data. -/
noncomputable def r1487 : CheckedMaskMove where
  level := 5
  source := 1198586
  destination := 48565
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1488 in the degree transfer data. -/
noncomputable def r1488 : CheckedMaskMove where
  level := 5
  source := 1199610
  destination := 48629
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1489 in the degree transfer data. -/
noncomputable def r1489 : CheckedMaskMove where
  level := 5
  source := 1575418
  destination := 48693
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1490 in the degree transfer data. -/
noncomputable def r1490 : CheckedMaskMove where
  level := 5
  source := 1576442
  destination := 48757
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1491 in the degree transfer data. -/
noncomputable def r1491 : CheckedMaskMove where
  level := 5
  source := 1591802
  destination := 48821
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1492 in the degree transfer data. -/
noncomputable def r1492 : CheckedMaskMove where
  level := 5
  source := 1592826
  destination := 48823
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1493 in the degree transfer data. -/
noncomputable def r1493 : CheckedMaskMove where
  level := 5
  source := 1706490
  destination := 48825
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1494 in the degree transfer data. -/
noncomputable def r1494 : CheckedMaskMove where
  level := 5
  source := 1707514
  destination := 48827
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1495 in the degree transfer data. -/
noncomputable def r1495 : CheckedMaskMove where
  level := 5
  source := 1722874
  destination := 48829
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1496 in the degree transfer data. -/
noncomputable def r1496 : CheckedMaskMove where
  level := 5
  source := 1723898
  destination := 48831
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1497 in the degree transfer data. -/
noncomputable def r1497 : CheckedMaskMove where
  level := 5
  source := 3546
  destination := 2926
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1498 in the degree transfer data. -/
noncomputable def r1498 : CheckedMaskMove where
  level := 5
  source := 19930
  destination := 7154
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1499 in the degree transfer data. -/
noncomputable def r1499 : CheckedMaskMove where
  level := 5
  source := 134618
  destination := 7156
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1500 in the degree transfer data. -/
noncomputable def r1500 : CheckedMaskMove where
  level := 5
  source := 151002
  destination := 39922
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1501 in the degree transfer data. -/
noncomputable def r1501 : CheckedMaskMove where
  level := 5
  source := 527834
  destination := 41958
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1502 in the degree transfer data. -/
noncomputable def r1502 : CheckedMaskMove where
  level := 5
  source := 544218
  destination := 44010
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1503 in the degree transfer data. -/
noncomputable def r1503 : CheckedMaskMove where
  level := 5
  source := 658906
  destination := 44024
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1504 in the degree transfer data. -/
noncomputable def r1504 : CheckedMaskMove where
  level := 5
  source := 675290
  destination := 48116
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1505 in the degree transfer data. -/
noncomputable def r1505 : CheckedMaskMove where
  level := 5
  source := 1052122
  destination := 42234
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1506 in the degree transfer data. -/
noncomputable def r1506 : CheckedMaskMove where
  level := 5
  source := 1068506
  destination := 44406
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1507 in the degree transfer data. -/
noncomputable def r1507 : CheckedMaskMove where
  level := 5
  source := 1183194
  destination := 44536
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1508 in the degree transfer data. -/
noncomputable def r1508 : CheckedMaskMove where
  level := 5
  source := 1199578
  destination := 48628
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1509 in the degree transfer data. -/
noncomputable def r1509 : CheckedMaskMove where
  level := 5
  source := 1576410
  destination := 48756
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1510 in the degree transfer data. -/
noncomputable def r1510 : CheckedMaskMove where
  level := 5
  source := 1592794
  destination := 48822
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1511 in the degree transfer data. -/
noncomputable def r1511 : CheckedMaskMove where
  level := 5
  source := 1707482
  destination := 48826
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1512 in the degree transfer data. -/
noncomputable def r1512 : CheckedMaskMove where
  level := 5
  source := 1723866
  destination := 48830
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1513 in the degree transfer data. -/
noncomputable def r1513 : CheckedMaskMove where
  level := 5
  source := 18906
  destination := 6827
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1514 in the degree transfer data. -/
noncomputable def r1514 : CheckedMaskMove where
  level := 5
  source := 149978
  destination := 39666
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1515 in the degree transfer data. -/
noncomputable def r1515 : CheckedMaskMove where
  level := 5
  source := 543194
  destination := 42222
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1516 in the degree transfer data. -/
noncomputable def r1516 : CheckedMaskMove where
  level := 5
  source := 674266
  destination := 48052
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1517 in the degree transfer data. -/
noncomputable def r1517 : CheckedMaskMove where
  level := 5
  source := 1067482
  destination := 44341
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1518 in the degree transfer data. -/
noncomputable def r1518 : CheckedMaskMove where
  level := 5
  source := 1198554
  destination := 48564
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1519 in the degree transfer data. -/
noncomputable def r1519 : CheckedMaskMove where
  level := 5
  source := 1591770
  destination := 48820
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1520 in the degree transfer data. -/
noncomputable def r1520 : CheckedMaskMove where
  level := 5
  source := 1722842
  destination := 48828
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1521 in the degree transfer data. -/
noncomputable def r1521 : CheckedMaskMove where
  level := 5
  source := 133594
  destination := 6892
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1522 in the degree transfer data. -/
noncomputable def r1522 : CheckedMaskMove where
  level := 5
  source := 657882
  destination := 43892
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1523 in the degree transfer data. -/
noncomputable def r1523 : CheckedMaskMove where
  level := 5
  source := 1182170
  destination := 44472
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1524 in the degree transfer data. -/
noncomputable def r1524 : CheckedMaskMove where
  level := 5
  source := 1706458
  destination := 48824
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1525 in the degree transfer data. -/
noncomputable def r1525 : CheckedMaskMove where
  level := 5
  source := 526810
  destination := 39525
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1526 in the degree transfer data. -/
noncomputable def r1526 : CheckedMaskMove where
  level := 5
  source := 1575386
  destination := 48692
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1527 in the degree transfer data. -/
noncomputable def r1527 : CheckedMaskMove where
  level := 5
  source := 1051098
  destination := 42220
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1528 in the degree transfer data. -/
noncomputable def r1528 : CheckedMaskMove where
  level := 5
  source := 133626
  destination := 6908
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1529 in the degree transfer data. -/
noncomputable def r1529 : CheckedMaskMove where
  level := 5
  source := 657914
  destination := 43900
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1530 in the degree transfer data. -/
noncomputable def r1530 : CheckedMaskMove where
  level := 5
  source := 658906
  destination := 44024
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1531 in the degree transfer data. -/
noncomputable def r1531 : CheckedMaskMove where
  level := 5
  source := 1199578
  destination := 48628
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1532 in the degree transfer data. -/
noncomputable def r1532 : CheckedMaskMove where
  level := 5
  source := 1198554
  destination := 48564
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1533 in the degree transfer data. -/
noncomputable def r1533 : CheckedMaskMove where
  level := 5
  source := 1052154
  destination := 42486
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1534 in the degree transfer data. -/
noncomputable def r1534 : CheckedMaskMove where
  level := 5
  source := 1068538
  destination := 44534
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1535 in the degree transfer data. -/
noncomputable def r1535 : CheckedMaskMove where
  level := 5
  source := 1575386
  destination := 48692
  witness := ⟨#[5, 3, 2, 4, 0, 1, 6], #[4, 5, 2, 1, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1536 in the degree transfer data. -/
noncomputable def r1536 : CheckedMaskMove where
  level := 5
  source := 527834
  destination := 41958
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1537 in the degree transfer data. -/
noncomputable def r1537 : CheckedMaskMove where
  level := 5
  source := 526810
  destination := 39525
  witness := ⟨#[1, 3, 2, 4, 0, 5, 6], #[4, 0, 2, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1538 in the degree transfer data. -/
noncomputable def r1538 : CheckedMaskMove where
  level := 4
  source := 10941
  destination := 5949
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1539 in the degree transfer data. -/
noncomputable def r1539 : CheckedMaskMove where
  level := 4
  source := 2749
  destination := 958
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1540 in the degree transfer data. -/
noncomputable def r1540 : CheckedMaskMove where
  level := 5
  source := 1706490
  destination := 48825
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1541 in the degree transfer data. -/
noncomputable def r1541 : CheckedMaskMove where
  level := 5
  source := 1706458
  destination := 48824
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1542 in the degree transfer data. -/
noncomputable def r1542 : CheckedMaskMove where
  level := 4
  source := 11181
  destination := 5949
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1543 in the degree transfer data. -/
noncomputable def r1543 : CheckedMaskMove where
  level := 4
  source := 9133
  destination := 958
  witness := ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1544 in the degree transfer data. -/
noncomputable def r1544 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[5, 1, 4, 0, 2, 3], #[3, 1, 4, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1545 in the degree transfer data. -/
noncomputable def r1545 : CheckedMaskMove where
  level := 4
  source := 27309
  destination := 7100
  witness := ⟨#[4, 0, 5, 1, 3, 2], #[1, 3, 5, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1546 in the degree transfer data. -/
noncomputable def r1546 : CheckedMaskMove where
  level := 4
  source := 763
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1547 in the degree transfer data. -/
noncomputable def r1547 : CheckedMaskMove where
  level := 5
  source := 2555
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1548 in the degree transfer data. -/
noncomputable def r1548 : CheckedMaskMove where
  level := 5
  source := 3579
  destination := 3067
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1549 in the degree transfer data. -/
noncomputable def r1549 : CheckedMaskMove where
  level := 5
  source := 18939
  destination := 6907
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1550 in the degree transfer data. -/
noncomputable def r1550 : CheckedMaskMove where
  level := 5
  source := 19963
  destination := 7159
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1551 in the degree transfer data. -/
noncomputable def r1551 : CheckedMaskMove where
  level := 5
  source := 133627
  destination := 6909
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1552 in the degree transfer data. -/
noncomputable def r1552 : CheckedMaskMove where
  level := 5
  source := 134651
  destination := 7165
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1553 in the degree transfer data. -/
noncomputable def r1553 : CheckedMaskMove where
  level := 5
  source := 150011
  destination := 39675
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1554 in the degree transfer data. -/
noncomputable def r1554 : CheckedMaskMove where
  level := 5
  source := 151035
  destination := 39927
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1555 in the degree transfer data. -/
noncomputable def r1555 : CheckedMaskMove where
  level := 5
  source := 526843
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1556 in the degree transfer data. -/
noncomputable def r1556 : CheckedMaskMove where
  level := 5
  source := 527867
  destination := 41967
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1557 in the degree transfer data. -/
noncomputable def r1557 : CheckedMaskMove where
  level := 5
  source := 543227
  destination := 43887
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1558 in the degree transfer data. -/
noncomputable def r1558 : CheckedMaskMove where
  level := 5
  source := 544251
  destination := 44015
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1559 in the degree transfer data. -/
noncomputable def r1559 : CheckedMaskMove where
  level := 5
  source := 657915
  destination := 43901
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1560 in the degree transfer data. -/
noncomputable def r1560 : CheckedMaskMove where
  level := 5
  source := 658939
  destination := 44027
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1561 in the degree transfer data. -/
noncomputable def r1561 : CheckedMaskMove where
  level := 5
  source := 674299
  destination := 48055
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1562 in the degree transfer data. -/
noncomputable def r1562 : CheckedMaskMove where
  level := 5
  source := 675323
  destination := 48119
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1563 in the degree transfer data. -/
noncomputable def r1563 : CheckedMaskMove where
  level := 5
  source := 1051131
  destination := 42423
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1564 in the degree transfer data. -/
noncomputable def r1564 : CheckedMaskMove where
  level := 5
  source := 1052155
  destination := 42487
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1565 in the degree transfer data. -/
noncomputable def r1565 : CheckedMaskMove where
  level := 5
  source := 1067515
  destination := 44471
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1566 in the degree transfer data. -/
noncomputable def r1566 : CheckedMaskMove where
  level := 5
  source := 1068539
  destination := 44535
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1567 in the degree transfer data. -/
noncomputable def r1567 : CheckedMaskMove where
  level := 5
  source := 1182203
  destination := 44475
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1568 in the degree transfer data. -/
noncomputable def r1568 : CheckedMaskMove where
  level := 5
  source := 1183227
  destination := 44539
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1569 in the degree transfer data. -/
noncomputable def r1569 : CheckedMaskMove where
  level := 5
  source := 1198587
  destination := 48567
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1570 in the degree transfer data. -/
noncomputable def r1570 : CheckedMaskMove where
  level := 5
  source := 1199611
  destination := 48631
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1571 in the degree transfer data. -/
noncomputable def r1571 : CheckedMaskMove where
  level := 5
  source := 1575419
  destination := 48695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1572 in the degree transfer data. -/
noncomputable def r1572 : CheckedMaskMove where
  level := 5
  source := 1576443
  destination := 48759
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1573 in the degree transfer data. -/
noncomputable def r1573 : CheckedMaskMove where
  level := 5
  source := 1591803
  destination := 48823
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1574 in the degree transfer data. -/
noncomputable def r1574 : CheckedMaskMove where
  level := 5
  source := 1592827
  destination := 48887
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1575 in the degree transfer data. -/
noncomputable def r1575 : CheckedMaskMove where
  level := 5
  source := 1706491
  destination := 48827
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1576 in the degree transfer data. -/
noncomputable def r1576 : CheckedMaskMove where
  level := 5
  source := 1707515
  destination := 48891
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1577 in the degree transfer data. -/
noncomputable def r1577 : CheckedMaskMove where
  level := 5
  source := 1722875
  destination := 48893
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1578 in the degree transfer data. -/
noncomputable def r1578 : CheckedMaskMove where
  level := 5
  source := 1723899
  destination := 48895
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1579 in the degree transfer data. -/
noncomputable def r1579 : CheckedMaskMove where
  level := 5
  source := 3547
  destination := 2927
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1580 in the degree transfer data. -/
noncomputable def r1580 : CheckedMaskMove where
  level := 5
  source := 19931
  destination := 7155
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1581 in the degree transfer data. -/
noncomputable def r1581 : CheckedMaskMove where
  level := 5
  source := 134619
  destination := 7157
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1582 in the degree transfer data. -/
noncomputable def r1582 : CheckedMaskMove where
  level := 5
  source := 151003
  destination := 39923
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1583 in the degree transfer data. -/
noncomputable def r1583 : CheckedMaskMove where
  level := 5
  source := 527835
  destination := 41959
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1584 in the degree transfer data. -/
noncomputable def r1584 : CheckedMaskMove where
  level := 5
  source := 544219
  destination := 44011
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1585 in the degree transfer data. -/
noncomputable def r1585 : CheckedMaskMove where
  level := 5
  source := 658907
  destination := 44025
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1586 in the degree transfer data. -/
noncomputable def r1586 : CheckedMaskMove where
  level := 5
  source := 675291
  destination := 48117
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1587 in the degree transfer data. -/
noncomputable def r1587 : CheckedMaskMove where
  level := 5
  source := 1052123
  destination := 42235
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1588 in the degree transfer data. -/
noncomputable def r1588 : CheckedMaskMove where
  level := 5
  source := 1068507
  destination := 44407
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1589 in the degree transfer data. -/
noncomputable def r1589 : CheckedMaskMove where
  level := 5
  source := 1183195
  destination := 44537
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1590 in the degree transfer data. -/
noncomputable def r1590 : CheckedMaskMove where
  level := 5
  source := 1199579
  destination := 48629
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1591 in the degree transfer data. -/
noncomputable def r1591 : CheckedMaskMove where
  level := 5
  source := 1576411
  destination := 48758
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1592 in the degree transfer data. -/
noncomputable def r1592 : CheckedMaskMove where
  level := 5
  source := 1592795
  destination := 48886
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1593 in the degree transfer data. -/
noncomputable def r1593 : CheckedMaskMove where
  level := 5
  source := 1707483
  destination := 48890
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1594 in the degree transfer data. -/
noncomputable def r1594 : CheckedMaskMove where
  level := 5
  source := 1723867
  destination := 48894
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1595 in the degree transfer data. -/
noncomputable def r1595 : CheckedMaskMove where
  level := 5
  source := 18907
  destination := 6891
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1596 in the degree transfer data. -/
noncomputable def r1596 : CheckedMaskMove where
  level := 5
  source := 149979
  destination := 39667
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1597 in the degree transfer data. -/
noncomputable def r1597 : CheckedMaskMove where
  level := 5
  source := 543195
  destination := 43879
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1598 in the degree transfer data. -/
noncomputable def r1598 : CheckedMaskMove where
  level := 5
  source := 674267
  destination := 48053
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1599 in the degree transfer data. -/
noncomputable def r1599 : CheckedMaskMove where
  level := 5
  source := 1067483
  destination := 44403
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.DegreeTransfer.R004
