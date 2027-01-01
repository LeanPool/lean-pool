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
namespace EN.Certificate.DegreeTransfer.P004

/-- The checked relabeling at position 1280 in the degree row witness data. -/
noncomputable def m1280 : CheckedMaskMove where
  level := 5
  source := 1573919
  destination := 510
  witness := ⟨#[0, 2, 5, 6, 3, 4, 1], #[0, 6, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1281 in the degree row witness data. -/
noncomputable def m1281 : CheckedMaskMove where
  level := 5
  source := 1590303
  destination := 1022
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1282 in the degree row witness data. -/
noncomputable def m1282 : CheckedMaskMove where
  level := 5
  source := 1704991
  destination := 1022
  witness := ⟨#[0, 2, 6, 3, 4, 5, 1], #[0, 6, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1283 in the degree row witness data. -/
noncomputable def m1283 : CheckedMaskMove where
  level := 5
  source := 1721375
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1284 in the degree row witness data. -/
noncomputable def m1284 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1285 in the degree row witness data. -/
noncomputable def m1285 : CheckedMaskMove where
  level := 5
  source := 16415
  destination := 125
  witness := ⟨#[0, 3, 1, 4, 5, 6, 2], #[0, 2, 6, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1286 in the degree row witness data. -/
noncomputable def m1286 : CheckedMaskMove where
  level := 5
  source := 147487
  destination := 254
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1287 in the degree row witness data. -/
noncomputable def m1287 : CheckedMaskMove where
  level := 5
  source := 540703
  destination := 254
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1288 in the degree row witness data. -/
noncomputable def m1288 : CheckedMaskMove where
  level := 5
  source := 671775
  destination := 510
  witness := ⟨#[0, 5, 2, 3, 4, 6, 1], #[0, 6, 2, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1289 in the degree row witness data. -/
noncomputable def m1289 : CheckedMaskMove where
  level := 5
  source := 1064991
  destination := 254
  witness := ⟨#[0, 4, 2, 5, 6, 3, 1], #[0, 6, 2, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1290 in the degree row witness data. -/
noncomputable def m1290 : CheckedMaskMove where
  level := 5
  source := 1196063
  destination := 510
  witness := ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1291 in the degree row witness data. -/
noncomputable def m1291 : CheckedMaskMove where
  level := 5
  source := 1589279
  destination := 510
  witness := ⟨#[0, 5, 2, 6, 3, 4, 1], #[0, 6, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1292 in the degree row witness data. -/
noncomputable def m1292 : CheckedMaskMove where
  level := 5
  source := 1720351
  destination := 1022
  witness := ⟨#[0, 6, 2, 3, 4, 5, 1], #[0, 6, 2, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1293 in the degree row witness data. -/
noncomputable def m1293 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1294 in the degree row witness data. -/
noncomputable def m1294 : CheckedMaskMove where
  level := 4
  source := 8207
  destination := 61
  witness := ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1295 in the degree row witness data. -/
noncomputable def m1295 : CheckedMaskMove where
  level := 4
  source := 24591
  destination := 126
  witness := ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1296 in the degree row witness data. -/
noncomputable def m1296 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1297 in the degree row witness data. -/
noncomputable def m1297 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1298 in the degree row witness data. -/
noncomputable def m1298 : CheckedMaskMove where
  level := 5
  source := 131103
  destination := 125
  witness := ⟨#[0, 3, 4, 1, 5, 6, 2], #[0, 3, 6, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1299 in the degree row witness data. -/
noncomputable def m1299 : CheckedMaskMove where
  level := 5
  source := 655391
  destination := 254
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1300 in the degree row witness data. -/
noncomputable def m1300 : CheckedMaskMove where
  level := 5
  source := 1179679
  destination := 254
  witness := ⟨#[0, 4, 5, 2, 6, 3, 1], #[0, 6, 3, 5, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1301 in the degree row witness data. -/
noncomputable def m1301 : CheckedMaskMove where
  level := 5
  source := 1703967
  destination := 510
  witness := ⟨#[0, 5, 6, 2, 3, 4, 1], #[0, 6, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1302 in the degree row witness data. -/
noncomputable def m1302 : CheckedMaskMove where
  level := 4
  source := 10285
  destination := 700
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1303 in the degree row witness data. -/
noncomputable def m1303 : CheckedMaskMove where
  level := 4
  source := 18477
  destination := 700
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1304 in the degree row witness data. -/
noncomputable def m1304 : CheckedMaskMove where
  level := 5
  source := 125
  destination := 125
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1305 in the degree row witness data. -/
noncomputable def m1305 : CheckedMaskMove where
  level := 5
  source := 1149
  destination := 251
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1306 in the degree row witness data. -/
noncomputable def m1306 : CheckedMaskMove where
  level := 5
  source := 16509
  destination := 254
  witness := ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1307 in the degree row witness data. -/
noncomputable def m1307 : CheckedMaskMove where
  level := 5
  source := 17533
  destination := 2299
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1308 in the degree row witness data. -/
noncomputable def m1308 : CheckedMaskMove where
  level := 5
  source := 131197
  destination := 2359
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1309 in the degree row witness data. -/
noncomputable def m1309 : CheckedMaskMove where
  level := 5
  source := 132221
  destination := 2423
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1310 in the degree row witness data. -/
noncomputable def m1310 : CheckedMaskMove where
  level := 5
  source := 147581
  destination := 2429
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1311 in the degree row witness data. -/
noncomputable def m1311 : CheckedMaskMove where
  level := 5
  source := 148605
  destination := 2555
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1312 in the degree row witness data. -/
noncomputable def m1312 : CheckedMaskMove where
  level := 5
  source := 524413
  destination := 2359
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1313 in the degree row witness data. -/
noncomputable def m1313 : CheckedMaskMove where
  level := 5
  source := 525437
  destination := 2423
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1314 in the degree row witness data. -/
noncomputable def m1314 : CheckedMaskMove where
  level := 5
  source := 540797
  destination := 2429
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1315 in the degree row witness data. -/
noncomputable def m1315 : CheckedMaskMove where
  level := 5
  source := 541821
  destination := 2555
  witness := ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1316 in the degree row witness data. -/
noncomputable def m1316 : CheckedMaskMove where
  level := 5
  source := 655485
  destination := 2875
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1317 in the degree row witness data. -/
noncomputable def m1317 : CheckedMaskMove where
  level := 5
  source := 656509
  destination := 2939
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1318 in the degree row witness data. -/
noncomputable def m1318 : CheckedMaskMove where
  level := 5
  source := 671869
  destination := 2941
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1319 in the degree row witness data. -/
noncomputable def m1319 : CheckedMaskMove where
  level := 5
  source := 672893
  destination := 3067
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1320 in the degree row witness data. -/
noncomputable def m1320 : CheckedMaskMove where
  level := 5
  source := 1048701
  destination := 2359
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1321 in the degree row witness data. -/
noncomputable def m1321 : CheckedMaskMove where
  level := 5
  source := 1049725
  destination := 2423
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1322 in the degree row witness data. -/
noncomputable def m1322 : CheckedMaskMove where
  level := 5
  source := 1065085
  destination := 2429
  witness := ⟨#[0, 3, 2, 5, 6, 4, 1], #[0, 6, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1323 in the degree row witness data. -/
noncomputable def m1323 : CheckedMaskMove where
  level := 5
  source := 1066109
  destination := 2555
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1324 in the degree row witness data. -/
noncomputable def m1324 : CheckedMaskMove where
  level := 5
  source := 1179773
  destination := 2875
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1325 in the degree row witness data. -/
noncomputable def m1325 : CheckedMaskMove where
  level := 5
  source := 1180797
  destination := 2939
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1326 in the degree row witness data. -/
noncomputable def m1326 : CheckedMaskMove where
  level := 5
  source := 1196157
  destination := 2941
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1327 in the degree row witness data. -/
noncomputable def m1327 : CheckedMaskMove where
  level := 5
  source := 1197181
  destination := 3067
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1328 in the degree row witness data. -/
noncomputable def m1328 : CheckedMaskMove where
  level := 5
  source := 1572989
  destination := 2875
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1329 in the degree row witness data. -/
noncomputable def m1329 : CheckedMaskMove where
  level := 5
  source := 1574013
  destination := 2939
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1330 in the degree row witness data. -/
noncomputable def m1330 : CheckedMaskMove where
  level := 5
  source := 1589373
  destination := 2941
  witness := ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1331 in the degree row witness data. -/
noncomputable def m1331 : CheckedMaskMove where
  level := 5
  source := 1590397
  destination := 3067
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1332 in the degree row witness data. -/
noncomputable def m1332 : CheckedMaskMove where
  level := 5
  source := 1704061
  destination := 3899
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1333 in the degree row witness data. -/
noncomputable def m1333 : CheckedMaskMove where
  level := 5
  source := 1705085
  destination := 3963
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1334 in the degree row witness data. -/
noncomputable def m1334 : CheckedMaskMove where
  level := 5
  source := 1720445
  destination := 3965
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1335 in the degree row witness data. -/
noncomputable def m1335 : CheckedMaskMove where
  level := 5
  source := 1721469
  destination := 3967
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1336 in the degree row witness data. -/
noncomputable def m1336 : CheckedMaskMove where
  level := 5
  source := 1117
  destination := 249
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1337 in the degree row witness data. -/
noncomputable def m1337 : CheckedMaskMove where
  level := 5
  source := 17501
  destination := 2297
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1338 in the degree row witness data. -/
noncomputable def m1338 : CheckedMaskMove where
  level := 5
  source := 132189
  destination := 2421
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1339 in the degree row witness data. -/
noncomputable def m1339 : CheckedMaskMove where
  level := 5
  source := 148573
  destination := 2554
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1340 in the degree row witness data. -/
noncomputable def m1340 : CheckedMaskMove where
  level := 5
  source := 525405
  destination := 2421
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1341 in the degree row witness data. -/
noncomputable def m1341 : CheckedMaskMove where
  level := 5
  source := 541789
  destination := 2554
  witness := ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1342 in the degree row witness data. -/
noncomputable def m1342 : CheckedMaskMove where
  level := 5
  source := 656477
  destination := 2938
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1343 in the degree row witness data. -/
noncomputable def m1343 : CheckedMaskMove where
  level := 5
  source := 672861
  destination := 3066
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1344 in the degree row witness data. -/
noncomputable def m1344 : CheckedMaskMove where
  level := 5
  source := 1049693
  destination := 2421
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1345 in the degree row witness data. -/
noncomputable def m1345 : CheckedMaskMove where
  level := 5
  source := 1066077
  destination := 2554
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1346 in the degree row witness data. -/
noncomputable def m1346 : CheckedMaskMove where
  level := 5
  source := 1180765
  destination := 2938
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1347 in the degree row witness data. -/
noncomputable def m1347 : CheckedMaskMove where
  level := 5
  source := 1197149
  destination := 3066
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1348 in the degree row witness data. -/
noncomputable def m1348 : CheckedMaskMove where
  level := 5
  source := 1573981
  destination := 2938
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1349 in the degree row witness data. -/
noncomputable def m1349 : CheckedMaskMove where
  level := 5
  source := 1590365
  destination := 3066
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1350 in the degree row witness data. -/
noncomputable def m1350 : CheckedMaskMove where
  level := 5
  source := 1705053
  destination := 3962
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1351 in the degree row witness data. -/
noncomputable def m1351 : CheckedMaskMove where
  level := 5
  source := 1721437
  destination := 3966
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1352 in the degree row witness data. -/
noncomputable def m1352 : CheckedMaskMove where
  level := 5
  source := 16477
  destination := 250
  witness := ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1353 in the degree row witness data. -/
noncomputable def m1353 : CheckedMaskMove where
  level := 5
  source := 147549
  destination := 2428
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1354 in the degree row witness data. -/
noncomputable def m1354 : CheckedMaskMove where
  level := 5
  source := 540765
  destination := 2428
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1355 in the degree row witness data. -/
noncomputable def m1355 : CheckedMaskMove where
  level := 5
  source := 671837
  destination := 2940
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1356 in the degree row witness data. -/
noncomputable def m1356 : CheckedMaskMove where
  level := 5
  source := 1065053
  destination := 2428
  witness := ⟨#[0, 3, 2, 5, 6, 4, 1], #[0, 6, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1357 in the degree row witness data. -/
noncomputable def m1357 : CheckedMaskMove where
  level := 5
  source := 1196125
  destination := 2940
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1358 in the degree row witness data. -/
noncomputable def m1358 : CheckedMaskMove where
  level := 5
  source := 1589341
  destination := 2940
  witness := ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1359 in the degree row witness data. -/
noncomputable def m1359 : CheckedMaskMove where
  level := 5
  source := 1720413
  destination := 3964
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1360 in the degree row witness data. -/
noncomputable def m1360 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1361 in the degree row witness data. -/
noncomputable def m1361 : CheckedMaskMove where
  level := 5
  source := 131165
  destination := 2355
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1362 in the degree row witness data. -/
noncomputable def m1362 : CheckedMaskMove where
  level := 5
  source := 655453
  destination := 2874
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1363 in the degree row witness data. -/
noncomputable def m1363 : CheckedMaskMove where
  level := 5
  source := 1179741
  destination := 2874
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1364 in the degree row witness data. -/
noncomputable def m1364 : CheckedMaskMove where
  level := 5
  source := 1704029
  destination := 3898
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1365 in the degree row witness data. -/
noncomputable def m1365 : CheckedMaskMove where
  level := 5
  source := 147549
  destination := 2428
  witness := ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1366 in the degree row witness data. -/
noncomputable def m1366 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1367 in the degree row witness data. -/
noncomputable def m1367 : CheckedMaskMove where
  level := 5
  source := 524381
  destination := 2355
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1368 in the degree row witness data. -/
noncomputable def m1368 : CheckedMaskMove where
  level := 5
  source := 1572957
  destination := 2874
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1369 in the degree row witness data. -/
noncomputable def m1369 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1370 in the degree row witness data. -/
noncomputable def m1370 : CheckedMaskMove where
  level := 4
  source := 16415
  destination := 63
  witness := ⟨#[0, 3, 4, 5, 2, 1], #[0, 5, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1371 in the degree row witness data. -/
noncomputable def m1371 : CheckedMaskMove where
  level := 4
  source := 16399
  destination := 61
  witness := ⟨#[0, 3, 4, 5, 1, 2], #[0, 4, 5, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1372 in the degree row witness data. -/
noncomputable def m1372 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1373 in the degree row witness data. -/
noncomputable def m1373 : CheckedMaskMove where
  level := 5
  source := 540765
  destination := 2428
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1374 in the degree row witness data. -/
noncomputable def m1374 : CheckedMaskMove where
  level := 5
  source := 1065053
  destination := 2428
  witness := ⟨#[0, 4, 1, 5, 6, 3, 2], #[0, 2, 6, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1375 in the degree row witness data. -/
noncomputable def m1375 : CheckedMaskMove where
  level := 5
  source := 131165
  destination := 2355
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1376 in the degree row witness data. -/
noncomputable def m1376 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1377 in the degree row witness data. -/
noncomputable def m1377 : CheckedMaskMove where
  level := 5
  source := 1048669
  destination := 2355
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1378 in the degree row witness data. -/
noncomputable def m1378 : CheckedMaskMove where
  level := 4
  source := 24893
  destination := 955
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1379 in the degree row witness data. -/
noncomputable def m1379 : CheckedMaskMove where
  level := 4
  source := 26685
  destination := 957
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1380 in the degree row witness data. -/
noncomputable def m1380 : CheckedMaskMove where
  level := 4
  source := 24877
  destination := 954
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1381 in the degree row witness data. -/
noncomputable def m1381 : CheckedMaskMove where
  level := 4
  source := 26669
  destination := 956
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1382 in the degree row witness data. -/
noncomputable def m1382 : CheckedMaskMove where
  level := 5
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1383 in the degree row witness data. -/
noncomputable def m1383 : CheckedMaskMove where
  level := 5
  source := 1151
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1384 in the degree row witness data. -/
noncomputable def m1384 : CheckedMaskMove where
  level := 5
  source := 16511
  destination := 255
  witness := ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1385 in the degree row witness data. -/
noncomputable def m1385 : CheckedMaskMove where
  level := 5
  source := 17535
  destination := 2303
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1386 in the degree row witness data. -/
noncomputable def m1386 : CheckedMaskMove where
  level := 5
  source := 131199
  destination := 2367
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1387 in the degree row witness data. -/
noncomputable def m1387 : CheckedMaskMove where
  level := 5
  source := 132223
  destination := 2431
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1388 in the degree row witness data. -/
noncomputable def m1388 : CheckedMaskMove where
  level := 5
  source := 147583
  destination := 2431
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1389 in the degree row witness data. -/
noncomputable def m1389 : CheckedMaskMove where
  level := 5
  source := 148607
  destination := 2559
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1390 in the degree row witness data. -/
noncomputable def m1390 : CheckedMaskMove where
  level := 5
  source := 524415
  destination := 2367
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1391 in the degree row witness data. -/
noncomputable def m1391 : CheckedMaskMove where
  level := 5
  source := 525439
  destination := 2431
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1392 in the degree row witness data. -/
noncomputable def m1392 : CheckedMaskMove where
  level := 5
  source := 540799
  destination := 2431
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1393 in the degree row witness data. -/
noncomputable def m1393 : CheckedMaskMove where
  level := 5
  source := 541823
  destination := 2559
  witness := ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1394 in the degree row witness data. -/
noncomputable def m1394 : CheckedMaskMove where
  level := 5
  source := 655487
  destination := 2879
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1395 in the degree row witness data. -/
noncomputable def m1395 : CheckedMaskMove where
  level := 5
  source := 656511
  destination := 2943
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1396 in the degree row witness data. -/
noncomputable def m1396 : CheckedMaskMove where
  level := 5
  source := 671871
  destination := 2943
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1397 in the degree row witness data. -/
noncomputable def m1397 : CheckedMaskMove where
  level := 5
  source := 672895
  destination := 3071
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1398 in the degree row witness data. -/
noncomputable def m1398 : CheckedMaskMove where
  level := 5
  source := 1048703
  destination := 2367
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1399 in the degree row witness data. -/
noncomputable def m1399 : CheckedMaskMove where
  level := 5
  source := 1049727
  destination := 2431
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1400 in the degree row witness data. -/
noncomputable def m1400 : CheckedMaskMove where
  level := 5
  source := 1065087
  destination := 2431
  witness := ⟨#[0, 3, 2, 5, 6, 4, 1], #[0, 6, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1401 in the degree row witness data. -/
noncomputable def m1401 : CheckedMaskMove where
  level := 5
  source := 1066111
  destination := 2559
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1402 in the degree row witness data. -/
noncomputable def m1402 : CheckedMaskMove where
  level := 5
  source := 1179775
  destination := 2879
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1403 in the degree row witness data. -/
noncomputable def m1403 : CheckedMaskMove where
  level := 5
  source := 1180799
  destination := 2943
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1404 in the degree row witness data. -/
noncomputable def m1404 : CheckedMaskMove where
  level := 5
  source := 1196159
  destination := 2943
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1405 in the degree row witness data. -/
noncomputable def m1405 : CheckedMaskMove where
  level := 5
  source := 1197183
  destination := 3071
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1406 in the degree row witness data. -/
noncomputable def m1406 : CheckedMaskMove where
  level := 5
  source := 1572991
  destination := 2879
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1407 in the degree row witness data. -/
noncomputable def m1407 : CheckedMaskMove where
  level := 5
  source := 1574015
  destination := 2943
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1408 in the degree row witness data. -/
noncomputable def m1408 : CheckedMaskMove where
  level := 5
  source := 1589375
  destination := 2943
  witness := ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1409 in the degree row witness data. -/
noncomputable def m1409 : CheckedMaskMove where
  level := 5
  source := 1590399
  destination := 3071
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1410 in the degree row witness data. -/
noncomputable def m1410 : CheckedMaskMove where
  level := 5
  source := 1704063
  destination := 3903
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1411 in the degree row witness data. -/
noncomputable def m1411 : CheckedMaskMove where
  level := 5
  source := 1705087
  destination := 3967
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1412 in the degree row witness data. -/
noncomputable def m1412 : CheckedMaskMove where
  level := 5
  source := 1720447
  destination := 3967
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1413 in the degree row witness data. -/
noncomputable def m1413 : CheckedMaskMove where
  level := 5
  source := 1721471
  destination := 4095
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1414 in the degree row witness data. -/
noncomputable def m1414 : CheckedMaskMove where
  level := 5
  source := 1119
  destination := 251
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1415 in the degree row witness data. -/
noncomputable def m1415 : CheckedMaskMove where
  level := 5
  source := 17503
  destination := 2299
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1416 in the degree row witness data. -/
noncomputable def m1416 : CheckedMaskMove where
  level := 5
  source := 132191
  destination := 2429
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1417 in the degree row witness data. -/
noncomputable def m1417 : CheckedMaskMove where
  level := 5
  source := 148575
  destination := 2558
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1418 in the degree row witness data. -/
noncomputable def m1418 : CheckedMaskMove where
  level := 5
  source := 525407
  destination := 2429
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1419 in the degree row witness data. -/
noncomputable def m1419 : CheckedMaskMove where
  level := 5
  source := 541791
  destination := 2558
  witness := ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1420 in the degree row witness data. -/
noncomputable def m1420 : CheckedMaskMove where
  level := 5
  source := 656479
  destination := 2942
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1421 in the degree row witness data. -/
noncomputable def m1421 : CheckedMaskMove where
  level := 5
  source := 672863
  destination := 3070
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1422 in the degree row witness data. -/
noncomputable def m1422 : CheckedMaskMove where
  level := 5
  source := 1049695
  destination := 2429
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1423 in the degree row witness data. -/
noncomputable def m1423 : CheckedMaskMove where
  level := 5
  source := 1066079
  destination := 2558
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1424 in the degree row witness data. -/
noncomputable def m1424 : CheckedMaskMove where
  level := 5
  source := 1180767
  destination := 2942
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1425 in the degree row witness data. -/
noncomputable def m1425 : CheckedMaskMove where
  level := 5
  source := 1197151
  destination := 3070
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1426 in the degree row witness data. -/
noncomputable def m1426 : CheckedMaskMove where
  level := 5
  source := 1573983
  destination := 2942
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1427 in the degree row witness data. -/
noncomputable def m1427 : CheckedMaskMove where
  level := 5
  source := 1590367
  destination := 3070
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1428 in the degree row witness data. -/
noncomputable def m1428 : CheckedMaskMove where
  level := 5
  source := 1705055
  destination := 3966
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1429 in the degree row witness data. -/
noncomputable def m1429 : CheckedMaskMove where
  level := 5
  source := 1721439
  destination := 4094
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1430 in the degree row witness data. -/
noncomputable def m1430 : CheckedMaskMove where
  level := 5
  source := 16479
  destination := 251
  witness := ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1431 in the degree row witness data. -/
noncomputable def m1431 : CheckedMaskMove where
  level := 5
  source := 147551
  destination := 2429
  witness := ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1432 in the degree row witness data. -/
noncomputable def m1432 : CheckedMaskMove where
  level := 5
  source := 540767
  destination := 2429
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1433 in the degree row witness data. -/
noncomputable def m1433 : CheckedMaskMove where
  level := 5
  source := 671839
  destination := 2942
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1434 in the degree row witness data. -/
noncomputable def m1434 : CheckedMaskMove where
  level := 5
  source := 1065055
  destination := 2429
  witness := ⟨#[0, 4, 1, 5, 6, 3, 2], #[0, 2, 6, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1435 in the degree row witness data. -/
noncomputable def m1435 : CheckedMaskMove where
  level := 5
  source := 1196127
  destination := 2942
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1436 in the degree row witness data. -/
noncomputable def m1436 : CheckedMaskMove where
  level := 5
  source := 1589343
  destination := 2942
  witness := ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1437 in the degree row witness data. -/
noncomputable def m1437 : CheckedMaskMove where
  level := 5
  source := 1720415
  destination := 3966
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1438 in the degree row witness data. -/
noncomputable def m1438 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1439 in the degree row witness data. -/
noncomputable def m1439 : CheckedMaskMove where
  level := 5
  source := 131167
  destination := 2359
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1440 in the degree row witness data. -/
noncomputable def m1440 : CheckedMaskMove where
  level := 5
  source := 655455
  destination := 2878
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1441 in the degree row witness data. -/
noncomputable def m1441 : CheckedMaskMove where
  level := 5
  source := 1179743
  destination := 2878
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1442 in the degree row witness data. -/
noncomputable def m1442 : CheckedMaskMove where
  level := 5
  source := 1704031
  destination := 3902
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1443 in the degree row witness data. -/
noncomputable def m1443 : CheckedMaskMove where
  level := 5
  source := 147583
  destination := 2431
  witness := ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1444 in the degree row witness data. -/
noncomputable def m1444 : CheckedMaskMove where
  level := 5
  source := 540799
  destination := 2431
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1445 in the degree row witness data. -/
noncomputable def m1445 : CheckedMaskMove where
  level := 5
  source := 1065087
  destination := 2431
  witness := ⟨#[0, 4, 1, 5, 6, 3, 2], #[0, 2, 6, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1446 in the degree row witness data. -/
noncomputable def m1446 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1447 in the degree row witness data. -/
noncomputable def m1447 : CheckedMaskMove where
  level := 5
  source := 131199
  destination := 2367
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1448 in the degree row witness data. -/
noncomputable def m1448 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1449 in the degree row witness data. -/
noncomputable def m1449 : CheckedMaskMove where
  level := 5
  source := 524383
  destination := 2359
  witness := ⟨#[0, 2, 3, 5, 1, 6, 4], #[0, 4, 1, 2, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1450 in the degree row witness data. -/
noncomputable def m1450 : CheckedMaskMove where
  level := 5
  source := 1572959
  destination := 2878
  witness := ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1451 in the degree row witness data. -/
noncomputable def m1451 : CheckedMaskMove where
  level := 5
  source := 524415
  destination := 2367
  witness := ⟨#[0, 2, 3, 5, 1, 6, 4], #[0, 4, 1, 2, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1452 in the degree row witness data. -/
noncomputable def m1452 : CheckedMaskMove where
  level := 5
  source := 1048703
  destination := 2367
  witness := ⟨#[0, 2, 3, 5, 6, 1, 4], #[0, 5, 1, 2, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1453 in the degree row witness data. -/
noncomputable def m1453 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1454 in the degree row witness data. -/
noncomputable def m1454 : CheckedMaskMove where
  level := 5
  source := 1048671
  destination := 2359
  witness := ⟨#[0, 2, 3, 5, 6, 1, 4], #[0, 5, 1, 2, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1455 in the degree row witness data. -/
noncomputable def m1455 : CheckedMaskMove where
  level := 4
  source := 26943
  destination := 1023
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1456 in the degree row witness data. -/
noncomputable def m1456 : CheckedMaskMove where
  level := 4
  source := 26927
  destination := 1022
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1457 in the degree row witness data. -/
noncomputable def m1457 : CheckedMaskMove where
  level := 4
  source := 121
  destination := 121
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1458 in the degree row witness data. -/
noncomputable def m1458 : CheckedMaskMove where
  level := 5
  source := 249
  destination := 249
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1459 in the degree row witness data. -/
noncomputable def m1459 : CheckedMaskMove where
  level := 5
  source := 1273
  destination := 499
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1460 in the degree row witness data. -/
noncomputable def m1460 : CheckedMaskMove where
  level := 5
  source := 16633
  destination := 2421
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1461 in the degree row witness data. -/
noncomputable def m1461 : CheckedMaskMove where
  level := 5
  source := 17657
  destination := 2547
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1462 in the degree row witness data. -/
noncomputable def m1462 : CheckedMaskMove where
  level := 5
  source := 131321
  destination := 2421
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1463 in the degree row witness data. -/
noncomputable def m1463 : CheckedMaskMove where
  level := 5
  source := 132345
  destination := 2547
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1464 in the degree row witness data. -/
noncomputable def m1464 : CheckedMaskMove where
  level := 5
  source := 147705
  destination := 6579
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1465 in the degree row witness data. -/
noncomputable def m1465 : CheckedMaskMove where
  level := 5
  source := 148729
  destination := 6643
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1466 in the degree row witness data. -/
noncomputable def m1466 : CheckedMaskMove where
  level := 5
  source := 524537
  destination := 2545
  witness := ⟨#[1, 0, 5, 6, 2, 4, 3], #[1, 0, 4, 6, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1467 in the degree row witness data. -/
noncomputable def m1467 : CheckedMaskMove where
  level := 5
  source := 525561
  destination := 2547
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1468 in the degree row witness data. -/
noncomputable def m1468 : CheckedMaskMove where
  level := 5
  source := 540921
  destination := 6827
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1469 in the degree row witness data. -/
noncomputable def m1469 : CheckedMaskMove where
  level := 5
  source := 541945
  destination := 6891
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1470 in the degree row witness data. -/
noncomputable def m1470 : CheckedMaskMove where
  level := 5
  source := 655609
  destination := 6827
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1471 in the degree row witness data. -/
noncomputable def m1471 : CheckedMaskMove where
  level := 5
  source := 656633
  destination := 6891
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1472 in the degree row witness data. -/
noncomputable def m1472 : CheckedMaskMove where
  level := 5
  source := 671993
  destination := 7091
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1473 in the degree row witness data. -/
noncomputable def m1473 : CheckedMaskMove where
  level := 5
  source := 673017
  destination := 7155
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1474 in the degree row witness data. -/
noncomputable def m1474 : CheckedMaskMove where
  level := 5
  source := 1048825
  destination := 2545
  witness := ⟨#[1, 0, 5, 6, 4, 2, 3], #[1, 0, 5, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1475 in the degree row witness data. -/
noncomputable def m1475 : CheckedMaskMove where
  level := 5
  source := 1049849
  destination := 2547
  witness := ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1476 in the degree row witness data. -/
noncomputable def m1476 : CheckedMaskMove where
  level := 5
  source := 1065209
  destination := 6827
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1477 in the degree row witness data. -/
noncomputable def m1477 : CheckedMaskMove where
  level := 5
  source := 1066233
  destination := 6891
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1478 in the degree row witness data. -/
noncomputable def m1478 : CheckedMaskMove where
  level := 5
  source := 1179897
  destination := 6827
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1479 in the degree row witness data. -/
noncomputable def m1479 : CheckedMaskMove where
  level := 5
  source := 1180921
  destination := 6891
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1480 in the degree row witness data. -/
noncomputable def m1480 : CheckedMaskMove where
  level := 5
  source := 1196281
  destination := 7091
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1481 in the degree row witness data. -/
noncomputable def m1481 : CheckedMaskMove where
  level := 5
  source := 1197305
  destination := 7155
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1482 in the degree row witness data. -/
noncomputable def m1482 : CheckedMaskMove where
  level := 5
  source := 1573113
  destination := 6641
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1483 in the degree row witness data. -/
noncomputable def m1483 : CheckedMaskMove where
  level := 5
  source := 1574137
  destination := 6643
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1484 in the degree row witness data. -/
noncomputable def m1484 : CheckedMaskMove where
  level := 5
  source := 1589497
  destination := 7154
  witness := ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1485 in the degree row witness data. -/
noncomputable def m1485 : CheckedMaskMove where
  level := 5
  source := 1590521
  destination := 7155
  witness := ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1486 in the degree row witness data. -/
noncomputable def m1486 : CheckedMaskMove where
  level := 5
  source := 1704185
  destination := 7154
  witness := ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1487 in the degree row witness data. -/
noncomputable def m1487 : CheckedMaskMove where
  level := 5
  source := 1705209
  destination := 7155
  witness := ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1488 in the degree row witness data. -/
noncomputable def m1488 : CheckedMaskMove where
  level := 5
  source := 1720569
  destination := 7805
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1489 in the degree row witness data. -/
noncomputable def m1489 : CheckedMaskMove where
  level := 5
  source := 1721593
  destination := 7807
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1490 in the degree row witness data. -/
noncomputable def m1490 : CheckedMaskMove where
  level := 4
  source := 121
  destination := 121
  witness := ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1491 in the degree row witness data. -/
noncomputable def m1491 : CheckedMaskMove where
  level := 5
  source := 16601
  destination := 2417
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1492 in the degree row witness data. -/
noncomputable def m1492 : CheckedMaskMove where
  level := 5
  source := 17625
  destination := 2545
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1493 in the degree row witness data. -/
noncomputable def m1493 : CheckedMaskMove where
  level := 5
  source := 147673
  destination := 6577
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1494 in the degree row witness data. -/
noncomputable def m1494 : CheckedMaskMove where
  level := 5
  source := 148697
  destination := 6641
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1495 in the degree row witness data. -/
noncomputable def m1495 : CheckedMaskMove where
  level := 5
  source := 540889
  destination := 6825
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1496 in the degree row witness data. -/
noncomputable def m1496 : CheckedMaskMove where
  level := 5
  source := 541913
  destination := 6827
  witness := ⟨#[1, 0, 4, 6, 3, 5, 2], #[1, 0, 6, 4, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1497 in the degree row witness data. -/
noncomputable def m1497 : CheckedMaskMove where
  level := 5
  source := 671961
  destination := 7090
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1498 in the degree row witness data. -/
noncomputable def m1498 : CheckedMaskMove where
  level := 5
  source := 672985
  destination := 7154
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1499 in the degree row witness data. -/
noncomputable def m1499 : CheckedMaskMove where
  level := 5
  source := 1065177
  destination := 6825
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1500 in the degree row witness data. -/
noncomputable def m1500 : CheckedMaskMove where
  level := 5
  source := 1066201
  destination := 6827
  witness := ⟨#[1, 0, 4, 6, 5, 3, 2], #[1, 0, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1501 in the degree row witness data. -/
noncomputable def m1501 : CheckedMaskMove where
  level := 5
  source := 1196249
  destination := 7090
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1502 in the degree row witness data. -/
noncomputable def m1502 : CheckedMaskMove where
  level := 5
  source := 1197273
  destination := 7154
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1503 in the degree row witness data. -/
noncomputable def m1503 : CheckedMaskMove where
  level := 5
  source := 1589465
  destination := 7090
  witness := ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1504 in the degree row witness data. -/
noncomputable def m1504 : CheckedMaskMove where
  level := 5
  source := 1590489
  destination := 7091
  witness := ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1505 in the degree row witness data. -/
noncomputable def m1505 : CheckedMaskMove where
  level := 5
  source := 1720537
  destination := 7804
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1506 in the degree row witness data. -/
noncomputable def m1506 : CheckedMaskMove where
  level := 5
  source := 1721561
  destination := 7805
  witness := ⟨#[2, 1, 5, 6, 3, 4, 0], #[6, 1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1507 in the degree row witness data. -/
noncomputable def m1507 : CheckedMaskMove where
  level := 4
  source := 121
  destination := 121
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1508 in the degree row witness data. -/
noncomputable def m1508 : CheckedMaskMove where
  level := 5
  source := 1241
  destination := 249
  witness := ⟨#[1, 0, 4, 5, 2, 3, 6], #[1, 0, 4, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1509 in the degree row witness data. -/
noncomputable def m1509 : CheckedMaskMove where
  level := 5
  source := 132313
  destination := 2545
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1510 in the degree row witness data. -/
noncomputable def m1510 : CheckedMaskMove where
  level := 5
  source := 525529
  destination := 2421
  witness := ⟨#[1, 0, 5, 6, 2, 4, 3], #[1, 0, 4, 6, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1511 in the degree row witness data. -/
noncomputable def m1511 : CheckedMaskMove where
  level := 5
  source := 656601
  destination := 6827
  witness := ⟨#[1, 0, 6, 4, 3, 5, 2], #[1, 0, 6, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1512 in the degree row witness data. -/
noncomputable def m1512 : CheckedMaskMove where
  level := 5
  source := 1049817
  destination := 2421
  witness := ⟨#[1, 0, 5, 6, 4, 2, 3], #[1, 0, 5, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1513 in the degree row witness data. -/
noncomputable def m1513 : CheckedMaskMove where
  level := 5
  source := 1180889
  destination := 6827
  witness := ⟨#[1, 0, 6, 4, 5, 3, 2], #[1, 0, 6, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1514 in the degree row witness data. -/
noncomputable def m1514 : CheckedMaskMove where
  level := 5
  source := 1574105
  destination := 6579
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1515 in the degree row witness data. -/
noncomputable def m1515 : CheckedMaskMove where
  level := 5
  source := 1705177
  destination := 7091
  witness := ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1516 in the degree row witness data. -/
noncomputable def m1516 : CheckedMaskMove where
  level := 4
  source := 121
  destination := 121
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1517 in the degree row witness data. -/
noncomputable def m1517 : CheckedMaskMove where
  level := 5
  source := 524505
  destination := 2417
  witness := ⟨#[1, 0, 5, 6, 2, 4, 3], #[1, 0, 4, 6, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1518 in the degree row witness data. -/
noncomputable def m1518 : CheckedMaskMove where
  level := 5
  source := 655577
  destination := 6825
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1519 in the degree row witness data. -/
noncomputable def m1519 : CheckedMaskMove where
  level := 5
  source := 1573081
  destination := 6577
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1520 in the degree row witness data. -/
noncomputable def m1520 : CheckedMaskMove where
  level := 5
  source := 1704153
  destination := 7090
  witness := ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1521 in the degree row witness data. -/
noncomputable def m1521 : CheckedMaskMove where
  level := 5
  source := 1048793
  destination := 2417
  witness := ⟨#[1, 0, 5, 6, 4, 2, 3], #[1, 0, 5, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1522 in the degree row witness data. -/
noncomputable def m1522 : CheckedMaskMove where
  level := 5
  source := 1179865
  destination := 6825
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1523 in the degree row witness data. -/
noncomputable def m1523 : CheckedMaskMove where
  level := 4
  source := 2109
  destination := 126
  witness := ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1524 in the degree row witness data. -/
noncomputable def m1524 : CheckedMaskMove where
  level := 4
  source := 2365
  destination := 635
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1525 in the degree row witness data. -/
noncomputable def m1525 : CheckedMaskMove where
  level := 4
  source := 16429
  destination := 659
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1526 in the degree row witness data. -/
noncomputable def m1526 : CheckedMaskMove where
  level := 4
  source := 121
  destination := 121
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1527 in the degree row witness data. -/
noncomputable def m1527 : CheckedMaskMove where
  level := 5
  source := 1066233
  destination := 6891
  witness := ⟨#[1, 0, 4, 6, 5, 3, 2], #[1, 0, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1528 in the degree row witness data. -/
noncomputable def m1528 : CheckedMaskMove where
  level := 5
  source := 1065177
  destination := 6825
  witness := ⟨#[1, 0, 4, 6, 5, 3, 2], #[1, 0, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1529 in the degree row witness data. -/
noncomputable def m1529 : CheckedMaskMove where
  level := 5
  source := 131289
  destination := 2417
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1530 in the degree row witness data. -/
noncomputable def m1530 : CheckedMaskMove where
  level := 4
  source := 2349
  destination := 633
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1531 in the degree row witness data. -/
noncomputable def m1531 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[1, 0, 5, 3, 2, 4], #[1, 0, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1532 in the degree row witness data. -/
noncomputable def m1532 : CheckedMaskMove where
  level := 5
  source := 250
  destination := 250
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1533 in the degree row witness data. -/
noncomputable def m1533 : CheckedMaskMove where
  level := 5
  source := 1274
  destination := 502
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1534 in the degree row witness data. -/
noncomputable def m1534 : CheckedMaskMove where
  level := 5
  source := 16634
  destination := 2422
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1535 in the degree row witness data. -/
noncomputable def m1535 : CheckedMaskMove where
  level := 5
  source := 17658
  destination := 2550
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1536 in the degree row witness data. -/
noncomputable def m1536 : CheckedMaskMove where
  level := 5
  source := 131322
  destination := 2428
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1537 in the degree row witness data. -/
noncomputable def m1537 : CheckedMaskMove where
  level := 5
  source := 132346
  destination := 2554
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1538 in the degree row witness data. -/
noncomputable def m1538 : CheckedMaskMove where
  level := 5
  source := 147706
  destination := 6581
  witness := ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1539 in the degree row witness data. -/
noncomputable def m1539 : CheckedMaskMove where
  level := 5
  source := 148730
  destination := 6645
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1540 in the degree row witness data. -/
noncomputable def m1540 : CheckedMaskMove where
  level := 5
  source := 524538
  destination := 2862
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1541 in the degree row witness data. -/
noncomputable def m1541 : CheckedMaskMove where
  level := 5
  source := 525562
  destination := 2926
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1542 in the degree row witness data. -/
noncomputable def m1542 : CheckedMaskMove where
  level := 5
  source := 540922
  destination := 6830
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1543 in the degree row witness data. -/
noncomputable def m1543 : CheckedMaskMove where
  level := 5
  source := 541946
  destination := 6894
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1544 in the degree row witness data. -/
noncomputable def m1544 : CheckedMaskMove where
  level := 5
  source := 655610
  destination := 6841
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1545 in the degree row witness data. -/
noncomputable def m1545 : CheckedMaskMove where
  level := 5
  source := 656634
  destination := 6905
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1546 in the degree row witness data. -/
noncomputable def m1546 : CheckedMaskMove where
  level := 5
  source := 671994
  destination := 7093
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1547 in the degree row witness data. -/
noncomputable def m1547 : CheckedMaskMove where
  level := 5
  source := 673018
  destination := 7157
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1548 in the degree row witness data. -/
noncomputable def m1548 : CheckedMaskMove where
  level := 5
  source := 1048826
  destination := 2862
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1549 in the degree row witness data. -/
noncomputable def m1549 : CheckedMaskMove where
  level := 5
  source := 1049850
  destination := 2926
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1550 in the degree row witness data. -/
noncomputable def m1550 : CheckedMaskMove where
  level := 5
  source := 1065210
  destination := 6830
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1551 in the degree row witness data. -/
noncomputable def m1551 : CheckedMaskMove where
  level := 5
  source := 1066234
  destination := 6894
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1552 in the degree row witness data. -/
noncomputable def m1552 : CheckedMaskMove where
  level := 5
  source := 1179898
  destination := 6841
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1553 in the degree row witness data. -/
noncomputable def m1553 : CheckedMaskMove where
  level := 5
  source := 1180922
  destination := 6905
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1554 in the degree row witness data. -/
noncomputable def m1554 : CheckedMaskMove where
  level := 5
  source := 1196282
  destination := 7093
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1555 in the degree row witness data. -/
noncomputable def m1555 : CheckedMaskMove where
  level := 5
  source := 1197306
  destination := 7157
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1556 in the degree row witness data. -/
noncomputable def m1556 : CheckedMaskMove where
  level := 5
  source := 1573114
  destination := 7152
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1557 in the degree row witness data. -/
noncomputable def m1557 : CheckedMaskMove where
  level := 5
  source := 1574138
  destination := 7154
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1558 in the degree row witness data. -/
noncomputable def m1558 : CheckedMaskMove where
  level := 5
  source := 1589498
  destination := 7861
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1559 in the degree row witness data. -/
noncomputable def m1559 : CheckedMaskMove where
  level := 5
  source := 1590522
  destination := 7863
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1560 in the degree row witness data. -/
noncomputable def m1560 : CheckedMaskMove where
  level := 5
  source := 1704186
  destination := 7865
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1561 in the degree row witness data. -/
noncomputable def m1561 : CheckedMaskMove where
  level := 5
  source := 1705210
  destination := 7867
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1562 in the degree row witness data. -/
noncomputable def m1562 : CheckedMaskMove where
  level := 5
  source := 1720570
  destination := 7869
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1563 in the degree row witness data. -/
noncomputable def m1563 : CheckedMaskMove where
  level := 5
  source := 1721594
  destination := 7871
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1564 in the degree row witness data. -/
noncomputable def m1564 : CheckedMaskMove where
  level := 5
  source := 1242
  destination := 498
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1565 in the degree row witness data. -/
noncomputable def m1565 : CheckedMaskMove where
  level := 5
  source := 17626
  destination := 2546
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1566 in the degree row witness data. -/
noncomputable def m1566 : CheckedMaskMove where
  level := 5
  source := 132314
  destination := 2552
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1567 in the degree row witness data. -/
noncomputable def m1567 : CheckedMaskMove where
  level := 5
  source := 148698
  destination := 6644
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1568 in the degree row witness data. -/
noncomputable def m1568 : CheckedMaskMove where
  level := 5
  source := 525530
  destination := 2924
  witness := ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1569 in the degree row witness data. -/
noncomputable def m1569 : CheckedMaskMove where
  level := 5
  source := 541914
  destination := 6892
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1570 in the degree row witness data. -/
noncomputable def m1570 : CheckedMaskMove where
  level := 5
  source := 656602
  destination := 6904
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1571 in the degree row witness data. -/
noncomputable def m1571 : CheckedMaskMove where
  level := 5
  source := 672986
  destination := 7156
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1572 in the degree row witness data. -/
noncomputable def m1572 : CheckedMaskMove where
  level := 5
  source := 1049818
  destination := 2924
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1573 in the degree row witness data. -/
noncomputable def m1573 : CheckedMaskMove where
  level := 5
  source := 1066202
  destination := 6892
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1574 in the degree row witness data. -/
noncomputable def m1574 : CheckedMaskMove where
  level := 5
  source := 1180890
  destination := 6904
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1575 in the degree row witness data. -/
noncomputable def m1575 : CheckedMaskMove where
  level := 5
  source := 1197274
  destination := 7156
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1576 in the degree row witness data. -/
noncomputable def m1576 : CheckedMaskMove where
  level := 5
  source := 1574106
  destination := 7090
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1577 in the degree row witness data. -/
noncomputable def m1577 : CheckedMaskMove where
  level := 5
  source := 1590490
  destination := 7862
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1578 in the degree row witness data. -/
noncomputable def m1578 : CheckedMaskMove where
  level := 5
  source := 1705178
  destination := 7866
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1579 in the degree row witness data. -/
noncomputable def m1579 : CheckedMaskMove where
  level := 5
  source := 1721562
  destination := 7870
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1580 in the degree row witness data. -/
noncomputable def m1580 : CheckedMaskMove where
  level := 5
  source := 16602
  destination := 2417
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1581 in the degree row witness data. -/
noncomputable def m1581 : CheckedMaskMove where
  level := 5
  source := 147674
  destination := 6577
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1582 in the degree row witness data. -/
noncomputable def m1582 : CheckedMaskMove where
  level := 5
  source := 540890
  destination := 6828
  witness := ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1583 in the degree row witness data. -/
noncomputable def m1583 : CheckedMaskMove where
  level := 5
  source := 671962
  destination := 7092
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1584 in the degree row witness data. -/
noncomputable def m1584 : CheckedMaskMove where
  level := 5
  source := 1065178
  destination := 6828
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1585 in the degree row witness data. -/
noncomputable def m1585 : CheckedMaskMove where
  level := 5
  source := 1196250
  destination := 7092
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1586 in the degree row witness data. -/
noncomputable def m1586 : CheckedMaskMove where
  level := 5
  source := 1589466
  destination := 7860
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1587 in the degree row witness data. -/
noncomputable def m1587 : CheckedMaskMove where
  level := 5
  source := 1720538
  destination := 7868
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1588 in the degree row witness data. -/
noncomputable def m1588 : CheckedMaskMove where
  level := 5
  source := 131290
  destination := 2420
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1589 in the degree row witness data. -/
noncomputable def m1589 : CheckedMaskMove where
  level := 5
  source := 655578
  destination := 6840
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1590 in the degree row witness data. -/
noncomputable def m1590 : CheckedMaskMove where
  level := 5
  source := 1179866
  destination := 6840
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1591 in the degree row witness data. -/
noncomputable def m1591 : CheckedMaskMove where
  level := 5
  source := 1704154
  destination := 7864
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1592 in the degree row witness data. -/
noncomputable def m1592 : CheckedMaskMove where
  level := 4
  source := 122
  destination := 122
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1593 in the degree row witness data. -/
noncomputable def m1593 : CheckedMaskMove where
  level := 5
  source := 524506
  destination := 2858
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1594 in the degree row witness data. -/
noncomputable def m1594 : CheckedMaskMove where
  level := 5
  source := 1573082
  destination := 7088
  witness := ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1595 in the degree row witness data. -/
noncomputable def m1595 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1596 in the degree row witness data. -/
noncomputable def m1596 : CheckedMaskMove where
  level := 5
  source := 656602
  destination := 6904
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1597 in the degree row witness data. -/
noncomputable def m1597 : CheckedMaskMove where
  level := 5
  source := 655578
  destination := 6840
  witness := ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1598 in the degree row witness data. -/
noncomputable def m1598 : CheckedMaskMove where
  level := 5
  source := 1048794
  destination := 2858
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1599 in the degree row witness data. -/
noncomputable def m1599 : CheckedMaskMove where
  level := 4
  source := 16746
  destination := 700
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.DegreeTransfer.P004
