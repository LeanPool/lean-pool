/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.AllWitnessRows.Table
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard00
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard01
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard02
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard03
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard04
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard05
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard06
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard07
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard08
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard09
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard10
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard11
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard12
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard13
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard14
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard15

/-! # Realizability of rows in the witness table -/

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses

universe u

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1248 (i : Fin 1448) (lower : 1248 ≤ i.val)
    (upper : i.val < 1264) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1256 then
    if below1 : i.val < 1252 then
      if below2 : i.val < 1250 then
        if below3 : i.val < 1249 then
          witness_mem_of_val_eq i ⟨1248, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1248
        else
          witness_mem_of_val_eq i ⟨1249, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1249
      else
        if below3 : i.val < 1251 then
          witness_mem_of_val_eq i ⟨1250, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1250
        else
          witness_mem_of_val_eq i ⟨1251, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1251
    else
      if below2 : i.val < 1254 then
        if below3 : i.val < 1253 then
          witness_mem_of_val_eq i ⟨1252, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1252
        else
          witness_mem_of_val_eq i ⟨1253, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1253
      else
        if below3 : i.val < 1255 then
          witness_mem_of_val_eq i ⟨1254, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1254
        else
          witness_mem_of_val_eq i ⟨1255, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1255
  else
    if below1 : i.val < 1260 then
      if below2 : i.val < 1258 then
        if below3 : i.val < 1257 then
          witness_mem_of_val_eq i ⟨1256, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1256
        else
          witness_mem_of_val_eq i ⟨1257, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1257
      else
        if below3 : i.val < 1259 then
          witness_mem_of_val_eq i ⟨1258, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1258
        else
          witness_mem_of_val_eq i ⟨1259, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1259
    else
      if below2 : i.val < 1262 then
        if below3 : i.val < 1261 then
          witness_mem_of_val_eq i ⟨1260, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1260
        else
          witness_mem_of_val_eq i ⟨1261, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1261
      else
        if below3 : i.val < 1263 then
          witness_mem_of_val_eq i ⟨1262, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1262
        else
          witness_mem_of_val_eq i ⟨1263, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1263

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1264 (i : Fin 1448) (lower : 1264 ≤ i.val)
    (upper : i.val < 1280) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1272 then
    if below1 : i.val < 1268 then
      if below2 : i.val < 1266 then
        if below3 : i.val < 1265 then
          witness_mem_of_val_eq i ⟨1264, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1264
        else
          witness_mem_of_val_eq i ⟨1265, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1265
      else
        if below3 : i.val < 1267 then
          witness_mem_of_val_eq i ⟨1266, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1266
        else
          witness_mem_of_val_eq i ⟨1267, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1267
    else
      if below2 : i.val < 1270 then
        if below3 : i.val < 1269 then
          witness_mem_of_val_eq i ⟨1268, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1268
        else
          witness_mem_of_val_eq i ⟨1269, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1269
      else
        if below3 : i.val < 1271 then
          witness_mem_of_val_eq i ⟨1270, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1270
        else
          witness_mem_of_val_eq i ⟨1271, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1271
  else
    if below1 : i.val < 1276 then
      if below2 : i.val < 1274 then
        if below3 : i.val < 1273 then
          witness_mem_of_val_eq i ⟨1272, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1272
        else
          witness_mem_of_val_eq i ⟨1273, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1273
      else
        if below3 : i.val < 1275 then
          witness_mem_of_val_eq i ⟨1274, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1274
        else
          witness_mem_of_val_eq i ⟨1275, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1275
    else
      if below2 : i.val < 1278 then
        if below3 : i.val < 1277 then
          witness_mem_of_val_eq i ⟨1276, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1276
        else
          witness_mem_of_val_eq i ⟨1277, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1277
      else
        if below3 : i.val < 1279 then
          witness_mem_of_val_eq i ⟨1278, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1278
        else
          witness_mem_of_val_eq i ⟨1279, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1279

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1280 (i : Fin 1448) (lower : 1280 ≤ i.val)
    (upper : i.val < 1296) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1288 then
    if below1 : i.val < 1284 then
      if below2 : i.val < 1282 then
        if below3 : i.val < 1281 then
          witness_mem_of_val_eq i ⟨1280, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1280
        else
          witness_mem_of_val_eq i ⟨1281, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1281
      else
        if below3 : i.val < 1283 then
          witness_mem_of_val_eq i ⟨1282, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1282
        else
          witness_mem_of_val_eq i ⟨1283, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1283
    else
      if below2 : i.val < 1286 then
        if below3 : i.val < 1285 then
          witness_mem_of_val_eq i ⟨1284, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1284
        else
          witness_mem_of_val_eq i ⟨1285, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1285
      else
        if below3 : i.val < 1287 then
          witness_mem_of_val_eq i ⟨1286, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1286
        else
          witness_mem_of_val_eq i ⟨1287, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1287
  else
    if below1 : i.val < 1292 then
      if below2 : i.val < 1290 then
        if below3 : i.val < 1289 then
          witness_mem_of_val_eq i ⟨1288, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1288
        else
          witness_mem_of_val_eq i ⟨1289, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1289
      else
        if below3 : i.val < 1291 then
          witness_mem_of_val_eq i ⟨1290, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1290
        else
          witness_mem_of_val_eq i ⟨1291, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1291
    else
      if below2 : i.val < 1294 then
        if below3 : i.val < 1293 then
          witness_mem_of_val_eq i ⟨1292, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1292
        else
          witness_mem_of_val_eq i ⟨1293, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1293
      else
        if below3 : i.val < 1295 then
          witness_mem_of_val_eq i ⟨1294, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1294
        else
          witness_mem_of_val_eq i ⟨1295, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1295

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1296 (i : Fin 1448) (lower : 1296 ≤ i.val)
    (upper : i.val < 1312) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1304 then
    if below1 : i.val < 1300 then
      if below2 : i.val < 1298 then
        if below3 : i.val < 1297 then
          witness_mem_of_val_eq i ⟨1296, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1296
        else
          witness_mem_of_val_eq i ⟨1297, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1297
      else
        if below3 : i.val < 1299 then
          witness_mem_of_val_eq i ⟨1298, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1298
        else
          witness_mem_of_val_eq i ⟨1299, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1299
    else
      if below2 : i.val < 1302 then
        if below3 : i.val < 1301 then
          witness_mem_of_val_eq i ⟨1300, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1300
        else
          witness_mem_of_val_eq i ⟨1301, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1301
      else
        if below3 : i.val < 1303 then
          witness_mem_of_val_eq i ⟨1302, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1302
        else
          witness_mem_of_val_eq i ⟨1303, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1303
  else
    if below1 : i.val < 1308 then
      if below2 : i.val < 1306 then
        if below3 : i.val < 1305 then
          witness_mem_of_val_eq i ⟨1304, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1304
        else
          witness_mem_of_val_eq i ⟨1305, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1305
      else
        if below3 : i.val < 1307 then
          witness_mem_of_val_eq i ⟨1306, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1306
        else
          witness_mem_of_val_eq i ⟨1307, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1307
    else
      if below2 : i.val < 1310 then
        if below3 : i.val < 1309 then
          witness_mem_of_val_eq i ⟨1308, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1308
        else
          witness_mem_of_val_eq i ⟨1309, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1309
      else
        if below3 : i.val < 1311 then
          witness_mem_of_val_eq i ⟨1310, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1310
        else
          witness_mem_of_val_eq i ⟨1311, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1311

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1312 (i : Fin 1448) (lower : 1312 ≤ i.val)
    (upper : i.val < 1328) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1320 then
    if below1 : i.val < 1316 then
      if below2 : i.val < 1314 then
        if below3 : i.val < 1313 then
          witness_mem_of_val_eq i ⟨1312, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1312
        else
          witness_mem_of_val_eq i ⟨1313, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1313
      else
        if below3 : i.val < 1315 then
          witness_mem_of_val_eq i ⟨1314, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1314
        else
          witness_mem_of_val_eq i ⟨1315, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1315
    else
      if below2 : i.val < 1318 then
        if below3 : i.val < 1317 then
          witness_mem_of_val_eq i ⟨1316, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1316
        else
          witness_mem_of_val_eq i ⟨1317, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1317
      else
        if below3 : i.val < 1319 then
          witness_mem_of_val_eq i ⟨1318, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1318
        else
          witness_mem_of_val_eq i ⟨1319, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1319
  else
    if below1 : i.val < 1324 then
      if below2 : i.val < 1322 then
        if below3 : i.val < 1321 then
          witness_mem_of_val_eq i ⟨1320, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1320
        else
          witness_mem_of_val_eq i ⟨1321, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1321
      else
        if below3 : i.val < 1323 then
          witness_mem_of_val_eq i ⟨1322, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1322
        else
          witness_mem_of_val_eq i ⟨1323, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1323
    else
      if below2 : i.val < 1326 then
        if below3 : i.val < 1325 then
          witness_mem_of_val_eq i ⟨1324, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1324
        else
          witness_mem_of_val_eq i ⟨1325, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1325
      else
        if below3 : i.val < 1327 then
          witness_mem_of_val_eq i ⟨1326, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1326
        else
          witness_mem_of_val_eq i ⟨1327, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1327

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1328 (i : Fin 1448) (lower : 1328 ≤ i.val)
    (upper : i.val < 1344) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1336 then
    if below1 : i.val < 1332 then
      if below2 : i.val < 1330 then
        if below3 : i.val < 1329 then
          witness_mem_of_val_eq i ⟨1328, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1328
        else
          witness_mem_of_val_eq i ⟨1329, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1329
      else
        if below3 : i.val < 1331 then
          witness_mem_of_val_eq i ⟨1330, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1330
        else
          witness_mem_of_val_eq i ⟨1331, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1331
    else
      if below2 : i.val < 1334 then
        if below3 : i.val < 1333 then
          witness_mem_of_val_eq i ⟨1332, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1332
        else
          witness_mem_of_val_eq i ⟨1333, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1333
      else
        if below3 : i.val < 1335 then
          witness_mem_of_val_eq i ⟨1334, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1334
        else
          witness_mem_of_val_eq i ⟨1335, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1335
  else
    if below1 : i.val < 1340 then
      if below2 : i.val < 1338 then
        if below3 : i.val < 1337 then
          witness_mem_of_val_eq i ⟨1336, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1336
        else
          witness_mem_of_val_eq i ⟨1337, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1337
      else
        if below3 : i.val < 1339 then
          witness_mem_of_val_eq i ⟨1338, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1338
        else
          witness_mem_of_val_eq i ⟨1339, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1339
    else
      if below2 : i.val < 1342 then
        if below3 : i.val < 1341 then
          witness_mem_of_val_eq i ⟨1340, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1340
        else
          witness_mem_of_val_eq i ⟨1341, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1341
      else
        if below3 : i.val < 1343 then
          witness_mem_of_val_eq i ⟨1342, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1342
        else
          witness_mem_of_val_eq i ⟨1343, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1343

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses
