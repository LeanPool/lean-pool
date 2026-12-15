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
theorem witness_range_1344 (i : Fin 1448) (lower : 1344 ≤ i.val)
    (upper : i.val < 1360) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1352 then
    if below1 : i.val < 1348 then
      if below2 : i.val < 1346 then
        if below3 : i.val < 1345 then
          witness_mem_of_val_eq i ⟨1344, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1344
        else
          witness_mem_of_val_eq i ⟨1345, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1345
      else
        if below3 : i.val < 1347 then
          witness_mem_of_val_eq i ⟨1346, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1346
        else
          witness_mem_of_val_eq i ⟨1347, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1347
    else
      if below2 : i.val < 1350 then
        if below3 : i.val < 1349 then
          witness_mem_of_val_eq i ⟨1348, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1348
        else
          witness_mem_of_val_eq i ⟨1349, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1349
      else
        if below3 : i.val < 1351 then
          witness_mem_of_val_eq i ⟨1350, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1350
        else
          witness_mem_of_val_eq i ⟨1351, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1351
  else
    if below1 : i.val < 1356 then
      if below2 : i.val < 1354 then
        if below3 : i.val < 1353 then
          witness_mem_of_val_eq i ⟨1352, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1352
        else
          witness_mem_of_val_eq i ⟨1353, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1353
      else
        if below3 : i.val < 1355 then
          witness_mem_of_val_eq i ⟨1354, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1354
        else
          witness_mem_of_val_eq i ⟨1355, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1355
    else
      if below2 : i.val < 1358 then
        if below3 : i.val < 1357 then
          witness_mem_of_val_eq i ⟨1356, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1356
        else
          witness_mem_of_val_eq i ⟨1357, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1357
      else
        if below3 : i.val < 1359 then
          witness_mem_of_val_eq i ⟨1358, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1358
        else
          witness_mem_of_val_eq i ⟨1359, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1359

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1360 (i : Fin 1448) (lower : 1360 ≤ i.val)
    (upper : i.val < 1376) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1368 then
    if below1 : i.val < 1364 then
      if below2 : i.val < 1362 then
        if below3 : i.val < 1361 then
          witness_mem_of_val_eq i ⟨1360, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1360
        else
          witness_mem_of_val_eq i ⟨1361, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1361
      else
        if below3 : i.val < 1363 then
          witness_mem_of_val_eq i ⟨1362, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1362
        else
          witness_mem_of_val_eq i ⟨1363, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1363
    else
      if below2 : i.val < 1366 then
        if below3 : i.val < 1365 then
          witness_mem_of_val_eq i ⟨1364, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1364
        else
          witness_mem_of_val_eq i ⟨1365, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1365
      else
        if below3 : i.val < 1367 then
          witness_mem_of_val_eq i ⟨1366, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1366
        else
          witness_mem_of_val_eq i ⟨1367, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1367
  else
    if below1 : i.val < 1372 then
      if below2 : i.val < 1370 then
        if below3 : i.val < 1369 then
          witness_mem_of_val_eq i ⟨1368, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1368
        else
          witness_mem_of_val_eq i ⟨1369, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1369
      else
        if below3 : i.val < 1371 then
          witness_mem_of_val_eq i ⟨1370, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1370
        else
          witness_mem_of_val_eq i ⟨1371, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1371
    else
      if below2 : i.val < 1374 then
        if below3 : i.val < 1373 then
          witness_mem_of_val_eq i ⟨1372, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1372
        else
          witness_mem_of_val_eq i ⟨1373, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1373
      else
        if below3 : i.val < 1375 then
          witness_mem_of_val_eq i ⟨1374, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1374
        else
          witness_mem_of_val_eq i ⟨1375, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1375

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1376 (i : Fin 1448) (lower : 1376 ≤ i.val)
    (upper : i.val < 1392) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1384 then
    if below1 : i.val < 1380 then
      if below2 : i.val < 1378 then
        if below3 : i.val < 1377 then
          witness_mem_of_val_eq i ⟨1376, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1376
        else
          witness_mem_of_val_eq i ⟨1377, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1377
      else
        if below3 : i.val < 1379 then
          witness_mem_of_val_eq i ⟨1378, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1378
        else
          witness_mem_of_val_eq i ⟨1379, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1379
    else
      if below2 : i.val < 1382 then
        if below3 : i.val < 1381 then
          witness_mem_of_val_eq i ⟨1380, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1380
        else
          witness_mem_of_val_eq i ⟨1381, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1381
      else
        if below3 : i.val < 1383 then
          witness_mem_of_val_eq i ⟨1382, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1382
        else
          witness_mem_of_val_eq i ⟨1383, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1383
  else
    if below1 : i.val < 1388 then
      if below2 : i.val < 1386 then
        if below3 : i.val < 1385 then
          witness_mem_of_val_eq i ⟨1384, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1384
        else
          witness_mem_of_val_eq i ⟨1385, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1385
      else
        if below3 : i.val < 1387 then
          witness_mem_of_val_eq i ⟨1386, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1386
        else
          witness_mem_of_val_eq i ⟨1387, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1387
    else
      if below2 : i.val < 1390 then
        if below3 : i.val < 1389 then
          witness_mem_of_val_eq i ⟨1388, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1388
        else
          witness_mem_of_val_eq i ⟨1389, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1389
      else
        if below3 : i.val < 1391 then
          witness_mem_of_val_eq i ⟨1390, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1390
        else
          witness_mem_of_val_eq i ⟨1391, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1391

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1392 (i : Fin 1448) (lower : 1392 ≤ i.val)
    (upper : i.val < 1408) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1400 then
    if below1 : i.val < 1396 then
      if below2 : i.val < 1394 then
        if below3 : i.val < 1393 then
          witness_mem_of_val_eq i ⟨1392, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1392
        else
          witness_mem_of_val_eq i ⟨1393, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1393
      else
        if below3 : i.val < 1395 then
          witness_mem_of_val_eq i ⟨1394, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1394
        else
          witness_mem_of_val_eq i ⟨1395, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1395
    else
      if below2 : i.val < 1398 then
        if below3 : i.val < 1397 then
          witness_mem_of_val_eq i ⟨1396, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1396
        else
          witness_mem_of_val_eq i ⟨1397, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1397
      else
        if below3 : i.val < 1399 then
          witness_mem_of_val_eq i ⟨1398, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1398
        else
          witness_mem_of_val_eq i ⟨1399, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1399
  else
    if below1 : i.val < 1404 then
      if below2 : i.val < 1402 then
        if below3 : i.val < 1401 then
          witness_mem_of_val_eq i ⟨1400, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1400
        else
          witness_mem_of_val_eq i ⟨1401, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1401
      else
        if below3 : i.val < 1403 then
          witness_mem_of_val_eq i ⟨1402, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1402
        else
          witness_mem_of_val_eq i ⟨1403, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1403
    else
      if below2 : i.val < 1406 then
        if below3 : i.val < 1405 then
          witness_mem_of_val_eq i ⟨1404, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1404
        else
          witness_mem_of_val_eq i ⟨1405, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1405
      else
        if below3 : i.val < 1407 then
          witness_mem_of_val_eq i ⟨1406, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1406
        else
          witness_mem_of_val_eq i ⟨1407, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1407

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1408 (i : Fin 1448) (lower : 1408 ≤ i.val)
    (upper : i.val < 1424) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1416 then
    if below1 : i.val < 1412 then
      if below2 : i.val < 1410 then
        if below3 : i.val < 1409 then
          witness_mem_of_val_eq i ⟨1408, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1408
        else
          witness_mem_of_val_eq i ⟨1409, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1409
      else
        if below3 : i.val < 1411 then
          witness_mem_of_val_eq i ⟨1410, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1410
        else
          witness_mem_of_val_eq i ⟨1411, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1411
    else
      if below2 : i.val < 1414 then
        if below3 : i.val < 1413 then
          witness_mem_of_val_eq i ⟨1412, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1412
        else
          witness_mem_of_val_eq i ⟨1413, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1413
      else
        if below3 : i.val < 1415 then
          witness_mem_of_val_eq i ⟨1414, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1414
        else
          witness_mem_of_val_eq i ⟨1415, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1415
  else
    if below1 : i.val < 1420 then
      if below2 : i.val < 1418 then
        if below3 : i.val < 1417 then
          witness_mem_of_val_eq i ⟨1416, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1416
        else
          witness_mem_of_val_eq i ⟨1417, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1417
      else
        if below3 : i.val < 1419 then
          witness_mem_of_val_eq i ⟨1418, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1418
        else
          witness_mem_of_val_eq i ⟨1419, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1419
    else
      if below2 : i.val < 1422 then
        if below3 : i.val < 1421 then
          witness_mem_of_val_eq i ⟨1420, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1420
        else
          witness_mem_of_val_eq i ⟨1421, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1421
      else
        if below3 : i.val < 1423 then
          witness_mem_of_val_eq i ⟨1422, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1422
        else
          witness_mem_of_val_eq i ⟨1423, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1423

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1424 (i : Fin 1448) (lower : 1424 ≤ i.val)
    (upper : i.val < 1440) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1432 then
    if below1 : i.val < 1428 then
      if below2 : i.val < 1426 then
        if below3 : i.val < 1425 then
          witness_mem_of_val_eq i ⟨1424, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1424
        else
          witness_mem_of_val_eq i ⟨1425, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1425
      else
        if below3 : i.val < 1427 then
          witness_mem_of_val_eq i ⟨1426, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1426
        else
          witness_mem_of_val_eq i ⟨1427, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1427
    else
      if below2 : i.val < 1430 then
        if below3 : i.val < 1429 then
          witness_mem_of_val_eq i ⟨1428, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1428
        else
          witness_mem_of_val_eq i ⟨1429, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1429
      else
        if below3 : i.val < 1431 then
          witness_mem_of_val_eq i ⟨1430, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1430
        else
          witness_mem_of_val_eq i ⟨1431, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1431
  else
    if below1 : i.val < 1436 then
      if below2 : i.val < 1434 then
        if below3 : i.val < 1433 then
          witness_mem_of_val_eq i ⟨1432, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1432
        else
          witness_mem_of_val_eq i ⟨1433, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1433
      else
        if below3 : i.val < 1435 then
          witness_mem_of_val_eq i ⟨1434, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1434
        else
          witness_mem_of_val_eq i ⟨1435, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1435
    else
      if below2 : i.val < 1438 then
        if below3 : i.val < 1437 then
          witness_mem_of_val_eq i ⟨1436, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1436
        else
          witness_mem_of_val_eq i ⟨1437, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1437
      else
        if below3 : i.val < 1439 then
          witness_mem_of_val_eq i ⟨1438, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1438
        else
          witness_mem_of_val_eq i ⟨1439, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1439

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses
