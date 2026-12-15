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
theorem witness_range_288 (i : Fin 1448) (lower : 288 ≤ i.val)
    (upper : i.val < 304) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 296 then
    if below1 : i.val < 292 then
      if below2 : i.val < 290 then
        if below3 : i.val < 289 then
          witness_mem_of_val_eq i ⟨288, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow288
        else
          witness_mem_of_val_eq i ⟨289, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow289
      else
        if below3 : i.val < 291 then
          witness_mem_of_val_eq i ⟨290, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow290
        else
          witness_mem_of_val_eq i ⟨291, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow291
    else
      if below2 : i.val < 294 then
        if below3 : i.val < 293 then
          witness_mem_of_val_eq i ⟨292, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow292
        else
          witness_mem_of_val_eq i ⟨293, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow293
      else
        if below3 : i.val < 295 then
          witness_mem_of_val_eq i ⟨294, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow294
        else
          witness_mem_of_val_eq i ⟨295, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow295
  else
    if below1 : i.val < 300 then
      if below2 : i.val < 298 then
        if below3 : i.val < 297 then
          witness_mem_of_val_eq i ⟨296, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow296
        else
          witness_mem_of_val_eq i ⟨297, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow297
      else
        if below3 : i.val < 299 then
          witness_mem_of_val_eq i ⟨298, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow298
        else
          witness_mem_of_val_eq i ⟨299, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow299
    else
      if below2 : i.val < 302 then
        if below3 : i.val < 301 then
          witness_mem_of_val_eq i ⟨300, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow300
        else
          witness_mem_of_val_eq i ⟨301, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow301
      else
        if below3 : i.val < 303 then
          witness_mem_of_val_eq i ⟨302, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow302
        else
          witness_mem_of_val_eq i ⟨303, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow303

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_304 (i : Fin 1448) (lower : 304 ≤ i.val)
    (upper : i.val < 320) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 312 then
    if below1 : i.val < 308 then
      if below2 : i.val < 306 then
        if below3 : i.val < 305 then
          witness_mem_of_val_eq i ⟨304, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow304
        else
          witness_mem_of_val_eq i ⟨305, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow305
      else
        if below3 : i.val < 307 then
          witness_mem_of_val_eq i ⟨306, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow306
        else
          witness_mem_of_val_eq i ⟨307, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow307
    else
      if below2 : i.val < 310 then
        if below3 : i.val < 309 then
          witness_mem_of_val_eq i ⟨308, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow308
        else
          witness_mem_of_val_eq i ⟨309, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow309
      else
        if below3 : i.val < 311 then
          witness_mem_of_val_eq i ⟨310, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow310
        else
          witness_mem_of_val_eq i ⟨311, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow311
  else
    if below1 : i.val < 316 then
      if below2 : i.val < 314 then
        if below3 : i.val < 313 then
          witness_mem_of_val_eq i ⟨312, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow312
        else
          witness_mem_of_val_eq i ⟨313, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow313
      else
        if below3 : i.val < 315 then
          witness_mem_of_val_eq i ⟨314, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow314
        else
          witness_mem_of_val_eq i ⟨315, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow315
    else
      if below2 : i.val < 318 then
        if below3 : i.val < 317 then
          witness_mem_of_val_eq i ⟨316, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow316
        else
          witness_mem_of_val_eq i ⟨317, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow317
      else
        if below3 : i.val < 319 then
          witness_mem_of_val_eq i ⟨318, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow318
        else
          witness_mem_of_val_eq i ⟨319, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow319

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_320 (i : Fin 1448) (lower : 320 ≤ i.val)
    (upper : i.val < 336) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 328 then
    if below1 : i.val < 324 then
      if below2 : i.val < 322 then
        if below3 : i.val < 321 then
          witness_mem_of_val_eq i ⟨320, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow320
        else
          witness_mem_of_val_eq i ⟨321, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow321
      else
        if below3 : i.val < 323 then
          witness_mem_of_val_eq i ⟨322, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow322
        else
          witness_mem_of_val_eq i ⟨323, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow323
    else
      if below2 : i.val < 326 then
        if below3 : i.val < 325 then
          witness_mem_of_val_eq i ⟨324, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow324
        else
          witness_mem_of_val_eq i ⟨325, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow325
      else
        if below3 : i.val < 327 then
          witness_mem_of_val_eq i ⟨326, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow326
        else
          witness_mem_of_val_eq i ⟨327, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow327
  else
    if below1 : i.val < 332 then
      if below2 : i.val < 330 then
        if below3 : i.val < 329 then
          witness_mem_of_val_eq i ⟨328, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow328
        else
          witness_mem_of_val_eq i ⟨329, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow329
      else
        if below3 : i.val < 331 then
          witness_mem_of_val_eq i ⟨330, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow330
        else
          witness_mem_of_val_eq i ⟨331, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow331
    else
      if below2 : i.val < 334 then
        if below3 : i.val < 333 then
          witness_mem_of_val_eq i ⟨332, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow332
        else
          witness_mem_of_val_eq i ⟨333, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow333
      else
        if below3 : i.val < 335 then
          witness_mem_of_val_eq i ⟨334, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow334
        else
          witness_mem_of_val_eq i ⟨335, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow335

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_336 (i : Fin 1448) (lower : 336 ≤ i.val)
    (upper : i.val < 352) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 344 then
    if below1 : i.val < 340 then
      if below2 : i.val < 338 then
        if below3 : i.val < 337 then
          witness_mem_of_val_eq i ⟨336, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow336
        else
          witness_mem_of_val_eq i ⟨337, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow337
      else
        if below3 : i.val < 339 then
          witness_mem_of_val_eq i ⟨338, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow338
        else
          witness_mem_of_val_eq i ⟨339, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow339
    else
      if below2 : i.val < 342 then
        if below3 : i.val < 341 then
          witness_mem_of_val_eq i ⟨340, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow340
        else
          witness_mem_of_val_eq i ⟨341, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow341
      else
        if below3 : i.val < 343 then
          witness_mem_of_val_eq i ⟨342, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow342
        else
          witness_mem_of_val_eq i ⟨343, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow343
  else
    if below1 : i.val < 348 then
      if below2 : i.val < 346 then
        if below3 : i.val < 345 then
          witness_mem_of_val_eq i ⟨344, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow344
        else
          witness_mem_of_val_eq i ⟨345, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow345
      else
        if below3 : i.val < 347 then
          witness_mem_of_val_eq i ⟨346, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow346
        else
          witness_mem_of_val_eq i ⟨347, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow347
    else
      if below2 : i.val < 350 then
        if below3 : i.val < 349 then
          witness_mem_of_val_eq i ⟨348, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow348
        else
          witness_mem_of_val_eq i ⟨349, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow349
      else
        if below3 : i.val < 351 then
          witness_mem_of_val_eq i ⟨350, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow350
        else
          witness_mem_of_val_eq i ⟨351, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow351

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_352 (i : Fin 1448) (lower : 352 ≤ i.val)
    (upper : i.val < 368) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 360 then
    if below1 : i.val < 356 then
      if below2 : i.val < 354 then
        if below3 : i.val < 353 then
          witness_mem_of_val_eq i ⟨352, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow352
        else
          witness_mem_of_val_eq i ⟨353, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow353
      else
        if below3 : i.val < 355 then
          witness_mem_of_val_eq i ⟨354, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow354
        else
          witness_mem_of_val_eq i ⟨355, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow355
    else
      if below2 : i.val < 358 then
        if below3 : i.val < 357 then
          witness_mem_of_val_eq i ⟨356, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow356
        else
          witness_mem_of_val_eq i ⟨357, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow357
      else
        if below3 : i.val < 359 then
          witness_mem_of_val_eq i ⟨358, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow358
        else
          witness_mem_of_val_eq i ⟨359, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow359
  else
    if below1 : i.val < 364 then
      if below2 : i.val < 362 then
        if below3 : i.val < 361 then
          witness_mem_of_val_eq i ⟨360, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow360
        else
          witness_mem_of_val_eq i ⟨361, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow361
      else
        if below3 : i.val < 363 then
          witness_mem_of_val_eq i ⟨362, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow362
        else
          witness_mem_of_val_eq i ⟨363, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow363
    else
      if below2 : i.val < 366 then
        if below3 : i.val < 365 then
          witness_mem_of_val_eq i ⟨364, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow364
        else
          witness_mem_of_val_eq i ⟨365, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow365
      else
        if below3 : i.val < 367 then
          witness_mem_of_val_eq i ⟨366, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow366
        else
          witness_mem_of_val_eq i ⟨367, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow367

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_368 (i : Fin 1448) (lower : 368 ≤ i.val)
    (upper : i.val < 384) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 376 then
    if below1 : i.val < 372 then
      if below2 : i.val < 370 then
        if below3 : i.val < 369 then
          witness_mem_of_val_eq i ⟨368, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow368
        else
          witness_mem_of_val_eq i ⟨369, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow369
      else
        if below3 : i.val < 371 then
          witness_mem_of_val_eq i ⟨370, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow370
        else
          witness_mem_of_val_eq i ⟨371, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow371
    else
      if below2 : i.val < 374 then
        if below3 : i.val < 373 then
          witness_mem_of_val_eq i ⟨372, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow372
        else
          witness_mem_of_val_eq i ⟨373, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow373
      else
        if below3 : i.val < 375 then
          witness_mem_of_val_eq i ⟨374, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow374
        else
          witness_mem_of_val_eq i ⟨375, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow375
  else
    if below1 : i.val < 380 then
      if below2 : i.val < 378 then
        if below3 : i.val < 377 then
          witness_mem_of_val_eq i ⟨376, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow376
        else
          witness_mem_of_val_eq i ⟨377, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow377
      else
        if below3 : i.val < 379 then
          witness_mem_of_val_eq i ⟨378, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow378
        else
          witness_mem_of_val_eq i ⟨379, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow379
    else
      if below2 : i.val < 382 then
        if below3 : i.val < 381 then
          witness_mem_of_val_eq i ⟨380, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow380
        else
          witness_mem_of_val_eq i ⟨381, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow381
      else
        if below3 : i.val < 383 then
          witness_mem_of_val_eq i ⟨382, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow382
        else
          witness_mem_of_val_eq i ⟨383, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow383

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses
