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
theorem witness_range_384 (i : Fin 1448) (lower : 384 ≤ i.val)
    (upper : i.val < 400) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 392 then
    if below1 : i.val < 388 then
      if below2 : i.val < 386 then
        if below3 : i.val < 385 then
          witness_mem_of_val_eq i ⟨384, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow384
        else
          witness_mem_of_val_eq i ⟨385, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow385
      else
        if below3 : i.val < 387 then
          witness_mem_of_val_eq i ⟨386, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow386
        else
          witness_mem_of_val_eq i ⟨387, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow387
    else
      if below2 : i.val < 390 then
        if below3 : i.val < 389 then
          witness_mem_of_val_eq i ⟨388, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow388
        else
          witness_mem_of_val_eq i ⟨389, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow389
      else
        if below3 : i.val < 391 then
          witness_mem_of_val_eq i ⟨390, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow390
        else
          witness_mem_of_val_eq i ⟨391, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow391
  else
    if below1 : i.val < 396 then
      if below2 : i.val < 394 then
        if below3 : i.val < 393 then
          witness_mem_of_val_eq i ⟨392, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow392
        else
          witness_mem_of_val_eq i ⟨393, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow393
      else
        if below3 : i.val < 395 then
          witness_mem_of_val_eq i ⟨394, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow394
        else
          witness_mem_of_val_eq i ⟨395, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow395
    else
      if below2 : i.val < 398 then
        if below3 : i.val < 397 then
          witness_mem_of_val_eq i ⟨396, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow396
        else
          witness_mem_of_val_eq i ⟨397, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow397
      else
        if below3 : i.val < 399 then
          witness_mem_of_val_eq i ⟨398, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow398
        else
          witness_mem_of_val_eq i ⟨399, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow399

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_400 (i : Fin 1448) (lower : 400 ≤ i.val)
    (upper : i.val < 416) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 408 then
    if below1 : i.val < 404 then
      if below2 : i.val < 402 then
        if below3 : i.val < 401 then
          witness_mem_of_val_eq i ⟨400, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow400
        else
          witness_mem_of_val_eq i ⟨401, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow401
      else
        if below3 : i.val < 403 then
          witness_mem_of_val_eq i ⟨402, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow402
        else
          witness_mem_of_val_eq i ⟨403, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow403
    else
      if below2 : i.val < 406 then
        if below3 : i.val < 405 then
          witness_mem_of_val_eq i ⟨404, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow404
        else
          witness_mem_of_val_eq i ⟨405, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow405
      else
        if below3 : i.val < 407 then
          witness_mem_of_val_eq i ⟨406, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow406
        else
          witness_mem_of_val_eq i ⟨407, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow407
  else
    if below1 : i.val < 412 then
      if below2 : i.val < 410 then
        if below3 : i.val < 409 then
          witness_mem_of_val_eq i ⟨408, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow408
        else
          witness_mem_of_val_eq i ⟨409, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow409
      else
        if below3 : i.val < 411 then
          witness_mem_of_val_eq i ⟨410, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow410
        else
          witness_mem_of_val_eq i ⟨411, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow411
    else
      if below2 : i.val < 414 then
        if below3 : i.val < 413 then
          witness_mem_of_val_eq i ⟨412, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow412
        else
          witness_mem_of_val_eq i ⟨413, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow413
      else
        if below3 : i.val < 415 then
          witness_mem_of_val_eq i ⟨414, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow414
        else
          witness_mem_of_val_eq i ⟨415, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow415

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_416 (i : Fin 1448) (lower : 416 ≤ i.val)
    (upper : i.val < 432) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 424 then
    if below1 : i.val < 420 then
      if below2 : i.val < 418 then
        if below3 : i.val < 417 then
          witness_mem_of_val_eq i ⟨416, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow416
        else
          witness_mem_of_val_eq i ⟨417, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow417
      else
        if below3 : i.val < 419 then
          witness_mem_of_val_eq i ⟨418, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow418
        else
          witness_mem_of_val_eq i ⟨419, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow419
    else
      if below2 : i.val < 422 then
        if below3 : i.val < 421 then
          witness_mem_of_val_eq i ⟨420, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow420
        else
          witness_mem_of_val_eq i ⟨421, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow421
      else
        if below3 : i.val < 423 then
          witness_mem_of_val_eq i ⟨422, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow422
        else
          witness_mem_of_val_eq i ⟨423, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow423
  else
    if below1 : i.val < 428 then
      if below2 : i.val < 426 then
        if below3 : i.val < 425 then
          witness_mem_of_val_eq i ⟨424, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow424
        else
          witness_mem_of_val_eq i ⟨425, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow425
      else
        if below3 : i.val < 427 then
          witness_mem_of_val_eq i ⟨426, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow426
        else
          witness_mem_of_val_eq i ⟨427, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow427
    else
      if below2 : i.val < 430 then
        if below3 : i.val < 429 then
          witness_mem_of_val_eq i ⟨428, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow428
        else
          witness_mem_of_val_eq i ⟨429, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow429
      else
        if below3 : i.val < 431 then
          witness_mem_of_val_eq i ⟨430, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow430
        else
          witness_mem_of_val_eq i ⟨431, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow431

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_432 (i : Fin 1448) (lower : 432 ≤ i.val)
    (upper : i.val < 448) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 440 then
    if below1 : i.val < 436 then
      if below2 : i.val < 434 then
        if below3 : i.val < 433 then
          witness_mem_of_val_eq i ⟨432, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow432
        else
          witness_mem_of_val_eq i ⟨433, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow433
      else
        if below3 : i.val < 435 then
          witness_mem_of_val_eq i ⟨434, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow434
        else
          witness_mem_of_val_eq i ⟨435, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow435
    else
      if below2 : i.val < 438 then
        if below3 : i.val < 437 then
          witness_mem_of_val_eq i ⟨436, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow436
        else
          witness_mem_of_val_eq i ⟨437, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow437
      else
        if below3 : i.val < 439 then
          witness_mem_of_val_eq i ⟨438, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow438
        else
          witness_mem_of_val_eq i ⟨439, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow439
  else
    if below1 : i.val < 444 then
      if below2 : i.val < 442 then
        if below3 : i.val < 441 then
          witness_mem_of_val_eq i ⟨440, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow440
        else
          witness_mem_of_val_eq i ⟨441, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow441
      else
        if below3 : i.val < 443 then
          witness_mem_of_val_eq i ⟨442, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow442
        else
          witness_mem_of_val_eq i ⟨443, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow443
    else
      if below2 : i.val < 446 then
        if below3 : i.val < 445 then
          witness_mem_of_val_eq i ⟨444, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow444
        else
          witness_mem_of_val_eq i ⟨445, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow445
      else
        if below3 : i.val < 447 then
          witness_mem_of_val_eq i ⟨446, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow446
        else
          witness_mem_of_val_eq i ⟨447, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow447

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_448 (i : Fin 1448) (lower : 448 ≤ i.val)
    (upper : i.val < 464) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 456 then
    if below1 : i.val < 452 then
      if below2 : i.val < 450 then
        if below3 : i.val < 449 then
          witness_mem_of_val_eq i ⟨448, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow448
        else
          witness_mem_of_val_eq i ⟨449, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow449
      else
        if below3 : i.val < 451 then
          witness_mem_of_val_eq i ⟨450, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow450
        else
          witness_mem_of_val_eq i ⟨451, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow451
    else
      if below2 : i.val < 454 then
        if below3 : i.val < 453 then
          witness_mem_of_val_eq i ⟨452, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow452
        else
          witness_mem_of_val_eq i ⟨453, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow453
      else
        if below3 : i.val < 455 then
          witness_mem_of_val_eq i ⟨454, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow454
        else
          witness_mem_of_val_eq i ⟨455, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow455
  else
    if below1 : i.val < 460 then
      if below2 : i.val < 458 then
        if below3 : i.val < 457 then
          witness_mem_of_val_eq i ⟨456, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow456
        else
          witness_mem_of_val_eq i ⟨457, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow457
      else
        if below3 : i.val < 459 then
          witness_mem_of_val_eq i ⟨458, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow458
        else
          witness_mem_of_val_eq i ⟨459, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow459
    else
      if below2 : i.val < 462 then
        if below3 : i.val < 461 then
          witness_mem_of_val_eq i ⟨460, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow460
        else
          witness_mem_of_val_eq i ⟨461, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow461
      else
        if below3 : i.val < 463 then
          witness_mem_of_val_eq i ⟨462, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow462
        else
          witness_mem_of_val_eq i ⟨463, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow463

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_464 (i : Fin 1448) (lower : 464 ≤ i.val)
    (upper : i.val < 480) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 472 then
    if below1 : i.val < 468 then
      if below2 : i.val < 466 then
        if below3 : i.val < 465 then
          witness_mem_of_val_eq i ⟨464, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow464
        else
          witness_mem_of_val_eq i ⟨465, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow465
      else
        if below3 : i.val < 467 then
          witness_mem_of_val_eq i ⟨466, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow466
        else
          witness_mem_of_val_eq i ⟨467, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow467
    else
      if below2 : i.val < 470 then
        if below3 : i.val < 469 then
          witness_mem_of_val_eq i ⟨468, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow468
        else
          witness_mem_of_val_eq i ⟨469, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow469
      else
        if below3 : i.val < 471 then
          witness_mem_of_val_eq i ⟨470, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow470
        else
          witness_mem_of_val_eq i ⟨471, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow471
  else
    if below1 : i.val < 476 then
      if below2 : i.val < 474 then
        if below3 : i.val < 473 then
          witness_mem_of_val_eq i ⟨472, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow472
        else
          witness_mem_of_val_eq i ⟨473, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow473
      else
        if below3 : i.val < 475 then
          witness_mem_of_val_eq i ⟨474, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow474
        else
          witness_mem_of_val_eq i ⟨475, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow475
    else
      if below2 : i.val < 478 then
        if below3 : i.val < 477 then
          witness_mem_of_val_eq i ⟨476, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow476
        else
          witness_mem_of_val_eq i ⟨477, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow477
      else
        if below3 : i.val < 479 then
          witness_mem_of_val_eq i ⟨478, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow478
        else
          witness_mem_of_val_eq i ⟨479, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow479

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses
