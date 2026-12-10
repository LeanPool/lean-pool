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
theorem witness_range_480 (i : Fin 1448) (lower : 480 ≤ i.val)
    (upper : i.val < 496) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 488 then
    if below1 : i.val < 484 then
      if below2 : i.val < 482 then
        if below3 : i.val < 481 then
          witness_mem_of_val_eq i ⟨480, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow480
        else
          witness_mem_of_val_eq i ⟨481, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow481
      else
        if below3 : i.val < 483 then
          witness_mem_of_val_eq i ⟨482, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow482
        else
          witness_mem_of_val_eq i ⟨483, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow483
    else
      if below2 : i.val < 486 then
        if below3 : i.val < 485 then
          witness_mem_of_val_eq i ⟨484, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow484
        else
          witness_mem_of_val_eq i ⟨485, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow485
      else
        if below3 : i.val < 487 then
          witness_mem_of_val_eq i ⟨486, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow486
        else
          witness_mem_of_val_eq i ⟨487, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow487
  else
    if below1 : i.val < 492 then
      if below2 : i.val < 490 then
        if below3 : i.val < 489 then
          witness_mem_of_val_eq i ⟨488, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow488
        else
          witness_mem_of_val_eq i ⟨489, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow489
      else
        if below3 : i.val < 491 then
          witness_mem_of_val_eq i ⟨490, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow490
        else
          witness_mem_of_val_eq i ⟨491, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow491
    else
      if below2 : i.val < 494 then
        if below3 : i.val < 493 then
          witness_mem_of_val_eq i ⟨492, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow492
        else
          witness_mem_of_val_eq i ⟨493, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow493
      else
        if below3 : i.val < 495 then
          witness_mem_of_val_eq i ⟨494, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow494
        else
          witness_mem_of_val_eq i ⟨495, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow495

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_496 (i : Fin 1448) (lower : 496 ≤ i.val)
    (upper : i.val < 512) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 504 then
    if below1 : i.val < 500 then
      if below2 : i.val < 498 then
        if below3 : i.val < 497 then
          witness_mem_of_val_eq i ⟨496, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow496
        else
          witness_mem_of_val_eq i ⟨497, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow497
      else
        if below3 : i.val < 499 then
          witness_mem_of_val_eq i ⟨498, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow498
        else
          witness_mem_of_val_eq i ⟨499, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow499
    else
      if below2 : i.val < 502 then
        if below3 : i.val < 501 then
          witness_mem_of_val_eq i ⟨500, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow500
        else
          witness_mem_of_val_eq i ⟨501, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow501
      else
        if below3 : i.val < 503 then
          witness_mem_of_val_eq i ⟨502, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow502
        else
          witness_mem_of_val_eq i ⟨503, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow503
  else
    if below1 : i.val < 508 then
      if below2 : i.val < 506 then
        if below3 : i.val < 505 then
          witness_mem_of_val_eq i ⟨504, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow504
        else
          witness_mem_of_val_eq i ⟨505, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow505
      else
        if below3 : i.val < 507 then
          witness_mem_of_val_eq i ⟨506, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow506
        else
          witness_mem_of_val_eq i ⟨507, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow507
    else
      if below2 : i.val < 510 then
        if below3 : i.val < 509 then
          witness_mem_of_val_eq i ⟨508, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow508
        else
          witness_mem_of_val_eq i ⟨509, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow509
      else
        if below3 : i.val < 511 then
          witness_mem_of_val_eq i ⟨510, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow510
        else
          witness_mem_of_val_eq i ⟨511, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow511

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_512 (i : Fin 1448) (lower : 512 ≤ i.val)
    (upper : i.val < 528) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 520 then
    if below1 : i.val < 516 then
      if below2 : i.val < 514 then
        if below3 : i.val < 513 then
          witness_mem_of_val_eq i ⟨512, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow512
        else
          witness_mem_of_val_eq i ⟨513, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow513
      else
        if below3 : i.val < 515 then
          witness_mem_of_val_eq i ⟨514, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow514
        else
          witness_mem_of_val_eq i ⟨515, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow515
    else
      if below2 : i.val < 518 then
        if below3 : i.val < 517 then
          witness_mem_of_val_eq i ⟨516, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow516
        else
          witness_mem_of_val_eq i ⟨517, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow517
      else
        if below3 : i.val < 519 then
          witness_mem_of_val_eq i ⟨518, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow518
        else
          witness_mem_of_val_eq i ⟨519, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow519
  else
    if below1 : i.val < 524 then
      if below2 : i.val < 522 then
        if below3 : i.val < 521 then
          witness_mem_of_val_eq i ⟨520, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow520
        else
          witness_mem_of_val_eq i ⟨521, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow521
      else
        if below3 : i.val < 523 then
          witness_mem_of_val_eq i ⟨522, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow522
        else
          witness_mem_of_val_eq i ⟨523, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow523
    else
      if below2 : i.val < 526 then
        if below3 : i.val < 525 then
          witness_mem_of_val_eq i ⟨524, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow524
        else
          witness_mem_of_val_eq i ⟨525, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow525
      else
        if below3 : i.val < 527 then
          witness_mem_of_val_eq i ⟨526, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow526
        else
          witness_mem_of_val_eq i ⟨527, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow527

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_528 (i : Fin 1448) (lower : 528 ≤ i.val)
    (upper : i.val < 544) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 536 then
    if below1 : i.val < 532 then
      if below2 : i.val < 530 then
        if below3 : i.val < 529 then
          witness_mem_of_val_eq i ⟨528, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow528
        else
          witness_mem_of_val_eq i ⟨529, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow529
      else
        if below3 : i.val < 531 then
          witness_mem_of_val_eq i ⟨530, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow530
        else
          witness_mem_of_val_eq i ⟨531, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow531
    else
      if below2 : i.val < 534 then
        if below3 : i.val < 533 then
          witness_mem_of_val_eq i ⟨532, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow532
        else
          witness_mem_of_val_eq i ⟨533, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow533
      else
        if below3 : i.val < 535 then
          witness_mem_of_val_eq i ⟨534, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow534
        else
          witness_mem_of_val_eq i ⟨535, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow535
  else
    if below1 : i.val < 540 then
      if below2 : i.val < 538 then
        if below3 : i.val < 537 then
          witness_mem_of_val_eq i ⟨536, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow536
        else
          witness_mem_of_val_eq i ⟨537, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow537
      else
        if below3 : i.val < 539 then
          witness_mem_of_val_eq i ⟨538, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow538
        else
          witness_mem_of_val_eq i ⟨539, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow539
    else
      if below2 : i.val < 542 then
        if below3 : i.val < 541 then
          witness_mem_of_val_eq i ⟨540, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow540
        else
          witness_mem_of_val_eq i ⟨541, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow541
      else
        if below3 : i.val < 543 then
          witness_mem_of_val_eq i ⟨542, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow542
        else
          witness_mem_of_val_eq i ⟨543, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow543

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_544 (i : Fin 1448) (lower : 544 ≤ i.val)
    (upper : i.val < 560) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 552 then
    if below1 : i.val < 548 then
      if below2 : i.val < 546 then
        if below3 : i.val < 545 then
          witness_mem_of_val_eq i ⟨544, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow544
        else
          witness_mem_of_val_eq i ⟨545, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow545
      else
        if below3 : i.val < 547 then
          witness_mem_of_val_eq i ⟨546, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow546
        else
          witness_mem_of_val_eq i ⟨547, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow547
    else
      if below2 : i.val < 550 then
        if below3 : i.val < 549 then
          witness_mem_of_val_eq i ⟨548, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow548
        else
          witness_mem_of_val_eq i ⟨549, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow549
      else
        if below3 : i.val < 551 then
          witness_mem_of_val_eq i ⟨550, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow550
        else
          witness_mem_of_val_eq i ⟨551, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow551
  else
    if below1 : i.val < 556 then
      if below2 : i.val < 554 then
        if below3 : i.val < 553 then
          witness_mem_of_val_eq i ⟨552, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow552
        else
          witness_mem_of_val_eq i ⟨553, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow553
      else
        if below3 : i.val < 555 then
          witness_mem_of_val_eq i ⟨554, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow554
        else
          witness_mem_of_val_eq i ⟨555, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow555
    else
      if below2 : i.val < 558 then
        if below3 : i.val < 557 then
          witness_mem_of_val_eq i ⟨556, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow556
        else
          witness_mem_of_val_eq i ⟨557, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow557
      else
        if below3 : i.val < 559 then
          witness_mem_of_val_eq i ⟨558, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow558
        else
          witness_mem_of_val_eq i ⟨559, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow559

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_560 (i : Fin 1448) (lower : 560 ≤ i.val)
    (upper : i.val < 576) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 568 then
    if below1 : i.val < 564 then
      if below2 : i.val < 562 then
        if below3 : i.val < 561 then
          witness_mem_of_val_eq i ⟨560, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow560
        else
          witness_mem_of_val_eq i ⟨561, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow561
      else
        if below3 : i.val < 563 then
          witness_mem_of_val_eq i ⟨562, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow562
        else
          witness_mem_of_val_eq i ⟨563, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow563
    else
      if below2 : i.val < 566 then
        if below3 : i.val < 565 then
          witness_mem_of_val_eq i ⟨564, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow564
        else
          witness_mem_of_val_eq i ⟨565, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow565
      else
        if below3 : i.val < 567 then
          witness_mem_of_val_eq i ⟨566, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow566
        else
          witness_mem_of_val_eq i ⟨567, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow567
  else
    if below1 : i.val < 572 then
      if below2 : i.val < 570 then
        if below3 : i.val < 569 then
          witness_mem_of_val_eq i ⟨568, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow568
        else
          witness_mem_of_val_eq i ⟨569, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow569
      else
        if below3 : i.val < 571 then
          witness_mem_of_val_eq i ⟨570, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow570
        else
          witness_mem_of_val_eq i ⟨571, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow571
    else
      if below2 : i.val < 574 then
        if below3 : i.val < 573 then
          witness_mem_of_val_eq i ⟨572, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow572
        else
          witness_mem_of_val_eq i ⟨573, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow573
      else
        if below3 : i.val < 575 then
          witness_mem_of_val_eq i ⟨574, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow574
        else
          witness_mem_of_val_eq i ⟨575, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow575

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses
