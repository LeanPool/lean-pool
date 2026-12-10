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
theorem witness_range_576 (i : Fin 1448) (lower : 576 ≤ i.val)
    (upper : i.val < 592) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 584 then
    if below1 : i.val < 580 then
      if below2 : i.val < 578 then
        if below3 : i.val < 577 then
          witness_mem_of_val_eq i ⟨576, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow576
        else
          witness_mem_of_val_eq i ⟨577, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow577
      else
        if below3 : i.val < 579 then
          witness_mem_of_val_eq i ⟨578, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow578
        else
          witness_mem_of_val_eq i ⟨579, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow579
    else
      if below2 : i.val < 582 then
        if below3 : i.val < 581 then
          witness_mem_of_val_eq i ⟨580, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow580
        else
          witness_mem_of_val_eq i ⟨581, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow581
      else
        if below3 : i.val < 583 then
          witness_mem_of_val_eq i ⟨582, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow582
        else
          witness_mem_of_val_eq i ⟨583, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow583
  else
    if below1 : i.val < 588 then
      if below2 : i.val < 586 then
        if below3 : i.val < 585 then
          witness_mem_of_val_eq i ⟨584, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow584
        else
          witness_mem_of_val_eq i ⟨585, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow585
      else
        if below3 : i.val < 587 then
          witness_mem_of_val_eq i ⟨586, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow586
        else
          witness_mem_of_val_eq i ⟨587, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow587
    else
      if below2 : i.val < 590 then
        if below3 : i.val < 589 then
          witness_mem_of_val_eq i ⟨588, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow588
        else
          witness_mem_of_val_eq i ⟨589, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow589
      else
        if below3 : i.val < 591 then
          witness_mem_of_val_eq i ⟨590, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow590
        else
          witness_mem_of_val_eq i ⟨591, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow591

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_592 (i : Fin 1448) (lower : 592 ≤ i.val)
    (upper : i.val < 608) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 600 then
    if below1 : i.val < 596 then
      if below2 : i.val < 594 then
        if below3 : i.val < 593 then
          witness_mem_of_val_eq i ⟨592, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow592
        else
          witness_mem_of_val_eq i ⟨593, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow593
      else
        if below3 : i.val < 595 then
          witness_mem_of_val_eq i ⟨594, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow594
        else
          witness_mem_of_val_eq i ⟨595, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow595
    else
      if below2 : i.val < 598 then
        if below3 : i.val < 597 then
          witness_mem_of_val_eq i ⟨596, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow596
        else
          witness_mem_of_val_eq i ⟨597, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow597
      else
        if below3 : i.val < 599 then
          witness_mem_of_val_eq i ⟨598, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow598
        else
          witness_mem_of_val_eq i ⟨599, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow599
  else
    if below1 : i.val < 604 then
      if below2 : i.val < 602 then
        if below3 : i.val < 601 then
          witness_mem_of_val_eq i ⟨600, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow600
        else
          witness_mem_of_val_eq i ⟨601, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow601
      else
        if below3 : i.val < 603 then
          witness_mem_of_val_eq i ⟨602, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow602
        else
          witness_mem_of_val_eq i ⟨603, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow603
    else
      if below2 : i.val < 606 then
        if below3 : i.val < 605 then
          witness_mem_of_val_eq i ⟨604, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow604
        else
          witness_mem_of_val_eq i ⟨605, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow605
      else
        if below3 : i.val < 607 then
          witness_mem_of_val_eq i ⟨606, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow606
        else
          witness_mem_of_val_eq i ⟨607, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow607

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_608 (i : Fin 1448) (lower : 608 ≤ i.val)
    (upper : i.val < 624) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 616 then
    if below1 : i.val < 612 then
      if below2 : i.val < 610 then
        if below3 : i.val < 609 then
          witness_mem_of_val_eq i ⟨608, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow608
        else
          witness_mem_of_val_eq i ⟨609, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow609
      else
        if below3 : i.val < 611 then
          witness_mem_of_val_eq i ⟨610, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow610
        else
          witness_mem_of_val_eq i ⟨611, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow611
    else
      if below2 : i.val < 614 then
        if below3 : i.val < 613 then
          witness_mem_of_val_eq i ⟨612, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow612
        else
          witness_mem_of_val_eq i ⟨613, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow613
      else
        if below3 : i.val < 615 then
          witness_mem_of_val_eq i ⟨614, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow614
        else
          witness_mem_of_val_eq i ⟨615, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow615
  else
    if below1 : i.val < 620 then
      if below2 : i.val < 618 then
        if below3 : i.val < 617 then
          witness_mem_of_val_eq i ⟨616, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow616
        else
          witness_mem_of_val_eq i ⟨617, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow617
      else
        if below3 : i.val < 619 then
          witness_mem_of_val_eq i ⟨618, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow618
        else
          witness_mem_of_val_eq i ⟨619, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow619
    else
      if below2 : i.val < 622 then
        if below3 : i.val < 621 then
          witness_mem_of_val_eq i ⟨620, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow620
        else
          witness_mem_of_val_eq i ⟨621, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow621
      else
        if below3 : i.val < 623 then
          witness_mem_of_val_eq i ⟨622, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow622
        else
          witness_mem_of_val_eq i ⟨623, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow623

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_624 (i : Fin 1448) (lower : 624 ≤ i.val)
    (upper : i.val < 640) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 632 then
    if below1 : i.val < 628 then
      if below2 : i.val < 626 then
        if below3 : i.val < 625 then
          witness_mem_of_val_eq i ⟨624, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow624
        else
          witness_mem_of_val_eq i ⟨625, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow625
      else
        if below3 : i.val < 627 then
          witness_mem_of_val_eq i ⟨626, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow626
        else
          witness_mem_of_val_eq i ⟨627, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow627
    else
      if below2 : i.val < 630 then
        if below3 : i.val < 629 then
          witness_mem_of_val_eq i ⟨628, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow628
        else
          witness_mem_of_val_eq i ⟨629, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow629
      else
        if below3 : i.val < 631 then
          witness_mem_of_val_eq i ⟨630, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow630
        else
          witness_mem_of_val_eq i ⟨631, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow631
  else
    if below1 : i.val < 636 then
      if below2 : i.val < 634 then
        if below3 : i.val < 633 then
          witness_mem_of_val_eq i ⟨632, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow632
        else
          witness_mem_of_val_eq i ⟨633, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow633
      else
        if below3 : i.val < 635 then
          witness_mem_of_val_eq i ⟨634, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow634
        else
          witness_mem_of_val_eq i ⟨635, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow635
    else
      if below2 : i.val < 638 then
        if below3 : i.val < 637 then
          witness_mem_of_val_eq i ⟨636, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow636
        else
          witness_mem_of_val_eq i ⟨637, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow637
      else
        if below3 : i.val < 639 then
          witness_mem_of_val_eq i ⟨638, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow638
        else
          witness_mem_of_val_eq i ⟨639, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow639

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_640 (i : Fin 1448) (lower : 640 ≤ i.val)
    (upper : i.val < 656) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 648 then
    if below1 : i.val < 644 then
      if below2 : i.val < 642 then
        if below3 : i.val < 641 then
          witness_mem_of_val_eq i ⟨640, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow640
        else
          witness_mem_of_val_eq i ⟨641, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow641
      else
        if below3 : i.val < 643 then
          witness_mem_of_val_eq i ⟨642, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow642
        else
          witness_mem_of_val_eq i ⟨643, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow643
    else
      if below2 : i.val < 646 then
        if below3 : i.val < 645 then
          witness_mem_of_val_eq i ⟨644, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow644
        else
          witness_mem_of_val_eq i ⟨645, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow645
      else
        if below3 : i.val < 647 then
          witness_mem_of_val_eq i ⟨646, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow646
        else
          witness_mem_of_val_eq i ⟨647, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow647
  else
    if below1 : i.val < 652 then
      if below2 : i.val < 650 then
        if below3 : i.val < 649 then
          witness_mem_of_val_eq i ⟨648, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow648
        else
          witness_mem_of_val_eq i ⟨649, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow649
      else
        if below3 : i.val < 651 then
          witness_mem_of_val_eq i ⟨650, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow650
        else
          witness_mem_of_val_eq i ⟨651, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow651
    else
      if below2 : i.val < 654 then
        if below3 : i.val < 653 then
          witness_mem_of_val_eq i ⟨652, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow652
        else
          witness_mem_of_val_eq i ⟨653, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow653
      else
        if below3 : i.val < 655 then
          witness_mem_of_val_eq i ⟨654, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow654
        else
          witness_mem_of_val_eq i ⟨655, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow655

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_656 (i : Fin 1448) (lower : 656 ≤ i.val)
    (upper : i.val < 672) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 664 then
    if below1 : i.val < 660 then
      if below2 : i.val < 658 then
        if below3 : i.val < 657 then
          witness_mem_of_val_eq i ⟨656, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow656
        else
          witness_mem_of_val_eq i ⟨657, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow657
      else
        if below3 : i.val < 659 then
          witness_mem_of_val_eq i ⟨658, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow658
        else
          witness_mem_of_val_eq i ⟨659, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow659
    else
      if below2 : i.val < 662 then
        if below3 : i.val < 661 then
          witness_mem_of_val_eq i ⟨660, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow660
        else
          witness_mem_of_val_eq i ⟨661, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow661
      else
        if below3 : i.val < 663 then
          witness_mem_of_val_eq i ⟨662, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow662
        else
          witness_mem_of_val_eq i ⟨663, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow663
  else
    if below1 : i.val < 668 then
      if below2 : i.val < 666 then
        if below3 : i.val < 665 then
          witness_mem_of_val_eq i ⟨664, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow664
        else
          witness_mem_of_val_eq i ⟨665, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow665
      else
        if below3 : i.val < 667 then
          witness_mem_of_val_eq i ⟨666, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow666
        else
          witness_mem_of_val_eq i ⟨667, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow667
    else
      if below2 : i.val < 670 then
        if below3 : i.val < 669 then
          witness_mem_of_val_eq i ⟨668, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow668
        else
          witness_mem_of_val_eq i ⟨669, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow669
      else
        if below3 : i.val < 671 then
          witness_mem_of_val_eq i ⟨670, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow670
        else
          witness_mem_of_val_eq i ⟨671, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow671

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses
