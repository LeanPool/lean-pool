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
theorem witness_range_672 (i : Fin 1448) (lower : 672 ≤ i.val)
    (upper : i.val < 688) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 680 then
    if below1 : i.val < 676 then
      if below2 : i.val < 674 then
        if below3 : i.val < 673 then
          witness_mem_of_val_eq i ⟨672, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow672
        else
          witness_mem_of_val_eq i ⟨673, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow673
      else
        if below3 : i.val < 675 then
          witness_mem_of_val_eq i ⟨674, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow674
        else
          witness_mem_of_val_eq i ⟨675, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow675
    else
      if below2 : i.val < 678 then
        if below3 : i.val < 677 then
          witness_mem_of_val_eq i ⟨676, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow676
        else
          witness_mem_of_val_eq i ⟨677, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow677
      else
        if below3 : i.val < 679 then
          witness_mem_of_val_eq i ⟨678, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow678
        else
          witness_mem_of_val_eq i ⟨679, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow679
  else
    if below1 : i.val < 684 then
      if below2 : i.val < 682 then
        if below3 : i.val < 681 then
          witness_mem_of_val_eq i ⟨680, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow680
        else
          witness_mem_of_val_eq i ⟨681, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow681
      else
        if below3 : i.val < 683 then
          witness_mem_of_val_eq i ⟨682, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow682
        else
          witness_mem_of_val_eq i ⟨683, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow683
    else
      if below2 : i.val < 686 then
        if below3 : i.val < 685 then
          witness_mem_of_val_eq i ⟨684, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow684
        else
          witness_mem_of_val_eq i ⟨685, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow685
      else
        if below3 : i.val < 687 then
          witness_mem_of_val_eq i ⟨686, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow686
        else
          witness_mem_of_val_eq i ⟨687, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow687

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_688 (i : Fin 1448) (lower : 688 ≤ i.val)
    (upper : i.val < 704) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 696 then
    if below1 : i.val < 692 then
      if below2 : i.val < 690 then
        if below3 : i.val < 689 then
          witness_mem_of_val_eq i ⟨688, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow688
        else
          witness_mem_of_val_eq i ⟨689, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow689
      else
        if below3 : i.val < 691 then
          witness_mem_of_val_eq i ⟨690, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow690
        else
          witness_mem_of_val_eq i ⟨691, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow691
    else
      if below2 : i.val < 694 then
        if below3 : i.val < 693 then
          witness_mem_of_val_eq i ⟨692, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow692
        else
          witness_mem_of_val_eq i ⟨693, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow693
      else
        if below3 : i.val < 695 then
          witness_mem_of_val_eq i ⟨694, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow694
        else
          witness_mem_of_val_eq i ⟨695, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow695
  else
    if below1 : i.val < 700 then
      if below2 : i.val < 698 then
        if below3 : i.val < 697 then
          witness_mem_of_val_eq i ⟨696, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow696
        else
          witness_mem_of_val_eq i ⟨697, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow697
      else
        if below3 : i.val < 699 then
          witness_mem_of_val_eq i ⟨698, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow698
        else
          witness_mem_of_val_eq i ⟨699, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow699
    else
      if below2 : i.val < 702 then
        if below3 : i.val < 701 then
          witness_mem_of_val_eq i ⟨700, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow700
        else
          witness_mem_of_val_eq i ⟨701, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow701
      else
        if below3 : i.val < 703 then
          witness_mem_of_val_eq i ⟨702, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow702
        else
          witness_mem_of_val_eq i ⟨703, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow703

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_704 (i : Fin 1448) (lower : 704 ≤ i.val)
    (upper : i.val < 720) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 712 then
    if below1 : i.val < 708 then
      if below2 : i.val < 706 then
        if below3 : i.val < 705 then
          witness_mem_of_val_eq i ⟨704, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow704
        else
          witness_mem_of_val_eq i ⟨705, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow705
      else
        if below3 : i.val < 707 then
          witness_mem_of_val_eq i ⟨706, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow706
        else
          witness_mem_of_val_eq i ⟨707, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow707
    else
      if below2 : i.val < 710 then
        if below3 : i.val < 709 then
          witness_mem_of_val_eq i ⟨708, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow708
        else
          witness_mem_of_val_eq i ⟨709, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow709
      else
        if below3 : i.val < 711 then
          witness_mem_of_val_eq i ⟨710, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow710
        else
          witness_mem_of_val_eq i ⟨711, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow711
  else
    if below1 : i.val < 716 then
      if below2 : i.val < 714 then
        if below3 : i.val < 713 then
          witness_mem_of_val_eq i ⟨712, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow712
        else
          witness_mem_of_val_eq i ⟨713, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow713
      else
        if below3 : i.val < 715 then
          witness_mem_of_val_eq i ⟨714, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow714
        else
          witness_mem_of_val_eq i ⟨715, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow715
    else
      if below2 : i.val < 718 then
        if below3 : i.val < 717 then
          witness_mem_of_val_eq i ⟨716, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow716
        else
          witness_mem_of_val_eq i ⟨717, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow717
      else
        if below3 : i.val < 719 then
          witness_mem_of_val_eq i ⟨718, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow718
        else
          witness_mem_of_val_eq i ⟨719, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow719

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_720 (i : Fin 1448) (lower : 720 ≤ i.val)
    (upper : i.val < 736) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 728 then
    if below1 : i.val < 724 then
      if below2 : i.val < 722 then
        if below3 : i.val < 721 then
          witness_mem_of_val_eq i ⟨720, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow720
        else
          witness_mem_of_val_eq i ⟨721, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow721
      else
        if below3 : i.val < 723 then
          witness_mem_of_val_eq i ⟨722, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow722
        else
          witness_mem_of_val_eq i ⟨723, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow723
    else
      if below2 : i.val < 726 then
        if below3 : i.val < 725 then
          witness_mem_of_val_eq i ⟨724, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow724
        else
          witness_mem_of_val_eq i ⟨725, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow725
      else
        if below3 : i.val < 727 then
          witness_mem_of_val_eq i ⟨726, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow726
        else
          witness_mem_of_val_eq i ⟨727, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow727
  else
    if below1 : i.val < 732 then
      if below2 : i.val < 730 then
        if below3 : i.val < 729 then
          witness_mem_of_val_eq i ⟨728, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow728
        else
          witness_mem_of_val_eq i ⟨729, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow729
      else
        if below3 : i.val < 731 then
          witness_mem_of_val_eq i ⟨730, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow730
        else
          witness_mem_of_val_eq i ⟨731, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow731
    else
      if below2 : i.val < 734 then
        if below3 : i.val < 733 then
          witness_mem_of_val_eq i ⟨732, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow732
        else
          witness_mem_of_val_eq i ⟨733, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow733
      else
        if below3 : i.val < 735 then
          witness_mem_of_val_eq i ⟨734, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow734
        else
          witness_mem_of_val_eq i ⟨735, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow735

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_736 (i : Fin 1448) (lower : 736 ≤ i.val)
    (upper : i.val < 752) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 744 then
    if below1 : i.val < 740 then
      if below2 : i.val < 738 then
        if below3 : i.val < 737 then
          witness_mem_of_val_eq i ⟨736, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow736
        else
          witness_mem_of_val_eq i ⟨737, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow737
      else
        if below3 : i.val < 739 then
          witness_mem_of_val_eq i ⟨738, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow738
        else
          witness_mem_of_val_eq i ⟨739, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow739
    else
      if below2 : i.val < 742 then
        if below3 : i.val < 741 then
          witness_mem_of_val_eq i ⟨740, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow740
        else
          witness_mem_of_val_eq i ⟨741, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow741
      else
        if below3 : i.val < 743 then
          witness_mem_of_val_eq i ⟨742, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow742
        else
          witness_mem_of_val_eq i ⟨743, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow743
  else
    if below1 : i.val < 748 then
      if below2 : i.val < 746 then
        if below3 : i.val < 745 then
          witness_mem_of_val_eq i ⟨744, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow744
        else
          witness_mem_of_val_eq i ⟨745, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow745
      else
        if below3 : i.val < 747 then
          witness_mem_of_val_eq i ⟨746, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow746
        else
          witness_mem_of_val_eq i ⟨747, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow747
    else
      if below2 : i.val < 750 then
        if below3 : i.val < 749 then
          witness_mem_of_val_eq i ⟨748, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow748
        else
          witness_mem_of_val_eq i ⟨749, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow749
      else
        if below3 : i.val < 751 then
          witness_mem_of_val_eq i ⟨750, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow750
        else
          witness_mem_of_val_eq i ⟨751, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow751

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_752 (i : Fin 1448) (lower : 752 ≤ i.val)
    (upper : i.val < 768) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 760 then
    if below1 : i.val < 756 then
      if below2 : i.val < 754 then
        if below3 : i.val < 753 then
          witness_mem_of_val_eq i ⟨752, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow752
        else
          witness_mem_of_val_eq i ⟨753, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow753
      else
        if below3 : i.val < 755 then
          witness_mem_of_val_eq i ⟨754, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow754
        else
          witness_mem_of_val_eq i ⟨755, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow755
    else
      if below2 : i.val < 758 then
        if below3 : i.val < 757 then
          witness_mem_of_val_eq i ⟨756, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow756
        else
          witness_mem_of_val_eq i ⟨757, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow757
      else
        if below3 : i.val < 759 then
          witness_mem_of_val_eq i ⟨758, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow758
        else
          witness_mem_of_val_eq i ⟨759, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow759
  else
    if below1 : i.val < 764 then
      if below2 : i.val < 762 then
        if below3 : i.val < 761 then
          witness_mem_of_val_eq i ⟨760, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow760
        else
          witness_mem_of_val_eq i ⟨761, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow761
      else
        if below3 : i.val < 763 then
          witness_mem_of_val_eq i ⟨762, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow762
        else
          witness_mem_of_val_eq i ⟨763, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow763
    else
      if below2 : i.val < 766 then
        if below3 : i.val < 765 then
          witness_mem_of_val_eq i ⟨764, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow764
        else
          witness_mem_of_val_eq i ⟨765, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow765
      else
        if below3 : i.val < 767 then
          witness_mem_of_val_eq i ⟨766, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow766
        else
          witness_mem_of_val_eq i ⟨767, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow767

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses
