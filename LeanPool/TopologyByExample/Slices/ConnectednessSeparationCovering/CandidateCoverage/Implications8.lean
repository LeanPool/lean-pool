/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateCoverage.Definitions
public import LeanPool.TopologyByExample.Generated.StudyTheory

/-! # Topological validity of the candidate clauses -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates

universe u

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_672 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 672 ≤ i.val) (upper : i.val < 688) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 680 then
    if below1 : i.val < 676 then
      if below2 : i.val < 674 then
        if below3 : i.val < 673 then
          satisfies_of_val_eq X i ⟨672, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies672 X)
        else
          satisfies_of_val_eq X i ⟨673, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies673 X)
      else
        if below3 : i.val < 675 then
          satisfies_of_val_eq X i ⟨674, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies674 X)
        else
          satisfies_of_val_eq X i ⟨675, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies675 X)
    else
      if below2 : i.val < 678 then
        if below3 : i.val < 677 then
          satisfies_of_val_eq X i ⟨676, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies676 X)
        else
          satisfies_of_val_eq X i ⟨677, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies677 X)
      else
        if below3 : i.val < 679 then
          satisfies_of_val_eq X i ⟨678, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies678 X)
        else
          satisfies_of_val_eq X i ⟨679, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies679 X)
  else
    if below1 : i.val < 684 then
      if below2 : i.val < 682 then
        if below3 : i.val < 681 then
          satisfies_of_val_eq X i ⟨680, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies680 X)
        else
          satisfies_of_val_eq X i ⟨681, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies681 X)
      else
        if below3 : i.val < 683 then
          satisfies_of_val_eq X i ⟨682, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies682 X)
        else
          satisfies_of_val_eq X i ⟨683, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies683 X)
    else
      if below2 : i.val < 686 then
        if below3 : i.val < 685 then
          satisfies_of_val_eq X i ⟨684, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies684 X)
        else
          satisfies_of_val_eq X i ⟨685, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies685 X)
      else
        if below3 : i.val < 687 then
          satisfies_of_val_eq X i ⟨686, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies686 X)
        else
          satisfies_of_val_eq X i ⟨687, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies687 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_688 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 688 ≤ i.val) (upper : i.val < 704) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 696 then
    if below1 : i.val < 692 then
      if below2 : i.val < 690 then
        if below3 : i.val < 689 then
          satisfies_of_val_eq X i ⟨688, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies688 X)
        else
          satisfies_of_val_eq X i ⟨689, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies689 X)
      else
        if below3 : i.val < 691 then
          satisfies_of_val_eq X i ⟨690, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies690 X)
        else
          satisfies_of_val_eq X i ⟨691, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies691 X)
    else
      if below2 : i.val < 694 then
        if below3 : i.val < 693 then
          satisfies_of_val_eq X i ⟨692, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies692 X)
        else
          satisfies_of_val_eq X i ⟨693, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies693 X)
      else
        if below3 : i.val < 695 then
          satisfies_of_val_eq X i ⟨694, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies694 X)
        else
          satisfies_of_val_eq X i ⟨695, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies695 X)
  else
    if below1 : i.val < 700 then
      if below2 : i.val < 698 then
        if below3 : i.val < 697 then
          satisfies_of_val_eq X i ⟨696, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies696 X)
        else
          satisfies_of_val_eq X i ⟨697, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies697 X)
      else
        if below3 : i.val < 699 then
          satisfies_of_val_eq X i ⟨698, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies698 X)
        else
          satisfies_of_val_eq X i ⟨699, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies699 X)
    else
      if below2 : i.val < 702 then
        if below3 : i.val < 701 then
          satisfies_of_val_eq X i ⟨700, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies700 X)
        else
          satisfies_of_val_eq X i ⟨701, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies701 X)
      else
        if below3 : i.val < 703 then
          satisfies_of_val_eq X i ⟨702, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies702 X)
        else
          satisfies_of_val_eq X i ⟨703, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies703 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_704 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 704 ≤ i.val) (upper : i.val < 720) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 712 then
    if below1 : i.val < 708 then
      if below2 : i.val < 706 then
        if below3 : i.val < 705 then
          satisfies_of_val_eq X i ⟨704, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies704 X)
        else
          satisfies_of_val_eq X i ⟨705, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies705 X)
      else
        if below3 : i.val < 707 then
          satisfies_of_val_eq X i ⟨706, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies706 X)
        else
          satisfies_of_val_eq X i ⟨707, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies707 X)
    else
      if below2 : i.val < 710 then
        if below3 : i.val < 709 then
          satisfies_of_val_eq X i ⟨708, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies708 X)
        else
          satisfies_of_val_eq X i ⟨709, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies709 X)
      else
        if below3 : i.val < 711 then
          satisfies_of_val_eq X i ⟨710, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies710 X)
        else
          satisfies_of_val_eq X i ⟨711, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies711 X)
  else
    if below1 : i.val < 716 then
      if below2 : i.val < 714 then
        if below3 : i.val < 713 then
          satisfies_of_val_eq X i ⟨712, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies712 X)
        else
          satisfies_of_val_eq X i ⟨713, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies713 X)
      else
        if below3 : i.val < 715 then
          satisfies_of_val_eq X i ⟨714, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies714 X)
        else
          satisfies_of_val_eq X i ⟨715, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies715 X)
    else
      if below2 : i.val < 718 then
        if below3 : i.val < 717 then
          satisfies_of_val_eq X i ⟨716, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies716 X)
        else
          satisfies_of_val_eq X i ⟨717, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies717 X)
      else
        if below3 : i.val < 719 then
          satisfies_of_val_eq X i ⟨718, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies718 X)
        else
          satisfies_of_val_eq X i ⟨719, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies719 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_720 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 720 ≤ i.val) (upper : i.val < 736) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 728 then
    if below1 : i.val < 724 then
      if below2 : i.val < 722 then
        if below3 : i.val < 721 then
          satisfies_of_val_eq X i ⟨720, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies720 X)
        else
          satisfies_of_val_eq X i ⟨721, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies721 X)
      else
        if below3 : i.val < 723 then
          satisfies_of_val_eq X i ⟨722, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies722 X)
        else
          satisfies_of_val_eq X i ⟨723, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies723 X)
    else
      if below2 : i.val < 726 then
        if below3 : i.val < 725 then
          satisfies_of_val_eq X i ⟨724, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies724 X)
        else
          satisfies_of_val_eq X i ⟨725, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies725 X)
      else
        if below3 : i.val < 727 then
          satisfies_of_val_eq X i ⟨726, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies726 X)
        else
          satisfies_of_val_eq X i ⟨727, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies727 X)
  else
    if below1 : i.val < 732 then
      if below2 : i.val < 730 then
        if below3 : i.val < 729 then
          satisfies_of_val_eq X i ⟨728, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies728 X)
        else
          satisfies_of_val_eq X i ⟨729, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies729 X)
      else
        if below3 : i.val < 731 then
          satisfies_of_val_eq X i ⟨730, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies730 X)
        else
          satisfies_of_val_eq X i ⟨731, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies731 X)
    else
      if below2 : i.val < 734 then
        if below3 : i.val < 733 then
          satisfies_of_val_eq X i ⟨732, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies732 X)
        else
          satisfies_of_val_eq X i ⟨733, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies733 X)
      else
        if below3 : i.val < 735 then
          satisfies_of_val_eq X i ⟨734, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies734 X)
        else
          satisfies_of_val_eq X i ⟨735, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies735 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_736 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 736 ≤ i.val) (upper : i.val < 752) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 744 then
    if below1 : i.val < 740 then
      if below2 : i.val < 738 then
        if below3 : i.val < 737 then
          satisfies_of_val_eq X i ⟨736, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies736 X)
        else
          satisfies_of_val_eq X i ⟨737, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies737 X)
      else
        if below3 : i.val < 739 then
          satisfies_of_val_eq X i ⟨738, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies738 X)
        else
          satisfies_of_val_eq X i ⟨739, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies739 X)
    else
      if below2 : i.val < 742 then
        if below3 : i.val < 741 then
          satisfies_of_val_eq X i ⟨740, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies740 X)
        else
          satisfies_of_val_eq X i ⟨741, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies741 X)
      else
        if below3 : i.val < 743 then
          satisfies_of_val_eq X i ⟨742, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies742 X)
        else
          satisfies_of_val_eq X i ⟨743, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies743 X)
  else
    if below1 : i.val < 748 then
      if below2 : i.val < 746 then
        if below3 : i.val < 745 then
          satisfies_of_val_eq X i ⟨744, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies744 X)
        else
          satisfies_of_val_eq X i ⟨745, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies745 X)
      else
        if below3 : i.val < 747 then
          satisfies_of_val_eq X i ⟨746, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies746 X)
        else
          satisfies_of_val_eq X i ⟨747, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies747 X)
    else
      if below2 : i.val < 750 then
        if below3 : i.val < 749 then
          satisfies_of_val_eq X i ⟨748, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies748 X)
        else
          satisfies_of_val_eq X i ⟨749, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies749 X)
      else
        if below3 : i.val < 751 then
          satisfies_of_val_eq X i ⟨750, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies750 X)
        else
          satisfies_of_val_eq X i ⟨751, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies751 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_752 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 752 ≤ i.val) (upper : i.val < 768) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 760 then
    if below1 : i.val < 756 then
      if below2 : i.val < 754 then
        if below3 : i.val < 753 then
          satisfies_of_val_eq X i ⟨752, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies752 X)
        else
          satisfies_of_val_eq X i ⟨753, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies753 X)
      else
        if below3 : i.val < 755 then
          satisfies_of_val_eq X i ⟨754, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies754 X)
        else
          satisfies_of_val_eq X i ⟨755, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies755 X)
    else
      if below2 : i.val < 758 then
        if below3 : i.val < 757 then
          satisfies_of_val_eq X i ⟨756, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies756 X)
        else
          satisfies_of_val_eq X i ⟨757, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies757 X)
      else
        if below3 : i.val < 759 then
          satisfies_of_val_eq X i ⟨758, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies758 X)
        else
          satisfies_of_val_eq X i ⟨759, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies759 X)
  else
    if below1 : i.val < 764 then
      if below2 : i.val < 762 then
        if below3 : i.val < 761 then
          satisfies_of_val_eq X i ⟨760, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies760 X)
        else
          satisfies_of_val_eq X i ⟨761, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies761 X)
      else
        if below3 : i.val < 763 then
          satisfies_of_val_eq X i ⟨762, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies762 X)
        else
          satisfies_of_val_eq X i ⟨763, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies763 X)
    else
      if below2 : i.val < 766 then
        if below3 : i.val < 765 then
          satisfies_of_val_eq X i ⟨764, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies764 X)
        else
          satisfies_of_val_eq X i ⟨765, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies765 X)
      else
        if below3 : i.val < 767 then
          satisfies_of_val_eq X i ⟨766, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies766 X)
        else
          satisfies_of_val_eq X i ⟨767, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies767 X)

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
