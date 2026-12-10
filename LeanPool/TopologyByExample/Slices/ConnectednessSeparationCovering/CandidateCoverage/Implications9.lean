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
theorem satisfies_range_768 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 768 ≤ i.val) (upper : i.val < 784) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 776 then
    if below1 : i.val < 772 then
      if below2 : i.val < 770 then
        if below3 : i.val < 769 then
          satisfies_of_val_eq X i ⟨768, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies768 X)
        else
          satisfies_of_val_eq X i ⟨769, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies769 X)
      else
        if below3 : i.val < 771 then
          satisfies_of_val_eq X i ⟨770, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies770 X)
        else
          satisfies_of_val_eq X i ⟨771, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies771 X)
    else
      if below2 : i.val < 774 then
        if below3 : i.val < 773 then
          satisfies_of_val_eq X i ⟨772, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies772 X)
        else
          satisfies_of_val_eq X i ⟨773, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies773 X)
      else
        if below3 : i.val < 775 then
          satisfies_of_val_eq X i ⟨774, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies774 X)
        else
          satisfies_of_val_eq X i ⟨775, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies775 X)
  else
    if below1 : i.val < 780 then
      if below2 : i.val < 778 then
        if below3 : i.val < 777 then
          satisfies_of_val_eq X i ⟨776, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies776 X)
        else
          satisfies_of_val_eq X i ⟨777, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies777 X)
      else
        if below3 : i.val < 779 then
          satisfies_of_val_eq X i ⟨778, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies778 X)
        else
          satisfies_of_val_eq X i ⟨779, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies779 X)
    else
      if below2 : i.val < 782 then
        if below3 : i.val < 781 then
          satisfies_of_val_eq X i ⟨780, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies780 X)
        else
          satisfies_of_val_eq X i ⟨781, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies781 X)
      else
        if below3 : i.val < 783 then
          satisfies_of_val_eq X i ⟨782, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies782 X)
        else
          satisfies_of_val_eq X i ⟨783, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies783 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_784 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 784 ≤ i.val) (upper : i.val < 800) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 792 then
    if below1 : i.val < 788 then
      if below2 : i.val < 786 then
        if below3 : i.val < 785 then
          satisfies_of_val_eq X i ⟨784, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies784 X)
        else
          satisfies_of_val_eq X i ⟨785, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies785 X)
      else
        if below3 : i.val < 787 then
          satisfies_of_val_eq X i ⟨786, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies786 X)
        else
          satisfies_of_val_eq X i ⟨787, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies787 X)
    else
      if below2 : i.val < 790 then
        if below3 : i.val < 789 then
          satisfies_of_val_eq X i ⟨788, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies788 X)
        else
          satisfies_of_val_eq X i ⟨789, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies789 X)
      else
        if below3 : i.val < 791 then
          satisfies_of_val_eq X i ⟨790, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies790 X)
        else
          satisfies_of_val_eq X i ⟨791, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies791 X)
  else
    if below1 : i.val < 796 then
      if below2 : i.val < 794 then
        if below3 : i.val < 793 then
          satisfies_of_val_eq X i ⟨792, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies792 X)
        else
          satisfies_of_val_eq X i ⟨793, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies793 X)
      else
        if below3 : i.val < 795 then
          satisfies_of_val_eq X i ⟨794, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies794 X)
        else
          satisfies_of_val_eq X i ⟨795, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies795 X)
    else
      if below2 : i.val < 798 then
        if below3 : i.val < 797 then
          satisfies_of_val_eq X i ⟨796, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies796 X)
        else
          satisfies_of_val_eq X i ⟨797, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies797 X)
      else
        if below3 : i.val < 799 then
          satisfies_of_val_eq X i ⟨798, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies798 X)
        else
          satisfies_of_val_eq X i ⟨799, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies799 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_800 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 800 ≤ i.val) (upper : i.val < 816) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 808 then
    if below1 : i.val < 804 then
      if below2 : i.val < 802 then
        if below3 : i.val < 801 then
          satisfies_of_val_eq X i ⟨800, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies800 X)
        else
          satisfies_of_val_eq X i ⟨801, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies801 X)
      else
        if below3 : i.val < 803 then
          satisfies_of_val_eq X i ⟨802, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies802 X)
        else
          satisfies_of_val_eq X i ⟨803, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies803 X)
    else
      if below2 : i.val < 806 then
        if below3 : i.val < 805 then
          satisfies_of_val_eq X i ⟨804, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies804 X)
        else
          satisfies_of_val_eq X i ⟨805, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies805 X)
      else
        if below3 : i.val < 807 then
          satisfies_of_val_eq X i ⟨806, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies806 X)
        else
          satisfies_of_val_eq X i ⟨807, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies807 X)
  else
    if below1 : i.val < 812 then
      if below2 : i.val < 810 then
        if below3 : i.val < 809 then
          satisfies_of_val_eq X i ⟨808, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies808 X)
        else
          satisfies_of_val_eq X i ⟨809, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies809 X)
      else
        if below3 : i.val < 811 then
          satisfies_of_val_eq X i ⟨810, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies810 X)
        else
          satisfies_of_val_eq X i ⟨811, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies811 X)
    else
      if below2 : i.val < 814 then
        if below3 : i.val < 813 then
          satisfies_of_val_eq X i ⟨812, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies812 X)
        else
          satisfies_of_val_eq X i ⟨813, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies813 X)
      else
        if below3 : i.val < 815 then
          satisfies_of_val_eq X i ⟨814, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies814 X)
        else
          satisfies_of_val_eq X i ⟨815, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies815 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_816 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 816 ≤ i.val) (upper : i.val < 832) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 824 then
    if below1 : i.val < 820 then
      if below2 : i.val < 818 then
        if below3 : i.val < 817 then
          satisfies_of_val_eq X i ⟨816, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies816 X)
        else
          satisfies_of_val_eq X i ⟨817, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies817 X)
      else
        if below3 : i.val < 819 then
          satisfies_of_val_eq X i ⟨818, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies818 X)
        else
          satisfies_of_val_eq X i ⟨819, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies819 X)
    else
      if below2 : i.val < 822 then
        if below3 : i.val < 821 then
          satisfies_of_val_eq X i ⟨820, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies820 X)
        else
          satisfies_of_val_eq X i ⟨821, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies821 X)
      else
        if below3 : i.val < 823 then
          satisfies_of_val_eq X i ⟨822, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies822 X)
        else
          satisfies_of_val_eq X i ⟨823, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies823 X)
  else
    if below1 : i.val < 828 then
      if below2 : i.val < 826 then
        if below3 : i.val < 825 then
          satisfies_of_val_eq X i ⟨824, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies824 X)
        else
          satisfies_of_val_eq X i ⟨825, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies825 X)
      else
        if below3 : i.val < 827 then
          satisfies_of_val_eq X i ⟨826, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies826 X)
        else
          satisfies_of_val_eq X i ⟨827, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies827 X)
    else
      if below2 : i.val < 830 then
        if below3 : i.val < 829 then
          satisfies_of_val_eq X i ⟨828, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies828 X)
        else
          satisfies_of_val_eq X i ⟨829, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies829 X)
      else
        if below3 : i.val < 831 then
          satisfies_of_val_eq X i ⟨830, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies830 X)
        else
          satisfies_of_val_eq X i ⟨831, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies831 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_832 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 832 ≤ i.val) (upper : i.val < 848) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 840 then
    if below1 : i.val < 836 then
      if below2 : i.val < 834 then
        if below3 : i.val < 833 then
          satisfies_of_val_eq X i ⟨832, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies832 X)
        else
          satisfies_of_val_eq X i ⟨833, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies833 X)
      else
        if below3 : i.val < 835 then
          satisfies_of_val_eq X i ⟨834, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies834 X)
        else
          satisfies_of_val_eq X i ⟨835, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies835 X)
    else
      if below2 : i.val < 838 then
        if below3 : i.val < 837 then
          satisfies_of_val_eq X i ⟨836, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies836 X)
        else
          satisfies_of_val_eq X i ⟨837, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies837 X)
      else
        if below3 : i.val < 839 then
          satisfies_of_val_eq X i ⟨838, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies838 X)
        else
          satisfies_of_val_eq X i ⟨839, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies839 X)
  else
    if below1 : i.val < 844 then
      if below2 : i.val < 842 then
        if below3 : i.val < 841 then
          satisfies_of_val_eq X i ⟨840, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies840 X)
        else
          satisfies_of_val_eq X i ⟨841, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies841 X)
      else
        if below3 : i.val < 843 then
          satisfies_of_val_eq X i ⟨842, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies842 X)
        else
          satisfies_of_val_eq X i ⟨843, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies843 X)
    else
      if below2 : i.val < 846 then
        if below3 : i.val < 845 then
          satisfies_of_val_eq X i ⟨844, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies844 X)
        else
          satisfies_of_val_eq X i ⟨845, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies845 X)
      else
        if below3 : i.val < 847 then
          satisfies_of_val_eq X i ⟨846, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies846 X)
        else
          satisfies_of_val_eq X i ⟨847, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies847 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_848 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 848 ≤ i.val) (upper : i.val < 864) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 856 then
    if below1 : i.val < 852 then
      if below2 : i.val < 850 then
        if below3 : i.val < 849 then
          satisfies_of_val_eq X i ⟨848, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies848 X)
        else
          satisfies_of_val_eq X i ⟨849, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies849 X)
      else
        if below3 : i.val < 851 then
          satisfies_of_val_eq X i ⟨850, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies850 X)
        else
          satisfies_of_val_eq X i ⟨851, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies851 X)
    else
      if below2 : i.val < 854 then
        if below3 : i.val < 853 then
          satisfies_of_val_eq X i ⟨852, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies852 X)
        else
          satisfies_of_val_eq X i ⟨853, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies853 X)
      else
        if below3 : i.val < 855 then
          satisfies_of_val_eq X i ⟨854, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies854 X)
        else
          satisfies_of_val_eq X i ⟨855, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies855 X)
  else
    if below1 : i.val < 860 then
      if below2 : i.val < 858 then
        if below3 : i.val < 857 then
          satisfies_of_val_eq X i ⟨856, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies856 X)
        else
          satisfies_of_val_eq X i ⟨857, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies857 X)
      else
        if below3 : i.val < 859 then
          satisfies_of_val_eq X i ⟨858, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies858 X)
        else
          satisfies_of_val_eq X i ⟨859, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies859 X)
    else
      if below2 : i.val < 862 then
        if below3 : i.val < 861 then
          satisfies_of_val_eq X i ⟨860, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies860 X)
        else
          satisfies_of_val_eq X i ⟨861, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies861 X)
      else
        if below3 : i.val < 863 then
          satisfies_of_val_eq X i ⟨862, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies862 X)
        else
          satisfies_of_val_eq X i ⟨863, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies863 X)

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
