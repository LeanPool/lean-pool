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
theorem witness_range_768 (i : Fin 1448) (lower : 768 ≤ i.val)
    (upper : i.val < 784) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 776 then
    if below1 : i.val < 772 then
      if below2 : i.val < 770 then
        if below3 : i.val < 769 then
          witness_mem_of_val_eq i ⟨768, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow768
        else
          witness_mem_of_val_eq i ⟨769, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow769
      else
        if below3 : i.val < 771 then
          witness_mem_of_val_eq i ⟨770, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow770
        else
          witness_mem_of_val_eq i ⟨771, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow771
    else
      if below2 : i.val < 774 then
        if below3 : i.val < 773 then
          witness_mem_of_val_eq i ⟨772, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow772
        else
          witness_mem_of_val_eq i ⟨773, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow773
      else
        if below3 : i.val < 775 then
          witness_mem_of_val_eq i ⟨774, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow774
        else
          witness_mem_of_val_eq i ⟨775, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow775
  else
    if below1 : i.val < 780 then
      if below2 : i.val < 778 then
        if below3 : i.val < 777 then
          witness_mem_of_val_eq i ⟨776, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow776
        else
          witness_mem_of_val_eq i ⟨777, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow777
      else
        if below3 : i.val < 779 then
          witness_mem_of_val_eq i ⟨778, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow778
        else
          witness_mem_of_val_eq i ⟨779, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow779
    else
      if below2 : i.val < 782 then
        if below3 : i.val < 781 then
          witness_mem_of_val_eq i ⟨780, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow780
        else
          witness_mem_of_val_eq i ⟨781, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow781
      else
        if below3 : i.val < 783 then
          witness_mem_of_val_eq i ⟨782, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow782
        else
          witness_mem_of_val_eq i ⟨783, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow783

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_784 (i : Fin 1448) (lower : 784 ≤ i.val)
    (upper : i.val < 800) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 792 then
    if below1 : i.val < 788 then
      if below2 : i.val < 786 then
        if below3 : i.val < 785 then
          witness_mem_of_val_eq i ⟨784, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow784
        else
          witness_mem_of_val_eq i ⟨785, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow785
      else
        if below3 : i.val < 787 then
          witness_mem_of_val_eq i ⟨786, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow786
        else
          witness_mem_of_val_eq i ⟨787, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow787
    else
      if below2 : i.val < 790 then
        if below3 : i.val < 789 then
          witness_mem_of_val_eq i ⟨788, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow788
        else
          witness_mem_of_val_eq i ⟨789, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow789
      else
        if below3 : i.val < 791 then
          witness_mem_of_val_eq i ⟨790, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow790
        else
          witness_mem_of_val_eq i ⟨791, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow791
  else
    if below1 : i.val < 796 then
      if below2 : i.val < 794 then
        if below3 : i.val < 793 then
          witness_mem_of_val_eq i ⟨792, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow792
        else
          witness_mem_of_val_eq i ⟨793, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow793
      else
        if below3 : i.val < 795 then
          witness_mem_of_val_eq i ⟨794, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow794
        else
          witness_mem_of_val_eq i ⟨795, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow795
    else
      if below2 : i.val < 798 then
        if below3 : i.val < 797 then
          witness_mem_of_val_eq i ⟨796, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow796
        else
          witness_mem_of_val_eq i ⟨797, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow797
      else
        if below3 : i.val < 799 then
          witness_mem_of_val_eq i ⟨798, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow798
        else
          witness_mem_of_val_eq i ⟨799, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow799

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_800 (i : Fin 1448) (lower : 800 ≤ i.val)
    (upper : i.val < 816) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 808 then
    if below1 : i.val < 804 then
      if below2 : i.val < 802 then
        if below3 : i.val < 801 then
          witness_mem_of_val_eq i ⟨800, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow800
        else
          witness_mem_of_val_eq i ⟨801, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow801
      else
        if below3 : i.val < 803 then
          witness_mem_of_val_eq i ⟨802, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow802
        else
          witness_mem_of_val_eq i ⟨803, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow803
    else
      if below2 : i.val < 806 then
        if below3 : i.val < 805 then
          witness_mem_of_val_eq i ⟨804, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow804
        else
          witness_mem_of_val_eq i ⟨805, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow805
      else
        if below3 : i.val < 807 then
          witness_mem_of_val_eq i ⟨806, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow806
        else
          witness_mem_of_val_eq i ⟨807, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow807
  else
    if below1 : i.val < 812 then
      if below2 : i.val < 810 then
        if below3 : i.val < 809 then
          witness_mem_of_val_eq i ⟨808, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow808
        else
          witness_mem_of_val_eq i ⟨809, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow809
      else
        if below3 : i.val < 811 then
          witness_mem_of_val_eq i ⟨810, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow810
        else
          witness_mem_of_val_eq i ⟨811, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow811
    else
      if below2 : i.val < 814 then
        if below3 : i.val < 813 then
          witness_mem_of_val_eq i ⟨812, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow812
        else
          witness_mem_of_val_eq i ⟨813, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow813
      else
        if below3 : i.val < 815 then
          witness_mem_of_val_eq i ⟨814, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow814
        else
          witness_mem_of_val_eq i ⟨815, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow815

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_816 (i : Fin 1448) (lower : 816 ≤ i.val)
    (upper : i.val < 832) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 824 then
    if below1 : i.val < 820 then
      if below2 : i.val < 818 then
        if below3 : i.val < 817 then
          witness_mem_of_val_eq i ⟨816, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow816
        else
          witness_mem_of_val_eq i ⟨817, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow817
      else
        if below3 : i.val < 819 then
          witness_mem_of_val_eq i ⟨818, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow818
        else
          witness_mem_of_val_eq i ⟨819, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow819
    else
      if below2 : i.val < 822 then
        if below3 : i.val < 821 then
          witness_mem_of_val_eq i ⟨820, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow820
        else
          witness_mem_of_val_eq i ⟨821, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow821
      else
        if below3 : i.val < 823 then
          witness_mem_of_val_eq i ⟨822, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow822
        else
          witness_mem_of_val_eq i ⟨823, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow823
  else
    if below1 : i.val < 828 then
      if below2 : i.val < 826 then
        if below3 : i.val < 825 then
          witness_mem_of_val_eq i ⟨824, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow824
        else
          witness_mem_of_val_eq i ⟨825, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow825
      else
        if below3 : i.val < 827 then
          witness_mem_of_val_eq i ⟨826, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow826
        else
          witness_mem_of_val_eq i ⟨827, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow827
    else
      if below2 : i.val < 830 then
        if below3 : i.val < 829 then
          witness_mem_of_val_eq i ⟨828, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow828
        else
          witness_mem_of_val_eq i ⟨829, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow829
      else
        if below3 : i.val < 831 then
          witness_mem_of_val_eq i ⟨830, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow830
        else
          witness_mem_of_val_eq i ⟨831, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow831

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_832 (i : Fin 1448) (lower : 832 ≤ i.val)
    (upper : i.val < 848) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 840 then
    if below1 : i.val < 836 then
      if below2 : i.val < 834 then
        if below3 : i.val < 833 then
          witness_mem_of_val_eq i ⟨832, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow832
        else
          witness_mem_of_val_eq i ⟨833, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow833
      else
        if below3 : i.val < 835 then
          witness_mem_of_val_eq i ⟨834, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow834
        else
          witness_mem_of_val_eq i ⟨835, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow835
    else
      if below2 : i.val < 838 then
        if below3 : i.val < 837 then
          witness_mem_of_val_eq i ⟨836, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow836
        else
          witness_mem_of_val_eq i ⟨837, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow837
      else
        if below3 : i.val < 839 then
          witness_mem_of_val_eq i ⟨838, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow838
        else
          witness_mem_of_val_eq i ⟨839, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow839
  else
    if below1 : i.val < 844 then
      if below2 : i.val < 842 then
        if below3 : i.val < 841 then
          witness_mem_of_val_eq i ⟨840, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow840
        else
          witness_mem_of_val_eq i ⟨841, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow841
      else
        if below3 : i.val < 843 then
          witness_mem_of_val_eq i ⟨842, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow842
        else
          witness_mem_of_val_eq i ⟨843, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow843
    else
      if below2 : i.val < 846 then
        if below3 : i.val < 845 then
          witness_mem_of_val_eq i ⟨844, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow844
        else
          witness_mem_of_val_eq i ⟨845, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow845
      else
        if below3 : i.val < 847 then
          witness_mem_of_val_eq i ⟨846, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow846
        else
          witness_mem_of_val_eq i ⟨847, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow847

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_848 (i : Fin 1448) (lower : 848 ≤ i.val)
    (upper : i.val < 864) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 856 then
    if below1 : i.val < 852 then
      if below2 : i.val < 850 then
        if below3 : i.val < 849 then
          witness_mem_of_val_eq i ⟨848, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow848
        else
          witness_mem_of_val_eq i ⟨849, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow849
      else
        if below3 : i.val < 851 then
          witness_mem_of_val_eq i ⟨850, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow850
        else
          witness_mem_of_val_eq i ⟨851, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow851
    else
      if below2 : i.val < 854 then
        if below3 : i.val < 853 then
          witness_mem_of_val_eq i ⟨852, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow852
        else
          witness_mem_of_val_eq i ⟨853, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow853
      else
        if below3 : i.val < 855 then
          witness_mem_of_val_eq i ⟨854, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow854
        else
          witness_mem_of_val_eq i ⟨855, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow855
  else
    if below1 : i.val < 860 then
      if below2 : i.val < 858 then
        if below3 : i.val < 857 then
          witness_mem_of_val_eq i ⟨856, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow856
        else
          witness_mem_of_val_eq i ⟨857, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow857
      else
        if below3 : i.val < 859 then
          witness_mem_of_val_eq i ⟨858, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow858
        else
          witness_mem_of_val_eq i ⟨859, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow859
    else
      if below2 : i.val < 862 then
        if below3 : i.val < 861 then
          witness_mem_of_val_eq i ⟨860, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow860
        else
          witness_mem_of_val_eq i ⟨861, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow861
      else
        if below3 : i.val < 863 then
          witness_mem_of_val_eq i ⟨862, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow862
        else
          witness_mem_of_val_eq i ⟨863, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow863

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses
