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
theorem satisfies_range_864 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 864 ≤ i.val) (upper : i.val < 880) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 872 then
    if below1 : i.val < 868 then
      if below2 : i.val < 866 then
        if below3 : i.val < 865 then
          satisfies_of_val_eq X i ⟨864, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies864 X)
        else
          satisfies_of_val_eq X i ⟨865, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies865 X)
      else
        if below3 : i.val < 867 then
          satisfies_of_val_eq X i ⟨866, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies866 X)
        else
          satisfies_of_val_eq X i ⟨867, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies867 X)
    else
      if below2 : i.val < 870 then
        if below3 : i.val < 869 then
          satisfies_of_val_eq X i ⟨868, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies868 X)
        else
          satisfies_of_val_eq X i ⟨869, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies869 X)
      else
        if below3 : i.val < 871 then
          satisfies_of_val_eq X i ⟨870, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies870 X)
        else
          satisfies_of_val_eq X i ⟨871, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies871 X)
  else
    if below1 : i.val < 876 then
      if below2 : i.val < 874 then
        if below3 : i.val < 873 then
          satisfies_of_val_eq X i ⟨872, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies872 X)
        else
          satisfies_of_val_eq X i ⟨873, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies873 X)
      else
        if below3 : i.val < 875 then
          satisfies_of_val_eq X i ⟨874, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies874 X)
        else
          satisfies_of_val_eq X i ⟨875, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies875 X)
    else
      if below2 : i.val < 878 then
        if below3 : i.val < 877 then
          satisfies_of_val_eq X i ⟨876, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies876 X)
        else
          satisfies_of_val_eq X i ⟨877, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies877 X)
      else
        if below3 : i.val < 879 then
          satisfies_of_val_eq X i ⟨878, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies878 X)
        else
          satisfies_of_val_eq X i ⟨879, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies879 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_880 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 880 ≤ i.val) (upper : i.val < 896) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 888 then
    if below1 : i.val < 884 then
      if below2 : i.val < 882 then
        if below3 : i.val < 881 then
          satisfies_of_val_eq X i ⟨880, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies880 X)
        else
          satisfies_of_val_eq X i ⟨881, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies881 X)
      else
        if below3 : i.val < 883 then
          satisfies_of_val_eq X i ⟨882, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies882 X)
        else
          satisfies_of_val_eq X i ⟨883, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies883 X)
    else
      if below2 : i.val < 886 then
        if below3 : i.val < 885 then
          satisfies_of_val_eq X i ⟨884, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies884 X)
        else
          satisfies_of_val_eq X i ⟨885, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies885 X)
      else
        if below3 : i.val < 887 then
          satisfies_of_val_eq X i ⟨886, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies886 X)
        else
          satisfies_of_val_eq X i ⟨887, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies887 X)
  else
    if below1 : i.val < 892 then
      if below2 : i.val < 890 then
        if below3 : i.val < 889 then
          satisfies_of_val_eq X i ⟨888, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies888 X)
        else
          satisfies_of_val_eq X i ⟨889, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies889 X)
      else
        if below3 : i.val < 891 then
          satisfies_of_val_eq X i ⟨890, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies890 X)
        else
          satisfies_of_val_eq X i ⟨891, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies891 X)
    else
      if below2 : i.val < 894 then
        if below3 : i.val < 893 then
          satisfies_of_val_eq X i ⟨892, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies892 X)
        else
          satisfies_of_val_eq X i ⟨893, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies893 X)
      else
        if below3 : i.val < 895 then
          satisfies_of_val_eq X i ⟨894, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies894 X)
        else
          satisfies_of_val_eq X i ⟨895, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies895 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_896 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 896 ≤ i.val) (upper : i.val < 912) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 904 then
    if below1 : i.val < 900 then
      if below2 : i.val < 898 then
        if below3 : i.val < 897 then
          satisfies_of_val_eq X i ⟨896, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies896 X)
        else
          satisfies_of_val_eq X i ⟨897, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies897 X)
      else
        if below3 : i.val < 899 then
          satisfies_of_val_eq X i ⟨898, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies898 X)
        else
          satisfies_of_val_eq X i ⟨899, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies899 X)
    else
      if below2 : i.val < 902 then
        if below3 : i.val < 901 then
          satisfies_of_val_eq X i ⟨900, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies900 X)
        else
          satisfies_of_val_eq X i ⟨901, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies901 X)
      else
        if below3 : i.val < 903 then
          satisfies_of_val_eq X i ⟨902, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies902 X)
        else
          satisfies_of_val_eq X i ⟨903, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies903 X)
  else
    if below1 : i.val < 908 then
      if below2 : i.val < 906 then
        if below3 : i.val < 905 then
          satisfies_of_val_eq X i ⟨904, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies904 X)
        else
          satisfies_of_val_eq X i ⟨905, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies905 X)
      else
        if below3 : i.val < 907 then
          satisfies_of_val_eq X i ⟨906, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies906 X)
        else
          satisfies_of_val_eq X i ⟨907, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies907 X)
    else
      if below2 : i.val < 910 then
        if below3 : i.val < 909 then
          satisfies_of_val_eq X i ⟨908, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies908 X)
        else
          satisfies_of_val_eq X i ⟨909, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies909 X)
      else
        if below3 : i.val < 911 then
          satisfies_of_val_eq X i ⟨910, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies910 X)
        else
          satisfies_of_val_eq X i ⟨911, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies911 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_912 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 912 ≤ i.val) (upper : i.val < 928) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 920 then
    if below1 : i.val < 916 then
      if below2 : i.val < 914 then
        if below3 : i.val < 913 then
          satisfies_of_val_eq X i ⟨912, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies912 X)
        else
          satisfies_of_val_eq X i ⟨913, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies913 X)
      else
        if below3 : i.val < 915 then
          satisfies_of_val_eq X i ⟨914, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies914 X)
        else
          satisfies_of_val_eq X i ⟨915, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies915 X)
    else
      if below2 : i.val < 918 then
        if below3 : i.val < 917 then
          satisfies_of_val_eq X i ⟨916, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies916 X)
        else
          satisfies_of_val_eq X i ⟨917, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies917 X)
      else
        if below3 : i.val < 919 then
          satisfies_of_val_eq X i ⟨918, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies918 X)
        else
          satisfies_of_val_eq X i ⟨919, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies919 X)
  else
    if below1 : i.val < 924 then
      if below2 : i.val < 922 then
        if below3 : i.val < 921 then
          satisfies_of_val_eq X i ⟨920, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies920 X)
        else
          satisfies_of_val_eq X i ⟨921, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies921 X)
      else
        if below3 : i.val < 923 then
          satisfies_of_val_eq X i ⟨922, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies922 X)
        else
          satisfies_of_val_eq X i ⟨923, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies923 X)
    else
      if below2 : i.val < 926 then
        if below3 : i.val < 925 then
          satisfies_of_val_eq X i ⟨924, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies924 X)
        else
          satisfies_of_val_eq X i ⟨925, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies925 X)
      else
        if below3 : i.val < 927 then
          satisfies_of_val_eq X i ⟨926, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies926 X)
        else
          satisfies_of_val_eq X i ⟨927, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies927 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_928 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 928 ≤ i.val) (upper : i.val < 944) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 936 then
    if below1 : i.val < 932 then
      if below2 : i.val < 930 then
        if below3 : i.val < 929 then
          satisfies_of_val_eq X i ⟨928, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies928 X)
        else
          satisfies_of_val_eq X i ⟨929, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies929 X)
      else
        if below3 : i.val < 931 then
          satisfies_of_val_eq X i ⟨930, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies930 X)
        else
          satisfies_of_val_eq X i ⟨931, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies931 X)
    else
      if below2 : i.val < 934 then
        if below3 : i.val < 933 then
          satisfies_of_val_eq X i ⟨932, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies932 X)
        else
          satisfies_of_val_eq X i ⟨933, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies933 X)
      else
        if below3 : i.val < 935 then
          satisfies_of_val_eq X i ⟨934, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies934 X)
        else
          satisfies_of_val_eq X i ⟨935, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies935 X)
  else
    if below1 : i.val < 940 then
      if below2 : i.val < 938 then
        if below3 : i.val < 937 then
          satisfies_of_val_eq X i ⟨936, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies936 X)
        else
          satisfies_of_val_eq X i ⟨937, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies937 X)
      else
        if below3 : i.val < 939 then
          satisfies_of_val_eq X i ⟨938, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies938 X)
        else
          satisfies_of_val_eq X i ⟨939, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies939 X)
    else
      if below2 : i.val < 942 then
        if below3 : i.val < 941 then
          satisfies_of_val_eq X i ⟨940, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies940 X)
        else
          satisfies_of_val_eq X i ⟨941, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies941 X)
      else
        if below3 : i.val < 943 then
          satisfies_of_val_eq X i ⟨942, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies942 X)
        else
          satisfies_of_val_eq X i ⟨943, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies943 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_944 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 944 ≤ i.val) (upper : i.val < 960) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 952 then
    if below1 : i.val < 948 then
      if below2 : i.val < 946 then
        if below3 : i.val < 945 then
          satisfies_of_val_eq X i ⟨944, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies944 X)
        else
          satisfies_of_val_eq X i ⟨945, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies945 X)
      else
        if below3 : i.val < 947 then
          satisfies_of_val_eq X i ⟨946, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies946 X)
        else
          satisfies_of_val_eq X i ⟨947, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies947 X)
    else
      if below2 : i.val < 950 then
        if below3 : i.val < 949 then
          satisfies_of_val_eq X i ⟨948, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies948 X)
        else
          satisfies_of_val_eq X i ⟨949, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies949 X)
      else
        if below3 : i.val < 951 then
          satisfies_of_val_eq X i ⟨950, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies950 X)
        else
          satisfies_of_val_eq X i ⟨951, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies951 X)
  else
    if below1 : i.val < 956 then
      if below2 : i.val < 954 then
        if below3 : i.val < 953 then
          satisfies_of_val_eq X i ⟨952, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies952 X)
        else
          satisfies_of_val_eq X i ⟨953, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies953 X)
      else
        if below3 : i.val < 955 then
          satisfies_of_val_eq X i ⟨954, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies954 X)
        else
          satisfies_of_val_eq X i ⟨955, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies955 X)
    else
      if below2 : i.val < 958 then
        if below3 : i.val < 957 then
          satisfies_of_val_eq X i ⟨956, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies956 X)
        else
          satisfies_of_val_eq X i ⟨957, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies957 X)
      else
        if below3 : i.val < 959 then
          satisfies_of_val_eq X i ⟨958, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies958 X)
        else
          satisfies_of_val_eq X i ⟨959, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies959 X)

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
