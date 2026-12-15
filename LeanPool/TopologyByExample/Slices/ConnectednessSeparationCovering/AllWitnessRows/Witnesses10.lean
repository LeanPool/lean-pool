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
theorem witness_range_864 (i : Fin 1448) (lower : 864 ≤ i.val)
    (upper : i.val < 880) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 872 then
    if below1 : i.val < 868 then
      if below2 : i.val < 866 then
        if below3 : i.val < 865 then
          witness_mem_of_val_eq i ⟨864, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow864
        else
          witness_mem_of_val_eq i ⟨865, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow865
      else
        if below3 : i.val < 867 then
          witness_mem_of_val_eq i ⟨866, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow866
        else
          witness_mem_of_val_eq i ⟨867, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow867
    else
      if below2 : i.val < 870 then
        if below3 : i.val < 869 then
          witness_mem_of_val_eq i ⟨868, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow868
        else
          witness_mem_of_val_eq i ⟨869, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow869
      else
        if below3 : i.val < 871 then
          witness_mem_of_val_eq i ⟨870, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow870
        else
          witness_mem_of_val_eq i ⟨871, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow871
  else
    if below1 : i.val < 876 then
      if below2 : i.val < 874 then
        if below3 : i.val < 873 then
          witness_mem_of_val_eq i ⟨872, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow872
        else
          witness_mem_of_val_eq i ⟨873, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow873
      else
        if below3 : i.val < 875 then
          witness_mem_of_val_eq i ⟨874, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow874
        else
          witness_mem_of_val_eq i ⟨875, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow875
    else
      if below2 : i.val < 878 then
        if below3 : i.val < 877 then
          witness_mem_of_val_eq i ⟨876, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow876
        else
          witness_mem_of_val_eq i ⟨877, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow877
      else
        if below3 : i.val < 879 then
          witness_mem_of_val_eq i ⟨878, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow878
        else
          witness_mem_of_val_eq i ⟨879, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow879

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_880 (i : Fin 1448) (lower : 880 ≤ i.val)
    (upper : i.val < 896) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 888 then
    if below1 : i.val < 884 then
      if below2 : i.val < 882 then
        if below3 : i.val < 881 then
          witness_mem_of_val_eq i ⟨880, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow880
        else
          witness_mem_of_val_eq i ⟨881, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow881
      else
        if below3 : i.val < 883 then
          witness_mem_of_val_eq i ⟨882, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow882
        else
          witness_mem_of_val_eq i ⟨883, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow883
    else
      if below2 : i.val < 886 then
        if below3 : i.val < 885 then
          witness_mem_of_val_eq i ⟨884, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow884
        else
          witness_mem_of_val_eq i ⟨885, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow885
      else
        if below3 : i.val < 887 then
          witness_mem_of_val_eq i ⟨886, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow886
        else
          witness_mem_of_val_eq i ⟨887, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow887
  else
    if below1 : i.val < 892 then
      if below2 : i.val < 890 then
        if below3 : i.val < 889 then
          witness_mem_of_val_eq i ⟨888, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow888
        else
          witness_mem_of_val_eq i ⟨889, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow889
      else
        if below3 : i.val < 891 then
          witness_mem_of_val_eq i ⟨890, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow890
        else
          witness_mem_of_val_eq i ⟨891, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow891
    else
      if below2 : i.val < 894 then
        if below3 : i.val < 893 then
          witness_mem_of_val_eq i ⟨892, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow892
        else
          witness_mem_of_val_eq i ⟨893, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow893
      else
        if below3 : i.val < 895 then
          witness_mem_of_val_eq i ⟨894, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow894
        else
          witness_mem_of_val_eq i ⟨895, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow895

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_896 (i : Fin 1448) (lower : 896 ≤ i.val)
    (upper : i.val < 912) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 904 then
    if below1 : i.val < 900 then
      if below2 : i.val < 898 then
        if below3 : i.val < 897 then
          witness_mem_of_val_eq i ⟨896, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow896
        else
          witness_mem_of_val_eq i ⟨897, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow897
      else
        if below3 : i.val < 899 then
          witness_mem_of_val_eq i ⟨898, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow898
        else
          witness_mem_of_val_eq i ⟨899, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow899
    else
      if below2 : i.val < 902 then
        if below3 : i.val < 901 then
          witness_mem_of_val_eq i ⟨900, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow900
        else
          witness_mem_of_val_eq i ⟨901, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow901
      else
        if below3 : i.val < 903 then
          witness_mem_of_val_eq i ⟨902, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow902
        else
          witness_mem_of_val_eq i ⟨903, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow903
  else
    if below1 : i.val < 908 then
      if below2 : i.val < 906 then
        if below3 : i.val < 905 then
          witness_mem_of_val_eq i ⟨904, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow904
        else
          witness_mem_of_val_eq i ⟨905, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow905
      else
        if below3 : i.val < 907 then
          witness_mem_of_val_eq i ⟨906, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow906
        else
          witness_mem_of_val_eq i ⟨907, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow907
    else
      if below2 : i.val < 910 then
        if below3 : i.val < 909 then
          witness_mem_of_val_eq i ⟨908, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow908
        else
          witness_mem_of_val_eq i ⟨909, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow909
      else
        if below3 : i.val < 911 then
          witness_mem_of_val_eq i ⟨910, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow910
        else
          witness_mem_of_val_eq i ⟨911, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow911

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_912 (i : Fin 1448) (lower : 912 ≤ i.val)
    (upper : i.val < 928) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 920 then
    if below1 : i.val < 916 then
      if below2 : i.val < 914 then
        if below3 : i.val < 913 then
          witness_mem_of_val_eq i ⟨912, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow912
        else
          witness_mem_of_val_eq i ⟨913, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow913
      else
        if below3 : i.val < 915 then
          witness_mem_of_val_eq i ⟨914, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow914
        else
          witness_mem_of_val_eq i ⟨915, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow915
    else
      if below2 : i.val < 918 then
        if below3 : i.val < 917 then
          witness_mem_of_val_eq i ⟨916, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow916
        else
          witness_mem_of_val_eq i ⟨917, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow917
      else
        if below3 : i.val < 919 then
          witness_mem_of_val_eq i ⟨918, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow918
        else
          witness_mem_of_val_eq i ⟨919, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow919
  else
    if below1 : i.val < 924 then
      if below2 : i.val < 922 then
        if below3 : i.val < 921 then
          witness_mem_of_val_eq i ⟨920, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow920
        else
          witness_mem_of_val_eq i ⟨921, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow921
      else
        if below3 : i.val < 923 then
          witness_mem_of_val_eq i ⟨922, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow922
        else
          witness_mem_of_val_eq i ⟨923, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow923
    else
      if below2 : i.val < 926 then
        if below3 : i.val < 925 then
          witness_mem_of_val_eq i ⟨924, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow924
        else
          witness_mem_of_val_eq i ⟨925, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow925
      else
        if below3 : i.val < 927 then
          witness_mem_of_val_eq i ⟨926, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow926
        else
          witness_mem_of_val_eq i ⟨927, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow927

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_928 (i : Fin 1448) (lower : 928 ≤ i.val)
    (upper : i.val < 944) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 936 then
    if below1 : i.val < 932 then
      if below2 : i.val < 930 then
        if below3 : i.val < 929 then
          witness_mem_of_val_eq i ⟨928, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow928
        else
          witness_mem_of_val_eq i ⟨929, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow929
      else
        if below3 : i.val < 931 then
          witness_mem_of_val_eq i ⟨930, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow930
        else
          witness_mem_of_val_eq i ⟨931, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow931
    else
      if below2 : i.val < 934 then
        if below3 : i.val < 933 then
          witness_mem_of_val_eq i ⟨932, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow932
        else
          witness_mem_of_val_eq i ⟨933, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow933
      else
        if below3 : i.val < 935 then
          witness_mem_of_val_eq i ⟨934, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow934
        else
          witness_mem_of_val_eq i ⟨935, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow935
  else
    if below1 : i.val < 940 then
      if below2 : i.val < 938 then
        if below3 : i.val < 937 then
          witness_mem_of_val_eq i ⟨936, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow936
        else
          witness_mem_of_val_eq i ⟨937, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow937
      else
        if below3 : i.val < 939 then
          witness_mem_of_val_eq i ⟨938, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow938
        else
          witness_mem_of_val_eq i ⟨939, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow939
    else
      if below2 : i.val < 942 then
        if below3 : i.val < 941 then
          witness_mem_of_val_eq i ⟨940, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow940
        else
          witness_mem_of_val_eq i ⟨941, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow941
      else
        if below3 : i.val < 943 then
          witness_mem_of_val_eq i ⟨942, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow942
        else
          witness_mem_of_val_eq i ⟨943, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow943

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_944 (i : Fin 1448) (lower : 944 ≤ i.val)
    (upper : i.val < 960) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 952 then
    if below1 : i.val < 948 then
      if below2 : i.val < 946 then
        if below3 : i.val < 945 then
          witness_mem_of_val_eq i ⟨944, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow944
        else
          witness_mem_of_val_eq i ⟨945, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow945
      else
        if below3 : i.val < 947 then
          witness_mem_of_val_eq i ⟨946, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow946
        else
          witness_mem_of_val_eq i ⟨947, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow947
    else
      if below2 : i.val < 950 then
        if below3 : i.val < 949 then
          witness_mem_of_val_eq i ⟨948, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow948
        else
          witness_mem_of_val_eq i ⟨949, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow949
      else
        if below3 : i.val < 951 then
          witness_mem_of_val_eq i ⟨950, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow950
        else
          witness_mem_of_val_eq i ⟨951, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow951
  else
    if below1 : i.val < 956 then
      if below2 : i.val < 954 then
        if below3 : i.val < 953 then
          witness_mem_of_val_eq i ⟨952, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow952
        else
          witness_mem_of_val_eq i ⟨953, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow953
      else
        if below3 : i.val < 955 then
          witness_mem_of_val_eq i ⟨954, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow954
        else
          witness_mem_of_val_eq i ⟨955, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow955
    else
      if below2 : i.val < 958 then
        if below3 : i.val < 957 then
          witness_mem_of_val_eq i ⟨956, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow956
        else
          witness_mem_of_val_eq i ⟨957, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow957
      else
        if below3 : i.val < 959 then
          witness_mem_of_val_eq i ⟨958, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow958
        else
          witness_mem_of_val_eq i ⟨959, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow959

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses
