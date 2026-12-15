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
theorem witness_range_960 (i : Fin 1448) (lower : 960 ≤ i.val)
    (upper : i.val < 976) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 968 then
    if below1 : i.val < 964 then
      if below2 : i.val < 962 then
        if below3 : i.val < 961 then
          witness_mem_of_val_eq i ⟨960, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow960
        else
          witness_mem_of_val_eq i ⟨961, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow961
      else
        if below3 : i.val < 963 then
          witness_mem_of_val_eq i ⟨962, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow962
        else
          witness_mem_of_val_eq i ⟨963, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow963
    else
      if below2 : i.val < 966 then
        if below3 : i.val < 965 then
          witness_mem_of_val_eq i ⟨964, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow964
        else
          witness_mem_of_val_eq i ⟨965, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow965
      else
        if below3 : i.val < 967 then
          witness_mem_of_val_eq i ⟨966, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow966
        else
          witness_mem_of_val_eq i ⟨967, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow967
  else
    if below1 : i.val < 972 then
      if below2 : i.val < 970 then
        if below3 : i.val < 969 then
          witness_mem_of_val_eq i ⟨968, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow968
        else
          witness_mem_of_val_eq i ⟨969, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow969
      else
        if below3 : i.val < 971 then
          witness_mem_of_val_eq i ⟨970, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow970
        else
          witness_mem_of_val_eq i ⟨971, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow971
    else
      if below2 : i.val < 974 then
        if below3 : i.val < 973 then
          witness_mem_of_val_eq i ⟨972, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow972
        else
          witness_mem_of_val_eq i ⟨973, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow973
      else
        if below3 : i.val < 975 then
          witness_mem_of_val_eq i ⟨974, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow974
        else
          witness_mem_of_val_eq i ⟨975, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow975

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_976 (i : Fin 1448) (lower : 976 ≤ i.val)
    (upper : i.val < 992) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 984 then
    if below1 : i.val < 980 then
      if below2 : i.val < 978 then
        if below3 : i.val < 977 then
          witness_mem_of_val_eq i ⟨976, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow976
        else
          witness_mem_of_val_eq i ⟨977, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow977
      else
        if below3 : i.val < 979 then
          witness_mem_of_val_eq i ⟨978, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow978
        else
          witness_mem_of_val_eq i ⟨979, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow979
    else
      if below2 : i.val < 982 then
        if below3 : i.val < 981 then
          witness_mem_of_val_eq i ⟨980, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow980
        else
          witness_mem_of_val_eq i ⟨981, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow981
      else
        if below3 : i.val < 983 then
          witness_mem_of_val_eq i ⟨982, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow982
        else
          witness_mem_of_val_eq i ⟨983, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow983
  else
    if below1 : i.val < 988 then
      if below2 : i.val < 986 then
        if below3 : i.val < 985 then
          witness_mem_of_val_eq i ⟨984, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow984
        else
          witness_mem_of_val_eq i ⟨985, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow985
      else
        if below3 : i.val < 987 then
          witness_mem_of_val_eq i ⟨986, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow986
        else
          witness_mem_of_val_eq i ⟨987, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow987
    else
      if below2 : i.val < 990 then
        if below3 : i.val < 989 then
          witness_mem_of_val_eq i ⟨988, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow988
        else
          witness_mem_of_val_eq i ⟨989, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow989
      else
        if below3 : i.val < 991 then
          witness_mem_of_val_eq i ⟨990, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow990
        else
          witness_mem_of_val_eq i ⟨991, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow991

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_992 (i : Fin 1448) (lower : 992 ≤ i.val)
    (upper : i.val < 1008) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1000 then
    if below1 : i.val < 996 then
      if below2 : i.val < 994 then
        if below3 : i.val < 993 then
          witness_mem_of_val_eq i ⟨992, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow992
        else
          witness_mem_of_val_eq i ⟨993, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow993
      else
        if below3 : i.val < 995 then
          witness_mem_of_val_eq i ⟨994, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow994
        else
          witness_mem_of_val_eq i ⟨995, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow995
    else
      if below2 : i.val < 998 then
        if below3 : i.val < 997 then
          witness_mem_of_val_eq i ⟨996, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow996
        else
          witness_mem_of_val_eq i ⟨997, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow997
      else
        if below3 : i.val < 999 then
          witness_mem_of_val_eq i ⟨998, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow998
        else
          witness_mem_of_val_eq i ⟨999, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow999
  else
    if below1 : i.val < 1004 then
      if below2 : i.val < 1002 then
        if below3 : i.val < 1001 then
          witness_mem_of_val_eq i ⟨1000, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1000
        else
          witness_mem_of_val_eq i ⟨1001, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1001
      else
        if below3 : i.val < 1003 then
          witness_mem_of_val_eq i ⟨1002, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1002
        else
          witness_mem_of_val_eq i ⟨1003, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1003
    else
      if below2 : i.val < 1006 then
        if below3 : i.val < 1005 then
          witness_mem_of_val_eq i ⟨1004, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1004
        else
          witness_mem_of_val_eq i ⟨1005, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1005
      else
        if below3 : i.val < 1007 then
          witness_mem_of_val_eq i ⟨1006, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1006
        else
          witness_mem_of_val_eq i ⟨1007, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1007

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1008 (i : Fin 1448) (lower : 1008 ≤ i.val)
    (upper : i.val < 1024) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1016 then
    if below1 : i.val < 1012 then
      if below2 : i.val < 1010 then
        if below3 : i.val < 1009 then
          witness_mem_of_val_eq i ⟨1008, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1008
        else
          witness_mem_of_val_eq i ⟨1009, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1009
      else
        if below3 : i.val < 1011 then
          witness_mem_of_val_eq i ⟨1010, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1010
        else
          witness_mem_of_val_eq i ⟨1011, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1011
    else
      if below2 : i.val < 1014 then
        if below3 : i.val < 1013 then
          witness_mem_of_val_eq i ⟨1012, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1012
        else
          witness_mem_of_val_eq i ⟨1013, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1013
      else
        if below3 : i.val < 1015 then
          witness_mem_of_val_eq i ⟨1014, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1014
        else
          witness_mem_of_val_eq i ⟨1015, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1015
  else
    if below1 : i.val < 1020 then
      if below2 : i.val < 1018 then
        if below3 : i.val < 1017 then
          witness_mem_of_val_eq i ⟨1016, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1016
        else
          witness_mem_of_val_eq i ⟨1017, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1017
      else
        if below3 : i.val < 1019 then
          witness_mem_of_val_eq i ⟨1018, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1018
        else
          witness_mem_of_val_eq i ⟨1019, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1019
    else
      if below2 : i.val < 1022 then
        if below3 : i.val < 1021 then
          witness_mem_of_val_eq i ⟨1020, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1020
        else
          witness_mem_of_val_eq i ⟨1021, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1021
      else
        if below3 : i.val < 1023 then
          witness_mem_of_val_eq i ⟨1022, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1022
        else
          witness_mem_of_val_eq i ⟨1023, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1023

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1024 (i : Fin 1448) (lower : 1024 ≤ i.val)
    (upper : i.val < 1040) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1032 then
    if below1 : i.val < 1028 then
      if below2 : i.val < 1026 then
        if below3 : i.val < 1025 then
          witness_mem_of_val_eq i ⟨1024, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1024
        else
          witness_mem_of_val_eq i ⟨1025, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1025
      else
        if below3 : i.val < 1027 then
          witness_mem_of_val_eq i ⟨1026, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1026
        else
          witness_mem_of_val_eq i ⟨1027, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1027
    else
      if below2 : i.val < 1030 then
        if below3 : i.val < 1029 then
          witness_mem_of_val_eq i ⟨1028, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1028
        else
          witness_mem_of_val_eq i ⟨1029, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1029
      else
        if below3 : i.val < 1031 then
          witness_mem_of_val_eq i ⟨1030, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1030
        else
          witness_mem_of_val_eq i ⟨1031, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1031
  else
    if below1 : i.val < 1036 then
      if below2 : i.val < 1034 then
        if below3 : i.val < 1033 then
          witness_mem_of_val_eq i ⟨1032, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1032
        else
          witness_mem_of_val_eq i ⟨1033, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1033
      else
        if below3 : i.val < 1035 then
          witness_mem_of_val_eq i ⟨1034, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1034
        else
          witness_mem_of_val_eq i ⟨1035, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1035
    else
      if below2 : i.val < 1038 then
        if below3 : i.val < 1037 then
          witness_mem_of_val_eq i ⟨1036, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1036
        else
          witness_mem_of_val_eq i ⟨1037, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1037
      else
        if below3 : i.val < 1039 then
          witness_mem_of_val_eq i ⟨1038, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1038
        else
          witness_mem_of_val_eq i ⟨1039, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1039

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1040 (i : Fin 1448) (lower : 1040 ≤ i.val)
    (upper : i.val < 1056) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1048 then
    if below1 : i.val < 1044 then
      if below2 : i.val < 1042 then
        if below3 : i.val < 1041 then
          witness_mem_of_val_eq i ⟨1040, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1040
        else
          witness_mem_of_val_eq i ⟨1041, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1041
      else
        if below3 : i.val < 1043 then
          witness_mem_of_val_eq i ⟨1042, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1042
        else
          witness_mem_of_val_eq i ⟨1043, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1043
    else
      if below2 : i.val < 1046 then
        if below3 : i.val < 1045 then
          witness_mem_of_val_eq i ⟨1044, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1044
        else
          witness_mem_of_val_eq i ⟨1045, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1045
      else
        if below3 : i.val < 1047 then
          witness_mem_of_val_eq i ⟨1046, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1046
        else
          witness_mem_of_val_eq i ⟨1047, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1047
  else
    if below1 : i.val < 1052 then
      if below2 : i.val < 1050 then
        if below3 : i.val < 1049 then
          witness_mem_of_val_eq i ⟨1048, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1048
        else
          witness_mem_of_val_eq i ⟨1049, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1049
      else
        if below3 : i.val < 1051 then
          witness_mem_of_val_eq i ⟨1050, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1050
        else
          witness_mem_of_val_eq i ⟨1051, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1051
    else
      if below2 : i.val < 1054 then
        if below3 : i.val < 1053 then
          witness_mem_of_val_eq i ⟨1052, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1052
        else
          witness_mem_of_val_eq i ⟨1053, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1053
      else
        if below3 : i.val < 1055 then
          witness_mem_of_val_eq i ⟨1054, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1054
        else
          witness_mem_of_val_eq i ⟨1055, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1055

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses
