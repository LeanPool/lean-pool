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
theorem witness_range_1056 (i : Fin 1448) (lower : 1056 ≤ i.val)
    (upper : i.val < 1072) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1064 then
    if below1 : i.val < 1060 then
      if below2 : i.val < 1058 then
        if below3 : i.val < 1057 then
          witness_mem_of_val_eq i ⟨1056, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1056
        else
          witness_mem_of_val_eq i ⟨1057, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1057
      else
        if below3 : i.val < 1059 then
          witness_mem_of_val_eq i ⟨1058, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1058
        else
          witness_mem_of_val_eq i ⟨1059, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1059
    else
      if below2 : i.val < 1062 then
        if below3 : i.val < 1061 then
          witness_mem_of_val_eq i ⟨1060, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1060
        else
          witness_mem_of_val_eq i ⟨1061, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1061
      else
        if below3 : i.val < 1063 then
          witness_mem_of_val_eq i ⟨1062, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1062
        else
          witness_mem_of_val_eq i ⟨1063, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1063
  else
    if below1 : i.val < 1068 then
      if below2 : i.val < 1066 then
        if below3 : i.val < 1065 then
          witness_mem_of_val_eq i ⟨1064, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1064
        else
          witness_mem_of_val_eq i ⟨1065, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1065
      else
        if below3 : i.val < 1067 then
          witness_mem_of_val_eq i ⟨1066, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1066
        else
          witness_mem_of_val_eq i ⟨1067, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1067
    else
      if below2 : i.val < 1070 then
        if below3 : i.val < 1069 then
          witness_mem_of_val_eq i ⟨1068, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1068
        else
          witness_mem_of_val_eq i ⟨1069, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1069
      else
        if below3 : i.val < 1071 then
          witness_mem_of_val_eq i ⟨1070, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1070
        else
          witness_mem_of_val_eq i ⟨1071, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1071

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1072 (i : Fin 1448) (lower : 1072 ≤ i.val)
    (upper : i.val < 1088) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1080 then
    if below1 : i.val < 1076 then
      if below2 : i.val < 1074 then
        if below3 : i.val < 1073 then
          witness_mem_of_val_eq i ⟨1072, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1072
        else
          witness_mem_of_val_eq i ⟨1073, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1073
      else
        if below3 : i.val < 1075 then
          witness_mem_of_val_eq i ⟨1074, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1074
        else
          witness_mem_of_val_eq i ⟨1075, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1075
    else
      if below2 : i.val < 1078 then
        if below3 : i.val < 1077 then
          witness_mem_of_val_eq i ⟨1076, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1076
        else
          witness_mem_of_val_eq i ⟨1077, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1077
      else
        if below3 : i.val < 1079 then
          witness_mem_of_val_eq i ⟨1078, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1078
        else
          witness_mem_of_val_eq i ⟨1079, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1079
  else
    if below1 : i.val < 1084 then
      if below2 : i.val < 1082 then
        if below3 : i.val < 1081 then
          witness_mem_of_val_eq i ⟨1080, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1080
        else
          witness_mem_of_val_eq i ⟨1081, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1081
      else
        if below3 : i.val < 1083 then
          witness_mem_of_val_eq i ⟨1082, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1082
        else
          witness_mem_of_val_eq i ⟨1083, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1083
    else
      if below2 : i.val < 1086 then
        if below3 : i.val < 1085 then
          witness_mem_of_val_eq i ⟨1084, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1084
        else
          witness_mem_of_val_eq i ⟨1085, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1085
      else
        if below3 : i.val < 1087 then
          witness_mem_of_val_eq i ⟨1086, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1086
        else
          witness_mem_of_val_eq i ⟨1087, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1087

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1088 (i : Fin 1448) (lower : 1088 ≤ i.val)
    (upper : i.val < 1104) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1096 then
    if below1 : i.val < 1092 then
      if below2 : i.val < 1090 then
        if below3 : i.val < 1089 then
          witness_mem_of_val_eq i ⟨1088, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1088
        else
          witness_mem_of_val_eq i ⟨1089, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1089
      else
        if below3 : i.val < 1091 then
          witness_mem_of_val_eq i ⟨1090, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1090
        else
          witness_mem_of_val_eq i ⟨1091, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1091
    else
      if below2 : i.val < 1094 then
        if below3 : i.val < 1093 then
          witness_mem_of_val_eq i ⟨1092, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1092
        else
          witness_mem_of_val_eq i ⟨1093, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1093
      else
        if below3 : i.val < 1095 then
          witness_mem_of_val_eq i ⟨1094, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1094
        else
          witness_mem_of_val_eq i ⟨1095, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1095
  else
    if below1 : i.val < 1100 then
      if below2 : i.val < 1098 then
        if below3 : i.val < 1097 then
          witness_mem_of_val_eq i ⟨1096, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1096
        else
          witness_mem_of_val_eq i ⟨1097, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1097
      else
        if below3 : i.val < 1099 then
          witness_mem_of_val_eq i ⟨1098, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1098
        else
          witness_mem_of_val_eq i ⟨1099, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1099
    else
      if below2 : i.val < 1102 then
        if below3 : i.val < 1101 then
          witness_mem_of_val_eq i ⟨1100, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1100
        else
          witness_mem_of_val_eq i ⟨1101, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1101
      else
        if below3 : i.val < 1103 then
          witness_mem_of_val_eq i ⟨1102, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1102
        else
          witness_mem_of_val_eq i ⟨1103, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1103

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1104 (i : Fin 1448) (lower : 1104 ≤ i.val)
    (upper : i.val < 1120) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1112 then
    if below1 : i.val < 1108 then
      if below2 : i.val < 1106 then
        if below3 : i.val < 1105 then
          witness_mem_of_val_eq i ⟨1104, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1104
        else
          witness_mem_of_val_eq i ⟨1105, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1105
      else
        if below3 : i.val < 1107 then
          witness_mem_of_val_eq i ⟨1106, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1106
        else
          witness_mem_of_val_eq i ⟨1107, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1107
    else
      if below2 : i.val < 1110 then
        if below3 : i.val < 1109 then
          witness_mem_of_val_eq i ⟨1108, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1108
        else
          witness_mem_of_val_eq i ⟨1109, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1109
      else
        if below3 : i.val < 1111 then
          witness_mem_of_val_eq i ⟨1110, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1110
        else
          witness_mem_of_val_eq i ⟨1111, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1111
  else
    if below1 : i.val < 1116 then
      if below2 : i.val < 1114 then
        if below3 : i.val < 1113 then
          witness_mem_of_val_eq i ⟨1112, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1112
        else
          witness_mem_of_val_eq i ⟨1113, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1113
      else
        if below3 : i.val < 1115 then
          witness_mem_of_val_eq i ⟨1114, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1114
        else
          witness_mem_of_val_eq i ⟨1115, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1115
    else
      if below2 : i.val < 1118 then
        if below3 : i.val < 1117 then
          witness_mem_of_val_eq i ⟨1116, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1116
        else
          witness_mem_of_val_eq i ⟨1117, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1117
      else
        if below3 : i.val < 1119 then
          witness_mem_of_val_eq i ⟨1118, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1118
        else
          witness_mem_of_val_eq i ⟨1119, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1119

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1120 (i : Fin 1448) (lower : 1120 ≤ i.val)
    (upper : i.val < 1136) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1128 then
    if below1 : i.val < 1124 then
      if below2 : i.val < 1122 then
        if below3 : i.val < 1121 then
          witness_mem_of_val_eq i ⟨1120, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1120
        else
          witness_mem_of_val_eq i ⟨1121, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1121
      else
        if below3 : i.val < 1123 then
          witness_mem_of_val_eq i ⟨1122, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1122
        else
          witness_mem_of_val_eq i ⟨1123, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1123
    else
      if below2 : i.val < 1126 then
        if below3 : i.val < 1125 then
          witness_mem_of_val_eq i ⟨1124, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1124
        else
          witness_mem_of_val_eq i ⟨1125, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1125
      else
        if below3 : i.val < 1127 then
          witness_mem_of_val_eq i ⟨1126, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1126
        else
          witness_mem_of_val_eq i ⟨1127, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1127
  else
    if below1 : i.val < 1132 then
      if below2 : i.val < 1130 then
        if below3 : i.val < 1129 then
          witness_mem_of_val_eq i ⟨1128, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1128
        else
          witness_mem_of_val_eq i ⟨1129, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1129
      else
        if below3 : i.val < 1131 then
          witness_mem_of_val_eq i ⟨1130, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1130
        else
          witness_mem_of_val_eq i ⟨1131, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1131
    else
      if below2 : i.val < 1134 then
        if below3 : i.val < 1133 then
          witness_mem_of_val_eq i ⟨1132, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1132
        else
          witness_mem_of_val_eq i ⟨1133, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1133
      else
        if below3 : i.val < 1135 then
          witness_mem_of_val_eq i ⟨1134, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1134
        else
          witness_mem_of_val_eq i ⟨1135, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1135

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1136 (i : Fin 1448) (lower : 1136 ≤ i.val)
    (upper : i.val < 1152) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1144 then
    if below1 : i.val < 1140 then
      if below2 : i.val < 1138 then
        if below3 : i.val < 1137 then
          witness_mem_of_val_eq i ⟨1136, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1136
        else
          witness_mem_of_val_eq i ⟨1137, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1137
      else
        if below3 : i.val < 1139 then
          witness_mem_of_val_eq i ⟨1138, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1138
        else
          witness_mem_of_val_eq i ⟨1139, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1139
    else
      if below2 : i.val < 1142 then
        if below3 : i.val < 1141 then
          witness_mem_of_val_eq i ⟨1140, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1140
        else
          witness_mem_of_val_eq i ⟨1141, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1141
      else
        if below3 : i.val < 1143 then
          witness_mem_of_val_eq i ⟨1142, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1142
        else
          witness_mem_of_val_eq i ⟨1143, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1143
  else
    if below1 : i.val < 1148 then
      if below2 : i.val < 1146 then
        if below3 : i.val < 1145 then
          witness_mem_of_val_eq i ⟨1144, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1144
        else
          witness_mem_of_val_eq i ⟨1145, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1145
      else
        if below3 : i.val < 1147 then
          witness_mem_of_val_eq i ⟨1146, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1146
        else
          witness_mem_of_val_eq i ⟨1147, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1147
    else
      if below2 : i.val < 1150 then
        if below3 : i.val < 1149 then
          witness_mem_of_val_eq i ⟨1148, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1148
        else
          witness_mem_of_val_eq i ⟨1149, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1149
      else
        if below3 : i.val < 1151 then
          witness_mem_of_val_eq i ⟨1150, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1150
        else
          witness_mem_of_val_eq i ⟨1151, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1151

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses
