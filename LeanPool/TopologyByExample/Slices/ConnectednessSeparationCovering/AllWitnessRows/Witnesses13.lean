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
theorem witness_range_1152 (i : Fin 1448) (lower : 1152 ≤ i.val)
    (upper : i.val < 1168) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1160 then
    if below1 : i.val < 1156 then
      if below2 : i.val < 1154 then
        if below3 : i.val < 1153 then
          witness_mem_of_val_eq i ⟨1152, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1152
        else
          witness_mem_of_val_eq i ⟨1153, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1153
      else
        if below3 : i.val < 1155 then
          witness_mem_of_val_eq i ⟨1154, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1154
        else
          witness_mem_of_val_eq i ⟨1155, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1155
    else
      if below2 : i.val < 1158 then
        if below3 : i.val < 1157 then
          witness_mem_of_val_eq i ⟨1156, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1156
        else
          witness_mem_of_val_eq i ⟨1157, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1157
      else
        if below3 : i.val < 1159 then
          witness_mem_of_val_eq i ⟨1158, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1158
        else
          witness_mem_of_val_eq i ⟨1159, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1159
  else
    if below1 : i.val < 1164 then
      if below2 : i.val < 1162 then
        if below3 : i.val < 1161 then
          witness_mem_of_val_eq i ⟨1160, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1160
        else
          witness_mem_of_val_eq i ⟨1161, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1161
      else
        if below3 : i.val < 1163 then
          witness_mem_of_val_eq i ⟨1162, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1162
        else
          witness_mem_of_val_eq i ⟨1163, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1163
    else
      if below2 : i.val < 1166 then
        if below3 : i.val < 1165 then
          witness_mem_of_val_eq i ⟨1164, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1164
        else
          witness_mem_of_val_eq i ⟨1165, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1165
      else
        if below3 : i.val < 1167 then
          witness_mem_of_val_eq i ⟨1166, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1166
        else
          witness_mem_of_val_eq i ⟨1167, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1167

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1168 (i : Fin 1448) (lower : 1168 ≤ i.val)
    (upper : i.val < 1184) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1176 then
    if below1 : i.val < 1172 then
      if below2 : i.val < 1170 then
        if below3 : i.val < 1169 then
          witness_mem_of_val_eq i ⟨1168, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1168
        else
          witness_mem_of_val_eq i ⟨1169, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1169
      else
        if below3 : i.val < 1171 then
          witness_mem_of_val_eq i ⟨1170, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1170
        else
          witness_mem_of_val_eq i ⟨1171, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1171
    else
      if below2 : i.val < 1174 then
        if below3 : i.val < 1173 then
          witness_mem_of_val_eq i ⟨1172, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1172
        else
          witness_mem_of_val_eq i ⟨1173, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1173
      else
        if below3 : i.val < 1175 then
          witness_mem_of_val_eq i ⟨1174, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1174
        else
          witness_mem_of_val_eq i ⟨1175, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1175
  else
    if below1 : i.val < 1180 then
      if below2 : i.val < 1178 then
        if below3 : i.val < 1177 then
          witness_mem_of_val_eq i ⟨1176, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1176
        else
          witness_mem_of_val_eq i ⟨1177, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1177
      else
        if below3 : i.val < 1179 then
          witness_mem_of_val_eq i ⟨1178, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1178
        else
          witness_mem_of_val_eq i ⟨1179, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1179
    else
      if below2 : i.val < 1182 then
        if below3 : i.val < 1181 then
          witness_mem_of_val_eq i ⟨1180, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1180
        else
          witness_mem_of_val_eq i ⟨1181, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1181
      else
        if below3 : i.val < 1183 then
          witness_mem_of_val_eq i ⟨1182, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1182
        else
          witness_mem_of_val_eq i ⟨1183, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1183

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1184 (i : Fin 1448) (lower : 1184 ≤ i.val)
    (upper : i.val < 1200) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1192 then
    if below1 : i.val < 1188 then
      if below2 : i.val < 1186 then
        if below3 : i.val < 1185 then
          witness_mem_of_val_eq i ⟨1184, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1184
        else
          witness_mem_of_val_eq i ⟨1185, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1185
      else
        if below3 : i.val < 1187 then
          witness_mem_of_val_eq i ⟨1186, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1186
        else
          witness_mem_of_val_eq i ⟨1187, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1187
    else
      if below2 : i.val < 1190 then
        if below3 : i.val < 1189 then
          witness_mem_of_val_eq i ⟨1188, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1188
        else
          witness_mem_of_val_eq i ⟨1189, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1189
      else
        if below3 : i.val < 1191 then
          witness_mem_of_val_eq i ⟨1190, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1190
        else
          witness_mem_of_val_eq i ⟨1191, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1191
  else
    if below1 : i.val < 1196 then
      if below2 : i.val < 1194 then
        if below3 : i.val < 1193 then
          witness_mem_of_val_eq i ⟨1192, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1192
        else
          witness_mem_of_val_eq i ⟨1193, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1193
      else
        if below3 : i.val < 1195 then
          witness_mem_of_val_eq i ⟨1194, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1194
        else
          witness_mem_of_val_eq i ⟨1195, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1195
    else
      if below2 : i.val < 1198 then
        if below3 : i.val < 1197 then
          witness_mem_of_val_eq i ⟨1196, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1196
        else
          witness_mem_of_val_eq i ⟨1197, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1197
      else
        if below3 : i.val < 1199 then
          witness_mem_of_val_eq i ⟨1198, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1198
        else
          witness_mem_of_val_eq i ⟨1199, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1199

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1200 (i : Fin 1448) (lower : 1200 ≤ i.val)
    (upper : i.val < 1216) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1208 then
    if below1 : i.val < 1204 then
      if below2 : i.val < 1202 then
        if below3 : i.val < 1201 then
          witness_mem_of_val_eq i ⟨1200, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1200
        else
          witness_mem_of_val_eq i ⟨1201, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1201
      else
        if below3 : i.val < 1203 then
          witness_mem_of_val_eq i ⟨1202, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1202
        else
          witness_mem_of_val_eq i ⟨1203, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1203
    else
      if below2 : i.val < 1206 then
        if below3 : i.val < 1205 then
          witness_mem_of_val_eq i ⟨1204, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1204
        else
          witness_mem_of_val_eq i ⟨1205, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1205
      else
        if below3 : i.val < 1207 then
          witness_mem_of_val_eq i ⟨1206, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1206
        else
          witness_mem_of_val_eq i ⟨1207, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1207
  else
    if below1 : i.val < 1212 then
      if below2 : i.val < 1210 then
        if below3 : i.val < 1209 then
          witness_mem_of_val_eq i ⟨1208, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1208
        else
          witness_mem_of_val_eq i ⟨1209, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1209
      else
        if below3 : i.val < 1211 then
          witness_mem_of_val_eq i ⟨1210, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1210
        else
          witness_mem_of_val_eq i ⟨1211, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1211
    else
      if below2 : i.val < 1214 then
        if below3 : i.val < 1213 then
          witness_mem_of_val_eq i ⟨1212, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1212
        else
          witness_mem_of_val_eq i ⟨1213, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1213
      else
        if below3 : i.val < 1215 then
          witness_mem_of_val_eq i ⟨1214, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1214
        else
          witness_mem_of_val_eq i ⟨1215, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1215

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1216 (i : Fin 1448) (lower : 1216 ≤ i.val)
    (upper : i.val < 1232) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1224 then
    if below1 : i.val < 1220 then
      if below2 : i.val < 1218 then
        if below3 : i.val < 1217 then
          witness_mem_of_val_eq i ⟨1216, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1216
        else
          witness_mem_of_val_eq i ⟨1217, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1217
      else
        if below3 : i.val < 1219 then
          witness_mem_of_val_eq i ⟨1218, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1218
        else
          witness_mem_of_val_eq i ⟨1219, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1219
    else
      if below2 : i.val < 1222 then
        if below3 : i.val < 1221 then
          witness_mem_of_val_eq i ⟨1220, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1220
        else
          witness_mem_of_val_eq i ⟨1221, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1221
      else
        if below3 : i.val < 1223 then
          witness_mem_of_val_eq i ⟨1222, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1222
        else
          witness_mem_of_val_eq i ⟨1223, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1223
  else
    if below1 : i.val < 1228 then
      if below2 : i.val < 1226 then
        if below3 : i.val < 1225 then
          witness_mem_of_val_eq i ⟨1224, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1224
        else
          witness_mem_of_val_eq i ⟨1225, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1225
      else
        if below3 : i.val < 1227 then
          witness_mem_of_val_eq i ⟨1226, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1226
        else
          witness_mem_of_val_eq i ⟨1227, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1227
    else
      if below2 : i.val < 1230 then
        if below3 : i.val < 1229 then
          witness_mem_of_val_eq i ⟨1228, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1228
        else
          witness_mem_of_val_eq i ⟨1229, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1229
      else
        if below3 : i.val < 1231 then
          witness_mem_of_val_eq i ⟨1230, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1230
        else
          witness_mem_of_val_eq i ⟨1231, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1231

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1232 (i : Fin 1448) (lower : 1232 ≤ i.val)
    (upper : i.val < 1248) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1240 then
    if below1 : i.val < 1236 then
      if below2 : i.val < 1234 then
        if below3 : i.val < 1233 then
          witness_mem_of_val_eq i ⟨1232, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow1232
        else
          witness_mem_of_val_eq i ⟨1233, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1233
      else
        if below3 : i.val < 1235 then
          witness_mem_of_val_eq i ⟨1234, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1234
        else
          witness_mem_of_val_eq i ⟨1235, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1235
    else
      if below2 : i.val < 1238 then
        if below3 : i.val < 1237 then
          witness_mem_of_val_eq i ⟨1236, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1236
        else
          witness_mem_of_val_eq i ⟨1237, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1237
      else
        if below3 : i.val < 1239 then
          witness_mem_of_val_eq i ⟨1238, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1238
        else
          witness_mem_of_val_eq i ⟨1239, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow1239
  else
    if below1 : i.val < 1244 then
      if below2 : i.val < 1242 then
        if below3 : i.val < 1241 then
          witness_mem_of_val_eq i ⟨1240, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow1240
        else
          witness_mem_of_val_eq i ⟨1241, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1241
      else
        if below3 : i.val < 1243 then
          witness_mem_of_val_eq i ⟨1242, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1242
        else
          witness_mem_of_val_eq i ⟨1243, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow1243
    else
      if below2 : i.val < 1246 then
        if below3 : i.val < 1245 then
          witness_mem_of_val_eq i ⟨1244, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow1244
        else
          witness_mem_of_val_eq i ⟨1245, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow1245
      else
        if below3 : i.val < 1247 then
          witness_mem_of_val_eq i ⟨1246, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow1246
        else
          witness_mem_of_val_eq i ⟨1247, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow1247

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses
