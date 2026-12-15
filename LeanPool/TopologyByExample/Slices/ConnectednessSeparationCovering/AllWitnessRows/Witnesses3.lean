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
theorem witness_range_192 (i : Fin 1448) (lower : 192 ≤ i.val)
    (upper : i.val < 208) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 200 then
    if below1 : i.val < 196 then
      if below2 : i.val < 194 then
        if below3 : i.val < 193 then
          witness_mem_of_val_eq i ⟨192, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow192
        else
          witness_mem_of_val_eq i ⟨193, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow193
      else
        if below3 : i.val < 195 then
          witness_mem_of_val_eq i ⟨194, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow194
        else
          witness_mem_of_val_eq i ⟨195, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow195
    else
      if below2 : i.val < 198 then
        if below3 : i.val < 197 then
          witness_mem_of_val_eq i ⟨196, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow196
        else
          witness_mem_of_val_eq i ⟨197, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow197
      else
        if below3 : i.val < 199 then
          witness_mem_of_val_eq i ⟨198, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow198
        else
          witness_mem_of_val_eq i ⟨199, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow199
  else
    if below1 : i.val < 204 then
      if below2 : i.val < 202 then
        if below3 : i.val < 201 then
          witness_mem_of_val_eq i ⟨200, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow200
        else
          witness_mem_of_val_eq i ⟨201, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow201
      else
        if below3 : i.val < 203 then
          witness_mem_of_val_eq i ⟨202, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow202
        else
          witness_mem_of_val_eq i ⟨203, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow203
    else
      if below2 : i.val < 206 then
        if below3 : i.val < 205 then
          witness_mem_of_val_eq i ⟨204, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow204
        else
          witness_mem_of_val_eq i ⟨205, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow205
      else
        if below3 : i.val < 207 then
          witness_mem_of_val_eq i ⟨206, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow206
        else
          witness_mem_of_val_eq i ⟨207, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow207

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_208 (i : Fin 1448) (lower : 208 ≤ i.val)
    (upper : i.val < 224) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 216 then
    if below1 : i.val < 212 then
      if below2 : i.val < 210 then
        if below3 : i.val < 209 then
          witness_mem_of_val_eq i ⟨208, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow208
        else
          witness_mem_of_val_eq i ⟨209, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow209
      else
        if below3 : i.val < 211 then
          witness_mem_of_val_eq i ⟨210, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow210
        else
          witness_mem_of_val_eq i ⟨211, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow211
    else
      if below2 : i.val < 214 then
        if below3 : i.val < 213 then
          witness_mem_of_val_eq i ⟨212, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow212
        else
          witness_mem_of_val_eq i ⟨213, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow213
      else
        if below3 : i.val < 215 then
          witness_mem_of_val_eq i ⟨214, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow214
        else
          witness_mem_of_val_eq i ⟨215, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow215
  else
    if below1 : i.val < 220 then
      if below2 : i.val < 218 then
        if below3 : i.val < 217 then
          witness_mem_of_val_eq i ⟨216, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow216
        else
          witness_mem_of_val_eq i ⟨217, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow217
      else
        if below3 : i.val < 219 then
          witness_mem_of_val_eq i ⟨218, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow218
        else
          witness_mem_of_val_eq i ⟨219, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow219
    else
      if below2 : i.val < 222 then
        if below3 : i.val < 221 then
          witness_mem_of_val_eq i ⟨220, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow220
        else
          witness_mem_of_val_eq i ⟨221, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow221
      else
        if below3 : i.val < 223 then
          witness_mem_of_val_eq i ⟨222, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow222
        else
          witness_mem_of_val_eq i ⟨223, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow223

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_224 (i : Fin 1448) (lower : 224 ≤ i.val)
    (upper : i.val < 240) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 232 then
    if below1 : i.val < 228 then
      if below2 : i.val < 226 then
        if below3 : i.val < 225 then
          witness_mem_of_val_eq i ⟨224, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow224
        else
          witness_mem_of_val_eq i ⟨225, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow225
      else
        if below3 : i.val < 227 then
          witness_mem_of_val_eq i ⟨226, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow226
        else
          witness_mem_of_val_eq i ⟨227, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow227
    else
      if below2 : i.val < 230 then
        if below3 : i.val < 229 then
          witness_mem_of_val_eq i ⟨228, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow228
        else
          witness_mem_of_val_eq i ⟨229, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow229
      else
        if below3 : i.val < 231 then
          witness_mem_of_val_eq i ⟨230, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow230
        else
          witness_mem_of_val_eq i ⟨231, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow231
  else
    if below1 : i.val < 236 then
      if below2 : i.val < 234 then
        if below3 : i.val < 233 then
          witness_mem_of_val_eq i ⟨232, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow232
        else
          witness_mem_of_val_eq i ⟨233, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow233
      else
        if below3 : i.val < 235 then
          witness_mem_of_val_eq i ⟨234, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow234
        else
          witness_mem_of_val_eq i ⟨235, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow235
    else
      if below2 : i.val < 238 then
        if below3 : i.val < 237 then
          witness_mem_of_val_eq i ⟨236, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow236
        else
          witness_mem_of_val_eq i ⟨237, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow237
      else
        if below3 : i.val < 239 then
          witness_mem_of_val_eq i ⟨238, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow238
        else
          witness_mem_of_val_eq i ⟨239, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow239

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_240 (i : Fin 1448) (lower : 240 ≤ i.val)
    (upper : i.val < 256) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 248 then
    if below1 : i.val < 244 then
      if below2 : i.val < 242 then
        if below3 : i.val < 241 then
          witness_mem_of_val_eq i ⟨240, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow240
        else
          witness_mem_of_val_eq i ⟨241, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow241
      else
        if below3 : i.val < 243 then
          witness_mem_of_val_eq i ⟨242, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow242
        else
          witness_mem_of_val_eq i ⟨243, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow243
    else
      if below2 : i.val < 246 then
        if below3 : i.val < 245 then
          witness_mem_of_val_eq i ⟨244, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow244
        else
          witness_mem_of_val_eq i ⟨245, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow245
      else
        if below3 : i.val < 247 then
          witness_mem_of_val_eq i ⟨246, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow246
        else
          witness_mem_of_val_eq i ⟨247, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow247
  else
    if below1 : i.val < 252 then
      if below2 : i.val < 250 then
        if below3 : i.val < 249 then
          witness_mem_of_val_eq i ⟨248, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow248
        else
          witness_mem_of_val_eq i ⟨249, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow249
      else
        if below3 : i.val < 251 then
          witness_mem_of_val_eq i ⟨250, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow250
        else
          witness_mem_of_val_eq i ⟨251, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow251
    else
      if below2 : i.val < 254 then
        if below3 : i.val < 253 then
          witness_mem_of_val_eq i ⟨252, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow252
        else
          witness_mem_of_val_eq i ⟨253, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow253
      else
        if below3 : i.val < 255 then
          witness_mem_of_val_eq i ⟨254, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow254
        else
          witness_mem_of_val_eq i ⟨255, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow255

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_256 (i : Fin 1448) (lower : 256 ≤ i.val)
    (upper : i.val < 272) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 264 then
    if below1 : i.val < 260 then
      if below2 : i.val < 258 then
        if below3 : i.val < 257 then
          witness_mem_of_val_eq i ⟨256, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow256
        else
          witness_mem_of_val_eq i ⟨257, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow257
      else
        if below3 : i.val < 259 then
          witness_mem_of_val_eq i ⟨258, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow258
        else
          witness_mem_of_val_eq i ⟨259, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow259
    else
      if below2 : i.val < 262 then
        if below3 : i.val < 261 then
          witness_mem_of_val_eq i ⟨260, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow260
        else
          witness_mem_of_val_eq i ⟨261, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow261
      else
        if below3 : i.val < 263 then
          witness_mem_of_val_eq i ⟨262, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow262
        else
          witness_mem_of_val_eq i ⟨263, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow263
  else
    if below1 : i.val < 268 then
      if below2 : i.val < 266 then
        if below3 : i.val < 265 then
          witness_mem_of_val_eq i ⟨264, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow264
        else
          witness_mem_of_val_eq i ⟨265, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow265
      else
        if below3 : i.val < 267 then
          witness_mem_of_val_eq i ⟨266, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow266
        else
          witness_mem_of_val_eq i ⟨267, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow267
    else
      if below2 : i.val < 270 then
        if below3 : i.val < 269 then
          witness_mem_of_val_eq i ⟨268, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow268
        else
          witness_mem_of_val_eq i ⟨269, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow269
      else
        if below3 : i.val < 271 then
          witness_mem_of_val_eq i ⟨270, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow270
        else
          witness_mem_of_val_eq i ⟨271, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow271

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_272 (i : Fin 1448) (lower : 272 ≤ i.val)
    (upper : i.val < 288) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 280 then
    if below1 : i.val < 276 then
      if below2 : i.val < 274 then
        if below3 : i.val < 273 then
          witness_mem_of_val_eq i ⟨272, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow272
        else
          witness_mem_of_val_eq i ⟨273, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow273
      else
        if below3 : i.val < 275 then
          witness_mem_of_val_eq i ⟨274, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow274
        else
          witness_mem_of_val_eq i ⟨275, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow275
    else
      if below2 : i.val < 278 then
        if below3 : i.val < 277 then
          witness_mem_of_val_eq i ⟨276, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow276
        else
          witness_mem_of_val_eq i ⟨277, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow277
      else
        if below3 : i.val < 279 then
          witness_mem_of_val_eq i ⟨278, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow278
        else
          witness_mem_of_val_eq i ⟨279, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow279
  else
    if below1 : i.val < 284 then
      if below2 : i.val < 282 then
        if below3 : i.val < 281 then
          witness_mem_of_val_eq i ⟨280, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow280
        else
          witness_mem_of_val_eq i ⟨281, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow281
      else
        if below3 : i.val < 283 then
          witness_mem_of_val_eq i ⟨282, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow282
        else
          witness_mem_of_val_eq i ⟨283, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow283
    else
      if below2 : i.val < 286 then
        if below3 : i.val < 285 then
          witness_mem_of_val_eq i ⟨284, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow284
        else
          witness_mem_of_val_eq i ⟨285, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow285
      else
        if below3 : i.val < 287 then
          witness_mem_of_val_eq i ⟨286, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow286
        else
          witness_mem_of_val_eq i ⟨287, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow287

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses
