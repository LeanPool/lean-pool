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
theorem witness_range_96 (i : Fin 1448) (lower : 96 ≤ i.val)
    (upper : i.val < 112) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 104 then
    if below1 : i.val < 100 then
      if below2 : i.val < 98 then
        if below3 : i.val < 97 then
          witness_mem_of_val_eq i ⟨96, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow96
        else
          witness_mem_of_val_eq i ⟨97, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow97
      else
        if below3 : i.val < 99 then
          witness_mem_of_val_eq i ⟨98, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow98
        else
          witness_mem_of_val_eq i ⟨99, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow99
    else
      if below2 : i.val < 102 then
        if below3 : i.val < 101 then
          witness_mem_of_val_eq i ⟨100, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow100
        else
          witness_mem_of_val_eq i ⟨101, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow101
      else
        if below3 : i.val < 103 then
          witness_mem_of_val_eq i ⟨102, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow102
        else
          witness_mem_of_val_eq i ⟨103, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow103
  else
    if below1 : i.val < 108 then
      if below2 : i.val < 106 then
        if below3 : i.val < 105 then
          witness_mem_of_val_eq i ⟨104, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow104
        else
          witness_mem_of_val_eq i ⟨105, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow105
      else
        if below3 : i.val < 107 then
          witness_mem_of_val_eq i ⟨106, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow106
        else
          witness_mem_of_val_eq i ⟨107, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow107
    else
      if below2 : i.val < 110 then
        if below3 : i.val < 109 then
          witness_mem_of_val_eq i ⟨108, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow108
        else
          witness_mem_of_val_eq i ⟨109, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow109
      else
        if below3 : i.val < 111 then
          witness_mem_of_val_eq i ⟨110, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow110
        else
          witness_mem_of_val_eq i ⟨111, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow111

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_112 (i : Fin 1448) (lower : 112 ≤ i.val)
    (upper : i.val < 128) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 120 then
    if below1 : i.val < 116 then
      if below2 : i.val < 114 then
        if below3 : i.val < 113 then
          witness_mem_of_val_eq i ⟨112, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow112
        else
          witness_mem_of_val_eq i ⟨113, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow113
      else
        if below3 : i.val < 115 then
          witness_mem_of_val_eq i ⟨114, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow114
        else
          witness_mem_of_val_eq i ⟨115, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow115
    else
      if below2 : i.val < 118 then
        if below3 : i.val < 117 then
          witness_mem_of_val_eq i ⟨116, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow116
        else
          witness_mem_of_val_eq i ⟨117, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow117
      else
        if below3 : i.val < 119 then
          witness_mem_of_val_eq i ⟨118, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow118
        else
          witness_mem_of_val_eq i ⟨119, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow119
  else
    if below1 : i.val < 124 then
      if below2 : i.val < 122 then
        if below3 : i.val < 121 then
          witness_mem_of_val_eq i ⟨120, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow120
        else
          witness_mem_of_val_eq i ⟨121, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow121
      else
        if below3 : i.val < 123 then
          witness_mem_of_val_eq i ⟨122, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow122
        else
          witness_mem_of_val_eq i ⟨123, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow123
    else
      if below2 : i.val < 126 then
        if below3 : i.val < 125 then
          witness_mem_of_val_eq i ⟨124, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow124
        else
          witness_mem_of_val_eq i ⟨125, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow125
      else
        if below3 : i.val < 127 then
          witness_mem_of_val_eq i ⟨126, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow126
        else
          witness_mem_of_val_eq i ⟨127, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow127

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_128 (i : Fin 1448) (lower : 128 ≤ i.val)
    (upper : i.val < 144) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 136 then
    if below1 : i.val < 132 then
      if below2 : i.val < 130 then
        if below3 : i.val < 129 then
          witness_mem_of_val_eq i ⟨128, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow128
        else
          witness_mem_of_val_eq i ⟨129, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow129
      else
        if below3 : i.val < 131 then
          witness_mem_of_val_eq i ⟨130, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow130
        else
          witness_mem_of_val_eq i ⟨131, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow131
    else
      if below2 : i.val < 134 then
        if below3 : i.val < 133 then
          witness_mem_of_val_eq i ⟨132, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow132
        else
          witness_mem_of_val_eq i ⟨133, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow133
      else
        if below3 : i.val < 135 then
          witness_mem_of_val_eq i ⟨134, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow134
        else
          witness_mem_of_val_eq i ⟨135, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow135
  else
    if below1 : i.val < 140 then
      if below2 : i.val < 138 then
        if below3 : i.val < 137 then
          witness_mem_of_val_eq i ⟨136, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow136
        else
          witness_mem_of_val_eq i ⟨137, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow137
      else
        if below3 : i.val < 139 then
          witness_mem_of_val_eq i ⟨138, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow138
        else
          witness_mem_of_val_eq i ⟨139, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow139
    else
      if below2 : i.val < 142 then
        if below3 : i.val < 141 then
          witness_mem_of_val_eq i ⟨140, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow140
        else
          witness_mem_of_val_eq i ⟨141, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow141
      else
        if below3 : i.val < 143 then
          witness_mem_of_val_eq i ⟨142, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow142
        else
          witness_mem_of_val_eq i ⟨143, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow143

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_144 (i : Fin 1448) (lower : 144 ≤ i.val)
    (upper : i.val < 160) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 152 then
    if below1 : i.val < 148 then
      if below2 : i.val < 146 then
        if below3 : i.val < 145 then
          witness_mem_of_val_eq i ⟨144, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow144
        else
          witness_mem_of_val_eq i ⟨145, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow145
      else
        if below3 : i.val < 147 then
          witness_mem_of_val_eq i ⟨146, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow146
        else
          witness_mem_of_val_eq i ⟨147, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow147
    else
      if below2 : i.val < 150 then
        if below3 : i.val < 149 then
          witness_mem_of_val_eq i ⟨148, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow148
        else
          witness_mem_of_val_eq i ⟨149, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow149
      else
        if below3 : i.val < 151 then
          witness_mem_of_val_eq i ⟨150, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow150
        else
          witness_mem_of_val_eq i ⟨151, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow151
  else
    if below1 : i.val < 156 then
      if below2 : i.val < 154 then
        if below3 : i.val < 153 then
          witness_mem_of_val_eq i ⟨152, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow152
        else
          witness_mem_of_val_eq i ⟨153, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow153
      else
        if below3 : i.val < 155 then
          witness_mem_of_val_eq i ⟨154, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow154
        else
          witness_mem_of_val_eq i ⟨155, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow155
    else
      if below2 : i.val < 158 then
        if below3 : i.val < 157 then
          witness_mem_of_val_eq i ⟨156, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow156
        else
          witness_mem_of_val_eq i ⟨157, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow157
      else
        if below3 : i.val < 159 then
          witness_mem_of_val_eq i ⟨158, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow158
        else
          witness_mem_of_val_eq i ⟨159, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow159

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_160 (i : Fin 1448) (lower : 160 ≤ i.val)
    (upper : i.val < 176) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 168 then
    if below1 : i.val < 164 then
      if below2 : i.val < 162 then
        if below3 : i.val < 161 then
          witness_mem_of_val_eq i ⟨160, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow160
        else
          witness_mem_of_val_eq i ⟨161, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow161
      else
        if below3 : i.val < 163 then
          witness_mem_of_val_eq i ⟨162, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow162
        else
          witness_mem_of_val_eq i ⟨163, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow163
    else
      if below2 : i.val < 166 then
        if below3 : i.val < 165 then
          witness_mem_of_val_eq i ⟨164, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow164
        else
          witness_mem_of_val_eq i ⟨165, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow165
      else
        if below3 : i.val < 167 then
          witness_mem_of_val_eq i ⟨166, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow166
        else
          witness_mem_of_val_eq i ⟨167, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow167
  else
    if below1 : i.val < 172 then
      if below2 : i.val < 170 then
        if below3 : i.val < 169 then
          witness_mem_of_val_eq i ⟨168, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow168
        else
          witness_mem_of_val_eq i ⟨169, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow169
      else
        if below3 : i.val < 171 then
          witness_mem_of_val_eq i ⟨170, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow170
        else
          witness_mem_of_val_eq i ⟨171, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow171
    else
      if below2 : i.val < 174 then
        if below3 : i.val < 173 then
          witness_mem_of_val_eq i ⟨172, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow172
        else
          witness_mem_of_val_eq i ⟨173, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow173
      else
        if below3 : i.val < 175 then
          witness_mem_of_val_eq i ⟨174, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow174
        else
          witness_mem_of_val_eq i ⟨175, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow175

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_176 (i : Fin 1448) (lower : 176 ≤ i.val)
    (upper : i.val < 192) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 184 then
    if below1 : i.val < 180 then
      if below2 : i.val < 178 then
        if below3 : i.val < 177 then
          witness_mem_of_val_eq i ⟨176, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower) existsRow176
        else
          witness_mem_of_val_eq i ⟨177, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow177
      else
        if below3 : i.val < 179 then
          witness_mem_of_val_eq i ⟨178, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow178
        else
          witness_mem_of_val_eq i ⟨179, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow179
    else
      if below2 : i.val < 182 then
        if below3 : i.val < 181 then
          witness_mem_of_val_eq i ⟨180, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow180
        else
          witness_mem_of_val_eq i ⟨181, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow181
      else
        if below3 : i.val < 183 then
          witness_mem_of_val_eq i ⟨182, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow182
        else
          witness_mem_of_val_eq i ⟨183, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3)) existsRow183
  else
    if below1 : i.val < 188 then
      if below2 : i.val < 186 then
        if below3 : i.val < 185 then
          witness_mem_of_val_eq i ⟨184, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0)) existsRow184
        else
          witness_mem_of_val_eq i ⟨185, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow185
      else
        if below3 : i.val < 187 then
          witness_mem_of_val_eq i ⟨186, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow186
        else
          witness_mem_of_val_eq i ⟨187, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3)) existsRow187
    else
      if below2 : i.val < 190 then
        if below3 : i.val < 189 then
          witness_mem_of_val_eq i ⟨188, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1)) existsRow188
        else
          witness_mem_of_val_eq i ⟨189, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3)) existsRow189
      else
        if below3 : i.val < 191 then
          witness_mem_of_val_eq i ⟨190, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2)) existsRow190
        else
          witness_mem_of_val_eq i ⟨191, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3)) existsRow191

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses
