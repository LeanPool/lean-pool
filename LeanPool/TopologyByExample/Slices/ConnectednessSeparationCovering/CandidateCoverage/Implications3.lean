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
theorem satisfies_range_192 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 192 ≤ i.val) (upper : i.val < 208) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 200 then
    if below1 : i.val < 196 then
      if below2 : i.val < 194 then
        if below3 : i.val < 193 then
          satisfies_of_val_eq X i ⟨192, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies192 X)
        else
          satisfies_of_val_eq X i ⟨193, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies193 X)
      else
        if below3 : i.val < 195 then
          satisfies_of_val_eq X i ⟨194, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies194 X)
        else
          satisfies_of_val_eq X i ⟨195, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies195 X)
    else
      if below2 : i.val < 198 then
        if below3 : i.val < 197 then
          satisfies_of_val_eq X i ⟨196, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies196 X)
        else
          satisfies_of_val_eq X i ⟨197, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies197 X)
      else
        if below3 : i.val < 199 then
          satisfies_of_val_eq X i ⟨198, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies198 X)
        else
          satisfies_of_val_eq X i ⟨199, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies199 X)
  else
    if below1 : i.val < 204 then
      if below2 : i.val < 202 then
        if below3 : i.val < 201 then
          satisfies_of_val_eq X i ⟨200, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies200 X)
        else
          satisfies_of_val_eq X i ⟨201, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies201 X)
      else
        if below3 : i.val < 203 then
          satisfies_of_val_eq X i ⟨202, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies202 X)
        else
          satisfies_of_val_eq X i ⟨203, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies203 X)
    else
      if below2 : i.val < 206 then
        if below3 : i.val < 205 then
          satisfies_of_val_eq X i ⟨204, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies204 X)
        else
          satisfies_of_val_eq X i ⟨205, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies205 X)
      else
        if below3 : i.val < 207 then
          satisfies_of_val_eq X i ⟨206, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies206 X)
        else
          satisfies_of_val_eq X i ⟨207, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies207 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_208 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 208 ≤ i.val) (upper : i.val < 224) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 216 then
    if below1 : i.val < 212 then
      if below2 : i.val < 210 then
        if below3 : i.val < 209 then
          satisfies_of_val_eq X i ⟨208, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies208 X)
        else
          satisfies_of_val_eq X i ⟨209, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies209 X)
      else
        if below3 : i.val < 211 then
          satisfies_of_val_eq X i ⟨210, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies210 X)
        else
          satisfies_of_val_eq X i ⟨211, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies211 X)
    else
      if below2 : i.val < 214 then
        if below3 : i.val < 213 then
          satisfies_of_val_eq X i ⟨212, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies212 X)
        else
          satisfies_of_val_eq X i ⟨213, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies213 X)
      else
        if below3 : i.val < 215 then
          satisfies_of_val_eq X i ⟨214, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies214 X)
        else
          satisfies_of_val_eq X i ⟨215, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies215 X)
  else
    if below1 : i.val < 220 then
      if below2 : i.val < 218 then
        if below3 : i.val < 217 then
          satisfies_of_val_eq X i ⟨216, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies216 X)
        else
          satisfies_of_val_eq X i ⟨217, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies217 X)
      else
        if below3 : i.val < 219 then
          satisfies_of_val_eq X i ⟨218, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies218 X)
        else
          satisfies_of_val_eq X i ⟨219, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies219 X)
    else
      if below2 : i.val < 222 then
        if below3 : i.val < 221 then
          satisfies_of_val_eq X i ⟨220, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies220 X)
        else
          satisfies_of_val_eq X i ⟨221, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies221 X)
      else
        if below3 : i.val < 223 then
          satisfies_of_val_eq X i ⟨222, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies222 X)
        else
          satisfies_of_val_eq X i ⟨223, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies223 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_224 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 224 ≤ i.val) (upper : i.val < 240) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 232 then
    if below1 : i.val < 228 then
      if below2 : i.val < 226 then
        if below3 : i.val < 225 then
          satisfies_of_val_eq X i ⟨224, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies224 X)
        else
          satisfies_of_val_eq X i ⟨225, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies225 X)
      else
        if below3 : i.val < 227 then
          satisfies_of_val_eq X i ⟨226, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies226 X)
        else
          satisfies_of_val_eq X i ⟨227, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies227 X)
    else
      if below2 : i.val < 230 then
        if below3 : i.val < 229 then
          satisfies_of_val_eq X i ⟨228, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies228 X)
        else
          satisfies_of_val_eq X i ⟨229, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies229 X)
      else
        if below3 : i.val < 231 then
          satisfies_of_val_eq X i ⟨230, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies230 X)
        else
          satisfies_of_val_eq X i ⟨231, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies231 X)
  else
    if below1 : i.val < 236 then
      if below2 : i.val < 234 then
        if below3 : i.val < 233 then
          satisfies_of_val_eq X i ⟨232, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies232 X)
        else
          satisfies_of_val_eq X i ⟨233, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies233 X)
      else
        if below3 : i.val < 235 then
          satisfies_of_val_eq X i ⟨234, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies234 X)
        else
          satisfies_of_val_eq X i ⟨235, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies235 X)
    else
      if below2 : i.val < 238 then
        if below3 : i.val < 237 then
          satisfies_of_val_eq X i ⟨236, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies236 X)
        else
          satisfies_of_val_eq X i ⟨237, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies237 X)
      else
        if below3 : i.val < 239 then
          satisfies_of_val_eq X i ⟨238, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies238 X)
        else
          satisfies_of_val_eq X i ⟨239, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies239 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_240 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 240 ≤ i.val) (upper : i.val < 256) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 248 then
    if below1 : i.val < 244 then
      if below2 : i.val < 242 then
        if below3 : i.val < 241 then
          satisfies_of_val_eq X i ⟨240, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies240 X)
        else
          satisfies_of_val_eq X i ⟨241, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies241 X)
      else
        if below3 : i.val < 243 then
          satisfies_of_val_eq X i ⟨242, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies242 X)
        else
          satisfies_of_val_eq X i ⟨243, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies243 X)
    else
      if below2 : i.val < 246 then
        if below3 : i.val < 245 then
          satisfies_of_val_eq X i ⟨244, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies244 X)
        else
          satisfies_of_val_eq X i ⟨245, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies245 X)
      else
        if below3 : i.val < 247 then
          satisfies_of_val_eq X i ⟨246, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies246 X)
        else
          satisfies_of_val_eq X i ⟨247, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies247 X)
  else
    if below1 : i.val < 252 then
      if below2 : i.val < 250 then
        if below3 : i.val < 249 then
          satisfies_of_val_eq X i ⟨248, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies248 X)
        else
          satisfies_of_val_eq X i ⟨249, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies249 X)
      else
        if below3 : i.val < 251 then
          satisfies_of_val_eq X i ⟨250, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies250 X)
        else
          satisfies_of_val_eq X i ⟨251, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies251 X)
    else
      if below2 : i.val < 254 then
        if below3 : i.val < 253 then
          satisfies_of_val_eq X i ⟨252, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies252 X)
        else
          satisfies_of_val_eq X i ⟨253, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies253 X)
      else
        if below3 : i.val < 255 then
          satisfies_of_val_eq X i ⟨254, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies254 X)
        else
          satisfies_of_val_eq X i ⟨255, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies255 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_256 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 256 ≤ i.val) (upper : i.val < 272) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 264 then
    if below1 : i.val < 260 then
      if below2 : i.val < 258 then
        if below3 : i.val < 257 then
          satisfies_of_val_eq X i ⟨256, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies256 X)
        else
          satisfies_of_val_eq X i ⟨257, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies257 X)
      else
        if below3 : i.val < 259 then
          satisfies_of_val_eq X i ⟨258, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies258 X)
        else
          satisfies_of_val_eq X i ⟨259, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies259 X)
    else
      if below2 : i.val < 262 then
        if below3 : i.val < 261 then
          satisfies_of_val_eq X i ⟨260, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies260 X)
        else
          satisfies_of_val_eq X i ⟨261, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies261 X)
      else
        if below3 : i.val < 263 then
          satisfies_of_val_eq X i ⟨262, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies262 X)
        else
          satisfies_of_val_eq X i ⟨263, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies263 X)
  else
    if below1 : i.val < 268 then
      if below2 : i.val < 266 then
        if below3 : i.val < 265 then
          satisfies_of_val_eq X i ⟨264, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies264 X)
        else
          satisfies_of_val_eq X i ⟨265, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies265 X)
      else
        if below3 : i.val < 267 then
          satisfies_of_val_eq X i ⟨266, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies266 X)
        else
          satisfies_of_val_eq X i ⟨267, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies267 X)
    else
      if below2 : i.val < 270 then
        if below3 : i.val < 269 then
          satisfies_of_val_eq X i ⟨268, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies268 X)
        else
          satisfies_of_val_eq X i ⟨269, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies269 X)
      else
        if below3 : i.val < 271 then
          satisfies_of_val_eq X i ⟨270, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies270 X)
        else
          satisfies_of_val_eq X i ⟨271, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies271 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_272 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 272 ≤ i.val) (upper : i.val < 288) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 280 then
    if below1 : i.val < 276 then
      if below2 : i.val < 274 then
        if below3 : i.val < 273 then
          satisfies_of_val_eq X i ⟨272, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies272 X)
        else
          satisfies_of_val_eq X i ⟨273, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies273 X)
      else
        if below3 : i.val < 275 then
          satisfies_of_val_eq X i ⟨274, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies274 X)
        else
          satisfies_of_val_eq X i ⟨275, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies275 X)
    else
      if below2 : i.val < 278 then
        if below3 : i.val < 277 then
          satisfies_of_val_eq X i ⟨276, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies276 X)
        else
          satisfies_of_val_eq X i ⟨277, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies277 X)
      else
        if below3 : i.val < 279 then
          satisfies_of_val_eq X i ⟨278, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies278 X)
        else
          satisfies_of_val_eq X i ⟨279, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies279 X)
  else
    if below1 : i.val < 284 then
      if below2 : i.val < 282 then
        if below3 : i.val < 281 then
          satisfies_of_val_eq X i ⟨280, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies280 X)
        else
          satisfies_of_val_eq X i ⟨281, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies281 X)
      else
        if below3 : i.val < 283 then
          satisfies_of_val_eq X i ⟨282, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies282 X)
        else
          satisfies_of_val_eq X i ⟨283, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies283 X)
    else
      if below2 : i.val < 286 then
        if below3 : i.val < 285 then
          satisfies_of_val_eq X i ⟨284, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies284 X)
        else
          satisfies_of_val_eq X i ⟨285, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies285 X)
      else
        if below3 : i.val < 287 then
          satisfies_of_val_eq X i ⟨286, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies286 X)
        else
          satisfies_of_val_eq X i ⟨287, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies287 X)

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
