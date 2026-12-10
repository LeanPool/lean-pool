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
theorem satisfies_range_288 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 288 ≤ i.val) (upper : i.val < 304) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 296 then
    if below1 : i.val < 292 then
      if below2 : i.val < 290 then
        if below3 : i.val < 289 then
          satisfies_of_val_eq X i ⟨288, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies288 X)
        else
          satisfies_of_val_eq X i ⟨289, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies289 X)
      else
        if below3 : i.val < 291 then
          satisfies_of_val_eq X i ⟨290, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies290 X)
        else
          satisfies_of_val_eq X i ⟨291, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies291 X)
    else
      if below2 : i.val < 294 then
        if below3 : i.val < 293 then
          satisfies_of_val_eq X i ⟨292, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies292 X)
        else
          satisfies_of_val_eq X i ⟨293, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies293 X)
      else
        if below3 : i.val < 295 then
          satisfies_of_val_eq X i ⟨294, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies294 X)
        else
          satisfies_of_val_eq X i ⟨295, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies295 X)
  else
    if below1 : i.val < 300 then
      if below2 : i.val < 298 then
        if below3 : i.val < 297 then
          satisfies_of_val_eq X i ⟨296, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies296 X)
        else
          satisfies_of_val_eq X i ⟨297, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies297 X)
      else
        if below3 : i.val < 299 then
          satisfies_of_val_eq X i ⟨298, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies298 X)
        else
          satisfies_of_val_eq X i ⟨299, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies299 X)
    else
      if below2 : i.val < 302 then
        if below3 : i.val < 301 then
          satisfies_of_val_eq X i ⟨300, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies300 X)
        else
          satisfies_of_val_eq X i ⟨301, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies301 X)
      else
        if below3 : i.val < 303 then
          satisfies_of_val_eq X i ⟨302, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies302 X)
        else
          satisfies_of_val_eq X i ⟨303, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies303 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_304 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 304 ≤ i.val) (upper : i.val < 320) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 312 then
    if below1 : i.val < 308 then
      if below2 : i.val < 306 then
        if below3 : i.val < 305 then
          satisfies_of_val_eq X i ⟨304, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies304 X)
        else
          satisfies_of_val_eq X i ⟨305, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies305 X)
      else
        if below3 : i.val < 307 then
          satisfies_of_val_eq X i ⟨306, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies306 X)
        else
          satisfies_of_val_eq X i ⟨307, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies307 X)
    else
      if below2 : i.val < 310 then
        if below3 : i.val < 309 then
          satisfies_of_val_eq X i ⟨308, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies308 X)
        else
          satisfies_of_val_eq X i ⟨309, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies309 X)
      else
        if below3 : i.val < 311 then
          satisfies_of_val_eq X i ⟨310, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies310 X)
        else
          satisfies_of_val_eq X i ⟨311, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies311 X)
  else
    if below1 : i.val < 316 then
      if below2 : i.val < 314 then
        if below3 : i.val < 313 then
          satisfies_of_val_eq X i ⟨312, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies312 X)
        else
          satisfies_of_val_eq X i ⟨313, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies313 X)
      else
        if below3 : i.val < 315 then
          satisfies_of_val_eq X i ⟨314, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies314 X)
        else
          satisfies_of_val_eq X i ⟨315, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies315 X)
    else
      if below2 : i.val < 318 then
        if below3 : i.val < 317 then
          satisfies_of_val_eq X i ⟨316, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies316 X)
        else
          satisfies_of_val_eq X i ⟨317, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies317 X)
      else
        if below3 : i.val < 319 then
          satisfies_of_val_eq X i ⟨318, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies318 X)
        else
          satisfies_of_val_eq X i ⟨319, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies319 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_320 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 320 ≤ i.val) (upper : i.val < 336) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 328 then
    if below1 : i.val < 324 then
      if below2 : i.val < 322 then
        if below3 : i.val < 321 then
          satisfies_of_val_eq X i ⟨320, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies320 X)
        else
          satisfies_of_val_eq X i ⟨321, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies321 X)
      else
        if below3 : i.val < 323 then
          satisfies_of_val_eq X i ⟨322, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies322 X)
        else
          satisfies_of_val_eq X i ⟨323, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies323 X)
    else
      if below2 : i.val < 326 then
        if below3 : i.val < 325 then
          satisfies_of_val_eq X i ⟨324, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies324 X)
        else
          satisfies_of_val_eq X i ⟨325, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies325 X)
      else
        if below3 : i.val < 327 then
          satisfies_of_val_eq X i ⟨326, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies326 X)
        else
          satisfies_of_val_eq X i ⟨327, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies327 X)
  else
    if below1 : i.val < 332 then
      if below2 : i.val < 330 then
        if below3 : i.val < 329 then
          satisfies_of_val_eq X i ⟨328, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies328 X)
        else
          satisfies_of_val_eq X i ⟨329, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies329 X)
      else
        if below3 : i.val < 331 then
          satisfies_of_val_eq X i ⟨330, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies330 X)
        else
          satisfies_of_val_eq X i ⟨331, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies331 X)
    else
      if below2 : i.val < 334 then
        if below3 : i.val < 333 then
          satisfies_of_val_eq X i ⟨332, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies332 X)
        else
          satisfies_of_val_eq X i ⟨333, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies333 X)
      else
        if below3 : i.val < 335 then
          satisfies_of_val_eq X i ⟨334, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies334 X)
        else
          satisfies_of_val_eq X i ⟨335, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies335 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_336 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 336 ≤ i.val) (upper : i.val < 352) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 344 then
    if below1 : i.val < 340 then
      if below2 : i.val < 338 then
        if below3 : i.val < 337 then
          satisfies_of_val_eq X i ⟨336, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies336 X)
        else
          satisfies_of_val_eq X i ⟨337, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies337 X)
      else
        if below3 : i.val < 339 then
          satisfies_of_val_eq X i ⟨338, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies338 X)
        else
          satisfies_of_val_eq X i ⟨339, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies339 X)
    else
      if below2 : i.val < 342 then
        if below3 : i.val < 341 then
          satisfies_of_val_eq X i ⟨340, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies340 X)
        else
          satisfies_of_val_eq X i ⟨341, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies341 X)
      else
        if below3 : i.val < 343 then
          satisfies_of_val_eq X i ⟨342, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies342 X)
        else
          satisfies_of_val_eq X i ⟨343, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies343 X)
  else
    if below1 : i.val < 348 then
      if below2 : i.val < 346 then
        if below3 : i.val < 345 then
          satisfies_of_val_eq X i ⟨344, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies344 X)
        else
          satisfies_of_val_eq X i ⟨345, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies345 X)
      else
        if below3 : i.val < 347 then
          satisfies_of_val_eq X i ⟨346, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies346 X)
        else
          satisfies_of_val_eq X i ⟨347, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies347 X)
    else
      if below2 : i.val < 350 then
        if below3 : i.val < 349 then
          satisfies_of_val_eq X i ⟨348, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies348 X)
        else
          satisfies_of_val_eq X i ⟨349, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies349 X)
      else
        if below3 : i.val < 351 then
          satisfies_of_val_eq X i ⟨350, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies350 X)
        else
          satisfies_of_val_eq X i ⟨351, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies351 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_352 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 352 ≤ i.val) (upper : i.val < 368) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 360 then
    if below1 : i.val < 356 then
      if below2 : i.val < 354 then
        if below3 : i.val < 353 then
          satisfies_of_val_eq X i ⟨352, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies352 X)
        else
          satisfies_of_val_eq X i ⟨353, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies353 X)
      else
        if below3 : i.val < 355 then
          satisfies_of_val_eq X i ⟨354, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies354 X)
        else
          satisfies_of_val_eq X i ⟨355, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies355 X)
    else
      if below2 : i.val < 358 then
        if below3 : i.val < 357 then
          satisfies_of_val_eq X i ⟨356, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies356 X)
        else
          satisfies_of_val_eq X i ⟨357, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies357 X)
      else
        if below3 : i.val < 359 then
          satisfies_of_val_eq X i ⟨358, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies358 X)
        else
          satisfies_of_val_eq X i ⟨359, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies359 X)
  else
    if below1 : i.val < 364 then
      if below2 : i.val < 362 then
        if below3 : i.val < 361 then
          satisfies_of_val_eq X i ⟨360, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies360 X)
        else
          satisfies_of_val_eq X i ⟨361, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies361 X)
      else
        if below3 : i.val < 363 then
          satisfies_of_val_eq X i ⟨362, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies362 X)
        else
          satisfies_of_val_eq X i ⟨363, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies363 X)
    else
      if below2 : i.val < 366 then
        if below3 : i.val < 365 then
          satisfies_of_val_eq X i ⟨364, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies364 X)
        else
          satisfies_of_val_eq X i ⟨365, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies365 X)
      else
        if below3 : i.val < 367 then
          satisfies_of_val_eq X i ⟨366, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies366 X)
        else
          satisfies_of_val_eq X i ⟨367, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies367 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_368 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 368 ≤ i.val) (upper : i.val < 384) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 376 then
    if below1 : i.val < 372 then
      if below2 : i.val < 370 then
        if below3 : i.val < 369 then
          satisfies_of_val_eq X i ⟨368, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies368 X)
        else
          satisfies_of_val_eq X i ⟨369, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies369 X)
      else
        if below3 : i.val < 371 then
          satisfies_of_val_eq X i ⟨370, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies370 X)
        else
          satisfies_of_val_eq X i ⟨371, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies371 X)
    else
      if below2 : i.val < 374 then
        if below3 : i.val < 373 then
          satisfies_of_val_eq X i ⟨372, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies372 X)
        else
          satisfies_of_val_eq X i ⟨373, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies373 X)
      else
        if below3 : i.val < 375 then
          satisfies_of_val_eq X i ⟨374, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies374 X)
        else
          satisfies_of_val_eq X i ⟨375, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies375 X)
  else
    if below1 : i.val < 380 then
      if below2 : i.val < 378 then
        if below3 : i.val < 377 then
          satisfies_of_val_eq X i ⟨376, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies376 X)
        else
          satisfies_of_val_eq X i ⟨377, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies377 X)
      else
        if below3 : i.val < 379 then
          satisfies_of_val_eq X i ⟨378, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies378 X)
        else
          satisfies_of_val_eq X i ⟨379, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies379 X)
    else
      if below2 : i.val < 382 then
        if below3 : i.val < 381 then
          satisfies_of_val_eq X i ⟨380, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies380 X)
        else
          satisfies_of_val_eq X i ⟨381, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies381 X)
      else
        if below3 : i.val < 383 then
          satisfies_of_val_eq X i ⟨382, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies382 X)
        else
          satisfies_of_val_eq X i ⟨383, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies383 X)

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
