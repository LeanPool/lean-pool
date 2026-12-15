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
theorem satisfies_range_384 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 384 ≤ i.val) (upper : i.val < 400) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 392 then
    if below1 : i.val < 388 then
      if below2 : i.val < 386 then
        if below3 : i.val < 385 then
          satisfies_of_val_eq X i ⟨384, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies384 X)
        else
          satisfies_of_val_eq X i ⟨385, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies385 X)
      else
        if below3 : i.val < 387 then
          satisfies_of_val_eq X i ⟨386, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies386 X)
        else
          satisfies_of_val_eq X i ⟨387, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies387 X)
    else
      if below2 : i.val < 390 then
        if below3 : i.val < 389 then
          satisfies_of_val_eq X i ⟨388, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies388 X)
        else
          satisfies_of_val_eq X i ⟨389, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies389 X)
      else
        if below3 : i.val < 391 then
          satisfies_of_val_eq X i ⟨390, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies390 X)
        else
          satisfies_of_val_eq X i ⟨391, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies391 X)
  else
    if below1 : i.val < 396 then
      if below2 : i.val < 394 then
        if below3 : i.val < 393 then
          satisfies_of_val_eq X i ⟨392, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies392 X)
        else
          satisfies_of_val_eq X i ⟨393, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies393 X)
      else
        if below3 : i.val < 395 then
          satisfies_of_val_eq X i ⟨394, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies394 X)
        else
          satisfies_of_val_eq X i ⟨395, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies395 X)
    else
      if below2 : i.val < 398 then
        if below3 : i.val < 397 then
          satisfies_of_val_eq X i ⟨396, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies396 X)
        else
          satisfies_of_val_eq X i ⟨397, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies397 X)
      else
        if below3 : i.val < 399 then
          satisfies_of_val_eq X i ⟨398, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies398 X)
        else
          satisfies_of_val_eq X i ⟨399, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies399 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_400 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 400 ≤ i.val) (upper : i.val < 416) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 408 then
    if below1 : i.val < 404 then
      if below2 : i.val < 402 then
        if below3 : i.val < 401 then
          satisfies_of_val_eq X i ⟨400, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies400 X)
        else
          satisfies_of_val_eq X i ⟨401, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies401 X)
      else
        if below3 : i.val < 403 then
          satisfies_of_val_eq X i ⟨402, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies402 X)
        else
          satisfies_of_val_eq X i ⟨403, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies403 X)
    else
      if below2 : i.val < 406 then
        if below3 : i.val < 405 then
          satisfies_of_val_eq X i ⟨404, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies404 X)
        else
          satisfies_of_val_eq X i ⟨405, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies405 X)
      else
        if below3 : i.val < 407 then
          satisfies_of_val_eq X i ⟨406, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies406 X)
        else
          satisfies_of_val_eq X i ⟨407, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies407 X)
  else
    if below1 : i.val < 412 then
      if below2 : i.val < 410 then
        if below3 : i.val < 409 then
          satisfies_of_val_eq X i ⟨408, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies408 X)
        else
          satisfies_of_val_eq X i ⟨409, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies409 X)
      else
        if below3 : i.val < 411 then
          satisfies_of_val_eq X i ⟨410, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies410 X)
        else
          satisfies_of_val_eq X i ⟨411, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies411 X)
    else
      if below2 : i.val < 414 then
        if below3 : i.val < 413 then
          satisfies_of_val_eq X i ⟨412, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies412 X)
        else
          satisfies_of_val_eq X i ⟨413, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies413 X)
      else
        if below3 : i.val < 415 then
          satisfies_of_val_eq X i ⟨414, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies414 X)
        else
          satisfies_of_val_eq X i ⟨415, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies415 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_416 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 416 ≤ i.val) (upper : i.val < 432) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 424 then
    if below1 : i.val < 420 then
      if below2 : i.val < 418 then
        if below3 : i.val < 417 then
          satisfies_of_val_eq X i ⟨416, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies416 X)
        else
          satisfies_of_val_eq X i ⟨417, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies417 X)
      else
        if below3 : i.val < 419 then
          satisfies_of_val_eq X i ⟨418, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies418 X)
        else
          satisfies_of_val_eq X i ⟨419, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies419 X)
    else
      if below2 : i.val < 422 then
        if below3 : i.val < 421 then
          satisfies_of_val_eq X i ⟨420, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies420 X)
        else
          satisfies_of_val_eq X i ⟨421, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies421 X)
      else
        if below3 : i.val < 423 then
          satisfies_of_val_eq X i ⟨422, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies422 X)
        else
          satisfies_of_val_eq X i ⟨423, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies423 X)
  else
    if below1 : i.val < 428 then
      if below2 : i.val < 426 then
        if below3 : i.val < 425 then
          satisfies_of_val_eq X i ⟨424, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies424 X)
        else
          satisfies_of_val_eq X i ⟨425, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies425 X)
      else
        if below3 : i.val < 427 then
          satisfies_of_val_eq X i ⟨426, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies426 X)
        else
          satisfies_of_val_eq X i ⟨427, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies427 X)
    else
      if below2 : i.val < 430 then
        if below3 : i.val < 429 then
          satisfies_of_val_eq X i ⟨428, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies428 X)
        else
          satisfies_of_val_eq X i ⟨429, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies429 X)
      else
        if below3 : i.val < 431 then
          satisfies_of_val_eq X i ⟨430, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies430 X)
        else
          satisfies_of_val_eq X i ⟨431, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies431 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_432 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 432 ≤ i.val) (upper : i.val < 448) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 440 then
    if below1 : i.val < 436 then
      if below2 : i.val < 434 then
        if below3 : i.val < 433 then
          satisfies_of_val_eq X i ⟨432, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies432 X)
        else
          satisfies_of_val_eq X i ⟨433, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies433 X)
      else
        if below3 : i.val < 435 then
          satisfies_of_val_eq X i ⟨434, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies434 X)
        else
          satisfies_of_val_eq X i ⟨435, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies435 X)
    else
      if below2 : i.val < 438 then
        if below3 : i.val < 437 then
          satisfies_of_val_eq X i ⟨436, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies436 X)
        else
          satisfies_of_val_eq X i ⟨437, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies437 X)
      else
        if below3 : i.val < 439 then
          satisfies_of_val_eq X i ⟨438, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies438 X)
        else
          satisfies_of_val_eq X i ⟨439, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies439 X)
  else
    if below1 : i.val < 444 then
      if below2 : i.val < 442 then
        if below3 : i.val < 441 then
          satisfies_of_val_eq X i ⟨440, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies440 X)
        else
          satisfies_of_val_eq X i ⟨441, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies441 X)
      else
        if below3 : i.val < 443 then
          satisfies_of_val_eq X i ⟨442, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies442 X)
        else
          satisfies_of_val_eq X i ⟨443, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies443 X)
    else
      if below2 : i.val < 446 then
        if below3 : i.val < 445 then
          satisfies_of_val_eq X i ⟨444, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies444 X)
        else
          satisfies_of_val_eq X i ⟨445, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies445 X)
      else
        if below3 : i.val < 447 then
          satisfies_of_val_eq X i ⟨446, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies446 X)
        else
          satisfies_of_val_eq X i ⟨447, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies447 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_448 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 448 ≤ i.val) (upper : i.val < 464) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 456 then
    if below1 : i.val < 452 then
      if below2 : i.val < 450 then
        if below3 : i.val < 449 then
          satisfies_of_val_eq X i ⟨448, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies448 X)
        else
          satisfies_of_val_eq X i ⟨449, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies449 X)
      else
        if below3 : i.val < 451 then
          satisfies_of_val_eq X i ⟨450, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies450 X)
        else
          satisfies_of_val_eq X i ⟨451, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies451 X)
    else
      if below2 : i.val < 454 then
        if below3 : i.val < 453 then
          satisfies_of_val_eq X i ⟨452, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies452 X)
        else
          satisfies_of_val_eq X i ⟨453, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies453 X)
      else
        if below3 : i.val < 455 then
          satisfies_of_val_eq X i ⟨454, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies454 X)
        else
          satisfies_of_val_eq X i ⟨455, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies455 X)
  else
    if below1 : i.val < 460 then
      if below2 : i.val < 458 then
        if below3 : i.val < 457 then
          satisfies_of_val_eq X i ⟨456, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies456 X)
        else
          satisfies_of_val_eq X i ⟨457, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies457 X)
      else
        if below3 : i.val < 459 then
          satisfies_of_val_eq X i ⟨458, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies458 X)
        else
          satisfies_of_val_eq X i ⟨459, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies459 X)
    else
      if below2 : i.val < 462 then
        if below3 : i.val < 461 then
          satisfies_of_val_eq X i ⟨460, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies460 X)
        else
          satisfies_of_val_eq X i ⟨461, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies461 X)
      else
        if below3 : i.val < 463 then
          satisfies_of_val_eq X i ⟨462, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies462 X)
        else
          satisfies_of_val_eq X i ⟨463, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies463 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_464 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 464 ≤ i.val) (upper : i.val < 480) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 472 then
    if below1 : i.val < 468 then
      if below2 : i.val < 466 then
        if below3 : i.val < 465 then
          satisfies_of_val_eq X i ⟨464, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies464 X)
        else
          satisfies_of_val_eq X i ⟨465, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies465 X)
      else
        if below3 : i.val < 467 then
          satisfies_of_val_eq X i ⟨466, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies466 X)
        else
          satisfies_of_val_eq X i ⟨467, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies467 X)
    else
      if below2 : i.val < 470 then
        if below3 : i.val < 469 then
          satisfies_of_val_eq X i ⟨468, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies468 X)
        else
          satisfies_of_val_eq X i ⟨469, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies469 X)
      else
        if below3 : i.val < 471 then
          satisfies_of_val_eq X i ⟨470, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies470 X)
        else
          satisfies_of_val_eq X i ⟨471, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies471 X)
  else
    if below1 : i.val < 476 then
      if below2 : i.val < 474 then
        if below3 : i.val < 473 then
          satisfies_of_val_eq X i ⟨472, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies472 X)
        else
          satisfies_of_val_eq X i ⟨473, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies473 X)
      else
        if below3 : i.val < 475 then
          satisfies_of_val_eq X i ⟨474, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies474 X)
        else
          satisfies_of_val_eq X i ⟨475, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies475 X)
    else
      if below2 : i.val < 478 then
        if below3 : i.val < 477 then
          satisfies_of_val_eq X i ⟨476, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies476 X)
        else
          satisfies_of_val_eq X i ⟨477, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies477 X)
      else
        if below3 : i.val < 479 then
          satisfies_of_val_eq X i ⟨478, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies478 X)
        else
          satisfies_of_val_eq X i ⟨479, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies479 X)

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
