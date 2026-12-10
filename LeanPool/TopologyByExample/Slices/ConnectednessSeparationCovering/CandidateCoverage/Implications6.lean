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
theorem satisfies_range_480 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 480 ≤ i.val) (upper : i.val < 496) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 488 then
    if below1 : i.val < 484 then
      if below2 : i.val < 482 then
        if below3 : i.val < 481 then
          satisfies_of_val_eq X i ⟨480, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies480 X)
        else
          satisfies_of_val_eq X i ⟨481, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies481 X)
      else
        if below3 : i.val < 483 then
          satisfies_of_val_eq X i ⟨482, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies482 X)
        else
          satisfies_of_val_eq X i ⟨483, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies483 X)
    else
      if below2 : i.val < 486 then
        if below3 : i.val < 485 then
          satisfies_of_val_eq X i ⟨484, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies484 X)
        else
          satisfies_of_val_eq X i ⟨485, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies485 X)
      else
        if below3 : i.val < 487 then
          satisfies_of_val_eq X i ⟨486, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies486 X)
        else
          satisfies_of_val_eq X i ⟨487, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies487 X)
  else
    if below1 : i.val < 492 then
      if below2 : i.val < 490 then
        if below3 : i.val < 489 then
          satisfies_of_val_eq X i ⟨488, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies488 X)
        else
          satisfies_of_val_eq X i ⟨489, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies489 X)
      else
        if below3 : i.val < 491 then
          satisfies_of_val_eq X i ⟨490, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies490 X)
        else
          satisfies_of_val_eq X i ⟨491, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies491 X)
    else
      if below2 : i.val < 494 then
        if below3 : i.val < 493 then
          satisfies_of_val_eq X i ⟨492, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies492 X)
        else
          satisfies_of_val_eq X i ⟨493, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies493 X)
      else
        if below3 : i.val < 495 then
          satisfies_of_val_eq X i ⟨494, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies494 X)
        else
          satisfies_of_val_eq X i ⟨495, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies495 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_496 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 496 ≤ i.val) (upper : i.val < 512) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 504 then
    if below1 : i.val < 500 then
      if below2 : i.val < 498 then
        if below3 : i.val < 497 then
          satisfies_of_val_eq X i ⟨496, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies496 X)
        else
          satisfies_of_val_eq X i ⟨497, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies497 X)
      else
        if below3 : i.val < 499 then
          satisfies_of_val_eq X i ⟨498, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies498 X)
        else
          satisfies_of_val_eq X i ⟨499, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies499 X)
    else
      if below2 : i.val < 502 then
        if below3 : i.val < 501 then
          satisfies_of_val_eq X i ⟨500, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies500 X)
        else
          satisfies_of_val_eq X i ⟨501, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies501 X)
      else
        if below3 : i.val < 503 then
          satisfies_of_val_eq X i ⟨502, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies502 X)
        else
          satisfies_of_val_eq X i ⟨503, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies503 X)
  else
    if below1 : i.val < 508 then
      if below2 : i.val < 506 then
        if below3 : i.val < 505 then
          satisfies_of_val_eq X i ⟨504, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies504 X)
        else
          satisfies_of_val_eq X i ⟨505, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies505 X)
      else
        if below3 : i.val < 507 then
          satisfies_of_val_eq X i ⟨506, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies506 X)
        else
          satisfies_of_val_eq X i ⟨507, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies507 X)
    else
      if below2 : i.val < 510 then
        if below3 : i.val < 509 then
          satisfies_of_val_eq X i ⟨508, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies508 X)
        else
          satisfies_of_val_eq X i ⟨509, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies509 X)
      else
        if below3 : i.val < 511 then
          satisfies_of_val_eq X i ⟨510, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies510 X)
        else
          satisfies_of_val_eq X i ⟨511, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies511 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_512 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 512 ≤ i.val) (upper : i.val < 528) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 520 then
    if below1 : i.val < 516 then
      if below2 : i.val < 514 then
        if below3 : i.val < 513 then
          satisfies_of_val_eq X i ⟨512, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies512 X)
        else
          satisfies_of_val_eq X i ⟨513, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies513 X)
      else
        if below3 : i.val < 515 then
          satisfies_of_val_eq X i ⟨514, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies514 X)
        else
          satisfies_of_val_eq X i ⟨515, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies515 X)
    else
      if below2 : i.val < 518 then
        if below3 : i.val < 517 then
          satisfies_of_val_eq X i ⟨516, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies516 X)
        else
          satisfies_of_val_eq X i ⟨517, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies517 X)
      else
        if below3 : i.val < 519 then
          satisfies_of_val_eq X i ⟨518, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies518 X)
        else
          satisfies_of_val_eq X i ⟨519, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies519 X)
  else
    if below1 : i.val < 524 then
      if below2 : i.val < 522 then
        if below3 : i.val < 521 then
          satisfies_of_val_eq X i ⟨520, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies520 X)
        else
          satisfies_of_val_eq X i ⟨521, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies521 X)
      else
        if below3 : i.val < 523 then
          satisfies_of_val_eq X i ⟨522, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies522 X)
        else
          satisfies_of_val_eq X i ⟨523, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies523 X)
    else
      if below2 : i.val < 526 then
        if below3 : i.val < 525 then
          satisfies_of_val_eq X i ⟨524, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies524 X)
        else
          satisfies_of_val_eq X i ⟨525, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies525 X)
      else
        if below3 : i.val < 527 then
          satisfies_of_val_eq X i ⟨526, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies526 X)
        else
          satisfies_of_val_eq X i ⟨527, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies527 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_528 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 528 ≤ i.val) (upper : i.val < 544) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 536 then
    if below1 : i.val < 532 then
      if below2 : i.val < 530 then
        if below3 : i.val < 529 then
          satisfies_of_val_eq X i ⟨528, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies528 X)
        else
          satisfies_of_val_eq X i ⟨529, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies529 X)
      else
        if below3 : i.val < 531 then
          satisfies_of_val_eq X i ⟨530, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies530 X)
        else
          satisfies_of_val_eq X i ⟨531, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies531 X)
    else
      if below2 : i.val < 534 then
        if below3 : i.val < 533 then
          satisfies_of_val_eq X i ⟨532, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies532 X)
        else
          satisfies_of_val_eq X i ⟨533, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies533 X)
      else
        if below3 : i.val < 535 then
          satisfies_of_val_eq X i ⟨534, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies534 X)
        else
          satisfies_of_val_eq X i ⟨535, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies535 X)
  else
    if below1 : i.val < 540 then
      if below2 : i.val < 538 then
        if below3 : i.val < 537 then
          satisfies_of_val_eq X i ⟨536, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies536 X)
        else
          satisfies_of_val_eq X i ⟨537, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies537 X)
      else
        if below3 : i.val < 539 then
          satisfies_of_val_eq X i ⟨538, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies538 X)
        else
          satisfies_of_val_eq X i ⟨539, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies539 X)
    else
      if below2 : i.val < 542 then
        if below3 : i.val < 541 then
          satisfies_of_val_eq X i ⟨540, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies540 X)
        else
          satisfies_of_val_eq X i ⟨541, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies541 X)
      else
        if below3 : i.val < 543 then
          satisfies_of_val_eq X i ⟨542, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies542 X)
        else
          satisfies_of_val_eq X i ⟨543, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies543 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_544 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 544 ≤ i.val) (upper : i.val < 560) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 552 then
    if below1 : i.val < 548 then
      if below2 : i.val < 546 then
        if below3 : i.val < 545 then
          satisfies_of_val_eq X i ⟨544, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies544 X)
        else
          satisfies_of_val_eq X i ⟨545, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies545 X)
      else
        if below3 : i.val < 547 then
          satisfies_of_val_eq X i ⟨546, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies546 X)
        else
          satisfies_of_val_eq X i ⟨547, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies547 X)
    else
      if below2 : i.val < 550 then
        if below3 : i.val < 549 then
          satisfies_of_val_eq X i ⟨548, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies548 X)
        else
          satisfies_of_val_eq X i ⟨549, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies549 X)
      else
        if below3 : i.val < 551 then
          satisfies_of_val_eq X i ⟨550, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies550 X)
        else
          satisfies_of_val_eq X i ⟨551, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies551 X)
  else
    if below1 : i.val < 556 then
      if below2 : i.val < 554 then
        if below3 : i.val < 553 then
          satisfies_of_val_eq X i ⟨552, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies552 X)
        else
          satisfies_of_val_eq X i ⟨553, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies553 X)
      else
        if below3 : i.val < 555 then
          satisfies_of_val_eq X i ⟨554, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies554 X)
        else
          satisfies_of_val_eq X i ⟨555, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies555 X)
    else
      if below2 : i.val < 558 then
        if below3 : i.val < 557 then
          satisfies_of_val_eq X i ⟨556, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies556 X)
        else
          satisfies_of_val_eq X i ⟨557, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies557 X)
      else
        if below3 : i.val < 559 then
          satisfies_of_val_eq X i ⟨558, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies558 X)
        else
          satisfies_of_val_eq X i ⟨559, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies559 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_560 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 560 ≤ i.val) (upper : i.val < 576) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 568 then
    if below1 : i.val < 564 then
      if below2 : i.val < 562 then
        if below3 : i.val < 561 then
          satisfies_of_val_eq X i ⟨560, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies560 X)
        else
          satisfies_of_val_eq X i ⟨561, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies561 X)
      else
        if below3 : i.val < 563 then
          satisfies_of_val_eq X i ⟨562, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies562 X)
        else
          satisfies_of_val_eq X i ⟨563, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies563 X)
    else
      if below2 : i.val < 566 then
        if below3 : i.val < 565 then
          satisfies_of_val_eq X i ⟨564, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies564 X)
        else
          satisfies_of_val_eq X i ⟨565, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies565 X)
      else
        if below3 : i.val < 567 then
          satisfies_of_val_eq X i ⟨566, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies566 X)
        else
          satisfies_of_val_eq X i ⟨567, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies567 X)
  else
    if below1 : i.val < 572 then
      if below2 : i.val < 570 then
        if below3 : i.val < 569 then
          satisfies_of_val_eq X i ⟨568, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies568 X)
        else
          satisfies_of_val_eq X i ⟨569, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies569 X)
      else
        if below3 : i.val < 571 then
          satisfies_of_val_eq X i ⟨570, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies570 X)
        else
          satisfies_of_val_eq X i ⟨571, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies571 X)
    else
      if below2 : i.val < 574 then
        if below3 : i.val < 573 then
          satisfies_of_val_eq X i ⟨572, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies572 X)
        else
          satisfies_of_val_eq X i ⟨573, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies573 X)
      else
        if below3 : i.val < 575 then
          satisfies_of_val_eq X i ⟨574, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies574 X)
        else
          satisfies_of_val_eq X i ⟨575, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies575 X)

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
