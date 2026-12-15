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
theorem satisfies_range_576 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 576 ≤ i.val) (upper : i.val < 592) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 584 then
    if below1 : i.val < 580 then
      if below2 : i.val < 578 then
        if below3 : i.val < 577 then
          satisfies_of_val_eq X i ⟨576, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies576 X)
        else
          satisfies_of_val_eq X i ⟨577, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies577 X)
      else
        if below3 : i.val < 579 then
          satisfies_of_val_eq X i ⟨578, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies578 X)
        else
          satisfies_of_val_eq X i ⟨579, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies579 X)
    else
      if below2 : i.val < 582 then
        if below3 : i.val < 581 then
          satisfies_of_val_eq X i ⟨580, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies580 X)
        else
          satisfies_of_val_eq X i ⟨581, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies581 X)
      else
        if below3 : i.val < 583 then
          satisfies_of_val_eq X i ⟨582, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies582 X)
        else
          satisfies_of_val_eq X i ⟨583, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies583 X)
  else
    if below1 : i.val < 588 then
      if below2 : i.val < 586 then
        if below3 : i.val < 585 then
          satisfies_of_val_eq X i ⟨584, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies584 X)
        else
          satisfies_of_val_eq X i ⟨585, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies585 X)
      else
        if below3 : i.val < 587 then
          satisfies_of_val_eq X i ⟨586, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies586 X)
        else
          satisfies_of_val_eq X i ⟨587, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies587 X)
    else
      if below2 : i.val < 590 then
        if below3 : i.val < 589 then
          satisfies_of_val_eq X i ⟨588, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies588 X)
        else
          satisfies_of_val_eq X i ⟨589, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies589 X)
      else
        if below3 : i.val < 591 then
          satisfies_of_val_eq X i ⟨590, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies590 X)
        else
          satisfies_of_val_eq X i ⟨591, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies591 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_592 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 592 ≤ i.val) (upper : i.val < 608) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 600 then
    if below1 : i.val < 596 then
      if below2 : i.val < 594 then
        if below3 : i.val < 593 then
          satisfies_of_val_eq X i ⟨592, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies592 X)
        else
          satisfies_of_val_eq X i ⟨593, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies593 X)
      else
        if below3 : i.val < 595 then
          satisfies_of_val_eq X i ⟨594, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies594 X)
        else
          satisfies_of_val_eq X i ⟨595, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies595 X)
    else
      if below2 : i.val < 598 then
        if below3 : i.val < 597 then
          satisfies_of_val_eq X i ⟨596, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies596 X)
        else
          satisfies_of_val_eq X i ⟨597, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies597 X)
      else
        if below3 : i.val < 599 then
          satisfies_of_val_eq X i ⟨598, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies598 X)
        else
          satisfies_of_val_eq X i ⟨599, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies599 X)
  else
    if below1 : i.val < 604 then
      if below2 : i.val < 602 then
        if below3 : i.val < 601 then
          satisfies_of_val_eq X i ⟨600, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies600 X)
        else
          satisfies_of_val_eq X i ⟨601, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies601 X)
      else
        if below3 : i.val < 603 then
          satisfies_of_val_eq X i ⟨602, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies602 X)
        else
          satisfies_of_val_eq X i ⟨603, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies603 X)
    else
      if below2 : i.val < 606 then
        if below3 : i.val < 605 then
          satisfies_of_val_eq X i ⟨604, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies604 X)
        else
          satisfies_of_val_eq X i ⟨605, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies605 X)
      else
        if below3 : i.val < 607 then
          satisfies_of_val_eq X i ⟨606, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies606 X)
        else
          satisfies_of_val_eq X i ⟨607, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies607 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_608 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 608 ≤ i.val) (upper : i.val < 624) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 616 then
    if below1 : i.val < 612 then
      if below2 : i.val < 610 then
        if below3 : i.val < 609 then
          satisfies_of_val_eq X i ⟨608, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies608 X)
        else
          satisfies_of_val_eq X i ⟨609, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies609 X)
      else
        if below3 : i.val < 611 then
          satisfies_of_val_eq X i ⟨610, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies610 X)
        else
          satisfies_of_val_eq X i ⟨611, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies611 X)
    else
      if below2 : i.val < 614 then
        if below3 : i.val < 613 then
          satisfies_of_val_eq X i ⟨612, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies612 X)
        else
          satisfies_of_val_eq X i ⟨613, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies613 X)
      else
        if below3 : i.val < 615 then
          satisfies_of_val_eq X i ⟨614, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies614 X)
        else
          satisfies_of_val_eq X i ⟨615, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies615 X)
  else
    if below1 : i.val < 620 then
      if below2 : i.val < 618 then
        if below3 : i.val < 617 then
          satisfies_of_val_eq X i ⟨616, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies616 X)
        else
          satisfies_of_val_eq X i ⟨617, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies617 X)
      else
        if below3 : i.val < 619 then
          satisfies_of_val_eq X i ⟨618, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies618 X)
        else
          satisfies_of_val_eq X i ⟨619, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies619 X)
    else
      if below2 : i.val < 622 then
        if below3 : i.val < 621 then
          satisfies_of_val_eq X i ⟨620, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies620 X)
        else
          satisfies_of_val_eq X i ⟨621, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies621 X)
      else
        if below3 : i.val < 623 then
          satisfies_of_val_eq X i ⟨622, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies622 X)
        else
          satisfies_of_val_eq X i ⟨623, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies623 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_624 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 624 ≤ i.val) (upper : i.val < 640) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 632 then
    if below1 : i.val < 628 then
      if below2 : i.val < 626 then
        if below3 : i.val < 625 then
          satisfies_of_val_eq X i ⟨624, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies624 X)
        else
          satisfies_of_val_eq X i ⟨625, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies625 X)
      else
        if below3 : i.val < 627 then
          satisfies_of_val_eq X i ⟨626, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies626 X)
        else
          satisfies_of_val_eq X i ⟨627, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies627 X)
    else
      if below2 : i.val < 630 then
        if below3 : i.val < 629 then
          satisfies_of_val_eq X i ⟨628, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies628 X)
        else
          satisfies_of_val_eq X i ⟨629, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies629 X)
      else
        if below3 : i.val < 631 then
          satisfies_of_val_eq X i ⟨630, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies630 X)
        else
          satisfies_of_val_eq X i ⟨631, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies631 X)
  else
    if below1 : i.val < 636 then
      if below2 : i.val < 634 then
        if below3 : i.val < 633 then
          satisfies_of_val_eq X i ⟨632, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies632 X)
        else
          satisfies_of_val_eq X i ⟨633, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies633 X)
      else
        if below3 : i.val < 635 then
          satisfies_of_val_eq X i ⟨634, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies634 X)
        else
          satisfies_of_val_eq X i ⟨635, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies635 X)
    else
      if below2 : i.val < 638 then
        if below3 : i.val < 637 then
          satisfies_of_val_eq X i ⟨636, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies636 X)
        else
          satisfies_of_val_eq X i ⟨637, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies637 X)
      else
        if below3 : i.val < 639 then
          satisfies_of_val_eq X i ⟨638, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies638 X)
        else
          satisfies_of_val_eq X i ⟨639, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies639 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_640 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 640 ≤ i.val) (upper : i.val < 656) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 648 then
    if below1 : i.val < 644 then
      if below2 : i.val < 642 then
        if below3 : i.val < 641 then
          satisfies_of_val_eq X i ⟨640, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies640 X)
        else
          satisfies_of_val_eq X i ⟨641, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies641 X)
      else
        if below3 : i.val < 643 then
          satisfies_of_val_eq X i ⟨642, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies642 X)
        else
          satisfies_of_val_eq X i ⟨643, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies643 X)
    else
      if below2 : i.val < 646 then
        if below3 : i.val < 645 then
          satisfies_of_val_eq X i ⟨644, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies644 X)
        else
          satisfies_of_val_eq X i ⟨645, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies645 X)
      else
        if below3 : i.val < 647 then
          satisfies_of_val_eq X i ⟨646, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies646 X)
        else
          satisfies_of_val_eq X i ⟨647, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies647 X)
  else
    if below1 : i.val < 652 then
      if below2 : i.val < 650 then
        if below3 : i.val < 649 then
          satisfies_of_val_eq X i ⟨648, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies648 X)
        else
          satisfies_of_val_eq X i ⟨649, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies649 X)
      else
        if below3 : i.val < 651 then
          satisfies_of_val_eq X i ⟨650, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies650 X)
        else
          satisfies_of_val_eq X i ⟨651, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies651 X)
    else
      if below2 : i.val < 654 then
        if below3 : i.val < 653 then
          satisfies_of_val_eq X i ⟨652, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies652 X)
        else
          satisfies_of_val_eq X i ⟨653, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies653 X)
      else
        if below3 : i.val < 655 then
          satisfies_of_val_eq X i ⟨654, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies654 X)
        else
          satisfies_of_val_eq X i ⟨655, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies655 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_656 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 656 ≤ i.val) (upper : i.val < 672) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 664 then
    if below1 : i.val < 660 then
      if below2 : i.val < 658 then
        if below3 : i.val < 657 then
          satisfies_of_val_eq X i ⟨656, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies656 X)
        else
          satisfies_of_val_eq X i ⟨657, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies657 X)
      else
        if below3 : i.val < 659 then
          satisfies_of_val_eq X i ⟨658, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies658 X)
        else
          satisfies_of_val_eq X i ⟨659, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies659 X)
    else
      if below2 : i.val < 662 then
        if below3 : i.val < 661 then
          satisfies_of_val_eq X i ⟨660, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies660 X)
        else
          satisfies_of_val_eq X i ⟨661, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies661 X)
      else
        if below3 : i.val < 663 then
          satisfies_of_val_eq X i ⟨662, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies662 X)
        else
          satisfies_of_val_eq X i ⟨663, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies663 X)
  else
    if below1 : i.val < 668 then
      if below2 : i.val < 666 then
        if below3 : i.val < 665 then
          satisfies_of_val_eq X i ⟨664, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies664 X)
        else
          satisfies_of_val_eq X i ⟨665, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies665 X)
      else
        if below3 : i.val < 667 then
          satisfies_of_val_eq X i ⟨666, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies666 X)
        else
          satisfies_of_val_eq X i ⟨667, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies667 X)
    else
      if below2 : i.val < 670 then
        if below3 : i.val < 669 then
          satisfies_of_val_eq X i ⟨668, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies668 X)
        else
          satisfies_of_val_eq X i ⟨669, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies669 X)
      else
        if below3 : i.val < 671 then
          satisfies_of_val_eq X i ⟨670, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies670 X)
        else
          satisfies_of_val_eq X i ⟨671, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies671 X)

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
