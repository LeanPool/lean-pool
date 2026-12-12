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
theorem satisfies_range_0 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 0 ≤ i.val) (upper : i.val < 16) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 8 then
    if below1 : i.val < 4 then
      if below2 : i.val < 2 then
        if below3 : i.val < 1 then
          satisfies_of_val_eq X i ⟨0, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies0 X)
        else
          satisfies_of_val_eq X i ⟨1, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies1 X)
      else
        if below3 : i.val < 3 then
          satisfies_of_val_eq X i ⟨2, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies2 X)
        else
          satisfies_of_val_eq X i ⟨3, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies3 X)
    else
      if below2 : i.val < 6 then
        if below3 : i.val < 5 then
          satisfies_of_val_eq X i ⟨4, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies4 X)
        else
          satisfies_of_val_eq X i ⟨5, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies5 X)
      else
        if below3 : i.val < 7 then
          satisfies_of_val_eq X i ⟨6, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies6 X)
        else
          satisfies_of_val_eq X i ⟨7, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies7 X)
  else
    if below1 : i.val < 12 then
      if below2 : i.val < 10 then
        if below3 : i.val < 9 then
          satisfies_of_val_eq X i ⟨8, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies8 X)
        else
          satisfies_of_val_eq X i ⟨9, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies9 X)
      else
        if below3 : i.val < 11 then
          satisfies_of_val_eq X i ⟨10, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies10 X)
        else
          satisfies_of_val_eq X i ⟨11, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies11 X)
    else
      if below2 : i.val < 14 then
        if below3 : i.val < 13 then
          satisfies_of_val_eq X i ⟨12, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies12 X)
        else
          satisfies_of_val_eq X i ⟨13, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies13 X)
      else
        if below3 : i.val < 15 then
          satisfies_of_val_eq X i ⟨14, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies14 X)
        else
          satisfies_of_val_eq X i ⟨15, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies15 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_16 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 16 ≤ i.val) (upper : i.val < 32) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 24 then
    if below1 : i.val < 20 then
      if below2 : i.val < 18 then
        if below3 : i.val < 17 then
          satisfies_of_val_eq X i ⟨16, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies16 X)
        else
          satisfies_of_val_eq X i ⟨17, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies17 X)
      else
        if below3 : i.val < 19 then
          satisfies_of_val_eq X i ⟨18, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies18 X)
        else
          satisfies_of_val_eq X i ⟨19, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies19 X)
    else
      if below2 : i.val < 22 then
        if below3 : i.val < 21 then
          satisfies_of_val_eq X i ⟨20, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies20 X)
        else
          satisfies_of_val_eq X i ⟨21, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies21 X)
      else
        if below3 : i.val < 23 then
          satisfies_of_val_eq X i ⟨22, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies22 X)
        else
          satisfies_of_val_eq X i ⟨23, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies23 X)
  else
    if below1 : i.val < 28 then
      if below2 : i.val < 26 then
        if below3 : i.val < 25 then
          satisfies_of_val_eq X i ⟨24, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies24 X)
        else
          satisfies_of_val_eq X i ⟨25, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies25 X)
      else
        if below3 : i.val < 27 then
          satisfies_of_val_eq X i ⟨26, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies26 X)
        else
          satisfies_of_val_eq X i ⟨27, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies27 X)
    else
      if below2 : i.val < 30 then
        if below3 : i.val < 29 then
          satisfies_of_val_eq X i ⟨28, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies28 X)
        else
          satisfies_of_val_eq X i ⟨29, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies29 X)
      else
        if below3 : i.val < 31 then
          satisfies_of_val_eq X i ⟨30, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies30 X)
        else
          satisfies_of_val_eq X i ⟨31, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies31 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_32 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 32 ≤ i.val) (upper : i.val < 48) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 40 then
    if below1 : i.val < 36 then
      if below2 : i.val < 34 then
        if below3 : i.val < 33 then
          satisfies_of_val_eq X i ⟨32, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies32 X)
        else
          satisfies_of_val_eq X i ⟨33, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies33 X)
      else
        if below3 : i.val < 35 then
          satisfies_of_val_eq X i ⟨34, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies34 X)
        else
          satisfies_of_val_eq X i ⟨35, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies35 X)
    else
      if below2 : i.val < 38 then
        if below3 : i.val < 37 then
          satisfies_of_val_eq X i ⟨36, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies36 X)
        else
          satisfies_of_val_eq X i ⟨37, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies37 X)
      else
        if below3 : i.val < 39 then
          satisfies_of_val_eq X i ⟨38, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies38 X)
        else
          satisfies_of_val_eq X i ⟨39, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies39 X)
  else
    if below1 : i.val < 44 then
      if below2 : i.val < 42 then
        if below3 : i.val < 41 then
          satisfies_of_val_eq X i ⟨40, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies40 X)
        else
          satisfies_of_val_eq X i ⟨41, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies41 X)
      else
        if below3 : i.val < 43 then
          satisfies_of_val_eq X i ⟨42, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies42 X)
        else
          satisfies_of_val_eq X i ⟨43, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies43 X)
    else
      if below2 : i.val < 46 then
        if below3 : i.val < 45 then
          satisfies_of_val_eq X i ⟨44, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies44 X)
        else
          satisfies_of_val_eq X i ⟨45, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies45 X)
      else
        if below3 : i.val < 47 then
          satisfies_of_val_eq X i ⟨46, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies46 X)
        else
          satisfies_of_val_eq X i ⟨47, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies47 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_48 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 48 ≤ i.val) (upper : i.val < 64) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 56 then
    if below1 : i.val < 52 then
      if below2 : i.val < 50 then
        if below3 : i.val < 49 then
          satisfies_of_val_eq X i ⟨48, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies48 X)
        else
          satisfies_of_val_eq X i ⟨49, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies49 X)
      else
        if below3 : i.val < 51 then
          satisfies_of_val_eq X i ⟨50, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies50 X)
        else
          satisfies_of_val_eq X i ⟨51, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies51 X)
    else
      if below2 : i.val < 54 then
        if below3 : i.val < 53 then
          satisfies_of_val_eq X i ⟨52, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies52 X)
        else
          satisfies_of_val_eq X i ⟨53, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies53 X)
      else
        if below3 : i.val < 55 then
          satisfies_of_val_eq X i ⟨54, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies54 X)
        else
          satisfies_of_val_eq X i ⟨55, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies55 X)
  else
    if below1 : i.val < 60 then
      if below2 : i.val < 58 then
        if below3 : i.val < 57 then
          satisfies_of_val_eq X i ⟨56, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies56 X)
        else
          satisfies_of_val_eq X i ⟨57, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies57 X)
      else
        if below3 : i.val < 59 then
          satisfies_of_val_eq X i ⟨58, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies58 X)
        else
          satisfies_of_val_eq X i ⟨59, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies59 X)
    else
      if below2 : i.val < 62 then
        if below3 : i.val < 61 then
          satisfies_of_val_eq X i ⟨60, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies60 X)
        else
          satisfies_of_val_eq X i ⟨61, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies61 X)
      else
        if below3 : i.val < 63 then
          satisfies_of_val_eq X i ⟨62, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies62 X)
        else
          satisfies_of_val_eq X i ⟨63, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies63 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_64 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 64 ≤ i.val) (upper : i.val < 80) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 72 then
    if below1 : i.val < 68 then
      if below2 : i.val < 66 then
        if below3 : i.val < 65 then
          satisfies_of_val_eq X i ⟨64, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies64 X)
        else
          satisfies_of_val_eq X i ⟨65, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies65 X)
      else
        if below3 : i.val < 67 then
          satisfies_of_val_eq X i ⟨66, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies66 X)
        else
          satisfies_of_val_eq X i ⟨67, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies67 X)
    else
      if below2 : i.val < 70 then
        if below3 : i.val < 69 then
          satisfies_of_val_eq X i ⟨68, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies68 X)
        else
          satisfies_of_val_eq X i ⟨69, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies69 X)
      else
        if below3 : i.val < 71 then
          satisfies_of_val_eq X i ⟨70, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies70 X)
        else
          satisfies_of_val_eq X i ⟨71, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies71 X)
  else
    if below1 : i.val < 76 then
      if below2 : i.val < 74 then
        if below3 : i.val < 73 then
          satisfies_of_val_eq X i ⟨72, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies72 X)
        else
          satisfies_of_val_eq X i ⟨73, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies73 X)
      else
        if below3 : i.val < 75 then
          satisfies_of_val_eq X i ⟨74, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies74 X)
        else
          satisfies_of_val_eq X i ⟨75, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies75 X)
    else
      if below2 : i.val < 78 then
        if below3 : i.val < 77 then
          satisfies_of_val_eq X i ⟨76, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies76 X)
        else
          satisfies_of_val_eq X i ⟨77, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies77 X)
      else
        if below3 : i.val < 79 then
          satisfies_of_val_eq X i ⟨78, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies78 X)
        else
          satisfies_of_val_eq X i ⟨79, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies79 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_80 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 80 ≤ i.val) (upper : i.val < 96) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 88 then
    if below1 : i.val < 84 then
      if below2 : i.val < 82 then
        if below3 : i.val < 81 then
          satisfies_of_val_eq X i ⟨80, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies80 X)
        else
          satisfies_of_val_eq X i ⟨81, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies81 X)
      else
        if below3 : i.val < 83 then
          satisfies_of_val_eq X i ⟨82, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies82 X)
        else
          satisfies_of_val_eq X i ⟨83, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies83 X)
    else
      if below2 : i.val < 86 then
        if below3 : i.val < 85 then
          satisfies_of_val_eq X i ⟨84, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies84 X)
        else
          satisfies_of_val_eq X i ⟨85, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies85 X)
      else
        if below3 : i.val < 87 then
          satisfies_of_val_eq X i ⟨86, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies86 X)
        else
          satisfies_of_val_eq X i ⟨87, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies87 X)
  else
    if below1 : i.val < 92 then
      if below2 : i.val < 90 then
        if below3 : i.val < 89 then
          satisfies_of_val_eq X i ⟨88, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies88 X)
        else
          satisfies_of_val_eq X i ⟨89, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies89 X)
      else
        if below3 : i.val < 91 then
          satisfies_of_val_eq X i ⟨90, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies90 X)
        else
          satisfies_of_val_eq X i ⟨91, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies91 X)
    else
      if below2 : i.val < 94 then
        if below3 : i.val < 93 then
          satisfies_of_val_eq X i ⟨92, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies92 X)
        else
          satisfies_of_val_eq X i ⟨93, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies93 X)
      else
        if below3 : i.val < 95 then
          satisfies_of_val_eq X i ⟨94, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies94 X)
        else
          satisfies_of_val_eq X i ⟨95, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies95 X)

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
