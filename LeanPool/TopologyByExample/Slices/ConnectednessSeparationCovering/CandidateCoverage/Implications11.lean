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
theorem satisfies_range_960 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 960 ≤ i.val) (upper : i.val < 976) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 968 then
    if below1 : i.val < 964 then
      if below2 : i.val < 962 then
        if below3 : i.val < 961 then
          satisfies_of_val_eq X i ⟨960, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies960 X)
        else
          satisfies_of_val_eq X i ⟨961, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies961 X)
      else
        if below3 : i.val < 963 then
          satisfies_of_val_eq X i ⟨962, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies962 X)
        else
          satisfies_of_val_eq X i ⟨963, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies963 X)
    else
      if below2 : i.val < 966 then
        if below3 : i.val < 965 then
          satisfies_of_val_eq X i ⟨964, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies964 X)
        else
          satisfies_of_val_eq X i ⟨965, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies965 X)
      else
        if below3 : i.val < 967 then
          satisfies_of_val_eq X i ⟨966, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies966 X)
        else
          satisfies_of_val_eq X i ⟨967, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies967 X)
  else
    if below1 : i.val < 972 then
      if below2 : i.val < 970 then
        if below3 : i.val < 969 then
          satisfies_of_val_eq X i ⟨968, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies968 X)
        else
          satisfies_of_val_eq X i ⟨969, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies969 X)
      else
        if below3 : i.val < 971 then
          satisfies_of_val_eq X i ⟨970, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies970 X)
        else
          satisfies_of_val_eq X i ⟨971, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies971 X)
    else
      if below2 : i.val < 974 then
        if below3 : i.val < 973 then
          satisfies_of_val_eq X i ⟨972, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies972 X)
        else
          satisfies_of_val_eq X i ⟨973, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies973 X)
      else
        if below3 : i.val < 975 then
          satisfies_of_val_eq X i ⟨974, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies974 X)
        else
          satisfies_of_val_eq X i ⟨975, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies975 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_976 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 976 ≤ i.val) (upper : i.val < 991) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 983 then
    if below1 : i.val < 979 then
      if below2 : i.val < 977 then
        satisfies_of_val_eq X i ⟨976, of_decide_eq_true rfl⟩
          (Nat.le_antisymm (Nat.le_of_lt_succ below2) lower)
          (Generated.StudyTheory.satisfies976 X)
      else
        if below3 : i.val < 978 then
          satisfies_of_val_eq X i ⟨977, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies977 X)
        else
          satisfies_of_val_eq X i ⟨978, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies978 X)
    else
      if below2 : i.val < 981 then
        if below3 : i.val < 980 then
          satisfies_of_val_eq X i ⟨979, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies979 X)
        else
          satisfies_of_val_eq X i ⟨980, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies980 X)
      else
        if below3 : i.val < 982 then
          satisfies_of_val_eq X i ⟨981, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies981 X)
        else
          satisfies_of_val_eq X i ⟨982, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies982 X)
  else
    if below1 : i.val < 987 then
      if below2 : i.val < 985 then
        if below3 : i.val < 984 then
          satisfies_of_val_eq X i ⟨983, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies983 X)
        else
          satisfies_of_val_eq X i ⟨984, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies984 X)
      else
        if below3 : i.val < 986 then
          satisfies_of_val_eq X i ⟨985, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies985 X)
        else
          satisfies_of_val_eq X i ⟨986, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies986 X)
    else
      if below2 : i.val < 989 then
        if below3 : i.val < 988 then
          satisfies_of_val_eq X i ⟨987, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies987 X)
        else
          satisfies_of_val_eq X i ⟨988, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies988 X)
      else
        if below3 : i.val < 990 then
          satisfies_of_val_eq X i ⟨989, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies989 X)
        else
          satisfies_of_val_eq X i ⟨990, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies990 X)

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
