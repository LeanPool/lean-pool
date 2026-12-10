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
theorem satisfies_range_96 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 96 ≤ i.val) (upper : i.val < 112) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 104 then
    if below1 : i.val < 100 then
      if below2 : i.val < 98 then
        if below3 : i.val < 97 then
          satisfies_of_val_eq X i ⟨96, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies96 X)
        else
          satisfies_of_val_eq X i ⟨97, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies97 X)
      else
        if below3 : i.val < 99 then
          satisfies_of_val_eq X i ⟨98, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies98 X)
        else
          satisfies_of_val_eq X i ⟨99, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies99 X)
    else
      if below2 : i.val < 102 then
        if below3 : i.val < 101 then
          satisfies_of_val_eq X i ⟨100, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies100 X)
        else
          satisfies_of_val_eq X i ⟨101, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies101 X)
      else
        if below3 : i.val < 103 then
          satisfies_of_val_eq X i ⟨102, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies102 X)
        else
          satisfies_of_val_eq X i ⟨103, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies103 X)
  else
    if below1 : i.val < 108 then
      if below2 : i.val < 106 then
        if below3 : i.val < 105 then
          satisfies_of_val_eq X i ⟨104, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies104 X)
        else
          satisfies_of_val_eq X i ⟨105, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies105 X)
      else
        if below3 : i.val < 107 then
          satisfies_of_val_eq X i ⟨106, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies106 X)
        else
          satisfies_of_val_eq X i ⟨107, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies107 X)
    else
      if below2 : i.val < 110 then
        if below3 : i.val < 109 then
          satisfies_of_val_eq X i ⟨108, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies108 X)
        else
          satisfies_of_val_eq X i ⟨109, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies109 X)
      else
        if below3 : i.val < 111 then
          satisfies_of_val_eq X i ⟨110, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies110 X)
        else
          satisfies_of_val_eq X i ⟨111, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies111 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_112 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 112 ≤ i.val) (upper : i.val < 128) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 120 then
    if below1 : i.val < 116 then
      if below2 : i.val < 114 then
        if below3 : i.val < 113 then
          satisfies_of_val_eq X i ⟨112, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies112 X)
        else
          satisfies_of_val_eq X i ⟨113, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies113 X)
      else
        if below3 : i.val < 115 then
          satisfies_of_val_eq X i ⟨114, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies114 X)
        else
          satisfies_of_val_eq X i ⟨115, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies115 X)
    else
      if below2 : i.val < 118 then
        if below3 : i.val < 117 then
          satisfies_of_val_eq X i ⟨116, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies116 X)
        else
          satisfies_of_val_eq X i ⟨117, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies117 X)
      else
        if below3 : i.val < 119 then
          satisfies_of_val_eq X i ⟨118, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies118 X)
        else
          satisfies_of_val_eq X i ⟨119, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies119 X)
  else
    if below1 : i.val < 124 then
      if below2 : i.val < 122 then
        if below3 : i.val < 121 then
          satisfies_of_val_eq X i ⟨120, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies120 X)
        else
          satisfies_of_val_eq X i ⟨121, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies121 X)
      else
        if below3 : i.val < 123 then
          satisfies_of_val_eq X i ⟨122, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies122 X)
        else
          satisfies_of_val_eq X i ⟨123, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies123 X)
    else
      if below2 : i.val < 126 then
        if below3 : i.val < 125 then
          satisfies_of_val_eq X i ⟨124, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies124 X)
        else
          satisfies_of_val_eq X i ⟨125, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies125 X)
      else
        if below3 : i.val < 127 then
          satisfies_of_val_eq X i ⟨126, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies126 X)
        else
          satisfies_of_val_eq X i ⟨127, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies127 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_128 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 128 ≤ i.val) (upper : i.val < 144) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 136 then
    if below1 : i.val < 132 then
      if below2 : i.val < 130 then
        if below3 : i.val < 129 then
          satisfies_of_val_eq X i ⟨128, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies128 X)
        else
          satisfies_of_val_eq X i ⟨129, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies129 X)
      else
        if below3 : i.val < 131 then
          satisfies_of_val_eq X i ⟨130, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies130 X)
        else
          satisfies_of_val_eq X i ⟨131, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies131 X)
    else
      if below2 : i.val < 134 then
        if below3 : i.val < 133 then
          satisfies_of_val_eq X i ⟨132, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies132 X)
        else
          satisfies_of_val_eq X i ⟨133, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies133 X)
      else
        if below3 : i.val < 135 then
          satisfies_of_val_eq X i ⟨134, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies134 X)
        else
          satisfies_of_val_eq X i ⟨135, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies135 X)
  else
    if below1 : i.val < 140 then
      if below2 : i.val < 138 then
        if below3 : i.val < 137 then
          satisfies_of_val_eq X i ⟨136, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies136 X)
        else
          satisfies_of_val_eq X i ⟨137, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies137 X)
      else
        if below3 : i.val < 139 then
          satisfies_of_val_eq X i ⟨138, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies138 X)
        else
          satisfies_of_val_eq X i ⟨139, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies139 X)
    else
      if below2 : i.val < 142 then
        if below3 : i.val < 141 then
          satisfies_of_val_eq X i ⟨140, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies140 X)
        else
          satisfies_of_val_eq X i ⟨141, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies141 X)
      else
        if below3 : i.val < 143 then
          satisfies_of_val_eq X i ⟨142, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies142 X)
        else
          satisfies_of_val_eq X i ⟨143, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies143 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_144 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 144 ≤ i.val) (upper : i.val < 160) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 152 then
    if below1 : i.val < 148 then
      if below2 : i.val < 146 then
        if below3 : i.val < 145 then
          satisfies_of_val_eq X i ⟨144, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies144 X)
        else
          satisfies_of_val_eq X i ⟨145, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies145 X)
      else
        if below3 : i.val < 147 then
          satisfies_of_val_eq X i ⟨146, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies146 X)
        else
          satisfies_of_val_eq X i ⟨147, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies147 X)
    else
      if below2 : i.val < 150 then
        if below3 : i.val < 149 then
          satisfies_of_val_eq X i ⟨148, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies148 X)
        else
          satisfies_of_val_eq X i ⟨149, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies149 X)
      else
        if below3 : i.val < 151 then
          satisfies_of_val_eq X i ⟨150, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies150 X)
        else
          satisfies_of_val_eq X i ⟨151, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies151 X)
  else
    if below1 : i.val < 156 then
      if below2 : i.val < 154 then
        if below3 : i.val < 153 then
          satisfies_of_val_eq X i ⟨152, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies152 X)
        else
          satisfies_of_val_eq X i ⟨153, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies153 X)
      else
        if below3 : i.val < 155 then
          satisfies_of_val_eq X i ⟨154, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies154 X)
        else
          satisfies_of_val_eq X i ⟨155, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies155 X)
    else
      if below2 : i.val < 158 then
        if below3 : i.val < 157 then
          satisfies_of_val_eq X i ⟨156, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies156 X)
        else
          satisfies_of_val_eq X i ⟨157, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies157 X)
      else
        if below3 : i.val < 159 then
          satisfies_of_val_eq X i ⟨158, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies158 X)
        else
          satisfies_of_val_eq X i ⟨159, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies159 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_160 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 160 ≤ i.val) (upper : i.val < 176) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 168 then
    if below1 : i.val < 164 then
      if below2 : i.val < 162 then
        if below3 : i.val < 161 then
          satisfies_of_val_eq X i ⟨160, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies160 X)
        else
          satisfies_of_val_eq X i ⟨161, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies161 X)
      else
        if below3 : i.val < 163 then
          satisfies_of_val_eq X i ⟨162, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies162 X)
        else
          satisfies_of_val_eq X i ⟨163, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies163 X)
    else
      if below2 : i.val < 166 then
        if below3 : i.val < 165 then
          satisfies_of_val_eq X i ⟨164, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies164 X)
        else
          satisfies_of_val_eq X i ⟨165, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies165 X)
      else
        if below3 : i.val < 167 then
          satisfies_of_val_eq X i ⟨166, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies166 X)
        else
          satisfies_of_val_eq X i ⟨167, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies167 X)
  else
    if below1 : i.val < 172 then
      if below2 : i.val < 170 then
        if below3 : i.val < 169 then
          satisfies_of_val_eq X i ⟨168, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies168 X)
        else
          satisfies_of_val_eq X i ⟨169, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies169 X)
      else
        if below3 : i.val < 171 then
          satisfies_of_val_eq X i ⟨170, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies170 X)
        else
          satisfies_of_val_eq X i ⟨171, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies171 X)
    else
      if below2 : i.val < 174 then
        if below3 : i.val < 173 then
          satisfies_of_val_eq X i ⟨172, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies172 X)
        else
          satisfies_of_val_eq X i ⟨173, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies173 X)
      else
        if below3 : i.val < 175 then
          satisfies_of_val_eq X i ⟨174, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies174 X)
        else
          satisfies_of_val_eq X i ⟨175, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies175 X)

/-- All clauses in this range hold on the profile of any topological space. -/
theorem satisfies_range_176 (X : Type u) [TopologicalSpace X] (i : Fin 991)
    (lower : 176 ≤ i.val) (upper : i.val < 192) :
    Satisfies (clauses i) (topologyRow X) :=
  if below0 : i.val < 184 then
    if below1 : i.val < 180 then
      if below2 : i.val < 178 then
        if below3 : i.val < 177 then
          satisfies_of_val_eq X i ⟨176, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) lower)
            (Generated.StudyTheory.satisfies176 X)
        else
          satisfies_of_val_eq X i ⟨177, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies177 X)
      else
        if below3 : i.val < 179 then
          satisfies_of_val_eq X i ⟨178, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies178 X)
        else
          satisfies_of_val_eq X i ⟨179, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies179 X)
    else
      if below2 : i.val < 182 then
        if below3 : i.val < 181 then
          satisfies_of_val_eq X i ⟨180, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies180 X)
        else
          satisfies_of_val_eq X i ⟨181, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies181 X)
      else
        if below3 : i.val < 183 then
          satisfies_of_val_eq X i ⟨182, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies182 X)
        else
          satisfies_of_val_eq X i ⟨183, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies183 X)
  else
    if below1 : i.val < 188 then
      if below2 : i.val < 186 then
        if below3 : i.val < 185 then
          satisfies_of_val_eq X i ⟨184, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below0))
            (Generated.StudyTheory.satisfies184 X)
        else
          satisfies_of_val_eq X i ⟨185, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies185 X)
      else
        if below3 : i.val < 187 then
          satisfies_of_val_eq X i ⟨186, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies186 X)
        else
          satisfies_of_val_eq X i ⟨187, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies187 X)
    else
      if below2 : i.val < 190 then
        if below3 : i.val < 189 then
          satisfies_of_val_eq X i ⟨188, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below1))
            (Generated.StudyTheory.satisfies188 X)
        else
          satisfies_of_val_eq X i ⟨189, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies189 X)
      else
        if below3 : i.val < 191 then
          satisfies_of_val_eq X i ⟨190, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ below3) (Nat.not_lt.mp below2))
            (Generated.StudyTheory.satisfies190 X)
        else
          satisfies_of_val_eq X i ⟨191, of_decide_eq_true rfl⟩
            (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below3))
            (Generated.StudyTheory.satisfies191 X)

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
