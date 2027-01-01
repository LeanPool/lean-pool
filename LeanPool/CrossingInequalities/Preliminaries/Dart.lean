/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors
-/

/-
Adapted from PaperLib (The Formal Papers Authors, Apache-2.0).
PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
Revision a83cc06f548cf3e81555fba2de928e8d66fbe8e5
Selected lines 54–63, 68–80, 98–101.
Imports and surrounding sections have been adapted for this package.
-/
module

public import LeanPool.CrossingInequalities.Preliminaries.Ribbon
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import TauCeti.GroupTheory.Perm.Splice
public import TauCeti.GroupTheory.Perm.SumCongr

/-! # Dart reversal and orbit counts on disjoint sums -/

@[expose] public section

open Equiv

namespace SimpleGraph

/-- The dart-reversal involution `d ↦ d.symm` on `G.Dart`. -/
def dartSymmPerm {V : Type*} (G : SimpleGraph V) : Perm G.Dart where
  toFun := Dart.symm
  invFun := Dart.symm
  left_inv := Dart.symm_symm
  right_inv := Dart.symm_symm

@[simp]
theorem dartSymmPerm_apply {V : Type*} (G : SimpleGraph V) (d : G.Dart) :
    G.dartSymmPerm d = d.symm := rfl

theorem involutive_dartSymmPerm {V : Type*} (G : SimpleGraph V) :
    Function.Involutive G.dartSymmPerm :=
  Dart.symm_symm

theorem dartSymmPerm_ne_self {V : Type*} (G : SimpleGraph V) (d : G.Dart) :
    G.dartSymmPerm d ≠ d := by
  intro h
  have hfst : d.snd = d.fst := congrArg (fun x : G.Dart ↦ x.fst) h
  exact d.adj.ne hfst.symm

theorem isPerfectMatching_dartSymmPerm {V : Type*} (G : SimpleGraph V) :
    TauCeti.IsPerfectMatching G.dartSymmPerm :=
  TauCeti.isPerfectMatching_iff.mpr ⟨G.involutive_dartSymmPerm, G.dartSymmPerm_ne_self⟩

variable {A B : Type*}

/-- Orbit count is additive under disjoint sums of permutations `Equiv.Perm.sumCongr`. -/
theorem orbitCount_sumCongr [Finite A] [Finite B] (σ₁ : Perm A) (σ₂ : Perm B) :
    TauCeti.orbitCount (σ₁.sumCongr σ₂) = TauCeti.orbitCount σ₁ + TauCeti.orbitCount σ₂ :=
  Equiv.Perm.orbitCount_sumCongr σ₁ σ₂

end SimpleGraph

end
