/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RelationalDependencies.Approximate
public import LeanPool.RelationalDependencies.Armstrong
public import LeanPool.RelationalDependencies.BoyceCodd
public import LeanPool.RelationalDependencies.Closure
public import LeanPool.RelationalDependencies.Multivalued
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_entails_iff_satisfies.{u} :
    ∀ {U : Type u} [Fintype U] [DecidableEq U]
      {D : Set (LeanPool.RelationalDependencies.Dependency U)}
      {d : LeanPool.RelationalDependencies.Dependency U},
      LeanPool.RelationalDependencies.Entails D d ↔
        ∀ T : Set (U → Prop), (∀ e ∈ D, LeanPool.RelationalDependencies.Satisfies T e) →
          LeanPool.RelationalDependencies.Satisfies T d :=
  _root_.LeanPool.RelationalDependencies.entails_iff_satisfies

public theorem problem_satisfies_of_entails.{u, v} :
    ∀ {U : Type u} {V : Type v} [Fintype U] [DecidableEq U]
      {D : Set (LeanPool.RelationalDependencies.Dependency U)} {T : Set (U → V)},
      (∀ d ∈ D, LeanPool.RelationalDependencies.Satisfies T d) →
        ∀ {d : LeanPool.RelationalDependencies.Dependency U},
          LeanPool.RelationalDependencies.Entails D d →
            LeanPool.RelationalDependencies.Satisfies T d :=
  _root_.LeanPool.RelationalDependencies.satisfies_of_entails

public theorem problem_derives_iff_sat.{u} :
    ∀ {U : Type u} [DecidableEq U] {F : Set (Finset U × Finset U)} {X Y : Finset U},
      LeanPool.RelationalDependencies.Derives F X Y ↔
        ∀ T : Set (U → Prop), (∀ p ∈ F, LeanPool.RelationalDependencies.Sat T p.1 p.2) →
          LeanPool.RelationalDependencies.Sat T X Y :=
  _root_.LeanPool.RelationalDependencies.derives_iff_sat

public theorem problem_satMulti_iff_lossless.{u, v} :
    ∀ {U : Type u} {V : Type v} [Fintype U] [DecidableEq U] {T : Set (U → V)}
      {X Y : Finset U},
      LeanPool.RelationalDependencies.SatMulti T X Y ↔
        LeanPool.RelationalDependencies.Lossless T Finset.univ [X ∪ Y, X ∪ Yᶜ] :=
  _root_.LeanPool.RelationalDependencies.satMulti_iff_lossless

public theorem problem_derives_iff_subset_attrClosure.{u} :
    ∀ {U : Type u} [DecidableEq U] {F : List (Finset U × Finset U)} {X Y : Finset U},
      LeanPool.RelationalDependencies.Derives (LeanPool.RelationalDependencies.deps F) X Y ↔
        Y ⊆ LeanPool.RelationalDependencies.attrClosure F X :=
  _root_.LeanPool.RelationalDependencies.derives_iff_subset_attrClosure

public theorem problem_bcnf_of_mem_decompose.{u} :
    ∀ {U : Type u} [DecidableEq U] (F : Set (Finset U × Finset U)) (S : Finset U),
      ∀ A ∈ LeanPool.RelationalDependencies.decompose F S,
        LeanPool.RelationalDependencies.BCNF F A :=
  _root_.LeanPool.RelationalDependencies.bcnf_of_mem_decompose

public theorem problem_lossless_decompose.{u, v} :
    ∀ {U : Type u} {V : Type v} [DecidableEq U] {F : Set (Finset U × Finset U)}
      {T : Set (U → V)},
      (∀ p ∈ F, LeanPool.RelationalDependencies.Sat T p.1 p.2) →
        ∀ S : Finset U,
          LeanPool.RelationalDependencies.Lossless T S
            (LeanPool.RelationalDependencies.decompose F S) :=
  _root_.LeanPool.RelationalDependencies.lossless_decompose

public theorem problem_defect_isLeast.{u, v, w} :
    ∀ {R : Type u} {K : Type v} {V : Type w} [Fintype R] [DecidableEq K] [DecidableEq V]
      [DecidableEq R] (X : R → K) (Y : R → V),
      IsLeast {n | ∃ D : Finset R, LeanPool.RelationalDependencies.HoldsOn Dᶜ X Y ∧ D.card = n}
        (LeanPool.RelationalDependencies.defect X Y) :=
  _root_.LeanPool.RelationalDependencies.defect_isLeast
