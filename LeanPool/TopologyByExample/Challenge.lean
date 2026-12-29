/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.TopologyByExample.Theorems.CompactTightPiWeight
public import LeanPool.TopologyByExample.Theorems.DeLaVega
public import LeanPool.TopologyByExample.Theorems.HahnMazurkiewicz
public import LeanPool.TopologyByExample.Theorems.KappaDowker
public import LeanPool.TopologyByExample.Theorems.Morita.ConjecturesBC
public import LeanPool.TopologyByExample.Theorems.PolishSpacesPseudoArc
meta import LeanPoolLinters.Challenge

/-! # Morita's conjectures and de la Vega's theorem -/

challenge_pair

open TopologicalSpace
open scoped Cardinal

public theorem problem_moritaConjectureA :
    ∀ (X : Type) [TopologicalSpace X], NormalSpace X → T1Space X →
      (∀ (Y : Type) [TopologicalSpace Y], NormalSpace Y → T1Space Y → NormalSpace (X × Y)) →
        DiscreteTopology X :=
  sorry

public theorem problem_moritaConjectureB :
    ∀ (X : Type) [TopologicalSpace X], NormalSpace X → T1Space X →
      (∀ (Y : Type) [TopologicalSpace Y], NormalSpace Y → T1Space Y →
        (∀ (M : Type) [TopologicalSpace M], MetrizableSpace M → NormalSpace (Y × M)) →
          NormalSpace (X × Y)) →
        MetrizableSpace X :=
  sorry

public theorem problem_moritaConjectureC :
    ∀ (X : Type) [TopologicalSpace X], NormalSpace X → T1Space X →
      (∀ (Y : Type) [TopologicalSpace Y], NormalSpace Y → T1Space Y →
        TopologyByExample.CountablyParacompactSpace Y → NormalSpace (X × Y)) →
        MetrizableSpace X ∧
          ∃ F : ℕ → Set X,
            (∀ n, IsClosed (F n) ∧ LocallyCompactSpace (F n)) ∧ ⋃ n, F n = Set.univ :=
  sorry

public theorem problem_mk_le_continuum_of_isHomogeneousSpace :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [TopologyByExample.CountablyTightSpace X],
      TopologyByExample.OpenProblems.IsHomogeneousSpace X → #X ≤ 𝔠 :=
  sorry

public theorem problem_card_le_two_pow :
    ∀ (X : Type*) [TopologicalSpace X] [T2Space X],
      #X ≤ 2 ^ max (TopologyByExample.OpenProblems.topLindelofDegree X)
        (max (TopologyByExample.OpenProblems.topTightness X)
          (TopologyByExample.OpenProblems.topPseudocharacter X)) :=
  sorry

public theorem problem_hahn_mazurkiewicz :
    ∀ {X : Type*} [TopologicalSpace X] [T2Space X],
      (∃ g : C(unitInterval, X), Function.Surjective g) ↔
        Nonempty X ∧ CompactSpace X ∧ MetrizableSpace X ∧ PreconnectedSpace X ∧
          LocallyConnectedSpace X :=
  sorry

public theorem problem_pseudoArc_homogeneous :
    TopologyByExample.HomogeneousSpace TopologyByExample.PseudoArcConstruction.Space :=
  sorry
