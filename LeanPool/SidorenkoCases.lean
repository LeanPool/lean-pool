/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Lean Pool adapted the imports and updated the code for its Lean and Mathlib version. -/

module

public import LeanPool.SidorenkoCases.StepGraphon
public import LeanPool.SidorenkoCases.CompleteBipartite
public import LeanPool.SidorenkoCases.EvenCycle
public import LeanPool.SidorenkoCases.TreeAndPath
public import LeanPool.SidorenkoCases.GraphonCompleteBipartite
public import LeanPool.SidorenkoCases.GraphonEvenCycle
public import LeanPool.SidorenkoCases.GraphonTree

/-!
# Finite-graph and graphon cases of Sidorenko's conjecture

Source: doi:10.1007/BF02988307, url:https://github.com/yooeonwoo/sidorenko-conjecture-cases-lean/tree/ff6b550885f9a64971bfdcb8572c1699ab5f6b01
Authors: Eonwoo Yoo
Status: verified
Main declarations: `SidorenkoConjecture.sidorenko_conjecture.variants.complete_bipartite`,
  `SidorenkoConjecture.sidorenko_conjecture.variants.even_cycle`,
  `SidorenkoConjecture.sidorenko_tree`,
  `SidorenkoConjecture.sidorenko_conjecture.variants.path_blakley_roy`,
  `SidorenkoConjecture.sidorenko_completeBipartiteGraph_graphon`,
  `SidorenkoConjecture.sidorenko_even_cycle_graphon`, `SidorenkoConjecture.sidorenko_tree_graphon`
Tags: extremal-graph-theory, graphons, homomorphism-densities, entropy
MSC: 05C35, 05C05
-/

@[expose] public section

open Finset SimpleGraph TauCeti.DenseGraphLimits

namespace SidorenkoConjecture

open LimitObjects

theorem sidorenko_tree_graphon {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hTree : H.IsTree)
    (W : TauCeti.DenseGraphLimits.Graphon UnitInterval MeasureTheory.volume) :
    homDensity (⊤ : SimpleGraph (Fin 2)) W ^ H.edgeFinset.card ≤ homDensity H W := by
  classical
  simpa only [graphonEdgeDensity_ofTauCeti, graphonHomDensity_ofTauCeti] using
    SidorenkoCases.graphon_of_weighted_matrix H (TreeGraphon.weighted_tree_bound H hTree)
      (LimitObjects.Graphon.ofTauCeti W)

theorem sidorenko_even_cycle_graphon (k : ℕ) (hk : 1 ≤ k)
    (W : TauCeti.DenseGraphLimits.Graphon UnitInterval MeasureTheory.volume) :
    homDensity (⊤ : SimpleGraph (Fin 2)) W ^ (cycleGraph (2 * k)).edgeFinset.card ≤
      homDensity (cycleGraph (2 * k)) W := by
  simpa only [graphonEdgeDensity_ofTauCeti, graphonHomDensity_ofTauCeti] using
    SidorenkoCases.graphon_of_weighted_matrix (cycleGraph (2 * k))
      (EvenCycleGraphon.weighted_cycle_bound k hk) (LimitObjects.Graphon.ofTauCeti W)

open scoped Classical in
theorem sidorenko_completeBipartiteGraph_graphon {A B : Type*} [Fintype A] [Fintype B]
    (W : TauCeti.DenseGraphLimits.Graphon UnitInterval MeasureTheory.volume) :
    homDensity (⊤ : SimpleGraph (Fin 2)) W ^ (completeBipartiteGraph A B).edgeFinset.card ≤
      homDensity (completeBipartiteGraph A B) W := by
  simpa only [graphonEdgeDensity_ofTauCeti, graphonHomDensity_ofTauCeti] using
    CompleteBipartiteGraphon.bound (A := A) (B := B) (LimitObjects.Graphon.ofTauCeti W)

theorem sidorenko_conjecture.variants.complete_bipartite (s t : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin s) (Fin t)).Adj]
    {W : Type} [Fintype W] [Nonempty W]
    (G : SimpleGraph W) :
    homDensityFin (completeGraph (Fin 2)) G ^
        ((completeBipartiteGraph (Fin s) (Fin t)).edgeFinset.card) ≤
      homDensityFin (completeBipartiteGraph (Fin s) (Fin t)) G :=
  SidorenkoCases.CB.proved s t G

theorem sidorenko_conjecture.variants.even_cycle (k : ℕ) (hk : 2 ≤ k)
    {W : Type} [Fintype W] [Nonempty W]
    (G : SimpleGraph W) :
    homDensityFin (completeGraph (Fin 2)) G ^
        ((cycleGraph (2 * k)).edgeFinset.card) ≤
      homDensityFin (cycleGraph (2 * k)) G :=
  SidorenkoCases.EC.proved k hk G

theorem sidorenko_tree {V W : Type} [Fintype V] [Fintype W]
    [Nonempty W]
    (H : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel H.Adj]
    (hTree : H.IsTree) :
    homDensityFin (completeGraph (Fin 2)) G ^ (H.edgeFinset.card) ≤ homDensityFin H G :=
  TreeEntropy.tree_bound G H hTree

theorem sidorenko_conjecture.variants.path_blakley_roy (n : ℕ)
    [DecidableRel (pathGraph n).Adj]
    {W : Type} [Fintype W] [Nonempty W]
    (G : SimpleGraph W) :
    homDensityFin (completeGraph (Fin 2)) G ^ ((pathGraph n).edgeFinset.card) ≤
      homDensityFin (pathGraph n) G := by
  cases n with
  | zero => exact SidorenkoConjecture.sidorenko_tree_subsingleton _ G
  | succ n => exact TreeEntropy.tree_bound G _ (isTree_pathGraph_add_one n)

end SidorenkoConjecture
