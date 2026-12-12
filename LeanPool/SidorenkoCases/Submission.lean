/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SidorenkoCases
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_complete_bipartite :
    ∀ (s t : ℕ)
      [
        DecidableRel (α := Fin s ⊕ Fin t)
          (SimpleGraph.Adj (completeBipartiteGraph (Fin s) (Fin t)))]
      {W : Type} [Fintype W] [Nonempty W] (G : SimpleGraph W),
      TauCeti.DenseGraphLimits.homDensityFin (V := Fin 2)
            (SimpleGraph.completeGraph (Fin 2)) G ^
          Finset.card (α := Sym2 (Fin s ⊕ Fin t))
            (SimpleGraph.edgeFinset (completeBipartiteGraph (Fin s) (Fin t))) ≤
        TauCeti.DenseGraphLimits.homDensityFin (V := Fin s ⊕ Fin t)
          (completeBipartiteGraph (Fin s) (Fin t)) G :=
  _root_.SidorenkoConjecture.sidorenko_conjecture.variants.complete_bipartite

public theorem problem_even_cycle :
    ∀ (k : ℕ),
      2 ≤ k →
        ∀ {W : Type} [Fintype W] [Nonempty W] (G : SimpleGraph W),
          TauCeti.DenseGraphLimits.homDensityFin (V := Fin 2)
                (SimpleGraph.completeGraph (Fin 2)) G ^
              Finset.card (α := Sym2 (Fin (2 * k)))
                (SimpleGraph.edgeFinset (SimpleGraph.cycleGraph (2 * k))) ≤
            TauCeti.DenseGraphLimits.homDensityFin (V := Fin (2 * k))
              (SimpleGraph.cycleGraph (2 * k)) G :=
  _root_.SidorenkoConjecture.sidorenko_conjecture.variants.even_cycle

public theorem problem_sidorenko_tree :
    ∀ {V W : Type} [Fintype V] [Fintype W] [Nonempty W] (H : SimpleGraph V)
      (G : SimpleGraph W) [DecidableRel H.Adj],
      H.IsTree →
        TauCeti.DenseGraphLimits.homDensityFin (V := Fin 2)
              (SimpleGraph.completeGraph (Fin 2)) G ^
            H.edgeFinset.card ≤
          TauCeti.DenseGraphLimits.homDensityFin H G :=
  _root_.SidorenkoConjecture.sidorenko_tree

public theorem problem_path_blakley_roy :
    ∀ (n : ℕ) [DecidableRel (SimpleGraph.pathGraph n).Adj] {W : Type}
      [Fintype W] [Nonempty W] (G : SimpleGraph W),
      TauCeti.DenseGraphLimits.homDensityFin (V := Fin 2)
            (SimpleGraph.completeGraph (Fin 2)) G ^
          (SimpleGraph.pathGraph n).edgeFinset.card ≤
        TauCeti.DenseGraphLimits.homDensityFin (SimpleGraph.pathGraph n) G :=
  _root_.SidorenkoConjecture.sidorenko_conjecture.variants.path_blakley_roy

public theorem problem_sidorenko_completeBipartiteGraph_graphon.{u_1, u_2} :
    ∀ {A : Type u_1} {B : Type u_2} [Fintype A] [Fintype B]
      (W :
        TauCeti.DenseGraphLimits.Graphon LimitObjects.UnitInterval
          MeasureTheory.MeasureSpace.volume),
      TauCeti.DenseGraphLimits.homDensity (V := Fin 2) ⊤ W ^
          (@SimpleGraph.edgeFinset _ (completeBipartiteGraph A B)
              (@SimpleGraph.fintypeEdgeSet _ (completeBipartiteGraph A B) _
                fun (a b : A ⊕ B) ↦
                Classical.propDecidable ((completeBipartiteGraph A B).Adj a b))).card ≤
        @TauCeti.DenseGraphLimits.homDensity _ _ _ _ _ _ (completeBipartiteGraph A B)
          (fun (a b : A ⊕ B) ↦
            Classical.propDecidable ((completeBipartiteGraph A B).Adj a b))
          W :=
  _root_.SidorenkoConjecture.sidorenko_completeBipartiteGraph_graphon

public theorem problem_sidorenko_even_cycle_graphon :
    ∀ (k : ℕ),
      1 ≤ k →
        ∀
          (W :
            TauCeti.DenseGraphLimits.Graphon LimitObjects.UnitInterval
              MeasureTheory.MeasureSpace.volume),
          TauCeti.DenseGraphLimits.homDensity (V := Fin 2) ⊤ W ^
              Finset.card (α := Sym2 (Fin (2 * k)))
                (SimpleGraph.edgeFinset (SimpleGraph.cycleGraph (2 * k))) ≤
            TauCeti.DenseGraphLimits.homDensity (V := Fin (2 * k))
              (SimpleGraph.cycleGraph (2 * k)) W :=
  _root_.SidorenkoConjecture.sidorenko_even_cycle_graphon

public theorem problem_sidorenko_tree_graphon.{u_1} :
    ∀ {V : Type u_1} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
      H.IsTree →
        ∀
          (W :
            TauCeti.DenseGraphLimits.Graphon LimitObjects.UnitInterval
              MeasureTheory.MeasureSpace.volume),
          TauCeti.DenseGraphLimits.homDensity (V := Fin 2) ⊤ W ^ H.edgeFinset.card ≤
            TauCeti.DenseGraphLimits.homDensity H W :=
  _root_.SidorenkoConjecture.sidorenko_tree_graphon
