/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs

/-! Strict witnesses, routes through a strict prefix, and the activation event
from corridors.tex, lines 405–457. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- An accessible strip vertex where the selected offer is strictly cheaper than its competitor.
-/
noncomputable def corHasWitness (k N : ℤ) (S T : Finset ℤ) (G H : ℤ → ℝ)
    (h c : ℝ) (ω : Config 1) (p x : Vertex 1) (a : Bool) : Prop :=
  corInStrip k 0 N x ∧ (corTime k 0 N ω p x : EReal) ≤ (h : EReal) ∧
    if a then corArrival k N (↑S) G 0 ω x < corArrival k N (↑T) H c ω x
    else corArrival k N (↑T) H c ω x < corArrival k N (↑S) G 0 ω x

/-- A route obtained by concatenating strip walks through a vertex with strict offer preference.
-/
noncomputable def corRouteThroughStrict (k N : ℤ) (S T : Finset ℤ) (G H f : ℤ → ℝ)
    (c : ℝ) (ω : Config 1) (x : Vertex 1) (a : Bool) (budget : EReal) : Prop :=
  ∃ (i j : ℤ) (γ : (latticeGraph 1).Walk (corVtx k 0 i) x)
    (ξ : (latticeGraph 1).Walk x (corVtx k N j)),
    corWalkIn (corStripEdges k 0 N) γ ∧ corWalkIn (corStripEdges k 0 N) ξ ∧
    (if a then i ∈ S else i ∈ T) ∧
    (if a then corArrival k N (↑S) G 0 ω x < corArrival k N (↑T) H c ω x
      else corArrival k N (↑T) H c ω x < corArrival k N (↑S) G 0 ω x) ∧
    let d := corArrivalMin k N (↑S) (↑T) G H c ω x
    (((if a then G i else H i + c) + (walkCost ω γ : ℝ) : ℝ) : EReal) = d ∧
      d + (((walkCost ω ξ : ℝ) + f j : ℝ) : EReal) ≤ budget

/-- Event that a field perturbation respects the metric comparison and activates the selected
offer. -/
noncomputable def corActivated (k N : ℤ) (S T : Finset ℤ) (G H f : ℤ → ℝ)
    (h c saving err gainErr timeErr : ℝ) (p : Vertex 1) (ω ξ : Config 1) : Prop :=
  let D := corArrivalMin k N (↑S) (↑T) G H c ω
  let D' := corArrivalMin k N (↑S) (↑T) G H c ξ
  let U := corBest k N (↑S) (↑T) G H f c ω
  (∀ x y : Vertex 1, corInStrip k 0 N x → corInStrip k 0 N y →
    corTime k 0 N ξ x y ≤ corTime k 0 N ω x y + ENNReal.ofReal err ∧
    corTime k 0 N ω x y ≤ corTime k 0 N ξ x y + ENNReal.ofReal err) ∧
  D' p = D p ∧
  (∀ (a : Bool) (x : Vertex 1), corHasWitness k N S T G H h c ω p x a →
    corHasWitness k N S T G H h c ξ p x a) ∧
  D' p + corExit k N f ξ p ≤ U + ((-saving + gainErr : ℝ) : EReal) ∧
  ∀ x y : Vertex 1,
    corRouteThroughStrict k N S T G H f c ξ x true (U + ((-saving + gainErr + 5 * h : ℝ) : EReal)) →
    corRouteThroughStrict k N S T G H f c ξ y false (U + ((-saving + gainErr + 5 * h : ℝ) : EReal))
      →
      min (D' x) (D' y) ≤ D' p + (timeErr : EReal)

end FPPLattice
