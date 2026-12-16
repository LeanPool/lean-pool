/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Ordered offers and strict-witness contacts in a corridor chart. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- Ordered offer domains and the Lipschitz bounds on their entry prices. -/
def corOrderedOffers (S T : Finset ℤ) (G H : ℤ → ℝ) (v : ℝ) : Prop :=
  (∃ i j : ℤ, i ≤ j ∧ S = Finset.Icc i j ∧ T = S ∧
    (∀ x y : ℤ, |G x - G y| ≤ v * |(x : ℝ) - y|) ∧
    (∀ x y : ℤ, |H x - H y| ≤ v * |(x : ℝ) - y|) ∧
    StrictMonoOn (fun x => G x - H x) (↑S : Set ℤ)) ∨
  (∃ i j : ℤ, i < j ∧ S = {i} ∧ T = {j})

/-- Minimum cost of reaching `x` from the initial offer with the given lag and prices. -/
noncomputable def corArrival (k N : ℤ) (S : Set ℤ) (G : ℤ → ℝ)
    (c : ℝ) (ω : Config 1) (x : Vertex 1) : EReal :=
  ⨅ i : S, ((G i + c : ℝ) : EReal) + (corTime k 0 N ω (corVtx k 0 i) x : EReal)

/-- Cheaper of the two arrival costs at `x`. -/
noncomputable def corArrivalMin (k N : ℤ) (S T : Set ℤ) (G H : ℤ → ℝ)
    (c : ℝ) (ω : Config 1) (x : Vertex 1) : EReal :=
  min (corArrival k N S G 0 ω x) (corArrival k N T H c ω x)

/-- Minimum cost of reaching the terminal column from `x`, including the exit price. -/
noncomputable def corExit (k N : ℤ) (f : ℤ → ℝ) (ω : Config 1) (x : Vertex 1) : EReal :=
  ⨅ j : ℤ, (corTime k 0 N ω x (corVtx k N j) : EReal) + (f j : EReal)

/-- Minimum combined entry and exit cost over vertices in the sheared strip. -/
noncomputable def corBest (k N : ℤ) (S T : Set ℤ) (G H f : ℤ → ℝ)
    (c : ℝ) (ω : Config 1) : EReal :=
  ⨅ x : {x : Vertex 1 // corInStrip k 0 N x},
    corArrivalMin k N S T G H c ω x + corExit k N f ω x

/-- A strip vertex whose combined entry and exit cost is within `h` of the optimum. -/
noncomputable def corContact (k N : ℤ) (S T : Finset ℤ) (G H f : ℤ → ℝ)
    (h c : ℝ) (ω : Config 1) (p : Vertex 1) : Prop :=
  corInStrip k 0 N p ∧
    corArrivalMin k N (↑S) (↑T) G H c ω p + corExit k N f ω p ≤
      corBest k N (↑S) (↑T) G H f c ω + (h : EReal) ∧
    ∃ x y : Vertex 1, corInStrip k 0 N x ∧ corInStrip k 0 N y ∧
      (corTime k 0 N ω p x : EReal) ≤ (h : EReal) ∧
      (corTime k 0 N ω p y : EReal) ≤ (h : EReal) ∧
      corArrival k N (↑S) G 0 ω x < corArrival k N (↑T) H c ω x ∧
      corArrival k N (↑T) H c ω y < corArrival k N (↑S) G 0 ω y

/-- Integrated expected number of contact vertices over the lag parameter. -/
noncomputable def corContactMass (P : Measure (Config 1)) (k N : ℤ)
    (S T : Finset ℤ) (G H f : ℤ → ℝ) (h : ℝ) : ℝ≥0∞ :=
  ∫⁻ c : ℝ, ∑' p : Vertex 1, P {ω | corContact k N S T G H f h c ω p}

/-- One plus the sum of the weights on strip edges in the radius-ten box around `p`. -/
noncomputable def corLocalWeight (k N : ℤ) (ω : Config 1) (p : Vertex 1) : ℝ≥0 :=
  1 + ∑' e : {e // e ∈ corStripEdges k 0 N ∩ corInternalEdges (corBox k p 10)}, ω e

/-- Sum of local-weight charges at vertices meeting the contact criterion. -/
noncomputable def corShiftCharge (k N : ℤ) (S T : Finset ℤ) (G H f : ℤ → ℝ)
    (c : ℝ) (ω : Config 1) : ℝ≥0∞ := by
  classical
  exact ∑' p : Vertex 1,
    if corContact k N S T G H f ↑(corLocalWeight k N ω p) c ω p then
      ↑(corLocalWeight k N ω p) else 0

/-- Strip exit cost with a linear terminal price in the transverse coordinate. -/
noncomputable def corLinearExit (k N : ℤ) (q : ℝ) (i : ℤ) (ω : Config 1) : EReal :=
  corExit k N (fun j => -(q * ((j : ℝ) - i))) ω (corVtx k 0 i)

end FPPLattice
