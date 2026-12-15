/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.Contact.Defs
import LeanPool.FPPFluctuations.Lattice.Contact.Bounds
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! Strict types persist on minimizing family prefixes. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

private theorem famArrival_lt_famArrival_of_mem_support (N : ℤ) (ω : Config 1)
    {I J : Finset ℤ} (G H : ℤ → ℝ) {i : ℤ} (hi : i ∈ I) {x : Vertex 1}
    (γ : (latticeGraph 1).Walk (vtx 0 i) x) (hγ : IsStripWalk 0 N γ)
    (hmin : (G i : EReal) + ((walkCost ω γ : ℝ≥0∞) : EReal) = famArrival N ω I G x)
    (hx : famArrival N ω I G x < famArrival N ω J H x)
    {y : Vertex 1} (hy : y ∈ γ.support) : famArrival N ω I G y < famArrival N ω J H y := by
  classical
  by_contra! h
  let pre := γ.takeUntil y hy
  let post := γ.dropUntil y hy
  have hpre : IsStripWalk 0 N pre := fun d hd => hγ d (γ.darts_takeUntil_subset_darts hy hd)
  have hpost : IsStripWalk 0 N post := fun d hd => hγ d (γ.darts_dropUntil_subset_darts hy hd)
  have hcost : walkCost ω pre + walkCost ω post = walkCost ω γ := by
    rw [← walkCost_append]
    exact congrArg (walkCost ω) (γ.take_spec hy)
  refine hx.not_ge ?_
  calc
    famArrival N ω J H x ≤ famArrival N ω J H y + (stripTime 0 N ω y x : EReal) :=
      famArrival_le_add _ _ _ _ _ _
    _ ≤ famArrival N ω I G y + ((walkCost ω post : ℝ≥0∞) : EReal) :=
      add_le_add h (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_le_walkCost _ _ _ _ hpost))
    _ ≤ (G i : EReal) + ((walkCost ω pre : ℝ≥0∞) : EReal) +
        ((walkCost ω post : ℝ≥0∞) : EReal) :=
      add_le_add_left ((famArrival_le_offer N ω G hi y).trans
        (add_le_add_right
          (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_le_walkCost _ _ _ _ hpre)) _)) _
    _ = _ := by rw [add_assoc, ← EReal.coe_ennreal_add, ← ENNReal.coe_add, hcost, hmin]

namespace StripCompetition

variable (K : StripCompetition)

/-- Strict types propagate along minimizing prefixes (lattice.tex l.232; aperture.tex l.217). -/
theorem A₁_lt_A₂_of_mem_support (ω : Config 1) (c : ℝ) {i : ℤ} (hi : i ∈ K.I₁) {x : Vertex 1}
    (γ : (latticeGraph 1).Walk (vtx 0 i) x) (hγ : IsStripWalk 0 K.N γ)
    (hmin : (K.G₁ i : EReal) + ((walkCost ω γ : ℝ≥0∞) : EReal) = K.A₁ ω x)
    (hx : K.A₁ ω x < K.A₂ ω c x) {y : Vertex 1} (hy : y ∈ γ.support) :
    K.A₁ ω y < K.A₂ ω c y :=
  famArrival_lt_famArrival_of_mem_support _ _ _ _ hi γ hγ hmin hx hy

theorem A₂_lt_A₁_of_mem_support (ω : Config 1) (c : ℝ) {i : ℤ} (hi : i ∈ K.I₂) {x : Vertex 1}
    (γ : (latticeGraph 1).Walk (vtx 0 i) x) (hγ : IsStripWalk 0 K.N γ)
    (hmin : ((K.G₂ i + c : ℝ) : EReal) + ((walkCost ω γ : ℝ≥0∞) : EReal) = K.A₂ ω c x)
    (hx : K.A₂ ω c x < K.A₁ ω x) {y : Vertex 1} (hy : y ∈ γ.support) :
    K.A₂ ω c y < K.A₁ ω y :=
  famArrival_lt_famArrival_of_mem_support _ _ _ _ hi γ hγ hmin hx hy

end StripCompetition
end FPPLattice
