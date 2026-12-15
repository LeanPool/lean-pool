/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPFluctuations.Lattice.BK.Defs
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationRestricted

/-! # Half-open cells and strict finite-edge witnesses for the local test -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

/-- Membership in the half-open cell indexed by c in the scaled rectangular mesh. -/
@[expose] noncomputable def regInCell (m : ℕ) (μ : PtNorm 1) (t θ : ℝ)
    (c : ℤ × ℤ) (x : Vertex 1) : Prop :=
  (x.1 : ℝ) ∈ Set.Ico ((c.1 : ℝ) * (m * θ)) (((c.1 : ℝ) + 1) * (m * θ)) ∧
  regTransverse t 0 x ∈ Set.Ico ((c.2 : ℝ) * (scaleR μ m t ^ 2 * θ))
    (((c.2 : ℝ) + 1) * (scaleR μ m t ^ 2 * θ))

/-- Strict thresholds for a single bad piece, on the geometry of the stopping rule. -/
@[expose] noncomputable def regCheapWitnesses (μ : PtNorm 1) (t b θ D : ℝ) (m : ℕ)
    (c : ℤ × ℤ) : Set (Finset (Edge 1) × ℝ) := by
  classical
  exact {w | ∃ (x y : Vertex 1) (p : (latticeGraph 1).Walk x y),
    p.IsPath ∧ regInCell m μ t θ c x ∧
    |(y.1 : ℝ) - (x.1 : ℝ)| ≤ m ∧
    |regTransverse t x y| ≤ (D + 1) * scaleR μ m t ^ 2 ∧
    w.1 = (p.darts.map fun d => (⟨d.edge, d.edge_mem⟩ : Edge 1)).toFinset ∧
    ((w.2 = regLinear μ t b x y - (D ^ (4 / 5 : ℝ) / 2) * scaleR μ m t) ∨
      (((D * scaleR μ m t ^ 2 ≤ |regTransverse t x y|) ∨
         (y.1 : ℝ) - (x.1 : ℝ) = -(m : ℝ)) ∧
        w.2 = regLinear μ t b x y + 10 * D ^ (4 / 5 : ℝ) * scaleR μ m t))}

theorem regCheapWitnesses_subset_localTest (μ : PtNorm 1) (t b θ D : ℝ) (m : ℕ)
    (c : ℤ × ℤ) (hD : 0 ≤ D) (hq : 0 ≤ scaleR μ m t) :
    witnessEvent (regCheapWitnesses μ t b θ D m c) ⊆
      {ω | ∃ x y : Vertex 1, regInCell m μ t θ c x ∧
        |(y.1 : ℝ) - (x.1 : ℝ)| ≤ m ∧
        |regTransverse t x y| ≤ (D + 1) * scaleR μ m t ^ 2 ∧
        let a := D ^ (4 / 5 : ℝ)
        let q := scaleR μ m t
        let cost := (passageTime ω x y : ℝ) - regLinear μ t b x y
        cost < -(a / 2) * q ∨
          ((D * q ^ 2 ≤ |regTransverse t x y| ∨ (y.1 : ℝ) - (x.1 : ℝ) = -(m : ℝ)) ∧
            cost < 20 * a * q)} := by
  classical
  rintro ω ⟨w, hw, hcost⟩
  rcases hw with ⟨x, y, p, hp, hx, hr, ht, he, hcut⟩
  have hle : (passageTime ω x y : ℝ) ≤ ∑ e ∈ w.1, (ω e : ℝ) := by
    rw [he, ← Infra.FPP.walkEdgeFinset, ← Infra.FPP.walkCost_eq_sum_walkEdgeFinset ω p hp]
    exact_mod_cast Infra.FPP.passageTime_le_walkCost ω p
  refine ⟨x, y, hx, hr, ht, ?_⟩
  rcases hcut with heq | ⟨hgeom, heq⟩
  · rw [heq] at hcost
    exact Or.inl (by linarith)
  · rw [heq] at hcost
    refine Or.inr ⟨hgeom, ?_⟩
    have ha : 0 ≤ D ^ (4 / 5 : ℝ) * scaleR μ m t := mul_nonneg (Real.rpow_nonneg hD _) hq
    nlinarith only [hle, hcost, ha]

end FPPLattice
