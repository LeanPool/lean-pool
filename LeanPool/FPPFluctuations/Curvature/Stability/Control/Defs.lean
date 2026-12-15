/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic

/-! The visit control event of the planar stability argument. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

namespace FPPCurvature

/-- a:control (pl:2779–2784): the event of Lemma a:control for the strip columns `[a, a+n]`,
the reference line of slope `t` through `(0,h)`, parameters `M, H` and constant `C`
(exponent `ρ = 1/10`). -/
def visitControlEvent (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n M : ℕ) (H C : ℝ) : Set (Config 1) :=
  {ω | ∀ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
    a ≤ x.1 → x.1 ≤ a + n → a ≤ y.1 → y.1 ≤ a + n →
    |lineOffset t h x| ≤ H * scaleW μ n t → |lineOffset t h y| ≤ H * scaleW μ n t →
    reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ H * scaleR μ n t →
    (∀ z ∈ π.support, a ≤ z.1 → z.1 ≤ a + n → |lineOffset t h z| ≤ C * H * scaleW μ n t) ∧
    (∀ (u v : Vertex 1) (p : (latticeGraph 1).Walk x u) (q : (latticeGraph 1).Walk u v)
        (r : (latticeGraph 1).Walk v y), π = p.append (q.append r) →
        a ≤ u.1 → u.1 ≤ a + n → a ≤ v.1 → v.1 ≤ a + n →
        reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ C * H * scaleR μ n t) ∧
    (∀ z ∈ π.support, ∀ z' ∈ π.support, a ≤ z.1 → z.1 ≤ a + n → a ≤ z'.1 → z'.1 ≤ a + n →
        |((z.1 - z'.1 : ℤ) : ℝ)| ≤ 2 * (n : ℝ) / M →
        |lineOffset t h z - lineOffset t h z'| ≤
          C * H * (M : ℝ) ^ (-(1 / 10 : ℝ)) * scaleW μ n t)}

end FPPCurvature
