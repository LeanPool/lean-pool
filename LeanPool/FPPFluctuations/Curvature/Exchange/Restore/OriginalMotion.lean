/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests

/-! The original-sample compactness estimate at the duration of the hole. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Specialize the motion conjunct of X9 to a fixed duration and retain the support bound. -/
theorem restore_original_support_and_motion
    {μ : PtNorm 1} {t r A s : ℝ} {k : ℕ} {o x y : Vertex 1} {ω : Config 1}
    (p : (latticeGraph 1).Walk x y) (hs : s ≤ 1)
    (hcompact : (∀ v ∈ p.support, |scaledY μ t o r v| ≤ A) ∧
      (∀ i j : ℕ, i ≤ j → j ≤ p.length → |segmentReduced μ t ω p i j| ≤ A * scaleR μ r t) ∧
      (∀ i j : ℕ, i ≤ p.length → j ≤ p.length → ∀ v : ℝ, v ≤ 1 →
        |scaledU o r (p.getVert j) - scaledU o r (p.getVert i)| ≤ v →
        |scaledY μ t o r (p.getVert j) - scaledY μ t o r (p.getVert i)| ≤
          A * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ))) :
    (∀ v ∈ p.support, |scaledY μ t o r v| ≤ A) ∧
    (∀ i j : ℕ, i ≤ p.length → j ≤ p.length →
      |scaledU o r (p.getVert j) - scaledU o r (p.getVert i)| ≤ s →
      |scaledY μ t o r (p.getVert j) - scaledY μ t o r (p.getVert i)| ≤
        A * (s + ((k ^ 19 : ℕ) : ℝ) / r) ^ (1 / 20 : ℝ)) := by
  refine ⟨hcompact.1, fun i j hi hj htime => ?_⟩
  simpa only [Nat.cast_pow] using hcompact.2.2 i j hi hj s hs htime

end FPPCurvature
