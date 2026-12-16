/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests

/-! The original-sample cut estimates in the coordinates of the restoration connectors. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Apply the cut-minimum and cut-continuity conjunct of X9 using the integer cut difference. -/
theorem restore_original_cut_estimates
    {μ : PtNorm 1} {t r B Cst : ℝ} {k : ℕ} {o : Vertex 1} {ω : Config 1}
    (sq : Vertex 1 → Prop)
    (hcut : (∀ i j y w : ℤ, sq (cutSite ((k ^ 19)) i y) → sq (cutSite ((k ^ 19)) j w) →
        1 / B ≤ ((j - i) * (k ^ 19) : ℝ) / r →
          (∃ S : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) ∧
            |S| ≤ Cst * scaleR μ r t) ∧
          (∀ y' w' : ℤ, sq (cutSite ((k ^ 19)) i y') → sq (cutSite ((k ^ 19)) j w') →
            ∀ v : ℝ, v ≤ 1 →
              |scaledY μ t o r (cutSite ((k ^ 19)) i y') - scaledY μ t o r (cutSite ((k ^ 19)) i
                y)| ≤ v →
              |scaledY μ t o r (cutSite ((k ^ 19)) j w') - scaledY μ t o r (cutSite ((k ^ 19)) j
                w)| ≤ v →
              ∀ S S' : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) →
                cutReduced μ t ((k ^ 19)) ω i j y' w' = (S' : EReal) →
                |S' - S| ≤ Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t))) :
    ∀ i j y w : ℤ, sq (cutSite ((k ^ 19)) i y) → sq (cutSite ((k ^ 19)) j w) →
        1 / B ≤ ((j - i : ℤ) : ℝ) * (k ^ 19 : ℕ) / r →
          (∃ S : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) ∧
            |S| ≤ Cst * scaleR μ r t) ∧
          (∀ y' w' : ℤ, sq (cutSite ((k ^ 19)) i y') → sq (cutSite ((k ^ 19)) j w') →
            ∀ v : ℝ, v ≤ 1 →
              |scaledY μ t o r (cutSite ((k ^ 19)) i y') - scaledY μ t o r (cutSite ((k ^ 19)) i
                y)| ≤ v →
              |scaledY μ t o r (cutSite ((k ^ 19)) j w') - scaledY μ t o r (cutSite ((k ^ 19)) j
                w)| ≤ v →
              ∀ S S' : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) →
                cutReduced μ t ((k ^ 19)) ω i j y' w' = (S' : EReal) →
                |S' - S| ≤ Cst * (v + ((k ^ 19 : ℕ) : ℝ) / r) ^ (1 / 20 : ℝ) * scaleR μ r t) := by
  intro i j y w hx hy hgap
  have hgap' : 1 / B ≤ ((j - i) * (k ^ 19) : ℝ) / r := by
    simpa only [Int.cast_sub, Nat.cast_pow] using hgap
  simpa only [Nat.cast_pow] using hcut i j y w hx hy hgap'

end FPPCurvature
