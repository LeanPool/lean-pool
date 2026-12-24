/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Isonormal.Defs
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Almost-sure linearity of isonormal processes
-/

@[expose] public section
namespace GaussianAnalysis
open MeasureTheory

/-- Finite linear combinations obey the almost-sure linearity in the definition
of an isonormal process (Nualart 2006, Definition 1.1.1). -/
theorem IsIsonormalProcess.sum_ae {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] {P : Measure Ω} {W : H → Ω → ℝ}
    (hW : IsIsonormalProcess P W) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → H) :
    W (∑ i ∈ s, c i • f i) =ᵐ[P] fun ω => ∑ i ∈ s, c i * W (f i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    -- Linearity at zero handles the empty sum.
    filter_upwards [hW.2.2.2.1 0 0 0 0] with ω h
    simpa using h
  | insert a s ha ih =>
    -- Add one summand on the intersection of the two full-measure events.
    filter_upwards [hW.2.2.2.1 (c a) 1 (f a) (∑ i ∈ s, c i • f i), ih] with ω h1 h2
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← h2]
    simpa using h1

/-- Measurable versions agreeing almost surely at every fixed test preserve the
isonormal structure (Nualart 2006, Definition 1.1.1), as used in [BI-4.3]. -/
theorem IsIsonormalProcess.congr {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    (P : Measure Ω) (W V : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W)
    (hm : ∀ f, Measurable (V f)) (he : ∀ f, V f =ᵐ[P] W f) :
    IsIsonormalProcess P V := by
  -- Transfer Gaussianity, means, finite linearity and covariance on fixed-test events.
  refine ⟨hm, hW.2.1.congr (fun f => (he f).symm), ?_, ?_, ?_⟩
  · intro f
    exact ⟨(hW.2.2.1 f).1.congr (he f).symm,
      (integral_congr_ae (he f)).trans (hW.2.2.1 f).2⟩
  · intro a c f g
    filter_upwards [he (a • f + c • g), he f, he g, hW.2.2.2.1 a c f g]
      with ω hs hf hg hw
    rw [hs, hf, hg, hw]
  · intro f g
    have hfg := (he f).mul (he g)
    exact ⟨(hW.2.2.2.2 f g).1.congr hfg.symm,
      (integral_congr_ae hfg).trans (hW.2.2.2.2 f g).2⟩

end GaussianAnalysis
end
