/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Isonormal Gaussian processes
-/

@[expose] public section

namespace GaussianAnalysis

open MeasureTheory ProbabilityTheory

/-- `W` is an isonormal Gaussian process on the real inner product space `H` under `P`
(Nualart 2006, Definition 1.1.1): each `W h` is a random variable, every finite family
`(W h)_{h ∈ F}` is jointly Gaussian, `E[W h] = 0` and `E[W h W g] = ⟪h, g⟫`, and
`W (a • h + b • g) = a W h + b W g` almost surely for each fixed `a, b, h, g`. Joint Gaussianity
forces `P` to be a probability measure. Linearity is implied by the other conditions and is kept
for agreement with the usual definition of white noise. -/
def IsIsonormalProcess {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ) : Prop :=
  (∀ f, Measurable (W f)) ∧ IsGaussianProcess W P ∧
  (∀ f, Integrable (W f) P ∧ ∫ ω, W f ω ∂P = 0) ∧
  (∀ (a b : ℝ) (f g : H), ∀ᵐ ω ∂P,
    W (a • f + b • g) ω = a * W f ω + b * W g ω) ∧
  ∀ f g, Integrable (fun ω => W f ω * W g ω) P ∧
    ∫ ω, W f ω * W g ω ∂P = inner ℝ f g

end GaussianAnalysis

end
