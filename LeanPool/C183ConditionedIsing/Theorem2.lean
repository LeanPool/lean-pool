/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Theorem2Model
public import LeanPool.C183ConditionedIsing.Native.C183BiasTriangular.Strict
public import LeanPool.C183ConditionedIsing.Native.C183RareStrict.Limit

/-! Native proofs of the two unconditional strict Ising-odds limits. -/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory unitInterval

namespace C183BiasTriangularReview

open scoped Classical NNReal in
open C183Theorem2Model.C183BiasStrict in
/-- The centered Gaussian probability law with variance `s²`. -/
def gaussianAtCriticalScale (s : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (Real.toNNReal (s^2)),inferInstance⟩

open scoped Classical NNReal in
open C183Theorem2Model.C183BiasStrict in
/-- The actual strict Gibbs log odds on the original homogeneous-marks
torus converge to a centered Gaussian with variance `s²` at the given
native activation. The temperature-dependent bias can approach either
endpoint or oscillate; it does not have to converge. -/
theorem native_varying_bias_strict_gibbs_gaussian {J t K s : ℝ}
    (tp : 0 < t) (gap : t < J) (s0 : 0 < s) (p : ℝ → I) (Lβ : ℝ → ℕ)
    (volume : ∀ᶠ β : ℝ in atTop, 4 ≤ Lβ β ∧ Real.log (Lβ β : ℝ) ≤ K * β)
    (side : Tendsto Lβ atTop atTop)
    (fit : ∀ᶠ β : ℝ in atTop, 2 * ⌈β ^ 2⌉₊ < Lβ β)
    (critical : Tendsto (fun β => currentScale (p β) β J t (Lβ β)) atTop (𝓝 s)) :
    Tendsto (fun β=>nativeStrictOddsLaw (p β) β J t (Lβ β)) atTop
      (𝓝 (gaussianAtCriticalScale s)) :=
  C183BiasTriangular.actual_varying_bias_strict_gibbs_gaussian tp gap s0 p Lβ
    volume side fit critical

end C183BiasTriangularReview

namespace C183RareStrictReview

open scoped Classical NNReal in
open C183Theorem2Model.C183RareStrict C183Theorem2Model.C183Rare in
/-- The literal native strict Gibbs log odds have the original
majority-minus Skellam limit at the exact domino activation quantum. -/
theorem native_strict_rare_gibbs_skellam {J t K τ : ℝ} (tp : 0 < t) (gap : t < J) (P : 0 < τ)
    (p : ℝ → I) (Lβ : ℝ → ℕ)
    (volume : ∀ᶠ β : ℝ in atTop, 4 ≤ Lβ β ∧ Real.log (Lβ β : ℝ) ≤ K * β)
    (side : Tendsto Lβ atTop atTop)
    (fit : ∀ᶠ β : ℝ in atTop, 2 * ⌈β ^ 2⌉₊ < Lβ β)
    (small : Tendsto (fun β => (p β : ℝ)) atTop (𝓝 0))
    (rate : Tendsto (fun β => (Lβ β : ℝ) ^ 2 * (p β : ℝ) ^ 3) atTop (𝓝 τ)) :
    Tendsto (fun β=>nativeStrictRareLaw (p β) β J t (Lβ β)) atTop
      (𝓝 (signedPoissonLaw (Real.toNNReal (2*τ)))) :=
  C183RareStrict.actual_rare_strict_gibbs_skellam tp gap P p Lβ volume side fit small rate

end C183RareStrictReview
