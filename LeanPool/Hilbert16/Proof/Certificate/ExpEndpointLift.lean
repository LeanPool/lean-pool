/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.IntervalProgram
public import Mathlib.Analysis.Complex.Exponential

/-!
# Lifting exponential point enclosures to interval enclosures

Source: `literature/source/verify_template.py`, lines 78–81, with the interval convention
at lines 3–4 and fixed scale at lines 12–13; the exponential-monotonicity argument is in
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §4.1, lines 395–396.
DAG node: `R01_ExpEndpointLift`.

The point evaluator is an arbitrary total function with explicit enclosure hypotheses.
The endpoint formula is exactly the one in `IntervalProgram.expInterval` after substituting
`expAt` for that function. Proving the point hypotheses for `expAt` remains the caller's
responsibility. The existing interval representation and its fixed denominator are reused.
This is the independent 960-bit checker, without any identification with the manuscript's
missing original attachment.
-/

@[expose] public section

namespace Hilbert16.Certificate.IntervalProgram

/-- Lift ordered exponential point enclosures using the source's endpoint formula.

Source: `literature/source/verify_template.py`, lines 78–81, and manuscript §4.1,
lines 395–396. DAG node: `R01_ExpEndpointLift`.

Proof. Write `X = (l, u)`, `S = scale = 2^960`, and `s = (S : ℝ)`. A natural power
of positive 2 is positive, so `s > 0`. Unfolding the existing interval predicates,
`X.Ordered` means `l ≤ u`, and `X.Encloses z` means `l/s ≤ z ≤ u/s`. Integer casts
preserve order, and division by positive `s` gives `l/s ≤ u/s`.

If `l = u`, the output is the entire interval `E l`. Every `z` enclosed by `X`
equals `l/s` by antisymmetry. The point hypothesis at `l` therefore supplies both
the output's orderedness and its enclosure of `Real.exp z`. The output itself need
not be a singleton.

If `l ≠ u`, put `p = (E l).1` and `q = (E u).2`. Given `l/s ≤ z ≤ u/s`, apply
`Real.exp_monotone` to both inequalities. Combine these with the lower half of the
point enclosure at `l` and the upper half at `u` to obtain
`p/s ≤ exp(l/s) ≤ exp(z) ≤ exp(u/s) ≤ q/s`. This is the claimed output enclosure.
For output orderedness, use the enclosed witness `z = l/s`, which is available
because `l/s ≤ u/s`. Its output enclosure gives `p/s ≤ q/s`. Multiply by positive
`s` and reflect integer casts to obtain `p ≤ q`. No monotonicity of the rounded
point-output endpoints is needed.

In both branches the output lower endpoint is `(E l).1`. Consequently the separate
hypothesis that every point output has a nonnegative lower endpoint implies the
same for this output. This hypothesis is used only for the final implication;
positivity of the exact exponential cannot replace it.

The displayed conditional performs one integer equality test and either one or
two applications of the total function `E`, followed by endpoint projections.
It has no recursion, so termination is structural; this counts calls at the
endpoint wrapper only and asserts no bound on work inside `E`. Substitution of
`expAt` for `E` gives the existing `expInterval` definition without assuming any
parent correctness theorem.
-/
theorem expEndpointLift_correct (E : ℤ → ScaledInterval)
    (hE : ∀ j : ℤ, (E j).Ordered ∧ (E j).Encloses (Real.exp ((j : ℝ) / (scale : ℝ))))
    (X : ScaledInterval) (hX : X.Ordered) :
    let Y := if X.1 = X.2 then E X.1 else ((E X.1).1, (E X.2).2)
    Y.Ordered ∧ (∀ z : ℝ, X.Encloses z → Y.Encloses (Real.exp z)) ∧
      ((∀ j : ℤ, 0 ≤ (E j).1) → 0 ≤ Y.1) := by
  dsimp only
  split_ifs with h
  · refine ⟨(hE X.1).1, ?_, fun hn ↦ hn X.1⟩
    intro z hz
    have hz' : z = (X.1 : ℝ) / (scale : ℝ) :=
      le_antisymm (by simpa only [← h] using hz.2) hz.1
    rw [hz']
    exact (hE X.1).2
  · have hs : 0 < (scale : ℝ) := by
      exact_mod_cast (show 0 < scale from pow_pos (by decide : (0 : ℤ) < 2) bits)
    have hencl : ∀ z : ℝ, X.Encloses z →
        ScaledInterval.Encloses ((E X.1).1, (E X.2).2) (Real.exp z) := by
      intro z hz
      exact ⟨((hE X.1).2.1).trans (Real.exp_monotone hz.1),
        (Real.exp_monotone hz.2).trans (hE X.2).2.2⟩
    refine ⟨?_, hencl, fun hn ↦ hn X.1⟩
    have hcast : (X.1 : ℝ) ≤ (X.2 : ℝ) := by exact_mod_cast hX
    have hx : X.Encloses ((X.1 : ℝ) / (scale : ℝ)) :=
      ⟨le_rfl, (div_le_div_iff_of_pos_right hs).2 hcast⟩
    have hy := hencl _ hx
    have horder := (div_le_div_iff_of_pos_right hs).1 (hy.1.trans hy.2)
    exact_mod_cast horder

end Hilbert16.Certificate.IntervalProgram
