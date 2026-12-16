/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.HerbstConcentrationAux

/-!
# Concentration from the exponential entropy inequality (Lemma 2.2, `metric:entropy`)

Source: Part V, Section 2 (Herbst argument and Markov's inequality). Generic: a bounded measurable
`G` on a
probability space whose exponential entropies satisfy `Ent(e^{lG}) ≤ (l²/2) e^{(lM)₊} V E e^{lG}`
for all real `l`
(here `Ent(e^{lG}) = l E[G e^{lG}] - E e^{lG} log E e^{lG}`) concentrates:
`P(|G - EG| > t) ≤ 2 exp(-t²/(C(V + Mt)))`, with `C` numerical. Proof: `H(l) = log E e^{lG}`
satisfies
`l H'(l) - H(l) ≤ (V/2) l² e^{(lM)₊}`; integrating `(H/l)'` from `0` gives `H(l) - l EG ≤ (e/2) V
l²` for
`0 < l ≤ 1/M` and `H(-l) + l EG ≤ (V/2) l²`; then Markov's inequality with `l` a small multiple of
`min(t/V, 1/M)`.
`M = 0` and `V = 0` are allowed (division by zero is `0` in Lean, and the bound is then at least
`2`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Concentration from the exponential entropy inequality (Herbst argument, Part V, Section 2). -/
theorem herbst_concentration :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
      (G : Ω → ℝ) (_hG : Measurable G) (B : ℝ) (_hB : ∀ᵐ ω ∂Q, |G ω| ≤ B) (V M : ℝ)
      (_hV : 0 ≤ V) (_hM : 0 ≤ M)
      (_hEnt : ∀ l : ℝ,
        l * (∫ ω, G ω * Real.exp (l * G ω) ∂Q) -
            (∫ ω, Real.exp (l * G ω) ∂Q) * Real.log (∫ ω, Real.exp (l * G ω) ∂Q) ≤
          l ^ 2 / 2 * Real.exp (max (l * M) 0) * V * ∫ ω, Real.exp (l * G ω) ∂Q)
      (t : ℝ), 0 < t →
        Q {ω | t < |G ω - ∫ ω', G ω' ∂Q|} ≤
          ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (C * (V + M * t))))) := by
  refine ⟨8, by norm_num, ?_⟩
  intro Ω _ Q _ G hG B hB V M hV hM hEnt t ht
  exact HerbstAux.herbst_concentration_eight (HerbstAux.integrable_exp_mul hG hB) hV hM hEnt ht

end AhlbergHoffman.Strict.Improvement
