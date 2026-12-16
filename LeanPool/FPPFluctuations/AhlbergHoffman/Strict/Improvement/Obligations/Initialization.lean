/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Pair
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PatchRoadMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ProxyPath
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.FloorMeanUniform
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MeanPassageLipschitz
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.InitializationAux

/-!
# The initial admissible pairs (Proposition 3.4, `prop:fb-upper`)

Source: Part V, Proposition 3.4 and Section 3.3. For fixed rational `v, w, s` there are admissible
pairs with `β ≤ C_s f(n)` on all
sufficiently large multiples of a fixed integer, with `f` nondecreasing, `f ≥ 1`, `f(n) = o(n)`.
Here the bound
`B = C_s f` is given per road geometry; the paper's uniformity over initial direction
neighbourhoods is not used.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Initialization (Proposition 3.4, Part V, Proposition 3.4), for one road geometry. -/
theorem initialization
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) :
    ∃ B : ℕ+ → ℝ, Monotone B ∧ (∀ n, 1 ≤ B n) ∧
      Tendsto (fun n : ℕ+ => B n / (n : ℝ)) atTop (𝓝 0) ∧
      ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n →
        ∃ π : RoadPair P g n, π.value ≤ B n := by
  obtain ⟨K₀, hK₀, C, c, hC, -, hproxy, -⟩ := proxy_path P F hPF p hp hMoment hAtom μ hμ
  obtain ⟨w, hw, -, hlip⟩ := meanPassage_lipschitz P F hPF p hp hMoment hAtom μ hμ
  obtain ⟨m, hm, q, hq⟩ := patchRoad_mean P F hPF p hp hMoment hAtom μ hμ f g K₀ hK₀
  refine InitializationAux.assemble g (fun z => (meanPassage P z).toReal) w hw ?_
    (fun C ε hC hε => floorMean_uniform P F hPF p hp hMoment hAtom μ hμ C ε hC hε) C hC.le m hm q ?_
  · intro z
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlip z 0).1).trans
      (ENNReal.toReal_ofReal (mul_nonneg hw (InitializationAux.latticeL1_nonneg z))).le
  · intro n hn
    obtain ⟨π, zA, zB, hzA, hzB, hfinA, hfinB, hpA, hpB⟩ := hq n hn
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    -- the patch cost has mean at most `g(z) + C`, by the proxy estimate
    have patch : ∀ z : ℤ × ℤ, 1 ≤ z.1.natAbs + z.2.natAbs →
        ∫⁻ ω, boundedMinimum ω 0 z (K₀ * (z.1.natAbs + z.2.natAbs)) ∂P < ∞ →
        ∀ pm : ℝ, pm = m * ((∫⁻ ω, boundedMinimum ω 0 z (K₀ * (z.1.natAbs + z.2.natAbs)) ∂P).toReal
          -
          tilt n * f.h (toPlane z)) →
        pm ≤ m * (C + ((meanPassage P z).toReal - tilt n * f.h (toPlane z))) := by
      intro z hR hfin pm hpm
      obtain ⟨-, -, hle, -⟩ := (hproxy _ hR z rfl)
      have hmeas := PatchRoadMeanAux.measurable_boundedMinimum z (K₀ * (z.1.natAbs + z.2.natAbs))
      have hint := integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hfin.ne)
      rw [hpm]
      have := mul_le_mul_of_nonneg_left (show (∫⁻ ω, boundedMinimum ω 0 z (K₀ * (z.1.natAbs +
        z.2.natAbs)) ∂P).toReal -
          tilt n * f.h (toPlane z) ≤ C + ((meanPassage P z).toReal - tilt n * f.h (toPlane z)) by
        rw [← hint]; linarith) hm0
      exact this
    refine ⟨π, zA, zB, hzA, hzB, ?_, ?_⟩
    · have hR := InitializationAux.one_le_natAbs_add (InitializationAux.directionA_ne_zero g) hm hzA
      exact patch zA hR hfinA _ hpA
    · have hR := InitializationAux.one_le_natAbs_add (InitializationAux.directionB_ne_zero g) hm hzB
      exact patch zB hR hfinB _ hpB

end AhlbergHoffman.Strict.Improvement
