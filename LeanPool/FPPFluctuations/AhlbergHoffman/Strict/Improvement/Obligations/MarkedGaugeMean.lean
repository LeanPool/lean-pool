/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeMeanAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeMeanAux

/-!
# The mean of the marked gauge (Part V, Lemma 4.2, (4.3))

Source: Part V, Lemma 4.2, (4.3) ("Centering gives the mean"). The marked gauge is integrable and
its mean is the
deterministic offset `m_d`: the centered conditional mean `𝓒_{U_x} Q_X(0,100)` has mean zero. Needs
the integrability of
the forward excess `Q_X(0,100)` (finite period means, `prepare_law`, and tracking, so that the
physical weights
on the walk are the mixed ones), the `L¹` contraction of the conditional mean, and the product
structure of the world law
(`mergeWorld` pushes the product of two copies of the law to the law).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The marked gauge is integrable with mean `m_d` (Part V, Lemma 4.2, (4.3)). -/
theorem markedGauge_mean
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n) {Λ : Type}
    (c : RoadCopy Λ) (i : ℤ) :
    letI := worldMeasurableSpace π.U Λ
    Integrable (fun x => markedGauge π c x i) (worldLaw P π.U Λ) ∧
      ∫ x, markedGauge π c x i ∂(worldLaw P π.U Λ) = anchorOffset π c.isB := by
  let := worldMeasurableSpace π.U Λ
  let := π.U.sampleMeasurable
  have : ∀ j, IsProbabilityMeasure (π.U.law j) := π.U.probability
  have hprob : IsProbabilityMeasure (worldLaw P π.U Λ) := by
    unfold worldLaw
    infer_instance
  have hG := MarkedGaugeMeanAux.integrable_copyForward F hPF p hp hMoment hAtom hμ π c i 100
  obtain ⟨h1, h2⟩ := MarkedGaugeMeanAux.integrable_centeredCond P F hPF π.U (gaugeWindow g n c i)
    (fun y => copyForward π c y i 100) hG
  have e : (fun x => markedGauge π c x i) = fun x => anchorOffset π c.isB -
      centeredCond P (gaugeWindow g n c i) (fun y => copyForward π c y i 100) x := rfl
  rw [e]
  refine ⟨(integrable_const _).sub h1, ?_⟩
  rw [integral_sub (integrable_const _) h1, h2]
  simp

end AhlbergHoffman.Strict.Improvement
