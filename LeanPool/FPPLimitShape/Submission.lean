/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.Main.ExistsIsShapeNormOfAtomLtHalf
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.Main.IsShapeNormUnique
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Infra.Shape.Theorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_isShapeNorm_of_atom_lt_half :
    ∀ (P : MeasureTheory.Measure AhlbergHoffman.Config)
      [MeasureTheory.IsProbabilityMeasure P] (F : MeasureTheory.Measure NNReal)
      [MeasureTheory.IsProbabilityMeasure F],
      AhlbergHoffman.IsIIDWeights P F →
        (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < 1 / 2 →
          ∫⁻ (ω : AhlbergHoffman.Config),
                (↑(Min.min
                        (Min.min (ω (AhlbergHoffman.hEdge 0)) (ω (AhlbergHoffman.vEdge 0)))
                        (Min.min (ω (AhlbergHoffman.hEdge (-1, 0)))
                          (ω (AhlbergHoffman.vEdge (0, -1))))) :
                    ENNReal) ^
                  2 ∂P <
              ⊤ →
            ∃ (μ : AhlbergHoffman.PlaneNorm), AhlbergHoffman.IsShapeNorm P μ :=
  _root_.AhlbergHoffman.exists_isShapeNorm_of_atom_lt_half

public theorem problem_exists_isShapeNorm_of_iid :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} {F : MeasureTheory.Measure NNReal}
      [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure F],
      AhlbergHoffman.IsIIDWeights P F →
        (F : Set NNReal → ENNReal) {0} <
            ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1) →
          ∫⁻ (ω : AhlbergHoffman.Config),
                (↑(AhlbergHoffman.Shape.minEdge ω) : ENNReal) ^ 2 ∂P <
              ⊤ →
            ∃ (μ : AhlbergHoffman.PlaneNorm), AhlbergHoffman.IsShapeNorm P μ :=
  _root_.AhlbergHoffman.Strict.Shape.exists_isShapeNorm_of_iid

public theorem problem_isShapeNorm_unique :
    ∀ (P : MeasureTheory.Measure AhlbergHoffman.Config)
      [MeasureTheory.IsProbabilityMeasure P] {μ ν : AhlbergHoffman.PlaneNorm},
      AhlbergHoffman.IsShapeNorm P μ → AhlbergHoffman.IsShapeNorm P ν → μ = ν :=
  _root_.AhlbergHoffman.isShapeNorm_unique
