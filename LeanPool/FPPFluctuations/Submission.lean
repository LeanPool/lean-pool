/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FPPFluctuations
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

open _root_.FPPFluctuations IsotropicVariance

public theorem problem_lintegral_exp_rpow_passageTime_le_of_isWhiteNoise :
    ∀ {Ω : Type*}
      [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {W : Ω → WhiteNoiseConfig (Pt 1)} (_hW : IsWhiteNoise W P)
      {ρ : WhiteNoiseConfig (Pt 1) → Pt 1 → ℝ}
      (_hρ : IsLocalDensity WhiteNoiseConfig.AgreeOn WhiteNoiseConfig.IsMovedBy ρ),
      ∃ μ : ℝ, Tendsto (fun s : ℝ => s⁻¹ * ∫ ω, passageTime (ρ (W ω)) 0 (s • e₁) ∂P) atTop
              (𝓝 μ) ∧
            ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s →
              AEMeasurable (fun ω => passageTime (ρ (W ω)) 0 (s • e₁)) P ∧
                ∫⁻ ω, ENNReal.ofReal (Real.exp
                    ((|passageTime (ρ (W ω)) 0 (s • e₁) - μ * s| / (C * s ^ ((1 : ℝ) / 3))) ^
                      ((3 : ℝ) / 2))) ∂P ≤ 2 :=
  FPPFluctuations.lintegral_exp_rpow_passageTime_le_of_isWhiteNoise

public theorem problem_lintegral_exp_rpow_passageTime_le_of_isPoissonProcess :
    ∀ {lam : ℝ≥0} (_hlam : 0 < lam)
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {η : Ω → Measure (Pt 1)} (_hη : IsPoissonProcess lam η P)
      {ρ : Measure (Pt 1) → Pt 1 → ℝ}
      (_hρ : IsLocalDensity PoissonConfig.AgreeOn PoissonConfig.IsMovedBy ρ),
      ∃ μ : ℝ, Tendsto (fun s : ℝ => s⁻¹ * ∫ ω, passageTime (ρ (η ω)) 0 (s • e₁) ∂P) atTop
              (𝓝 μ) ∧
            ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s →
              AEMeasurable (fun ω => passageTime (ρ (η ω)) 0 (s • e₁)) P ∧
                ∫⁻ ω, ENNReal.ofReal (Real.exp
                    ((|passageTime (ρ (η ω)) 0 (s • e₁) - μ * s| / (C * s ^ ((1 : ℝ) / 3))) ^
                      ((3 : ℝ) / 2))) ∂P ≤ 2 :=
  FPPFluctuations.lintegral_exp_rpow_passageTime_le_of_isPoissonProcess

public theorem problem_variance_passageTime_le_rpow_of_isWhiteNoise :
    ∀ {Ω : Type*}
      [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {W : Ω → WhiteNoiseConfig (Pt 1)} (_hW : IsWhiteNoise W P)
      {ρ : WhiteNoiseConfig (Pt 1) → Pt 1 → ℝ}
      (_hρ : IsLocalDensity WhiteNoiseConfig.AgreeOn WhiteNoiseConfig.IsMovedBy ρ),
      ∃ C : ℝ, ∀ s : ℝ, 1 ≤ s →
            AEMeasurable (fun ω => passageTime (ρ (W ω)) 0 (s • e₁)) P ∧
              evariance (fun ω => passageTime (ρ (W ω)) 0 (s • e₁)) P ≤
                ENNReal.ofReal (C * s ^ ((2 : ℝ) / 3)) :=
  FPPFluctuations.variance_passageTime_le_rpow_of_isWhiteNoise

public theorem problem_variance_passageTime_le_rpow_of_isPoissonProcess :
    ∀ {lam : ℝ≥0} (_hlam : 0 < lam)
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {η : Ω → Measure (Pt 1)} (_hη : IsPoissonProcess lam η P)
      {ρ : Measure (Pt 1) → Pt 1 → ℝ}
      (_hρ : IsLocalDensity PoissonConfig.AgreeOn PoissonConfig.IsMovedBy ρ),
      ∃ C : ℝ, ∀ s : ℝ, 1 ≤ s →
            AEMeasurable (fun ω => passageTime (ρ (η ω)) 0 (s • e₁)) P ∧
              evariance (fun ω => passageTime (ρ (η ω)) 0 (s • e₁)) P ≤
                ENNReal.ofReal (C * s ^ ((2 : ℝ) / 3)) :=
  FPPFluctuations.variance_passageTime_le_rpow_of_isPoissonProcess

open FPPLattice CurvatureVariance

public theorem problem_evariance_passageTime_rpow_bounds_of_atom_lt_half :
    ∀ (F : Measure ℝ≥0)
      [IsProbabilityMeasure F] (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b *
        x)) F)
      (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ ε : ℝ, 0 < ε ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : Vertex 1, z ≠ 0 →
            ENNReal.ofReal ((c * ‖point z‖ ^ ((1 : ℝ) / 4 + ε)) ^ 2) ≤
                evariance (fun ω => (passageTime ω 0 z : ℝ)) P ∧
              evariance (fun ω => (passageTime ω 0 z : ℝ)) P ≤
                ENNReal.ofReal ((C * ‖point z‖ ^ ((1 : ℝ) / 2 - ε)) ^ 2) :=
  FPPLattice.evariance_passageTime_rpow_bounds_of_atom_lt_half

public theorem problem_isC1HolderOnCircle_timeConstant_of_atom_lt_half :
    ∀ (F : Measure ℝ≥0)
      [IsProbabilityMeasure F] (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b *
        x)) F)
      (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ ε : ℝ, 0 < ε ∧ IsC1HolderOnCircle μ (1 / 2 + ε) :=
  FPPLattice.isC1HolderOnCircle_timeConstant_of_atom_lt_half

public theorem problem_passageTime_scaleR_bounds_of_atom_lt_half :
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
            AEMeasurable (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
            ENNReal.ofReal ((c * scaleR μ n t) ^ 2) ≤
                evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
            evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
                ENNReal.ofReal ((C * scaleR μ n t) ^ 2) ∧
            (∀ x : ℝ, 1 ≤ x →
              P {ω | C * x ^ 2 * scaleR μ n t <
                  |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
                ENNReal.ofReal (Real.exp (-x))) ∧
            ENNReal.ofReal c ≤
              P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
                  n * slopeCost μ t - c * scaleR μ n t} :=
  FPPLattice.passageTime_scaleR_bounds_of_atom_lt_half

public theorem problem_evariance_passageTime_asymp_of_secondDiff_of_atom_lt_half :
    ∀ (F : Measure ℝ≥0)
      [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (p a b u₀ : ℝ)
      (_hp : 1 < p) (_ha : 0 < a) (_hb : 0 < b) (_hu₀ : 0 < u₀),
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ t : ℝ, |t| ≤ 1 →
            (∀ u : ℝ, 0 < u → u ≤ u₀ → a * u ^ p ≤ secondDiff μ t u ∧ secondDiff μ t u ≤
              b * u ^ p) →
            ∀ n : ℕ, n₀ ≤ n →
              ENNReal.ofReal ((c * (n : ℝ) ^ ((p - 1) / (2 * p - 1))) ^ 2) ≤
                  evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
                evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
                  ENNReal.ofReal ((C * (n : ℝ) ^ ((p - 1) / (2 * p - 1))) ^ 2) :=
  FPPLattice.evariance_passageTime_asymp_of_secondDiff_of_atom_lt_half

public theorem problem_secondDiff_ge_of_evariance_le_of_atom_lt_half :
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (C : ℝ) (n₀ : ℕ),
      ∃ c u₀ : ℝ, 0 < c ∧ 0 < u₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
            (∀ n : ℕ, n₀ ≤ n →
              evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
                ENNReal.ofReal ((C * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2)) →
            ∀ u : ℝ, 0 < u → u ≤ u₀ → c * u ^ 2 ≤ secondDiff μ t u :=
  FPPLattice.secondDiff_ge_of_evariance_le_of_atom_lt_half

public theorem problem_measure_abs_passageTime_sub_gt_le_of_bounds_of_atom_lt_half :
    ∀ (F : Measure ℝ≥0)
      [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t₀ : ℝ) (_ht₀ : |t₀| ≤ 1)
      (d₀ D₀ b₀ δ r : ℝ) (_hd₀ : 0 < d₀) (_hD₀ : 0 < D₀) (_hδ : 1 / 2 < δ) (_hδ₁ : δ ≤ 1)
      (_hr : 0 < r)
      (_hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
      slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)),
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ u : ℝ, 1 ≤ u →
            P {ω | C * n * ((y : ℝ) / n - t₀) ^ 2 + u * (n : ℝ) ^ ((1 : ℝ) / 3) <
                |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
              ENNReal.ofReal
                (C * Real.exp (-(c * min (u ^ ((3 : ℝ) / 2)) (u * (n : ℝ) ^ ((1 : ℝ) / 3))))) :=
  FPPLattice.measure_abs_passageTime_sub_gt_le_of_bounds_of_atom_lt_half

public theorem problem_passageTime_oneThird_of_curvatureBounds_of_atom_lt_half :
    ∀ (F : Measure ℝ≥0)
      [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t₀ : ℝ) (_ht₀ : |t₀| ≤ 1)
      (κ K b₀ r : ℝ) (_hκ : 0 < κ) (_hr : 0 < r)
      (_hG : ∀ v : ℝ, |v| ≤ r →
      κ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
      slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ K * v ^ 2),
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ,
            (∀ n : ℕ, n₀ ≤ n →
              ENNReal.ofReal ((c * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2) ≤
                  evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t₀))) : ℝ)) P ∧
                evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t₀))) : ℝ)) P ≤
                  ENNReal.ofReal ((C * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2)) ∧
            ∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 1 ≤ u →
              P {ω | u * (n : ℝ) ^ ((1 : ℝ) / 3) <
                  |(passageTime ω 0 (vtx n (round ((n : ℝ) * t₀))) : ℝ) -
                    μ.val (point (vtx n (round ((n : ℝ) * t₀))))|} ≤
                ENNReal.ofReal
                  (C * Real.exp (-(c * min (u ^ ((3 : ℝ) / 2)) (u * (n : ℝ) ^ ((1 : ℝ) / 3))))) :=
  FPPLattice.passageTime_oneThird_of_curvatureBounds_of_atom_lt_half

open FPPCurvature CurvatureVariance FPPLattice

public theorem problem_evariance_and_mean_passageTime_oneThird_of_useful :
    ∀ (F : Measure ℝ≥0)
      [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_huse₀ : minWeight F = 0 → F {0} < 1 / 2)
      (_huse : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb)
      (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : Vertex 1, z ≠ 0 →
            Integrable (fun ω => (passageTime ω 0 z : ℝ)) P ∧
            ENNReal.ofReal ((c * ‖point z‖ ^ ((1 : ℝ) / 3)) ^ 2) ≤
                evariance (fun ω => (passageTime ω 0 z : ℝ)) P ∧
            evariance (fun ω => (passageTime ω 0 z : ℝ)) P ≤
                ENNReal.ofReal ((C * ‖point z‖ ^ ((1 : ℝ) / 3)) ^ 2) ∧
            c * ‖point z‖ ^ ((1 : ℝ) / 3) ≤ (∫ ω, (passageTime ω 0 z : ℝ) ∂P) - μ.val (point z) ∧
            (∫ ω, (passageTime ω 0 z : ℝ) ∂P) - μ.val (point z) ≤ C * ‖point z‖ ^ ((1 : ℝ) / 3) :=
  FPPCurvature.evariance_and_mean_passageTime_oneThird_of_useful

public theorem problem_measure_abs_passageTime_sub_gt_le_of_useful :
    ∀ (F : Measure ℝ≥0)
      [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_huse₀ : minWeight F = 0 → F {0} < 1 / 2)
      (_huse : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb)
      (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ C : ℝ, 0 < C ∧ ∀ z : Vertex 1, z ≠ 0 → ∀ v : ℝ, 1 ≤ v →
            P {ω | C * v ^ 2 * ‖point z‖ ^ ((1 : ℝ) / 3) <
                |(passageTime ω 0 z : ℝ) - μ.val (point z)|} ≤ ENNReal.ofReal (Real.exp (-v)) :=
  FPPCurvature.measure_abs_passageTime_sub_gt_le_of_useful

public theorem problem_contDiff_two_slopeCost_of_useful :
    ∀ (F : Measure ℝ≥0)
      [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_huse₀ : minWeight F = 0 → F {0} < 1 / 2)
      (_huse : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb)
      (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ContDiff ℝ 2 (slopeCost μ) ∧
          ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
            (∀ t : ℝ, |t| ≤ 1 → c ≤ iteratedDeriv 2 (slopeCost μ) t ∧ iteratedDeriv 2 (slopeCost μ)
              t ≤ C) ∧
            ∃ γ K : ℝ≥0, 0 < γ ∧ HolderOnWith K γ (iteratedDeriv 2 (slopeCost μ)) (Set.Icc (-1) 1)
              :=
  FPPCurvature.contDiff_two_slopeCost_of_useful

public theorem problem_curvature_limitShape_pos_holder_of_useful :
    ∀ (F : Measure ℝ≥0)
      [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_huse₀ : minWeight F = 0 → F {0} < 1 / 2)
      (_huse : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb)
      (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      let x : ℝ → ℝ := fun t => 1 / slopeCost μ t
          let y : ℝ → ℝ := fun t => t / slopeCost μ t
          let κ : ℝ → ℝ := fun t =>
            (deriv x t * iteratedDeriv 2 y t - deriv y t * iteratedDeriv 2 x t) /
              ((deriv x t) ^ 2 + (deriv y t) ^ 2) ^ ((3 : ℝ) / 2)
          ContDiff ℝ 2 x ∧ ContDiff ℝ 2 y ∧
          ∃ c : ℝ, 0 < c ∧ (∀ t ∈ Set.Icc (-1 : ℝ) 1, c ≤ κ t) ∧
            ∃ γ K : ℝ≥0, 0 < γ ∧ HolderOnWith K γ κ (Set.Icc (-1) 1) :=
  FPPCurvature.curvature_limitShape_pos_holder_of_useful
