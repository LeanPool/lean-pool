/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
public import LeanPool.FPPFluctuations.Lattice.IntPinLogic
public import LeanPool.FPPFluctuations.Lattice.IntPinSwitch.Costs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import LeanPool.FPPFluctuations.Curvature.Natural.Inputs.Upper
import LeanPool.FPPFluctuations.Lattice.IntPin
import LeanPool.FPPFluctuations.Lattice.IntPinGain
import LeanPool.FPPFluctuations.Lattice.IntPinSwitch

/-! Switching, clipped gains, and pinning under (U). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- Conditional (U)-twin of `FPPLattice.int_pin_switch_lag_mass`
(`Lattice/IntPinSwitch/Finishing.lean`).
-/
theorem int_pin_switch_lag_mass_of_useful_of_inputs
    (h_strictConvex_timeConstant_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_pow_common_endpoint_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (κ : ℝ) (_hκ : 0 < κ),
        ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ ≤ κ ∧ ∀ c₀ : ℝ, 0 < c₀ →
          ∀ (t w p lam : ℕ → ℝ) (i j a : ℕ → ℤ),
          Tendsto (fun n => w n / n) atTop (𝓝 0) →
          (∀ᶠ n in atTop, |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ c₀ ≤ w n ∧
            |p n| ≤ μ.val (pt2 0 1) - 4 * κ ∧
            (Real.log n) ^ (-4 : ℝ) ≤ lam n ∧ lam n ≤ lam₀ ∧
            |(i n : ℝ)| ≤ w n / 8 ∧ |(j n : ℝ)| ≤ w n / 8 ∧
            i n < j n ∧ |(a n : ℝ) - n * t n| ≤ w n / 8 ∧
            (∀ u : ℝ, |u| ≤ w n / (2 * n) →
              |deriv (slopeCost μ) (t n + u) - p n| ≤ (Real.log n) ^ (-50 : ℝ))) →
          Tendsto (fun n => P {ω | ¬ ∃ y : ℤ,
            let f := fun y : ℤ => -(n * slopeCost μ (t n)) - p n * ((y : ℝ) - n * t n) +
              lam n * |(y : ℝ) - a n|
            ((stripTime 0 n ω (vtx 0 (i n)) (vtx n y) : EReal) + ↑(p n * i n + f y) =
              powPinCost μ n (t n) (p n) (lam n) (i n) (a n) ω) ∧
            ((stripTime 0 n ω (vtx 0 (j n)) (vtx n y) : EReal) + ↑(p n * j n + f y) ≤
              powPinCost μ n (t n) (p n) (lam n) (j n) (a n) ω + 1)}) atTop (𝓝 0))
    (h_pow_scaleR_le_rpow_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
          ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
            scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ))
    (h_secondDiff_le_rpow_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε))
    (h_slopeCost_deriv_holder_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        (∀ t : ℝ, |t| ≤ 2 → DifferentiableAt ℝ (slopeCost μ) t) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2,
            |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ Λ →
    ∀ (m : ℕ) (n : ℕ → ℕ) (t : ℕ → ℝ), Tendsto n atTop atTop → (∀ j, |t j| ≤ 1) →
    ∀ h : ℚ, 1 ≤ h → h ≤ 2 → ∀ γ : ℝ, |γ| ≤ 1 →
    ∀ r v₀ : ℝ, 0 < r → r < 1 →
    ∀ (H : ℕ → ℝ), Tendsto (fun j => H j / scaleR μ (n j) (t j) ^ 2) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      let N := intDuration h (n j)
      let q := scaleR μ (n j) (t j)
      let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
      let W := scaleR μ (n j) (t j) ^ 2
      ∀ i a : ℤ, |(a : ℝ) - t j * N - v₀ * W| ≤ r * W →
        -(r * W / 2) ≤ (i : ℝ) → (i : ℝ) ≤ -(r * W / 4) →
        let C := intPinCompetition μ N (t j) p lam i a
        let E := intPinSmallEvent μ N (t j) p lam (H j) i a ∩
          intPinSmallEvent μ N (t j) p lam (H j) 0 a
        (volume.prod P) {s : ℝ × Config 1 | s ∈ intNomeetLagWitness C E ∧
          ¬ PowSwitch N (4 * m : ℝ) s.2 C.I₁ C.I₂ C.G₁ C.G₂ C.F s.1} ≤ ENNReal.ofReal ε := by
  exact int_pin_switch_lag_mass_of_inputs (Adm := @UsefulLaw)
    @h_strictConvex_timeConstant_input_of_useful @assumptionW_input_of_useful
    @h_pow_common_endpoint_input_of_useful @h_pow_scaleR_le_rpow_input_of_useful
    @h_secondDiff_le_rpow_input_of_useful @h_slopeCost_deriv_holder_input_of_useful F hexp hU P hP μ
    hμ

/-- Conditional (U)-twin of `FPPLattice.int_pin_clipped_gain` (`Lattice/IntPinGain/Finishing.lean`).
-/
theorem int_pin_clipped_gain_of_useful_of_inputs
    (h_strictConvex_timeConstant_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_secondDiff_le_rpow_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε))
    (h_slopeCost_deriv_holder_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        (∀ t : ℝ, |t| ≤ 2 → DifferentiableAt ℝ (slopeCost μ) t) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2,
            |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (h_pow_common_endpoint_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (κ : ℝ) (_hκ : 0 < κ),
        ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ ≤ κ ∧ ∀ c₀ : ℝ, 0 < c₀ →
          ∀ (t w p lam : ℕ → ℝ) (i j a : ℕ → ℤ),
          Tendsto (fun n => w n / n) atTop (𝓝 0) →
          (∀ᶠ n in atTop, |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ c₀ ≤ w n ∧
            |p n| ≤ μ.val (pt2 0 1) - 4 * κ ∧
            (Real.log n) ^ (-4 : ℝ) ≤ lam n ∧ lam n ≤ lam₀ ∧
            |(i n : ℝ)| ≤ w n / 8 ∧ |(j n : ℝ)| ≤ w n / 8 ∧
            i n < j n ∧ |(a n : ℝ) - n * t n| ≤ w n / 8 ∧
            (∀ u : ℝ, |u| ≤ w n / (2 * n) →
              |deriv (slopeCost μ) (t n + u) - p n| ≤ (Real.log n) ^ (-50 : ℝ))) →
          Tendsto (fun n => P {ω | ¬ ∃ y : ℤ,
            let f := fun y : ℤ => -(n * slopeCost μ (t n)) - p n * ((y : ℝ) - n * t n) +
              lam n * |(y : ℝ) - a n|
            ((stripTime 0 n ω (vtx 0 (i n)) (vtx n y) : EReal) + ↑(p n * i n + f y) =
              powPinCost μ n (t n) (p n) (lam n) (i n) (a n) ω) ∧
            ((stripTime 0 n ω (vtx 0 (j n)) (vtx n y) : EReal) + ↑(p n * j n + f y) ≤
              powPinCost μ n (t n) (p n) (lam n) (j n) (a n) ω + 1)}) atTop (𝓝 0))
    (h_pow_scaleR_le_rpow_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
          ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
            scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ))
    (h_pow_move_save_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (κ : ℝ) (_hκ : 0 < κ),
        ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε →
          ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ δ : ℝ, 0 < δ →
          ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
          ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
          ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (t p : ℝ) (ψ : ℤ → ℝ),
          |t| ≤ 3 / 2 → |p - deriv (slopeCost μ) t| ≤ η →
          (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
          let f := fun y : ℤ => -p * y + ψ y
          PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
          ∃ L : ℝ × Config 1 → ℝ≥0∞, Measurable L ∧
            (∫⁻ lag : ℝ, ∫⁻ ω, L (lag, ω) ∂P) ≤ ENNReal.ofReal δ ∧
          ∃ B : Set (ℝ × Config 1), MeasurableSet B ∧
            (volume.prod P) B ≤ ENNReal.ofReal ε ∧
            (∀ᵐ lag : ℝ ∂volume,
              ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
                (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
                Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
                (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P ∧
                (∀ᵐ ω ∂P, (∀ ξ : Config 1,
                  powShiftedTwoMin n m (powFill (copy ω) ω ξ) I₁ I₂ g₁ g₂ f lag ≤
                    (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)) ∧
                  ((lag, ω) ∉ B → PowSwitch n (4 * m : ℝ) ω I₁ I₂ g₁ g₂ f lag →
                    ENNReal.ofReal p₀ ≤ P {ξ |
                      powShiftedTwoMin n m (powFill (copy ω) ω ξ) I₁ I₂ g₁ g₂ f lag + 2 ≤
                        (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)}))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ m : ℕ, 0 < m ∧ ∃ bGain Λ : ℝ, 0 < bGain ∧ 0 < Λ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ Λ →
    ∀ (n : ℕ → ℕ) (t : ℕ → ℝ), Tendsto n atTop atTop → (∀ j, |t j| ≤ 1) →
    ∀ h : ℚ, 1 ≤ h → h ≤ 2 → ∀ γ : ℝ, |γ| ≤ 1 →
    ∀ r v₀ : ℝ, 0 < r → r < 1 →
    ∀ (H : ℕ → ℝ), Tendsto H atTop atTop →
    Tendsto (fun j => H j / scaleR μ (n j) (t j) ^ 2) atTop (𝓝 0) →
    (∀ᶠ j in atTop,
      let N := intDuration h (n j)
      let q := scaleR μ (n j) (t j)
      let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
      let Fpin := fun i a ω => powPinCost μ N (t j) p lam i a ω
      ∀ i a : ℤ, (i, a) ∈ intPinBox (n j) N μ (t j) r v₀ →
        ENNReal.ofReal (0.95 : ℝ) ≤
          P {ω | Fpin i a ω ∈ Icc ((-(H j) / 4 : ℝ) : EReal) ((H j / 4 : ℝ) : EReal)}) →
    ∀ᶠ j in atTop,
      let N := intDuration h (n j)
      let q := scaleR μ (n j) (t j)
      let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
      let Fpin := fun i a ω => powPinCost μ N (t j) p lam i a ω
      let W := scaleR μ (n j) (t j) ^ 2
      ∀ i a : ℤ, |(a : ℝ) - t j * N - v₀ * W| ≤ r * W →
        -(r * W / 2) ≤ (i : ℝ) → (i : ℝ) ≤ -(r * W / 4) →
        (∫ ω, intLagCost (H j) (Fpin (i - (m : ℤ)) (a - (m : ℤ)) ω) (Fpin 0 a ω) ∂P) +
          bGain ≤ ∫ ω, intLagCost (H j) (Fpin i a ω) (Fpin 0 a ω) ∂P := by
  exact int_pin_clipped_gain_of_inputs (Adm := @UsefulLaw)
    @h_strictConvex_timeConstant_input_of_useful @h_secondDiff_le_rpow_input_of_useful
    @h_slopeCost_deriv_holder_input_of_useful
    (@int_pin_switch_lag_mass_of_useful_of_inputs h_strictConvex_timeConstant_input_of_useful
      h_pow_common_endpoint_input_of_useful h_pow_scaleR_le_rpow_input_of_useful
      h_secondDiff_le_rpow_input_of_useful h_slopeCost_deriv_holder_input_of_useful)
    @h_pow_move_save_input_of_useful F hexp hU P hP μ hμ

/-- Conditional (U)-twin of `FPPLattice.int_pin_of_atom_lt_half` (`Lattice/IntPin/Finishing.lean`).
-/
theorem int_pin_of_useful_of_inputs
    (h_strictConvex_timeConstant_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_secondDiff_le_rpow_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε))
    (h_slopeCost_deriv_holder_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        (∀ t : ℝ, |t| ≤ 2 → DifferentiableAt ℝ (slopeCost μ) t) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2,
            |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (h_pow_common_endpoint_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (κ : ℝ) (_hκ : 0 < κ),
        ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ ≤ κ ∧ ∀ c₀ : ℝ, 0 < c₀ →
          ∀ (t w p lam : ℕ → ℝ) (i j a : ℕ → ℤ),
          Tendsto (fun n => w n / n) atTop (𝓝 0) →
          (∀ᶠ n in atTop, |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ c₀ ≤ w n ∧
            |p n| ≤ μ.val (pt2 0 1) - 4 * κ ∧
            (Real.log n) ^ (-4 : ℝ) ≤ lam n ∧ lam n ≤ lam₀ ∧
            |(i n : ℝ)| ≤ w n / 8 ∧ |(j n : ℝ)| ≤ w n / 8 ∧
            i n < j n ∧ |(a n : ℝ) - n * t n| ≤ w n / 8 ∧
            (∀ u : ℝ, |u| ≤ w n / (2 * n) →
              |deriv (slopeCost μ) (t n + u) - p n| ≤ (Real.log n) ^ (-50 : ℝ))) →
          Tendsto (fun n => P {ω | ¬ ∃ y : ℤ,
            let f := fun y : ℤ => -(n * slopeCost μ (t n)) - p n * ((y : ℝ) - n * t n) +
              lam n * |(y : ℝ) - a n|
            ((stripTime 0 n ω (vtx 0 (i n)) (vtx n y) : EReal) + ↑(p n * i n + f y) =
              powPinCost μ n (t n) (p n) (lam n) (i n) (a n) ω) ∧
            ((stripTime 0 n ω (vtx 0 (j n)) (vtx n y) : EReal) + ↑(p n * j n + f y) ≤
              powPinCost μ n (t n) (p n) (lam n) (j n) (a n) ω + 1)}) atTop (𝓝 0))
    (h_pow_scaleR_le_rpow_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
          ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
            scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ))
    (h_pow_move_save_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (κ : ℝ) (_hκ : 0 < κ),
        ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε →
          ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ δ : ℝ, 0 < δ →
          ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
          ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
          ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (t p : ℝ) (ψ : ℤ → ℝ),
          |t| ≤ 3 / 2 → |p - deriv (slopeCost μ) t| ≤ η →
          (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
          let f := fun y : ℤ => -p * y + ψ y
          PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
          ∃ L : ℝ × Config 1 → ℝ≥0∞, Measurable L ∧
            (∫⁻ lag : ℝ, ∫⁻ ω, L (lag, ω) ∂P) ≤ ENNReal.ofReal δ ∧
          ∃ B : Set (ℝ × Config 1), MeasurableSet B ∧
            (volume.prod P) B ≤ ENNReal.ofReal ε ∧
            (∀ᵐ lag : ℝ ∂volume,
              ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
                (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
                Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
                (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P ∧
                (∀ᵐ ω ∂P, (∀ ξ : Config 1,
                  powShiftedTwoMin n m (powFill (copy ω) ω ξ) I₁ I₂ g₁ g₂ f lag ≤
                    (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)) ∧
                  ((lag, ω) ∉ B → PowSwitch n (4 * m : ℝ) ω I₁ I₂ g₁ g₂ f lag →
                    ENNReal.ofReal p₀ ≤ P {ξ |
                      powShiftedTwoMin n m (powFill (copy ω) ω ξ) I₁ I₂ g₁ g₂ f lag + 2 ≤
                        (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)}))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ lam c : ℝ, 0 < lam ∧ 0 < c ∧
    ∀ (n : ℕ → ℕ) (t : ℕ → ℝ), Tendsto n atTop atTop → (∀ j, |t j| ≤ 1) →
    (∀ j, 0 < scaleR μ (n j) (t j)) →
    ∀ h : ℚ, 1 ≤ h → h ≤ 2 → ∀ γ : ℝ, |γ| ≤ 1 →
    ∀ r v₀ : ℝ, 0 < r → r < 1 →
    ∀ (H : ℕ → ℝ), Tendsto H atTop atTop →
    Tendsto (fun j => H j / scaleR μ (n j) (t j) ^ 2) atTop (𝓝 0) →
    (∀ᶠ j in atTop,
      let N := intDuration h (n j)
      let q := scaleR μ (n j) (t j)
      let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
      let Fpin := fun i a ω => powPinCost μ N (t j) p lam i a ω
      ∀ i a : ℤ, (i, a) ∈ intPinBox (n j) N μ (t j) r v₀ →
        ENNReal.ofReal (0.95 : ℝ) ≤
          P {ω | Fpin i a ω ∈ Icc ((-(H j) / 4 : ℝ) : EReal) ((H j / 4 : ℝ) : EReal)}) →
    ∀ᶠ j in atTop, c * r * scaleR μ (n j) (t j) ^ 2 ≤ H j ^ 2 := by
  exact int_pin_of_atom_lt_half_of_inputs (Adm := @UsefulLaw)
    @h_strictConvex_timeConstant_input_of_useful @assumptionW_input_of_useful
    (@int_pin_clipped_gain_of_useful_of_inputs h_strictConvex_timeConstant_input_of_useful
      h_secondDiff_le_rpow_input_of_useful h_slopeCost_deriv_holder_input_of_useful
      h_pow_common_endpoint_input_of_useful h_pow_scaleR_le_rpow_input_of_useful
      h_pow_move_save_input_of_useful)
    @h_secondDiff_le_rpow_input_of_useful F hexp hU P hP μ hμ

end FPPCurvature
